import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36146 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260721) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 128654940913716) (lf 125905692565667) (lf 125905692565667)) (node (lf 117661570228418) (lf 8412724221582542372950) (lf 117661570228418) (lf 117661570228418)) (node (lf 1603338648727093284) (lf 999906881764573252) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 126456051843126) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040845519) (lf 7231862342004387381256) (lf 16040845519) (lf 16040845519)) (lf 131407411765419)) (node (node (lf 10256632915856673923090) (lf 126454038577176) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12282405043) (lf 9150620990736868098106) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631495) (lf 7969732112650693017622) (lf 122609976631495) (lf 122609976631495)) (lf 679987)) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 434205) (lf 139653681234026) (lf 434205) (lf 434205)) (node (lf 69825364451407) (lf 7674701306558673305632) (lf 69825364451407) (lf 69825364451407)) (lf 1974497))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 1324114369164140578) (lf 8043735278220454035508) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 129206375243971) (lf 9371981937213971415130) (lf 129206375243971) (lf 129206375243971)) (node (lf 61029808136231) (lf 1044957171689521246) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3309935) (lf 9731940489) (lf 9731940489)) (node (lf 3288702989) (lf 8265105215404137693238) (lf 3288702989) (lf 3288702989)) (node (lf 1080987069898670284) (lf 7969903241739952013320) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 69826438324303)) (node (node (lf 1253401) (lf 7896161310237346398232) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 119860458373196) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1044936278686892054) (lf 48934106603545) (lf 48934106603545)) (lf 8523800631)) (node (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019321196298414) (lf 125358687682646) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699612319) (lf 972878685588357156) (lf 140202699612319) (lf 140202699612319)) (lf 3326217))) (node (node (node (lf 1188963496839159812) (lf 3244369) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15637815463) (lf 8855419039062914973748) (lf 15637815463) (lf 15637815463)) (node (lf 1495239061920104460) (lf 9371981942711529554020) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 135805189808295) (lf 8781623065464292442182) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1466515) (lf 3506553) (lf 1466515) (lf 1466515)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 7969786150348663422988) (lf 14430134419) (lf 14430134419)) (lf 140203773485263)) (node (node (lf 14564139161) (lf 8855464059666025971736) (lf 14564139161) (lf 14564139161)) (node (lf 135801968320663) (lf 119861129461846) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493337) (lf 8781397861293667696666) (lf 123709622493337) (lf 123709622493337)) (lf 1693419988264484952)) (node (node (lf 725166411895472272) (lf 131952938975276) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14161633475) (lf 128658162139236) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 936849888703545382) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277079))) (node (node (node (lf 95118293049477) (lf 3277145) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279761125512) (lf 8855491096656953032756) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (lf 16175145191)) (node (node (lf 12147957893) (lf 98966247473176) (lf 12147957893) (lf 12147957893)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 828747003898052630) (lf 52232775721031) (lf 52232775721031)) (lf 16175194345)) (node (node (lf 981886983818403986) (lf 116558702215196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1116994424628740248) (lf 126458870415456) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 122610245066955) (lf 828753601639006240) (lf 122610245066955) (lf 122610245066955)) (lf 17114783983)) (node (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 8043744303011894837332) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 855785096081817648) (lf 15504023779) (lf 15504023779)) (lf 3227941)))) (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 116560312827956) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575865442498) (lf 9371972927815693402198) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 127558718603460) (lf 999907981276201030) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 113261375897744) (lf 3506533) (lf 113261375897744) (lf 113261375897744)) (node (lf 1053937981860438178) (lf 139650191573046) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 62128917192781) (lf 828755799051681800) (lf 62128917192781) (lf 62128917192781)) (lf 130857655943338)) (node (node (lf 10256777044239291965458) (lf 139648178307096) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12550856883) (lf 1671244) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 8781397859094644441110) (lf 122609976533143) (lf 122609976533143)) (lf 2023603)) (node (node (lf 6375596055) (lf 7527091331768779194412) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 119860458373196) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 8560181050895361425440) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 8855392017465150701620) (lf 15503515811) (lf 15503515811)) (node (lf 129207314768067) (lf 9372063002007264231514) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108608643271) (lf 7969876249829001691198) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715081) (lf 3457393) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 8412697182392592056374) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653840) (lf 8781623031379431981064) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 110620845065368920025317422)) (node (node (lf 48930482233353) (lf 8043744270026546003992) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578646) (lf 131955086458956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 8191327228716233981974) (lf 66526963769429) (lf 66526963769429)) (lf 17114800375)) (node (node (lf 53328528744465) (lf 125355869110316) (lf 53328528744465) (lf 53328528744465)) (node (lf 9371806279240076607646) (lf 139652339056726) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8265145767599913156766) (lf 7969903257133114802212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260685))) (node (node (node (lf 9731907717) (lf 3375445) (lf 9731907717) (lf 9731907717)) (node (lf 12416589989) (lf 8634085131775761973300) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 9150639029324633423974) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076843046387410583718) (lf 8781695128555888640080) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 131953878499386) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 972878683977744396) (lf 1744981) (lf 1744981)) (lf 8855513644349823500462)) (node (node (lf 10404368998033204142098) (lf 9150638986443679940632) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9076626847213796245654) (lf 128657222615126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9150593986187843240088) (lf 855785094605422618) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 16712130793)) (node (node (lf 1008894837821472912) (lf 8412679162496524402732) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042021443) (lf 128658296356966) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321425) (lf 1071957877524906022) (lf 15101321425) (lf 15101321425)) (lf 3522841))) (node (node (node (lf 774704907479523460) (lf 3440987) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827026571307) (lf 9372026952319524274228) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 828747002958528520) (lf 6375989319) (lf 6375989319)) (lf 16712081641)) (node (node (lf 14295474309) (lf 100065759117336) (lf 14295474309) (lf 14295474309)) (node (lf 1369155862660497424) (lf 8855392020763685584954) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215151174) (lf 6125039690877872898070) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16175194289)) (node (node (lf 2214830107) (lf 125354795368476) (lf 2214830107) (lf 2214830107)) (node (lf 105015911276699) (lf 139653010145376) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244874) (lf 828759099197227040) (lf 122060489244874) (lf 122060489244874)) (lf 17114718399)) (node (node (lf 8338730055520019054755) (lf 9150404814656219037748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 8412724220483030745172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772475619) (lf 1071957878195994672) (lf 15772475619) (lf 15772475619)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 126455917625396) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979607107) (lf 9372026971011221946454) (lf 58829979607107) (lf 58829979607107)) (node (lf 127558718357668) (lf 1044946176573243466) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 3288473613) (lf 3359083) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 119858981978166) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 891813890416492552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 62129856929895)) (node (node (lf 118208171532435) (lf 119856968712216) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 1835104) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 7231916392896497319958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135255098540210)) (node (node (lf 12819112095) (lf 8412535047308448284716) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 123159530176596) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 8560262115688654241824) (lf 123710025162959) (lf 123710025162959)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 8265105214304626065460) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173263995074) (lf 8855473106447699329120) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 135805324288199) (lf 8781587032269226901566) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14027071633) (lf 3424627) (lf 14027071633) (lf 14027071633)) (node (lf 95119165653132) (lf 8855446061760190873654) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704933395) (lf 7969714092754625363980) (lf 5704933395) (lf 5704933395)) (lf 140203907735787)) (node (node (lf 10268893321) (lf 8265123213309972791320) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565912) (lf 6125039693076896153626) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 17114783975)) (node (node (lf 10625756950164884619280) (lf 136350985551916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 131956025983066) (lf 5033746499) (lf 5033746499)) (node (lf 9371950412022486253726) (lf 828755801064947750) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211535))) (node (node (node (lf 9887652997286160605188) (lf 3490133) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15637717129) (lf 8486529193584326639668) (lf 15637717129) (lf 15637717129)) (node (lf 936861435992506508) (lf 9150666053121420951658) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129454243941)) (node (node (lf 12147957907) (lf 3441023) (lf 12147957907) (lf 12147957907)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647172) (lf 7969849200743446724620) (lf 186922681647172) (lf 186922681647172)) (lf 1974385)) (node (node (lf 102814874558611) (lf 7896017197248293535772) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107974297) (lf 123159932829786) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 972878684917268506) (lf 1794139) (lf 1794139)) (lf 136904835801273)) (node (node (lf 2885984291) (lf 8486511174787770613804) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 131957099724906) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709622460577) (lf 8560262118987189125158) (lf 123709622460577) (lf 123709622460577)) (lf 3277083))) (node (node (node (lf 918828892453707908) (lf 3244383) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10994736881380318601250) (lf 8486340043499488362550) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14027448519) (lf 6493974564656153624584) (lf 14027448519) (lf 14027448519)) (lf 61030076604459)) (node (node (lf 954848893111255172) (lf 102264782405656) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11879686289) (lf 8634040099078023069754) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 7305631311597431685142) (lf 119311441748167) (lf 119311441748167)) (lf 132506789224625)) (node (node (lf 10537361549) (lf 136349911810076) (lf 10537361549) (lf 10537361549)) (node (lf 104466155454618) (lf 136354743648356) (lf 104466155454618) (lf 104466155454618)) (node (lf 1826911) (lf 855785095008075808) (lf 1826911) (lf 1826911)) (lf 140204310257855)) (node (node (lf 55528357404677) (lf 1474612) (lf 55528357404677) (lf 55528357404677)) (node (lf 1468220762757849154) (lf 9371972926716181774420) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15772442787) (lf 8781623053369664536624) (lf 15772442787) (lf 15772442787)) (lf 3326247)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 8634085152666482901082) (lf 113813212455107) (lf 113813212455107)) (node (lf 65427989127207) (lf 1071971072872398928) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5435957257) (lf 3506539) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 999900281473581064) (lf 132505178595533) (lf 132505178595533)) (lf 62129856897071)) (node (node (lf 963857191877664914) (lf 131951596797976) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622771) (lf 1966192) (lf 12416622771) (lf 12416622771)) (node (lf 9076798001593970114710) (lf 855785094336987158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121147479)) (node (node (lf 14966579355) (lf 102266124582956) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866527) (lf 136353669906516) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245099727) (lf 828755800930730020) (lf 122610245099727) (lf 122610245099727)) (lf 3211529))) (node (node (node (lf 1351813) (lf 3457357) (lf 1351813) (lf 1351813)) (node (lf 11208532105) (lf 9371909858729212428340) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 9371999954911015813216) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 7969930296323065118788) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 112162668904506) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7969741114352389636108) (lf 14295916739) (lf 14295916739)) (lf 132507192058031)) (node (node (lf 10805780617) (lf 8486511163792654336024) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841239) (lf 128657088397396) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441764505) (lf 8781370839695903424538) (lf 119311441764505) (lf 119311441764505)) (lf 16577781943)) (node (node (lf 88521223381137) (lf 119858310889516) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235326147) (lf 128657893703776) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 855785095410728998) (lf 53332689952801) (lf 53332689952801)) (lf 3326223))) (node (node (node (lf 112709673787525) (lf 3424599) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637880969) (lf 8634112153373526245428) (lf 15637880969) (lf 15637880969)) (node (lf 1695823) (lf 7969624018563054534664) (lf 1695823) (lf 1695823)) (lf 132506789404901)) (node (node (lf 14295670931) (lf 94568200896536) (lf 14295670931) (lf 14295670931)) (node (lf 12819226791) (lf 125356808634426) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 8560262104693537964044) (lf 14295916741) (lf 14295916741)) (lf 1657386792662138960)) (node (node (lf 120409073868947) (lf 102265050841116) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297241) (lf 131956025983066) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558297154224275482) (lf 828752502127362080) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1720444884563640414)) (node (node (lf 11476967587) (lf 8855473077860397006892) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 139654083887216) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 972878685991010346) (lf 1859683) (lf 1859683)) (lf 3277089))) (node (node (node (lf 647215) (lf 3408225) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 117659958689846) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 7969714090555602108424) (lf 14966972619) (lf 14966972619)) (lf 1630363545428901930)) (node (node (lf 954862087519273092) (lf 117657945423896) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1080961229026328720) (lf 8855419042361449857082) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 8560009908611962896406) (lf 122610110881943) (lf 122610110881943)) (lf 974931)) (node (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (node (lf 483381) (lf 136354877866086) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 972878685319921696) (lf 53332690001951) (lf 53332690001951)) (lf 2089201)) (node (node (lf 10773348927598900822020) (lf 119858847760436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118211393151171) (lf 8486484176279750525014) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139018789) (lf 999903583229689918) (lf 57731139018789) (lf 57731139018789)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 131953475846196) (lf 125906229436579) (lf 125906229436579)) (node (lf 126457663250626) (lf 8486511197877514797142) (lf 126457663250626) (lf 126457663250626)) (node (lf 128108474425541) (lf 1044942878038360132) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 128655075131446) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 7969732104954111623176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 129207851638955)) (node (node (lf 10256777031044749778962) (lf 128653061865496) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12550840499) (lf 9150639005135377612858) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 6494001593950499291158) (lf 122609976631447) (lf 122609976631447)) (lf 1666396739890462770)) (node (node (lf 4228112411) (lf 8412526040109193527340) (lf 4228112411) (lf 4228112411)) (node (lf 368669) (lf 136355548954736) (lf 368669) (lf 368669)) (node (lf 69825364418639) (lf 7969849211738563002400) (lf 69825364418639) (lf 69825364418639)) (lf 139654621692128))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164197927) (lf 8265096207105371308084) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 129207314784459) (lf 9150639022727563657306) (lf 129207314784459) (lf 129207314784459)) (node (lf 108203214782563847118798918) (lf 1071978769453793374) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 3342703) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 8486466144289054965814) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 7969930263337716285448) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 69826438324271)) (node (node (lf 18143619768329) (lf 8412670144302153367576) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680279) (lf 123158993305676) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 1071957876451164182) (lf 66526963769431) (lf 66526963769431)) (lf 7986798679)) (node (node (lf 1318945) (lf 117659287601196) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298398) (lf 126458199326806) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699579599) (lf 999900283352629284) (lf 140202699579599) (lf 140202699579599)) (lf 3178765))) (node (node (node (lf 1188963496839159812) (lf 3260753) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12416508041) (lf 9150566944242804670516) (lf 12416508041) (lf 12416508041)) (node (lf 1495237412451287052) (lf 9150639028225121796196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9076870068535266394310) (lf 8560289158177139441734) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1728659) (lf 3539321) (lf 1728659) (lf 1728659)) (node (lf 7449468971) (lf 125356808634426) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 855785093665898508) (lf 14698569923) (lf 14698569923)) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 9371972893730832941080) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762026649) (lf 828755800259641370) (lf 136903762026649) (lf 136903762026649)) (lf 206716307161192)) (node (node (lf 8264866511433774596240) (lf 136350985551916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15235375299) (lf 131956697071716) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 972878685722574886) (lf 123710025179345) (lf 123710025179345)) (lf 3293463))) (node (node (node (lf 112710479093893) (lf 3342681) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936280432230536) (lf 9150639001836842729524) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302214727) (lf 7969669054559328321544) (lf 5302214727) (lf 5302214727)) (lf 16712016103)) (node (node (lf 14295441541) (lf 8264952076524132401176) (lf 14295441541) (lf 14295441541)) (node (lf 62125695672337) (lf 7822338323837052616762) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 7010456384819777716246) (lf 48934106488855) (lf 48934106488855)) (lf 132507192074449)) (node (node (lf 981886983952621714) (lf 117658213859356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 7231871362397781671968) (lf 122610245066907) (lf 122610245066907)) (lf 17114783967)) (node (node (lf 15235080355) (lf 7896026217641687826484) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 936849889374634032) (lf 15772459235) (lf 15772459235)) (lf 3260709)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 117659824472116) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 8634112172065223917654) (lf 1663051) (lf 1663051)) (node (lf 127558718603428) (lf 1044943977549987910) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 112162400469046) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192721) (lf 7010555456314998652936) (lf 62128917192721) (lf 62128917192721)) (lf 129207784521898)) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 1736788) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 828755799991205910) (lf 135804653068439) (lf 135804653068439)) (lf 1859795)) (node (node (lf 6375858207) (lf 7896026213243641315372) (lf 6375858207) (lf 6375858207)) (node (lf 69823216672815) (lf 136353133035596) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195735) (lf 8560199065293870940192) (lf 123710025195735) (lf 123710025195735)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 9150539922645040398388) (lf 12282355879) (lf 12282355879)) (node (lf 981897982156300482) (lf 8855464099248444571744) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135805726957799) (lf 7969885257028256448574) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 8634058111277509328950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 828744804203675660) (lf 1728595) (lf 1728595)) (lf 110621361578709332567638062)) (node (node (lf 1261056276323049494) (lf 8265105198911463276568) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 93696104730988573316399126) (lf 136353133035596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332377) (lf 8560262110191096102934) (lf 53332287332377) (lf 53332287332377)) (lf 16712130791)) (node (node (lf 10625473221738958618640) (lf 126455380754476) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1597507) (lf 123159932829786) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161194654) (lf 8191327236412815376420) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293453))) (node (node (node (lf 10268778629) (lf 3391829) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 8855446060660679245876) (lf 11879620745) (lf 11879620745)) (node (lf 114912724033677) (lf 9371999958209550696550) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 8560289168072744091736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522516036) (lf 999900281742016524) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 9372026984762365821102)) (node (node (lf 10404369013426501156891) (lf 9150666008041444212760) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9076653869361651826838) (lf 131955757547606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117012018962530456) (lf 882806692369694746) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 16712130777)) (node (node (lf 1008894837687255184) (lf 8486466138791496826924) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55531042086981) (lf 131956831289446) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 7969876236634862157862) (lf 123710025113761) (lf 123710025113761)) (lf 3162395))) (node (node (node (lf 918820095555379332) (lf 3473755) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58827831877675) (lf 9372062981116543303732) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 7969687068957837836296) (lf 7449731143) (lf 7449731143)) (lf 1117024664621465828)) (node (node (lf 14295670941) (lf 8264961083723387158552) (lf 14295670941) (lf 14295670941)) (node (lf 11879702701) (lf 8043744288718243676218) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 6493974572352735019030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132507191877809)) (node (node (lf 1946378253) (lf 126454307012636) (lf 1946378253) (lf 1946378253)) (node (lf 105015911211163) (lf 126459138850916) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244826) (lf 7010555469509138186272) (lf 122060489244826) (lf 122060489244826)) (lf 17114587327)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 8855446078252865290324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007363) (lf 7969885249331675054128) (lf 15504007363) (lf 15504007363)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 128654940913716) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500821782594) (lf 9372062999808240975958) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1892455) (lf 972891881070067792) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3391851) (lf 5435957261) (lf 5435957261)) (node (lf 3288703019) (lf 123157516910646) (lf 3288703019) (lf 3288703019)) (node (lf 12396716473473078771728) (lf 909828288926007304) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 69826572574827)) (node (node (lf 118209782145171) (lf 123155503644696) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 1867876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 7305703369191469744150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023543)) (node (node (lf 14966595743) (lf 8855256905078282829868) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 125358553464916) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202833862871) (lf 8781623044573571514400) (lf 140202833862871) (lf 140202833862871)) (lf 3547567))) (node (node (node (lf 1155205) (lf 3195211) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652258) (lf 8412679166894570913844) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053962173398212802) (lf 9150621011627589025888) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 128108608413863) (lf 8191327250706466537534) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 96768634421388) (lf 9371981917422762115126) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 828752500785184780) (lf 6107619411) (lf 6107619411)) (lf 132507192090831)) (node (node (lf 12416393367) (lf 9150566928849641881624) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498008) (lf 828750302701420570) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 17114783959)) (node (node (lf 88521357631641) (lf 139649520484396) (lf 88521357631641) (lf 88521357631641)) (node (lf 13356277955) (lf 139652607492186) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 828759099599880230) (lf 1843297) (lf 1843297)) (lf 3244303))) (node (node (node (lf 9887797112474236461060) (lf 3539285) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12416589961) (lf 8855464075059188760628) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260748) (lf 9372063010803357253738) (lf 114362968260748) (lf 114362968260748)) (lf 66527500755045)) (node (node (lf 14295441555) (lf 3473791) (lf 14295441555) (lf 14295441555)) (node (lf 11745452199) (lf 117660227125306) (lf 11745452199) (lf 11745452199)) (node (lf 186922882998340) (lf 7969885229540465754124) (lf 186922882998340) (lf 186922882998340)) (lf 62129856913489)) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 125358956118106) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909905947) (lf 999900282681540634) (lf 52232909905947) (lf 52232909905947)) (lf 1121531562716496056)) (node (node (lf 3422855203) (lf 8855446056262632734764) (lf 3422855203) (lf 3422855203)) (node (lf 11953940565910645915652) (lf 136355146301546) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101272225) (lf 828759099868315690) (lf 15101272225) (lf 15101272225)) (lf 3178785))) (node (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 1490998) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966989007) (lf 828750301493461000) (lf 14966989007) (lf 14966989007)) (lf 58830516477995)) (node (node (lf 954862087519273106) (lf 1245208) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16174686381) (lf 9371909862027747311674) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 7674566193072293806102) (lf 119311441748119) (lf 119311441748119)) (lf 16174948529)) (node (node (lf 10805813389) (lf 139648446742556) (lf 10805813389) (lf 10805813389)) (node (lf 104466155389082) (lf 139653278580836) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034775) (lf 882806692772347936) (lf 53332690034775) (lf 53332690034775)) (lf 140203773386943)) (node (node (lf 10773132750418740527108) (lf 112162266251316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229558850871362) (lf 8634112170965712289876) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 8634112179769926238370) (lf 891817192172601406) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162411)))) (node (node (node (node (lf 106663500726404) (lf 3547567) (lf 106663500726404) (lf 106663500726404)) (node (lf 56628540203047) (lf 7822338320538517733428) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 8855446081551400173658) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273252903) (lf 999917876880851032) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3162479) (lf 3288604689) (lf 3288604689)) (node (lf 3020251149) (lf 136351656640566) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353741) (lf 1044936277747367944) (lf 132506252353741) (lf 132506252353741)) (lf 69826572574767)) (node (node (lf 963870386017198226) (lf 136349643374616) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12148170917) (lf 2031736) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 936849887629803542) (lf 1777753) (lf 1777753)) (lf 8121147447)) (node (node (lf 12819095703) (lf 8264979109117012951084) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833775) (lf 139652204838996) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612375) (lf 7969759141945038684196) (lf 140202699612375) (lf 140202699612375)) (lf 3227913))) (node (node (node (lf 1613957) (lf 3490125) (lf 1613957) (lf 1613957)) (node (lf 15637733541) (lf 8265123228703135580212) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 9150666047623862812768) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941383) (lf 8191327254005001420868) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3422773267) (lf 3424633) (lf 3422773267) (lf 3422773267)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 828755799320117260) (lf 14295916691) (lf 14295916691)) (lf 140203773485287)) (node (node (lf 12416458905) (lf 8855446045267516456984) (lf 12416458905) (lf 12416458905)) (node (lf 100617327796375) (lf 131955623329876) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509721) (lf 7969732114849716273178) (lf 123709622509721) (lf 123709622509721)) (lf 16577650871)) (node (node (lf 123705863938201) (lf 125355869110316) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624729795) (lf 136354475212896) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 882806693175001126) (lf 53332287299617) (lf 53332287299617)) (lf 3162391))) (node (node (node (lf 95118293082253) (lf 3490135) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 8855473082258443518004) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 5682272789415183171592) (lf 5436465227) (lf 5436465227)) (lf 136904835916005)) (node (node (lf 10537345157) (lf 94568200896536) (lf 10537345157) (lf 10537345157)) (node (lf 16040452263) (lf 128655343566906) (lf 16040452263) (lf 16040452263)) (node (lf 14564368581) (lf 8781623033578455236620) (lf 14564368581) (lf 14564368581)) (lf 1657386792662138928)) (node (node (lf 837756402579759250) (lf 7896044218846057807900) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622745) (lf 136354072559706) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224209946) (lf 7969732118148251156512) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1720444884563640382)) (node (node (lf 12013838499) (lf 9371981911925203976236) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 139654620758136) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1044936280029069354) (lf 6913040483) (lf 6913040483)) (lf 3326241))) (node (node (node (lf 1216014783430770704) (lf 3440993) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 129204227498147) (lf 119858981978166) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 8560009900915381501960) (lf 16040714443) (lf 16040714443)) (lf 1630361895557480490)) (node (node (lf 1237015) (lf 119856968712216) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 9150566947541339553850) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8781370837496880168982) (lf 135804250415303) (lf 135804250415303)) (lf 974899)) (node (node (lf 2214846487) (lf 136349911810076) (lf 2214846487) (lf 2214846487)) (node (lf 483373) (lf 139653412798566) (lf 483373) (lf 483373)) (node (lf 69825498701855) (lf 999900283084193824) (lf 69825498701855) (lf 69825498701855)) (lf 2089185)) (node (node (lf 11611185315) (lf 123157382692916) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 8634058128869695373398) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603338648727339076) (lf 1044939579503476798) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178801))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 136351522422836) (lf 12148121765) (lf 12148121765)) (node (lf 126458200121538) (lf 8855446079352376918102) (lf 126458200121538) (lf 126458200121538)) (node (lf 125909316706469) (lf 1071964475802632260) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695903) (lf 3424613) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 131953610063926) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 828753600028393480) (lf 1712209) (lf 1712209)) (lf 130857656139978)) (node (node (lf 10256777044238889312274) (lf 131951596797976) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12148170915) (lf 9371999934020294885434) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 828753600967917590) (lf 118211661586583) (lf 118211661586583)) (lf 2023651)) (node (node (lf 6375596059) (lf 9371756731943835041836) (lf 6375596059) (lf 6375596059)) (node (lf 1423169371576303644) (lf 139654083887216) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 105784551419033653416149022) (lf 8191210140623480274976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 11745419427) (lf 8486457135990288580660) (lf 11745419427) (lf 11745419427)) (node (lf 120410416439491) (lf 9371999951612480929882) (lf 120410416439491) (lf 120410416439491)) (node (lf 108203214782563847118798886) (lf 1071984267011932264) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 3375473) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 8855401025763917086774) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360118928) (lf 8191327221019652587528) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 69826438291535)) (node (node (lf 48930482233367) (lf 8855392002071987912728) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 126457528238156) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 7969849206241004863510) (lf 53332287348761) (lf 53332287348761)) (lf 7986798647)) (node (node (lf 53328528793625) (lf 119858310889516) (lf 53328528793625) (lf 53328528793625)) (node (lf 1144019321196232862) (lf 131955757547606) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699579551) (lf 7969849213937586257956) (lf 140202699579551) (lf 140202699579551)) (lf 3195149))) (node (node (node (lf 145136608681988) (lf 3293521) (lf 145136608681988) (lf 145136608681988)) (node (lf 15637880999) (lf 9371927873127721943092) (lf 15637880999) (lf 15637880999)) (node (lf 114912724082885) (lf 9372026978707803340900) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394278) (lf 8781650087062056714310) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 891813890684928012) (lf 14698569875) (lf 14698569875)) (lf 9372026984762366017742)) (node (node (lf 1269787) (lf 9150620972045170425880) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 125358687682646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570708) (lf 7305703371390492999706) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 206716307161176)) (node (node (lf 1008894837821505688) (lf 139649520484396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8338874188302428700867) (lf 136354743648356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321433) (lf 999900283486847014) (lf 15101321433) (lf 15101321433)) (lf 3326231))) (node (node (node (lf 112711552835717) (lf 3359067) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432214152) (lf 9371999930721760002100) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6375989323) (lf 8559964864919107715080) (lf 6375989323) (lf 6375989323)) (lf 16175145189)) (node (node (lf 14295670937) (lf 8633886957998994522136) (lf 14295670937) (lf 14295670937)) (node (lf 1369121227842879504) (lf 8043699252721969889338) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641470535) (lf 7305604289999667413014) (lf 52232641470535) (lf 52232641470535)) (lf 132507192074417)) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 131956428636256) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 7674593220167616217120) (lf 122610245001371) (lf 122610245001371)) (lf 17114783935)) (node (node (lf 12013887651) (lf 8264961099116549947444) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839618) (lf 9150548947436481200212) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789635) (lf 972878686393663536) (lf 15369789635) (lf 15369789635)) (lf 3309861)))) (node (node (node (node (lf 1161964990027153412) (lf 3424567) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 15369412773) (lf 123157382692916) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 8855473100950141190230) (lf 58829979623499) (lf 58829979623499)) (node (lf 1044961022799544484) (lf 1071965575314260038) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1140957193) (lf 3408231) (lf 1140957193) (lf 1140957193)) (node (lf 1053944579064422562) (lf 116560447045686) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396644407632502292496) (lf 7969786148149640167432) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1071985919098699946)) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 1753174) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 828759098526138390) (lf 135804116066455) (lf 135804116066455)) (lf 1859763)) (node (node (lf 10805829787) (lf 8043600165833586163756) (lf 10805829787) (lf 10805829787)) (node (lf 69823216672799) (lf 117661971955796) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195727) (lf 7969930276531855818784) (lf 123710025195727) (lf 123710025195727)) (lf 3350935))) (node (node (node (lf 1122437) (lf 3293511) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 9371900851529957670964) (lf 15503581351) (lf 15503581351)) (node (lf 1053955576194228418) (lf 9150612004428334268512) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407277777095) (lf 7969930293024530235454) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940553) (lf 3359091) (lf 14026940553) (lf 14026940553)) (node (lf 96768634470564) (lf 8855419040162426601526) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839167571) (lf 7969669056758351577100) (lf 5839167571) (lf 5839167571)) (lf 110621361578709332299202606)) (node (node (lf 1261056275853262856) (lf 9150548914451132366872) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107957927) (lf 139651667968076) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 8781623039076013375510) (lf 66526426865689) (lf 66526426865689)) (lf 16712130775)) (node (node (lf 87046200935750735069642768) (lf 128654404042796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 125358956118106) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161129118) (lf 8560262117887677497380) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326221))) (node (node (node (lf 83572548509828) (lf 3424597) (lf 83572548509828) (lf 83572548509828)) (node (lf 12416491657) (lf 9150593965840568942644) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260804) (lf 9150666050922397696102) (lf 114362968260804) (lf 114362968260804)) (node (lf 9076870067985174806694) (lf 8781650096957661364312) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 139650460008506) (lf 11879702695) (lf 11879702695)) (node (lf 186922882998354) (lf 1044936278015803404) (lf 186922882998354) (lf 186922882998354)) (lf 9372026984762097385646)) (node (node (lf 102815008792731) (lf 94568469331996) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653868811560468630) (lf 136353804124246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570648) (lf 891813891624452122) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16712016089)) (node (node (lf 1335331) (lf 8855401020266358947884) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 136354877866086) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321377) (lf 8191291208715307974694) (lf 15101321377) (lf 15101321377)) (lf 3195163))) (node (node (node (lf 918828891648401540) (lf 3490139) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10994520702001000833058) (lf 102266795671606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 7449862223) (lf 6125039683181291503624) (lf 7449862223) (lf 7449862223)) (lf 1925227)) (node (node (lf 14295670917) (lf 9150404799263056248856) (lf 14295670917) (lf 14295670917)) (node (lf 132503030849709) (lf 8265105217603160948794) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215052822) (lf 828750302432985110) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16175145169)) (node (node (lf 2214830093) (lf 128653330300956) (lf 2214830093) (lf 2214830093)) (node (lf 102816351084699) (lf 128658162139236) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489179290) (lf 7969786161343779700768) (lf 122060489179290) (lf 122060489179290)) (lf 140204310388959)) (node (node (lf 55528357404707) (lf 102266661453876) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026937276964839556) (lf 9150593983432754987092) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007331) (lf 7969903263730184568880) (lf 15504007331) (lf 15504007331)) (lf 3260711)))) (node (node (node (node (lf 1335443) (lf 3211583) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 131953475846196) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328513094859710530) (lf 8412724223781565628506) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 61029942616135) (lf 999913478834339920) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 3441003) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 125356540198966) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078755344) (lf 936849886690279432) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129856929839)) (node (node (lf 118209782210711) (lf 125354526933016) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 1884262) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 7969786155846221561878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523817079)) (node (node (lf 10671579287) (lf 9371765739143089799212) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866551) (lf 128657088397396) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025162911) (lf 828753601907441700) (lf 123710025162911) (lf 123710025162911)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 8634040095779488186420) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 9371981940512506298464) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 8560262132181328658494) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 9371999931821271629878) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 7969732107153134878732) (lf 14430150867) (lf 14430150867)) (lf 132507192090799)) (node (node (lf 14563877015) (lf 9371927857734559154200) (lf 14563877015) (lf 14563877015)) (node (lf 135802505339063) (lf 125358553464916) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 7010483408616565243930) (lf 123709622509781) (lf 123709622509781)) (lf 17114783927)) (node (node (lf 123705863954589) (lf 116559775957036) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 7969786164642314584102) (lf 53332690018385) (lf 53332690018385)) (lf 3260687))) (node (node (node (lf 9887797121270329483268) (lf 3359063) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15637881009) (lf 9150611980239078457396) (lf 15637881009) (lf 15637881009)) (node (lf 112713499443340) (lf 9372063014101892137072) (lf 112713499443340) (lf 112713499443340)) (lf 66528037642343)) (node (node (lf 12147990675) (lf 3506559) (lf 12147990675) (lf 12147990675)) (node (lf 12819226795) (lf 119859250413626) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 7969930265536739541004) (lf 119311307530437) (lf 119311307530437)) (lf 62129856716849)) (node (node (lf 120409073885339) (lf 8486322014807327686684) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639129) (lf 126458467762266) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 1044936278955327514) (lf 52232909840411) (lf 52232909840411)) (lf 2089087)) (node (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565911115702276) (lf 139653681234026) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101206689) (lf 7969786166841337839658) (lf 15101206689) (lf 15101206689)) (lf 3211553))) (node (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 112162400469046) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 7453205256490795139080) (lf 16040730831) (lf 16040730831)) (lf 1630363545429098570)) (node (node (lf 954862087250788484) (lf 112160387203096) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 132503030833297) (lf 8265123232001670463546) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 7969714098252183502870) (lf 122610110881991) (lf 122610110881991)) (lf 1085498367650955440)) (node (node (lf 87971467575436) (lf 116558702215196) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 128658296356966) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701915) (lf 891813892027105312) (lf 69825498701915) (lf 69825498701915)) (lf 1148553160883421374)) (node (node (lf 10773348927599370608674) (lf 116560312827956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1468229559387799623) (lf 9371981933915436531796) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1876069) (lf 909831590682116158) (lf 1876069) (lf 1876069)) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 1324087980348203042) (lf 8043699249423435006004) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 129206509478091) (lf 9150593986731289870426) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029808365639) (lf 1044953873154637912) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5436088337) (lf 3244399) (lf 5436088337) (lf 5436088337)) (node (lf 3288703013) (lf 139650191573046) (lf 3288703013) (lf 3288703013)) (node (lf 123709085556881) (lf 1071957875511640072) (lf 123709085556881) (lf 123709085556881)) (lf 69826438324327)) (node (node (lf 963870386419859607) (lf 139648178307096) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622757) (lf 2080894) (lf 12416622757) (lf 12416622757)) (node (lf 53332287348821) (lf 972878684648833046) (lf 53332287348821) (lf 53332287348821)) (lf 8523800679)) (node (node (lf 14966579351) (lf 1409068) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833759) (lf 119861129461846) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245099679) (lf 7969786163542802956324) (lf 122610245099679) (lf 122610245099679)) (lf 3260681))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 8412697181293080428596) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 9372026976508780085344) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941351) (lf 8781623064364780814404) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1237139) (lf 3449251) (lf 1237139) (lf 1237139)) (node (lf 7449485359) (lf 117660227125306) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 7969759128750899150860) (lf 14698602707) (lf 14698602707)) (lf 131407411994831)) (node (node (lf 14563942553) (lf 9150593950447406153752) (lf 14563942553) (lf 14563942553)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043033) (lf 6494001596149522546714) (lf 136903762043033) (lf 136903762043033)) (lf 9372063017957162926262)) (node (node (lf 123705863938193) (lf 126455380754476) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 139653010145376) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 891813892429758502) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211543))) (node (node (node (lf 112710479126669) (lf 3178841) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044936280432230564) (lf 9150620987438333214772) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465223) (lf 5903633718300100444168) (lf 5436465223) (lf 5436465223)) (lf 15638257893)) (node (node (lf 12147990681) (lf 7527046284777389129752) (lf 12147990681) (lf 12147990681)) (node (lf 16040583343) (lf 131953878499386) (lf 16040583343) (lf 16040583343)) (node (lf 118761551708356) (lf 5903651740395191353366) (lf 118761551708356) (lf 118761551708356)) (lf 13577312605488242360368)) (node (node (lf 981871590655615122) (lf 1277980) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622837) (lf 139652607492186) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 6272640670563140157472) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1720444884563509310)) (node (node (lf 15235063971) (lf 9150638997438796218412) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 9150548943038434689100) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 1071957877793341482) (lf 7181475939) (lf 7181475939)) (lf 3178789))) (node (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 123157516910646) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 8781370829800298774536) (lf 14966972615) (lf 14966972615)) (lf 131407411962059)) (node (node (lf 47832447000599) (lf 123155503644696) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 9371927876426256826426) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 6493992586751244533782) (lf 119311441649815) (lf 119311441649815)) (lf 811091)) (node (node (lf 4228128799) (lf 98967589650476) (lf 4228128799) (lf 4228128799)) (node (lf 483357) (lf 131957099724906) (lf 483357) (lf 483357)) (node (lf 52232909938767) (lf 1044936279357980704) (lf 52232909938767) (lf 52232909938767)) (lf 2040049)) (node (node (lf 12148056227) (lf 125356405981236) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 8855419057754612645974) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603338648727339044) (lf 1071961177267748926) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211569))))) (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 139650057355316) (lf 11611185285) (lf 11611185285)) (node (lf 126458200178887) (lf 9150593984532266614870) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108474179749) (lf 972886383511928902) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695919) (lf 3457381) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 136351656640566) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62128917192783) (lf 7969741112153366380552) (lf 62128917192783) (lf 62128917192783)) (lf 130857656139946)) (node (node (lf 10256777044239291973655) (lf 136349643374616) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12148170899) (lf 9372062984415078187066) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 7969741119849947774998) (lf 135804653068487) (lf 135804653068487)) (lf 2023635)) (node (node (lf 4228112407) (lf 100067101294636) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 139654620758136) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 7969876233336327274528) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 8634031088580233429044) (lf 12282290339) (lf 12282290339)) (node (lf 129206509461699) (lf 9372026973210245202010) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407277777123) (lf 7674728344649111994430) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940557) (lf 3408241) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 9371909859828724056118) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 8560262102494514708488) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 69826438291503)) (node (node (lf 48929945346057) (lf 9150539907251877609496) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578662) (lf 128656551526476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882073) (lf 7969930271034297679894) (lf 66526426882073) (lf 66526426882073)) (lf 7986667575)) (node (node (lf 53328528777241) (lf 123156845821996) (lf 53328528777241) (lf 53328528777241)) (node (lf 1144019320927797406) (lf 136353804124246) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918371161194702) (lf 7969885242734605287460) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244301))) (node (node (node (lf 145137145610249) (lf 3342673) (lf 145137145610249) (lf 145137145610249)) (node (lf 15637733513) (lf 8412724202890844700724) (lf 15637733513) (lf 15637733513)) (node (lf 114912724082829) (lf 9372063007504822370404) (lf 114912724082829) (lf 114912724082829)) (node (lf 8781695141208057757862) (lf 8191327257303536304202) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 936849886958714892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372026984762366017710)) (node (node (lf 10404224882845128286226) (lf 9371981900930087698456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9076653869361651925142) (lf 126458199326806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638552) (lf 8781442897289941483546) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 206716307046488)) (node (node (lf 1008894837821505680) (lf 8043744281021662281772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 139653278580836) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1044936279760633894) (lf 123710025179297) (lf 123710025179297)) (lf 3490073))) (node (node (node (lf 112711552966797) (lf 3391835) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 9150666023434607001652) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 5903651732698609958920) (lf 7449731147) (lf 7449731147)) (lf 16712016101)) (node (node (lf 12147990661) (lf 100065759117336) (lf 12147990661) (lf 12147990661)) (node (lf 11216124826914795126800) (lf 8265096210403906191418) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 8781343815899115896854) (lf 52232641372183) (lf 52232641372183)) (lf 16175194321)) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 136354475212896) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 7969741125347505913888) (lf 120410684874907) (lf 120410684874907)) (lf 17114718431)) (node (node (lf 15235113123) (lf 8412535051706494795828) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 8265123246295321624660) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789603) (lf 999900284157935664) (lf 15369789603) (lf 15369789603)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 125356405981236) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 9371981935014948159574) (lf 58829979639883) (lf 58829979639883)) (node (lf 125909249589412) (lf 972888582535184458) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731789) (lf 3457383) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220432) (lf 855785093397463048) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1957999)) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 1785946) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 7010555464011580047382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1728691)) (node (node (lf 10805829783) (lf 8264961094718503436332) (lf 10805829783) (lf 10805829783)) (node (lf 96114251522628260181950494) (lf 119860995244116) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195679) (lf 8191327234213792120864) (lf 123710025195679) (lf 123710025195679)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 8043744285419708792884) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398221003) (lf 9371972933313251541088) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407277777063) (lf 8191291221909447508030) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879587985) (lf 3391859) (lf 11879587985) (lf 11879587985)) (node (lf 96768634470540) (lf 9371927874227233570870) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107603027) (lf 828750301761896460) (lf 6107603027) (lf 6107603027)) (lf 132507192090855)) (node (node (lf 10805780631) (lf 9371909843336049639448) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957911) (lf 117661971955796) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769369) (lf 6051252716781923729434) (lf 66526963769369) (lf 66526963769369)) (lf 16712130743)) (node (node (lf 10625756950164884652048) (lf 131952938975276) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 126458467762266) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918370892693662) (lf 8781623046772594769956) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162383))) (node (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 15637880997) (lf 9371954894725486215220) (lf 15637880997) (lf 15637880997)) (node (lf 936861435992506508) (lf 9372063008604333998182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1908841) (lf 8781695136252470034526) (lf 1908841) (lf 1908841))) (node (node (lf 10537345171) (lf 3408255) (lf 10537345171) (lf 10537345171)) (node (lf 12819243183) (lf 112162668904506) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 1071957875780075532) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 9372022478413690945710)) (node (node (lf 120407194837147) (lf 98966515908636) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 139652339056726) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454554264) (lf 909828290133966874) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 16712016057)) (node (node (lf 2617548835) (lf 8412697176895033917484) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 139653412798566) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101272273) (lf 8191327237512327004198) (lf 15101272273) (lf 15101272273)) (lf 3244315))) (node (node (node (lf 918828892453732493) (lf 3162463) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10994736874783114616866) (lf 102266795671606) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14027448523) (lf 6272613635771236352008) (lf 14027448523) (lf 14027448523)) (lf 61030076801099)) (node (node (lf 810733705035399300) (lf 102264782405656) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16174686383) (lf 8412679170193105797178) (lf 16174686383) (lf 16174686383)) (node (lf 122610110882003) (lf 7010483406417541988374) (lf 122610110882003) (lf 122610110882003)) (lf 16175145137)) (node (node (lf 10805813403) (lf 131951865233436) (lf 10805813403) (lf 10805813403)) (node (lf 104466155454634) (lf 131956697071716) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410617757850) (lf 8781442900588476366880) (lf 120410617757850) (lf 120410617757850)) (lf 140204310388927)) (node (node (lf 55528894341157) (lf 7896044232040197341236) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8486529211176512684116) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 8191327243009885143088) (lf 15772442819) (lf 15772442819)) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 136351522422836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063694914) (lf 8486511200076538052698) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 61029942616103) (lf 1044949475108126800) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 3457387) (lf 3288473609) (lf 3288473609)) (node (lf 3020251173) (lf 126456051843126) (lf 3020251173) (lf 3020251173)) (node (lf 123709085573325) (lf 972878683709308936) (lf 123709085573325) (lf 123709085573325)) (lf 69826572574823)) (node (node (lf 819742003801809042) (lf 128653061865496) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 169328347856932) (lf 1917034) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076798002144061472918) (lf 8781442895090918227990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121147495)) (node (node (lf 12819095707) (lf 102266124582956) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866543) (lf 131955623329876) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862815) (lf 7969741127546529169444) (lf 140202833862815) (lf 140202833862815)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 9150548929844295155764) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 9150639026026098540640) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 8781623061066245931070) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 1523770) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 828753600296828940) (lf 14698586323) (lf 14698586323)) (lf 132507192058063)) (node (node (lf 119307817394327) (lf 8412724187497681911832) (lf 119307817394327) (lf 119307817394327)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043093) (lf 8191075029336124031002) (lf 136903762043093) (lf 136903762043093)) (lf 16577781975)) (node (node (lf 123705863954585) (lf 117659287601196) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 8781442903887011250214) (lf 53332690018337) (lf 53332690018337)) (lf 3293455))) (node (node (node (lf 9887797121271134814221) (lf 3408215) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 15637815433) (lf 9371972909123995729972) (lf 15637815433) (lf 15637815433)) (node (lf 114362968211596) (lf 828739306377019400) (lf 114362968211596) (lf 114362968211596)) (lf 66528037642341)) (node (node (lf 14295474323) (lf 85772107743256) (lf 14295474323) (lf 14295474323)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (node (lf 14564368595) (lf 8191327223218675843084) (lf 14564368595) (lf 14564368595)) (lf 62129454063665)) (node (node (lf 120409073901723) (lf 8855256896282189807644) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 128657491050586) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 8191327230915257237530) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 69826438225983)) (node (node (lf 11208532131) (lf 9371954890327439704108) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 136355548954736) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976446263456) (lf 936849888971980842) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244321))) (node (node (node (lf 647199) (lf 3342687) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 116560447045686) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 7674566185375712411656) (lf 13893198023) (lf 13893198023)) (lf 1630363545429098538)) (node (node (lf 954862087519223940) (lf 116558433779736) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16174686353) (lf 8634058113476532584506) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 8191075027137100775446) (lf 135804653084887) (lf 135804653084887)) (lf 974947)) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 131956831289446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 936849888300892192) (lf 69825498701911) (lf 69825498701911)) (lf 2089209)) (node (node (lf 10773348923200854310916) (lf 117659824472116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504854511682) (lf 8412697199984778100822) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 55531981545509) (lf 972881985465417790) (lf 55531981545509) (lf 55531981545509)) (lf 3244331)))) (node (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 1324114368627269666) (lf 7896161325630509187124) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 120410282221763) (lf 9371972930014716657754) (lf 120410282221763) (lf 120410282221763)) (node (lf 65428391780423) (lf 1071975470918910040) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 9150503894947532996662) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 7969849198544423469064) (lf 132505178579089) (lf 132505178579089)) (lf 61030076833839)) (node (node (lf 963870386419851410) (lf 9150503878454858579992) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101167217918116) (lf 116561923440716) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526426882133) (lf 999900282413105174) (lf 66526426882133) (lf 66526426882133)) (lf 8523800663)) (node (node (lf 14966841503) (lf 112161729380396) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 123159664394326) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140202699612367) (lf 855785095276511268) (lf 140202699612367) (lf 140202699612367)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 8634058110177997701172) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920104516) (lf 9372063005305799114848) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407143297191) (lf 8781695121958818873412) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269907) (lf 3473785) (lf 1269907) (lf 1269907)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 7674638245168773726220) (lf 14430134467) (lf 14430134467)) (lf 131407411994799)) (node (node (lf 14563877001) (lf 9371954879332323426328) (lf 14563877001) (lf 14563877001)) (node (lf 135802505322647) (lf 139652204838996) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 828753601236353050) (lf 136904298930389) (lf 136904298930389)) (lf 2039929)) (node (node (lf 123705863905425) (lf 128654404042796) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235342531) (lf 126459138850916) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315872) (lf 909828290939273254) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227927))) (node (node (node (lf 112711552868493) (lf 3227993) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881714614408) (lf 9371981916323250487348) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6376005711) (lf 6493929528659879837704) (lf 6376005711) (lf 6376005711)) (lf 136905372803303)) (node (node (lf 14295474329) (lf 98966247473176) (lf 14295474329) (lf 14295474329)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 6125012669280108625942) (lf 1761367) (lf 1761367)) (lf 1657386792259289136)) (node (node (lf 981886983952629915) (lf 112160655638556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622809) (lf 125359358771296) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287405265141786) (lf 6494001599448057430048) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 1720444884026638398)) (node (node (lf 11476983971) (lf 9372026947921477763116) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 8634112166567665778764) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 8781650071668893925418) (lf 7181492323) (lf 7181492323)) (lf 3195173))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 125356540198966) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714439) (lf 828752500516749320) (lf 16040714439) (lf 16040714439)) (lf 131407411962027)) (node (node (lf 47832446984211) (lf 125354526933016) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 9371954898024021098554) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 828752501456273430) (lf 135804250415255) (lf 135804250415255)) (lf 811059)) (node (node (lf 6375612447) (lf 98967589650476) (lf 6375612447) (lf 6375612447)) (node (lf 434221) (lf 136355146301546) (lf 434221) (lf 434221)) (node (lf 69825364451415) (lf 1071957877122252832) (lf 69825364451415) (lf 69825364451415)) (lf 2040033)) (node (node (lf 15369281699) (lf 126455917625396) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 9150566962934502342742) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603336999258325028) (lf 972885284000301124) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p36146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7e46387de8e0722cc3814811915a1c0a1c2c81107091e264098384801b1e2400647878f0e0032020c09500813cc605c8f309d8300e47604e7f815a39fa752c3bb1d493ede16e8f569ee704a40d640419ee601027dac5bb1f213ece2f7801a9e7704bc0c78f208feb3cec3fa4f0b80563c2a40bc097008d15f62bf857d102e0e3a7d8c0b1094d3ebe2d685af1f5b12f42b749c78aee271a3e5c8c50f953eae048829f004a01427cfc1991f3d3ea600b800f07d53e9e05f801a9ea3063c04442719ea209c273dc0311cf53e9616b86ce9f470a7c0488f148f6b0dec4ac407b8f6a01ea7d0c0b308e202227cfc0b308e602227cec7e700a93e6e17780889f331b542474f97904a1e5a79fcf3f02c530663c58f8a911b22bc4464bfb984a30642bb8bfa9f2b209c419c8c710653e4e165808885eb0bd40444f3780f63cdc0814f91808e3e3e7a781b09f1b007c02a4f8b88b63e261d883f29f0f20f424747b98f7201ea7c2c4db0a8d1ebe03d87af118a1e5c0224f838246040a745c5b91d153e063cd88409eff1ebc03d4f7d8eae15545ae4f199e32087a40bc81700f522be46488af0e053dee26d83e69ef31e6c3ff4f3d812a011a78fc0210081001e09180950572001a3f7c02300851f0e2dc8492800f1f0c43a87ef043a001c0018f1e8f871e7c3e18f3c902f1ed444f88169e4701ec79181b09eef1efc3e74f29801a01ec79487868ff321d43fc4821916a20827bac1d9055d20be40c882e8fcf1f9c03d47b18f6201ea795c36500f63cac0a34e8b80f6124c74587ae9ee73d3c0d54f71811a01440218f6f8f361e9a7b6c36504d93dae25985730ab13da616783a49ecf0de45634f65908e20643d64f418ff221d43d542a9814a0aa47a04f63895e14b478247918f2221427b0c7150e853d7e46788679192219a45dc8bd11751ede3db807a90b7216c43f88d4909723244254f5d8e3e15dc3ae4f5b832e0ea27acc6531ce13c3e0518f0e919723344658ef89eaf11d40444f55890216b27a9c19b0666045a7a8c07b1e521fd23f9c8c50fe51fae45a87ea9e9f1f5c3cdc8b50f353d3603d8f3702113d2e05885d103913d261da84569e8f1fd479d82e68f4b231c3d24f139e260b9a7a2ce6111013d0601a80689e6b07547a0826f0fd2276646387f4905b05e40b3807b00a61f9e3d788c50f451e3634989d88f1720bc03d878d0f711e163f387ef0f0a1e2c3cb882d1e691ece3d9807a9e6b3cd40224829916a20a27a1c7ef10ea20b27a0c1d5043d3cfe00a828c9d6300b47584f3d808200040804f3b918e1ff279cc46f01111efe45a87be9e6f1efc45a87b290071e2c4014f35800a0fca787c1731e1d1eee46287ba9e67008404a81231e23010403d8f110f2d1f4644f87d09e6306040804f2f85b20d22796c8c50fcd1f3646387cc904b23144124f2b8f9a3ca646387b09e4f1f4c0d64f25813606ac03d8f239e221f4a790c0bd022d3c7e08080411e3b1eec46287969cd339a445b88cd11593c6e46788939192224a78cc7ef00f61e2c3db4f17818a058a78ac2e51e2701ec3fd8f11918a1eba787c03300d13c3603e807f075122a646986db0f1f1e3c4544f0b81420132784c7150eb6398e73187409ccf1214226480f8a26145423e85aa87471c5473343a18746020c1d047938f26203a783c1e103c61c42782c4cd1e0721443a287918f222302780ceed0f2b1e544654eff834e16fa77ec10f06913bee02e84569df31c543ae4ef79172201646488048f2b1e5445b87449deb067c1d280870b5d3bce38a87449de33a9c00d4eef909a1332776c7210eb9202e466880a9dd716f442588c910f13ba607e8328916322c4381484d917a2132773c0fd02551f1e3c887c69dcb2124432c8cd10c93b8e43288cd116d215646688549dc30dc41b9830f05113b7e76e8710900f22f44034edd802a005c2f94edb80ba06f40ba4ed983ce0b5c1444ed78e4e149407e84ea9dab0b541434ed385a60a22768c3dd08993b3e211844c90f716f4254c8bb117a21ea250c4a1010212a2766c4ad09953b2e007801707cd3b260ed81d906e93b1e1b883751d8b0764761c2d505113b0618d80c101dd3a161dd8e849d7f11dc1dd84329d7b04bc75dc0bd01dd3ae617387e7118a1fea75bc47d033a14242d44eb5810202140e14eb388061cdc2004eb1815204e40264eaf90561f0644f87c09d5b100c755c6290c621c42754c303063d3a9e0ed81dd0e21144639b851108ee100a752c47708013a8e23c84329d431ca439685a69d3f12040444e9d8186131a74dc7050e16144a74cc1930b513a5e39587529d2b116c2484e93827a153a437c8c510dd072e05e80f0838b072c03e81c49d2311cc2534e8f891a3a364128e8b918a20f2744c7290e6219aa743c2d10d993a1623b842a8a2f145c38385109d0708343084e79876a39e2740c4710b570ecc20145a78b5602142d34e7f88e2129a73ec471080539ee056804c9cf3111473bc46f08550856238840084070854101801a9ceb1c6c29787449ce7077c1434e718e8617f4737c8b9110723244414e6d8e1e1c1c1aa822f069139ae206855c9cd317743814e678e8639963ad8e63916e398646688ca9cbf03340ae4e5d8e361d1272dc96f06fa2b2272cc383135d395e25c84bb003539560ef82d30465394e2b984b30aad394658685231621) (ReplayFast.packedGroup 6 0x43c25a880f09b944f60f281e70e2144ee38881e706e944e672985230ae6219c43c85bea26f0adc3db5135876e12d41f351338b8e16ba898c0b91e6d44be8658432a25b119443f512b839e07ca894c033014a0a940365127832e44961b5815aa2471c743ad5121815e447e0c88088a23b02bc88dc1930111446623f8406a22f0b2c15181d9050d445632b8bcaa22719543298bc29197232c45b46018c0244467378742a21f12f4849510d8bba17fa885d06f0ced442636d878f117d441e45c910590961332881c84d1129412682483f0a2033d7c2ac4f478ce23d1a87fc555082543f601c80f4a1f718fc11950f980fe072287bc7d10f52014a0a3c1810172051a87acf81091d43ce16a8088a1e3032c1b481630b360e82877c0cb02c543b601e801aa1d7074414c826ca1d317ac39c87108feb0adc17287f504d9439e15b81d1052209ba872c46b0c2a0fca174c6d505d1438e27e90e1832a031408f50df88fa101a85fc477217d43760cb836b05aa0e7a86dc67721b30e1c133836ea1af21b446a886b11221a4c33a86f70eb116062c086a10eb13c061c48f00a1ab176c2fe50d3895a147426648778c4a21dc44050d1895a14747ae84cd109a2342867c205063d433638a8f62a19712f42b540f9817e056a079c0f9001e03ca864c6930eb5431e3858608a18b0b541d350c38b1a10b2860c4b709b942fe1dd8402a17b17ec1f6c88511290f961f2801307d942ee053806ca17300dc22490b7876a0f9a85ac70d0c1d42ce42588830bf61bf4265455f8afe157a854c7150bc6108c2b490a90d0942c608790af8e761462856c73b068d42ae2968744a1531a3c2b88758a14f213426550a58e16182c304803d076e0f9a851c3dd0c1d428639d810f068d427e13e8374a13b147c78246798d2619e284dc5e30d0942662118568a12f21e42de50958e76043c29c8512a12705542b550918bce006a847c5750ab53bbe7778868a11b0b541d2508b902620fa844c8b90e89421e2f385e50035421624285bca10714a42665081896e15a217ac2ed05e941fe0de81b5011141f6106831ea0f709f434350798bc6182a83bc27d06dd41d6181836ea0e7076414450718cf61d04837c8bb112941b63b88370a0d73dac834c86920cf22ec3a250658bba19ea831c039063d4186257855c9eb70b541b58f5aa0bf1ccc3ba505d8146022282dc3b3080122364468624a0b300dc035438f86ca0e3a7a4c42f1e9210ca82bc7a5104d32fe04c808d012e32fa82ac3b120a70fcc828cf970089413e0118097008941362f48684a097008c1f990499f2e010a823c02b00d541162cc9043897a15a2820c195018a056a81fc5631cbd40f636986150d513fc60288ff1035940ee065830302b540e62798568a06f04cc08b503582fa0102819c4bd0b1615a2818c0bf031a05bc0ad4fe5876614247f24f83857e07547c1502f8126009c21e8054819b056c0af80cd0ad13d1e14881d11e8d40b60c781c8a057019c0ba46eb8dd6129a814c5f11f65409e31a863b0e213fce27e8ff2a04b17cc3885023877e0ef4388502182e64082138c2c104e21ee4005882f07e13cae1608f2a84e30b041b28270a04317540e2501f9efe0f9a80ec4b509b9406e180831ea033059c0d5501788be21fa80ac19b0111172e2e581c8a027007c21e80431ede014a808c19d022d403e16886e905f140362f186089f9304bc7e4500b811a007c0215009810e128a803c3a5200b0e9c1848374a007067c74f5001815601327ffc0f101f2030418f4ffd8d9a1b2c2f4868a9ff716ec2464ff9875a0fc27fbc6b301113fd605e811e9f6f066c7db4ff38232005c2004ff18f4a1f527f7cf7f07d53f8e2408fe29fdb0cfc19c87109d3f0b7474f4feb8bc61a2a7f4c5e90c913d3e2dd80471e9e06b27f3c3b309ea3f9623e84009fc71dcc7ea4fe1887a014a7efc5bb03593f7623884a29fb715bc2d84fd987660f9a7ebc01907d13c9e43f8f269f0f21fc7c34fd585ba1b327e9c0d503fa006a355c8730d553f46075854e9f9f3a9c10b4fcd88fe16aa79ac0971e693f2e30382629f9305cc0e04fc7805e01327e2c3ad07e53f0e0cd8f209f83176c7384f47856e3d1c1374fbf85ba1da41d24fbd907a12327ddc77305ba0e9a7dcc3b307d13e66053844b00d93e0e0288f4104dd3dfe1dc83b70e213d0e0c2887e9e63010c78e8f309e6b1b54230848e9e670b743b483a69cb302c42514c1986960462466c79b00890d2e39d834486870d0c384834a9193088c463cf4307e520b6047882c918b00b402648bd813e3e6245ac463183122ce0bd8f328a23144428948b1813212323e1c45f0f8522b615d82e89157394458d48a382f63e0a003c17b000d228622e83f2913f0afc79a443f891210fa44dce5912dd225e45e88b090b322f442c480d917a2032442c8bd110920de4648836801b22d4006485f916a217a3f0c8b50fc121fe4628f7e9063231444d481b918a20c23e4c81b0f9121f643f887c90db21fc436485190fe214241dc87f107522464558896911f22ac4474839915620e2443c8ab110d20464668810911723344484877919a222a40cc819114521d640c887690c7206443148479032211a411c819104521ce43a88a08fcb21d43f24789913e1e22430c89f10e5207e44f88608fb3227c3ec4787918e1e1a409c8c7103d)) (q (ReplayFast.packedGroup 6 0x20c0ad529f817e03da94ec5290a3a2e9a94dc51d121d24862918920a53302cc94bc20705654a5622b803d25270bc415950a7a14e2252944c41b083e019402f9288a52322448b75289a5122564947c27502ae02224acc38106f22562946c38112d94a2e16b86caa5134a240ac9280a513006c13c9280a50f14a428e8a36a50b14a450b5283940a28044fe8a0722fa1774837867aa503253c1be89eaa4ff06340e348cd81322332780c7211e013fc60478ff09fa7082c7e94f2b83063caa7a7c0991e9d3ed604c8fb4a45f026491748778ca221da8c5c653231520ae04c882a85d3027c1744f73812a3dca407c539101d43c60cf90f0871f0b041c7503d88d640f293ec0ad118922f623088bc916b026445a502d815e40b28fdc02523f5470616991c0a3031a4c8c0512b804244aa88ac65322293f860498fe0a2430b3c8905133832644ca2afc4b30abd404e04990129edb0b047b647c3813a1f0a456c09b1159487e22d921ea437066490d527b833248228cec18f233949e632890d4a1f70b6c87d4fbb833e3eea7c6c08d1f1940fe0cc903e9db319fc76c4e7385a639ca93bc03300d549d6932926f00d949ce01a8216a4e310bc21680190782424c145526f8022004c936c289010e10b23c2c6210f0949ae0aa856ca4d30554933c56b0e1e0dd2932c07f01020a2400c842ca4c7120416b8088a4c312242de525f8e323c0c8a8525d909a134a92dc8bb0e8549660aa9228a4af0c241a252558cae1d1a929d1771e7549468348e52a49f1bdc33d524da0de1d12925c70d0c9149263878348a48f0c0c1b8406f814e01ba829c47b05ae1a043644785a0a61e12922c481033e1dcc2d652438e6612f42cd850ea483166c865523f86f2237a91ec03901ed48ee55d837d12c148e61be89628ce3384471286711bb548de1e5910c8e471c8c38c871f189d48d69198bcf0d222f52919c6970d262f22918c73b0a120d22889c6510cae2f325dfcbc522262efa7b8c01f1ee13a7e0508e9ea45f16ec24950478142411a916c02d017a04c4078522b84f60ac2914c4b70ad5489e0cc80f8a44b1c447bf92238bda006a731c7151cc61d62910c3b30429487e1d7843708250ea61ba83a8a43b18b48d94ed383be3b4a7e4c18f01463f2290dc4790aca16b290cc5ef08421a128dac013076a469418091b4a06f02f41979036a42f485c599851f16cd485e28e852316791b1e0eb82328d8b1b1404386c6a42b09f415648778bb6435434b8876a4271f7c3f45211806e01a2845c43d004e024c22e83ad21163fe44138829102621041e7852b0919422e21e80270126148429283cf21161232794c0b903023ca25f6c5210a4a149c5f6520f806201328c5c7170bb6462c3a151e7a3ce1d0a8dbc621236d1f863d387e103ed483625784caa4171e543ac520184aa4802904c56502b944de13687f9226d481e2638710a40b478c25352038312139c08152018492182a8ffc7a500a147f61928006a3f70a7c02a51f98bc218228fbc8bf0e8d08760e7821c8f231e443a351f58e1e47ce3848518901f1cec40751f1803e3cc28f7c2e70ffb1f7c3fe51ed870e05548dd51eb9096134a8f4c74123cf204445b51e58bc2182a325c70b0e0a1452323c64b0e0a191a698c17b1a61478e37686f304c547862b4815ca3bf1c543ac51dd88461a128edc06708ad47660a084db0a9d475e1d88412a263060489850538016000c82951d58046010c8e9c3d110261e628e8c797104a0fc28e7d05700a5473607e8d28a0970eb48254f799ef20b9a8e5cd011906048c6ad51c990260f3a727cc97024a3182722c1231af5390e7278e430c2e3912727c61b0c42393a8e3c211216b42d418f51c58bc21922415c79d10560fc40028042a3871a043418642a383077c17982888f0b1e1410f51bf8e161c3c0f451bd851a46ee1848370a373073c8dbc2c7043d46d626e80f4919b12344668840a36711fc20151b1810201fc3b986cea35f11248d6c3b5085546ae03e807f023e166c1d451a9857a02443d951a7830202e408447b783121eda8d2c4bf23470f0c38851a1876a467e01d801aa33b04bc08c519b8aca3a128ccc03b07d1465e16682a503be0a2244fc17101f1206620d904485c719c40ea8f19043e227c3f882e310321aa28cad1910e21464e0ba80bf02c5464623d867d078610b28c7c89110d5463608c834ca31722e444185faa3131c5c3a05187896a461639d87108dff1bfc18b4ef78bba17ea404c4bd0ad242fc28c46fb8cae1bec44385fd0dee1bfc3a18ef7062d1bee40488bf062e1bec3a15183832243ca8c0c57521ae1bf437c917f8cea3c6c3ac50d78aea435c8b8517d8e2a1d028bdc42308a945e641d8888a16f182c304803d216d45de39d850ea2eb1074229517388ae173c26e50bd8d26177485e8674a2e315d42ab516f8d22177c33a516d80ce0aba8b5c2e10db532ee14f8cbaa2d339843ad47038e06459e42884caa2cb22e472e51638d1e1d6a8b0c3c70c19457e35688730f6d45761c483a2a2b717742fe51598e363d8a8abc40d0aad45562959153895e13328a8c4ad0a4213328a7c40d0cf5453625b856ea297189c388505588c641523c9c3290f261d0a461c3290f271e4c46151498aea15628a3c01f00863dbc7c65145912e23428a1c78b07e145063f78f1d020144fe01b806c901f) (q (ReplayFast.packedGroup 6 0x4d7c304836d0e921c4255ac4bf0035234e3ca933104f209d475f826708164b843bc8ab5187230b49ae9361166a019c13385dd0cf62264448886d11a64d8c3c08b32a6c715d48b8908f1ca6477c77c84ab028a2cbc34e838702ea2cdc8de87371e7614629b0c40b20c24c4c832878117693c162578f04a6bb2cfc205906126b719ec2ee8b72985b1df45c38b3d08164184832877d08164d6c3c08c2ca6b712bc9778869109a4ad42664c3984f24b8461c8b5d16621c543c0935784ce102c5a88b530a524c9e2ee8c4ba49a19ea61cc77d16b52ad63ca93310ef22d5c59c935b1d7e1e042579347156a1c549938f04956b30e429493511cba2ad43a287470e2e193c9ae8c4aa68f1df45bf531185e60aca883ca150cf22862534d1070e81292e53493131495299e533931114994336237849d268d420e9aa91db08de10cc1e192ba93cf195c4f34a538cf6177452b867914a528f651e8a4314822914445c6570cf2279c44588a4a0c312bc033840b112a2264426886d20c2051426883c723b611bc219801700264d7a4f3c693217a1b641e3848523b523960ba81bb219a23924f2ca17095e27944f39357148d27962ee867b112a22ec42690831496279432b871b0e854d7e0ba80f5016206cc044534f94ae293c2ee867b269e22529aec22f0c8d4d6e23d8433076a1b9c8ed5305837203d27afd349260a3d7a970c0670f024d5403391db25c211bc3049359878610ca9a4ca3f2692289a9abc52926a239729a1c39526854d561ec83e10866006c040808502a205d406781c8a6a74c949a8c8b91096420a9a7c84d21054d369778575269721b446a8758a693298c5328a49a62629229a3c14d0111479e2ef871723cd4d16396850ea6871cd43ba53418e621784326533f90a2222299ec47b05ae4cca99dc7310c994ce63329337a66a0a34043843307860ed4304533583ce07643055333851a006421952fd94424bf4513533193e24cbe1c0895ca65b1c5c926916ea0d341a4977532ba62e2812963d2c711a14ca629d850ea64f14a45dc53258caa4622991c70b0e0a143a990c6970caa3c2298fc347263b0654062815c86534c64194531b8e02133298cc0fb0a2d4c5e1c08970a5ef4bdc501531588f61b2a989d2ef095e14a477752fda5fa28b292dd25b11294c46521918114d54c3e45c8746a207440c266530da34a10ca985c3c709a14c266f18a06a60f0e1c0a28370a60b196c2f092f8a3f3196c8fc530391264c0645386d89ebf29245308a65144e28fc52c857525de3d7c97fc71d0d2e1d6297eca292302288a946d28d14014bee1c983468547098c1518260a5f31cac32152f7870225ba6f1c38112e535a66f18d690b72379a5e5c6930d3a2f2a618c6930d3a30c25f0c5750aee2f8294dc52b25354bd61e080170e5a14648d28309022d296e349869d14b54bce2918b8ca5e32d8c5bf8b3917023b8c5ab52ef895e45c2976c9f913ea27ec5028a071dc712bc8b887151dc54bae00d831125d313043884ee5895e418477284caa5cf15fc60152e58982044c85752e18dda115a8f9d2e104ea02248c1818f23e60dc2971c70906e14b8624f8456a5bf10cc96ec017002603da96dc38112a54b5e04f8f86a243126c7a44ee39dc61d0a3cad1210f2939a62568e689e073c0c26952d58a52134a890c41f0836019c89092d502ea15ac26292d705664b660ec803900354b5e16580af051a3e4c00881b301e94b5620d841f02a6053c03392d505660bc47c952d583b24a5e103801aa243019c20d841f02aa09e40ba856b01861c3c1b8801b22424a5a254c4a90e8d4b4e1d3813b06914a2646587448f2b4a243ca52d18d26195c73152cf9e06434a966c71f0d1e3e9437087590c9223441f7885909d14a1e0ec860ea50345f43a0871914711e563ca89590f2a4a02919c4010c992f469198bd0a0e3197430547958ad61314387870b0956432c13c8371070e41c43ca87810ef61dfc954841f251a006c964838112d225cc4b8896f12c6195c28f909d8d263c22734c71921391e5613c82670f2a39a41c0896d0816259c1c3897312de258c7ae8f1b0cf139a620f8777072a4aa41c0897112ce25b44b18953003614a438c82fd25921d1473489688f2b0e1c3bc877d25520e044b8896712e6258c38a85290f2a3d72838c56b0e1e0dc41c38279098a1c2c865841f04ce102c9679071250e1dfc5008a07140619e4349889111a61d6c38a871f146d4a1e20f9071070e4b32838c40b0ef61ddc9548a0100364b244fd928713fa281450189f70bba195c38c9070a59f15ac3878371070e432c3c08779259b4aa450392cb93f643444fb52c987c24a56109860ea5134a2494a92aca58f22ec7b0529584f2056420d841f251e006c24e805f25294b1634b9122a5870b8415952c187c2115a95fc9fb257b0e044b352a18cca182a944d28925414aee104860ea5434a8495652b9917245f295bd06f23114ace1048610a54f0fb42fe52a184f20564950841b083e4acc95384a6a56b14a458d52b38836127c94752a7a532006a738c7151ce14a8695392a1253d4ac6104860aa55f22e43a052ad92b24a02955c1a711fd4a9e13c815908ae107c95383e100354a9e22b841b083e4a9a954c9f507022582953c3eb007a4a4c94752a58a3a2c32951c6650c210b4e0ef82d305194a86008800f051a) (ReplayFast.packedGroup 6 0x27f44f983cb259627848f59164a2f30bcc15682af03d6013c91b917908854bf691b82f303d60ab2965c30906de0e1c96587390a1e1464087854ea57314a450389fd13e627fc1e5865321664ae2976c3c30be54b7e1e18665216d20ee621877d1076312e89c92a89077310c41d9139251920ee41d8c43189627c295ec3c3076a4aae332860898971e0413c82672272102c92992ab070225c44b585df0e2e312c95e52ab8bc21964305860904264a661da801aa51f178432c860aa4a713140ac856a9133194c3a1483b988644e4954925304ce310c89c840b251a0e044b4895f20ca0f2c44a8899110a20ec91b844303d6013c988465f8cbe4be2929c77d24a549761e58ecca4a71e042058c432272099c50292a913e627f44fd8a0107964194294925d112948f618490e8a14f27cc4fe89f714020f2c83284ad242e429a8f9c3bb08ee10b28b7c70f06e144e60aa856b24ce13141e08279085a1e040408085003601840ba80db039142ae10482aca00b0ed495d4de382ba4012176c78118860bb404292de85db1e546f1837306ea0c241888779074e0bb491e82ac9bc71df4621815d0ef24aa400b843308f6126420590ab257a102c00b8433093211ec85583811bc625c49898964a1570bcc37a864f25d9390e1ba836f032e0572623c4470de60aba621c795083e106c933815702b20bd415682af00ca07ec00d4c23888a11bc26e84b9096e10ca529c79507da287a469cf6714011c0692985168dff1ccc388467988de129a2aec7370c990fb646990ab04f24cc489084db23b611bc21983c32576234c99890ab04f2019c89084db23b611bc21983c31cae037c8b983ed0aba15343a584a70e2202c41b681748abb1df42a643ed91a64cc4855827900ce448426d91db08de10cc1e18e57090a45cc28d82751d7e099c20585372106129c05880b302ea0acc0a2836d03d646948c387130e661cdc98a855d14a60fb437f874487db2f5c1f686930cf2224c45386d922262efa1f6cc4f188e45bc1f692788abb19ac5098c230e8a22e44028867062e1c0417e855d1555308e6118c4318a230dc6298c490aea390c43b51219cae1374883c3b521af035c00d508380ce09e48558e5704ea3afc84184db23b611bc24f8089029a47cc0ba46ff9172201444986ff0cf5433632b8a14a157004c1ef8065212f10cc2378456a107137428b83df076a02f400d50618c9e3e9e17986f49ebf4aac4b44f3f80260f7c03284330932115a622c085074d30b626e83b51f4d2fde5ab8e531691299e2bb8bf694a7099c533924d14a5291e38a9066945713742a18a21817e03ba469c4b70ad6234c50fc9f113cb0de455b48d38836107c46948e5854e0a9412d48d382b209e4947801b00be0f7c94c84569117021408b47958f2a3afc99880671116234c61c8c4502c605d40d18f3f037604f4097851713ca239420592fd1446288450f8777227228aa4f2c067187231140b181751e7e06ec4f28a471ece102c58784af185a3d7c86b8f049ebf0de45644f3fa1fa03d4159801105960a32622c015002e0a3404384329873020c04293329857065c1d24a4b90ce425a523d33d05a63afc205877b148e3d9c61c93372682193c61584af06f2292c5608ac50a524cb2525cb7714962d9261ccc2b095e0de47828ac31592195c4f34a4b8a524d448c44a478eee30e24f2c267081627943bd8a0113f2441c03390610106021c165919308660acc0dd801721f927d600b801301e927964fa873f13ca1e0a51ec4af13cf14a49a8874693cb27944fa933d05a63afc9a089f9095e280c4fd89ff0a524d4a4f2c9f50e7e099c20589e51426294c51e8893095e292c453934f2302279c52349e593ea1cfc99e82d31d7e099c2058a0113f2279439a877505aa0a3483081e720ca19ec99d85df14a127d699e8ebf0816311499b89f51ebe199c5334c4584ce102c4fa8a1314a622644368a0713f24bbc4fd49f58eee285a469c88b11a627d4472c3791575234e3ca933111161e043bc88d311ca311499c840b185a1c549ab93131e0b0de45604c4591ca1df461cc379159530b61bc8acc98570de455f4afd86f22bf2472c7810ef2102c47289f9140e25069898a0c91cb1df450248d391a61de4205934711ca2e049898b6291cb0de457b48d38ef2019c2058a3f14ca1df49a48a632242239404380851e7d222e998879511a62c2c6168b1704f209d4133840b188a222c61c90cd1282418461586790cf61bdc7b1890898572e1438a8f63123125065ac8941112a22ec5ae88fb0e2a42aa4a0c67916b9222e033840b1116418483289410cf22dca4a0c40b20ca2e1461587151ec63c144a0851b0376420a445cb5916ba222c5a94c45985a2c5c13a826708161dec61c8c4520c2419433d86f71e0a14a45da4c4596b2311444a88bb16a62d4432b85290e8d31168328b52985730ac9898c44989714a46254c2d962e102c616935b16762cf45988b3f0efe4604599535b985a1ddc59e4c2d962e09d4133840b26b630e4616877b16b641845c3867917054d6e58b827504ce102c9ae8b0f20c24d6c33c906516dd4d7613a826708161ddc5ad90610cf617745b8535585fa0c5a866c0670376420c06d80cf0b9e006c1da91daa10705d486685d6987309e40339082985b09e413a80670efe4d548ed846f0866005c00983c10786)))) (q (q (ReplayFast.packedGroup 6 0xfb498b5061806602940344a578afe15d46034a5194ae3c6c5284ec39492378e39b854c94c73b4c1b743ed87da27c2529c3df08ad1e561ba8ec306e10fb63bc878126ee0fb421883c30782004c00c842f08f6021404383811d7e0bb4205879514a6448428d8b1d0e2a496c844889320ca099c8308b1494a7005c0ae897324b625ac91e83a725c629223cad37707da10c41da83c300260064217847b08de0e0475f82ed0816294c890851b0f2a0ed41e1840b1bc61c543a288b91176224c93783c30816441c5a98b6b14c6423a883d3411629378e9558b728f2b2da45af93410c12193c3ca4a53885e11ec2378ebf0816259c4b4897312ca4d042ba92e112d50fb63bc8a5305da4ddc1c083ed1bc642ae1bf899c9f4f441c13c936487db1774176878108164b7c1f68c4712ce25cc4b2925b0aea25ac9a4868f0cc23e9a529c7810ef20bb41c0937714a6378c966840b26de4bd444292cb26d215d41bf92e11355294e1768a5312d1378e1f6936494a7378c52990aaa7130c248c34c018afe300295ec70d06dd378e1ee936f257a115c2198087010202144ee8069001e378a9c3c4dd078e44429c2ce6f0e814e0e25b84dd076a46629c0c5e703fe182a9bfc5e10cb218229bec7370e214dee184937987220dba9bbc9f105da496499753759cc23bb2983c0392621423e2ba886911a2423c41dd3071df10bb6176883b16713c6e34e926f1e36448a41dc77d10754dce184872f0e2127764ee828890771de441d536f88de4af421953138aea4b8297acebf0bc219649a0860908f60f64219483b8f0220ea978c3a706dd496e38a865324b649ba41dc2ed25e220ec98992f4a6cf21ec8be53498cea3c6c8ef531385da0dfc9b389a086ef0c241bb5111a2223bda97acebf081610bc218847b07862cc459f8b3d16661c542ba92e1166e292439b8b2f24a3148c92852b7a4de194c95b52f185da2822970d26f1e364a0a176c77905d9459e77b8889a2ce22228b2d2df22c9110e1e08442a5bf0e049a45165a2ca253a943c8b910964b52830d23d074e0dbc531c7091493198432142ed8efa0bb2221d2f50a7a143a176c78105da20ec524844293bb179c943444388162e042218b5716c64c4c1bf89dc949320ec1769367081610bc237847b20c24bc2221ca3f1492298a176c77d0f0220ec22182ed1d7e4af4219847b086212649a0906908164b845ad92df16cd4b8620592e126de4da29b8c26706e94dbe98992caa5c327e44fd92ef0aea4c4c4368a5d11aa4a0a96fd2ef0aea21b446a8b7925071a7438e87588f2b45f445c928316c10bb6221883b05da4b7c21842ed85da20ec970879500ce0804158536d85fa22bc84452fd879642ca853c22f214d25062ee917d1172220c44985fd052e4192221c4431076102c83492fd12814dae1bf89b0a6d30dfc4d3494193f2250450252fda5960dfc4d3931313614b2e1bf89a4a0d3281c442c37f1365110e41d844326ce102c217846f08f641a45b38b7116b64bbc434886b110a2244832826725fa2caa834cb110e2a14a48348b530bba2c841e590612595110e41d844326cf0bb43ca93648887102c5c38b6916e614a45ae8b2d095e110a9b2c2f322d9110e1e584cb109e221c41c8891246e110c83281eb009e099c158536385120dba95cc72d0e2149b617d83749bc705746f18372a49b099c8325183a57222227acc39321e5312e2bb875890771de441d49818bb61c5c7ac472585fa1c94408483b989620ec936898123064aa24c0c7810efa102c9368981167225d4887926904ce2cd45998b3d167e2cbc83287150a464932848c6110c160f848484981870220ec9368980a507224c937526da6c620ec6259283230649b49a453639076312c941918324da253a8c1d25308360554934856b0e161c3c76383710c1e11241f08175260a460a9b0c30926bf1ce41a4535d897a45da941d28310764d6e3be935793620dfc502528390764a0c99c928324da20ec20592cd2692055488792690ad6099c2559065112a21341bf84cd0a3e268a966c37f13514a0e9368c4b10761e044fe841b08161cfc4a78a0713f6055488792690a5215ac4fb82671da64a0c25587070e1615dc3278653259a19144ff530580ba4c140ba53538e76043c289534f81fa214c3e4812a9f370bdc7cd5337a66e281a9a4c37f1299226638b889880e300d40384c4b9076312c934926d129e0dfc934894ca3470f048d153418cb24a3c969c647046a1bd2937c5df0d3a19d289cd13924de49d4769927102aa443c0ba8087010a109400d856b1dc2079438380f5233a4b4a625c83b18964cf6504933386fe26824c0c3831301429e39c9256989749b441d877d2272312c937927504ce102c853933326730dfc4d6533386fe267c4d493331299429e4a78155221e05d485381bb01e94cce1e5906502aa22542b5884d09561342936c83b070245961c1897ca273005400b926c989749bc95e801b03ce07641f3860e988700d4035483b8efa20ec6218c4a90771de441d8c43227245943c08966a2cb1e04999883b907616cc8b290ab85e642aa99bc69d13fd4596621913922ca4afa999c38113f545966219139251a310c89c9165265545e6053806aa2cb20ec62191390816499c2b39165070225a44af83cb22f14b2e2fd8e6f22f94ae642884d2a2cb4ae429491f3140e) (ReplayFast.packedGroup 6 0x2d9a927d33508821ddc9d393d70c9e4f349e384af16ce08348b0d3ef0c1d41ae38c906aa2b31ddc95a4e67878e399a735d33508824e9c9eb87771636193c51e4441a66a1de42204989810a128a220d3a708824eb4599844116a2502c220820d1d520d3c1ad88dd94fa456447e48658a5a037447e4851897e080a220d40b275a110459c933510a20834754834f06b62a0c8ac89028883502c9d6933508822cc4428c30301ce0834754834f06b614a453d88fb278e39d445c884b099a434c25588398dfe2d02220d41528164eb42208b1f01ce4eb4206820d1d520d3c1ad8a7711ee4f1c2978e75265a22e459b88370cba458421f4441a82a502c2208839041a3aa41a7835b1312456446e48398a5212bc206820d099a213c424885110722194460843f1cd61d1c1e381450c9e4fd2220d40b0a5212bc220820d1d520d3c1ad84cd10a229d447a88c11ce91106a058529095e50542068489099a213c42888391122230422087450536493aa0acb59275a2ceca059415041a3aa41a78f630e362a12a0ac0dd1209504e1c3826720e9502ea058b1aa82312fc37f540f94ba394aa06c4ab0999502e181940a885f11e4217540b86ba41f2a04c20d0c19501e25f8710a66b2c4499a93fba75a2c2a99ad335274e2c3c9fd8b1ca7af0c0c9eb815101ce4f1c304860b07b2080a9fdcb1b20cf15d438a852920ce21a446891491df205141c39246a66b199c99a53f78606277299ad3fb279a4fdc1ec93a7266a0c0c1ba8151040642429fdcb0916224eb458793fb172a2e6c2069181280b1df45cb53fba75a10d485589f106064fec58780e702a2037458e93c7280e501458b85472536169c2ba8435081a42dc723540787ce080c3065405897e1cb49e387109dd73bac906540390d22134906540189122c629ffc4b30ae63b5a9fec77d135d4fee9e287951d8e004400c83e70c194fe61ab8752a7ef4f349e38608a18b0dd48628370a77300449dc53f5a78a18329f9c6911869436e45388a5112639843ac875f0dee436a9f8c4ad22094fbe1e38790a7db1a4c3908758a7d70e9c77053e988f210b24eec37506e20b544ee53e78e324b3a9f2c4bd24494f8e2b8910ea7c3281c9a089f2a7bf08a43245369821e4da2936c3551df900360e8800d0fee09b28b8c26724d9292e2ba8a4b22e14f76943874490f721ec3a24e6b895e39aa4eec9dd05124f6e008801907cd4f66018825ea7af4f14763860aa29312bc8a453d58cca083c30853d38b36443a9e8c3d90c1d4ede32e93b70c154f269e4891a89974f4494287471172212c2658a08a7a34ccc3c893cf8a5214b4489510ba2161d0a960c06325814f36009806307c2425a9e5c69d0ced4f262958bba8f231e4426753c78bce17949cc53c58e1a179c3ca53c3a21e12f42ce93c30e121cec8628374a7874e443885285941a4a1450453c188e6106c22653bf88f216ba9dec6650f054bce9de929d25e62e6299ad33527312fb69c8836e97cb07a413f8088924f4ef494e939d124e2fb45f253bd97222eec28f8b9ea777100432353b9802a03d29dbc1ff27314ed60588efa95671c5438d871715654ece08c8342a763179c0ff860ea75f054476353ad81d64e9a9d5c5df0d2219da9d4c71b0e32278a9d3d0ab13e14e9632a8a10a7471924321822d0d954e864708525141528be5178a450ae628e2517c5770aea28ba9cfd39106e14e762978523121d4e6e25a86fea7334e4400d939782a21e52717cf3f02a238ba9cac9130a4e2e7a717cf3f26d2053408c4d85810216a26c0cd811c5e16ec6c24d818b6e16d46c053939b0638b42dc8e32a7230c3c188801aa71f179c0f4538d8e8a4e2e38d871914f14dde0e48174a6df3afc217888b91161462937d26f09b9425e84b845495431c6438d8aa0a6d70f1400d536986120e5439a8a6306993b661b78ed90e214d962a684dca6930ed421653478d26477a9a2c30f0bce1c429a0c40d23012ec62448bb0a62f177c34e90db22454c4e1bf89c0a5eb1ce411785e10cba1912971c57716814b86387836ea5bf44247b052ab870e281292dc4b50a6e1372919c6970caa1b62912c6490c8a436623f8400a113020c0cf8ee0981b3c6c7ae908918192816397830906de0dc4769814d02a22812844c6930cea1bdc3ad50838a7a3a5e3318e969e7f0c241ca83709d870c241ca836e988f1cac0aa910f24d2107c20d856b1da64a2c385923297ef006c187922494cf21a442c8ed693d312d44f44a5d90b221a252ac16f02b929263c083ed268e29241f68b630ef20fb49bb8b5707da2e049bb842f08620f0400980170032021475f83ed05da102c38a928d2242146c06f8745117222ec433908f17ee1c241848a4d822e1462524c3ed1402292452682ed26ee3cfc3be8c46949b0fb499c4a49a51a0fb63be83ec946f15d45334a05869a495c1ac811893d314dc9a243ed8f021de49bb8a0508620ed41e183c1085e11ec1f68ebf08163b0c5218a4d14d615d49708a5d26fe48f45248a5513d21c2439b8a371ca621ac436889111aa419486c8eec9d874ddc1f68a0508620f0c0098019085e11ec75f82ed0816422489080df16b62e1c7618b6726262de27d3c171200d28161f68a052112496c17693771e7e311e6238fa723b5311e1768c23188e420c937c0df0a99496e1f6936aa20f1ce42f68710a113)) (q (ReplayFast.packedGroup 6 0x278e031877705da278c834924d14b61d441bf93e093c7018c3bb82ed01ba0c0c07589e3145e2c3a52dc99f268226b2517c5750da22c2c5028b27120639ac1e5852b1dd528168c0840d1611278e5968b5d1702242459f89c78a563b924c1d2cd1305018e031874988822c4a031c77d1632267403187488ea30dfc500474986fe27c2031c99d162e1d241768063161e15d4181869321b61cb43a888970c9e0d743a948978bba1b6c149829d254e27323a8c7490d260bb403180eb161e15d458584af06061cb428d8751028a3bba3a8c375144a099c25591031399121e1bf8a0684d30d7c3a940638efa11041348b6f04d21104176877700c605145b9848701ba28dc4d489c716a5121e5b98a37168a121c5a9426980c605143be82ed04d203743a8889713974c4c501489794be272c4d189a5112e26b24e5ca5f110a271e1bf89f71402225e38f8f6b0d264d2a442c37f13f11d463a8826980c605143be82ed0e9209a44e389a3135e121c4d242698e92018c0a282ed04d121662ba857717f909a63be885914be0dfc1348885090e27da42cca5f16962d6448284b31ed621a4436885911aa3b5c7ae92ab1509221652f8269090e4cd40758b2e890f1c7c2598f6b10d221b442c88d51eba1d641c38693140a2a0c76b890284d3297c5a08b5711f61c7c29285dd0d261d6446788d51106224c43e89cd0cea16fc2de829704d206940d48487221a1ec4419921e8e931ddc58e40638e92018c06e92908e93018c17687490eee0bb4031888513961df444b838706e20bec52f837f130e268c4d789a5135a1c8452d48978eee0bb4031888513961df444b49c78aea271a44bd3132672297c2ee86930ebe233c4688893139a099c1ba82fb06fe261c4d189a50e4212cc44b49cb8e920374517877d13960e1c1b882fb13c627e450089e1140627dc52dc5dd27da12cc8a249cb81ba28bc3be89cb1401278e38f872113c5272e2ee89f913c2280c4fb87211dda1a4c25988cf112622bc8b889cc910b018c3a8c0dd11091d26184872f01be4582031c7490e1e0c0c188830f0882272c1c383731dc23b4c165807f010607240ba8c3700c649cc785801b07ae13743a8825a9397296c4e582ed0e920c2417d877d2626297c99c86930ebe2344406837f130e268c46c87211dd124a62ba85771251297e2ba92e294b71d24528c30313e11d463a8825e93971d2418188858eee41a23a4c7491d8e110461d92868e931ddc3ca837503ce1df44429373218a289413f807d05f23b4c0088ec7009a1d2412f48858eee0bb42d387950032005426380eb09ae1c1c5288a5b110a0dc41c3837504ce0dfc4e588cf11264ce44e6869d135522163bb82ed0b4e1e5400c8015098e03ac26b870714a2296c3bb888494b71b149d08a2f14023934516ca2d142929463ca837503ce3b4c00c8663244927362ee86768f1b1a743c649cb9eba273496289ca945b296c3488a5e85db1ddc0aa82ed145a1cb488784bd0b3a16642b78a2523e610b418183090622004c1da93eb24b601fc07a806d0a7a05d40978514945b05549dc87070e1e12dc262879506ea28b40088ed301ba44e484485af218a02041ac806d069246740ba42ed82aa1ddc176872d221e12f42ce856f083e2894184939100c64fac06d90f902e9289689d879485db05543bb8441278e1c3c25b84c30f2a00441f582ed21124f042d742ed82aa1ddc9e3870f096e4f5c06e8371070e0dd413384ab088215b420582ed188e49d45128a5117de14745d04a2582aa15b42059065112a213451292a5099928969998a2494a329445f784cd109e21244488e61181a22125f7cbf11e362fba9ebc1550eee4f1c387879500223b1c26284b7187603d289cc155227215b29dcc155212615bc84493be945b05541ba8ec727724344754908906a64312513c41f272128965168a271e3628929e3c1550ade424c20d90890b5d4f1607483d727214f0e29588f294cf299c5984ee796922a0c7738902a77b167c20d856ca7734ee43ca4a5d94ba13aa9dbc4790b514dde23d91a30865463e8c78674a66b12bc99a4eef9dde156299fc019098d4cd62ac8869109a4a6c8a952b589a24cfc77b529188824a1a8a6c15522994a1e96689fca4eb4ce4500524da59627e2772c40d07964834772884f028a22449268374a4cb15cc2df4a6794ee23dc59784b314cd45863ca8375002a4582533c57314ce3daa8b3d0230811458600c84c7227939961e5916698770d747544c3782ea2e3601980f490732e34292890c88834eb45858839088230ce85589fa888320e42208155278a0c0c92380e70f2a006406e8c33249e49049e14c33888205541818ec71d5239949eb874f277a11040aa83031d8e4f14732860f078e3aa43ca93d70e9e193c923801901ce20e43bc876b0ada15ac9db840b095645842678c37187630cc948884ea49f2e7c2908912a2b302042d750d18ada49c493a9265010a4dda735cb7d09122c9a41cc839274d399622081551cc920e62208155107239969d693f6907311040aa83031d8e3aa441c93d70e9e2c6a4eed0d1169920e69d693a710721102432ce650e8920e60aa83031d8e4f144ee852927ae183c32783c7250e1d1a220d3fb266a11049d3886517564f5c3278303279a4f1c3bb8b5b22b208348b084ab095a20e2432ce6b266a1ddc9d3924f10ca) (q (ReplayFast.packedGroup 6 0xdd41c382670b0113ae42d84ea91ab195c963934680c742ac03148bb934612cc0f68986912f1a4c5fe483b895e156645c88b710ce398441d855890db099c44989cc80c7018c4f8486b8e2a4a22429ca5d0bf91dc615d809f1e2916fe7ae8a4711a116063a288b9116e224c73090651df2102c2b8856c853b43a48839398825b0554096910e83e30e5439a8a62825b1674862406381d6018c14e81f10259103e0fe820b003507c629481f120ce2c3a0f8c71502aa0dc41c38745117222dc4258e61099a07c477c412d967204b4031829d081e03742c0852f11ed160638a8581124207ac44b45818ca603745a58b370e720d3c117831f14c60d247e983930d460462207c5810a5e103a2c0c5dd0e2a2cc42ba89a10b021d044a088b91182102c206888310fa2c7c2fd8e670b79160606e8b3114ee15d432b871511da23dc45b88c11176398443e908f1df216042df85bd081a0e2c1c68982825b018c14e812d1672055476380dd1d520dd413387150ee242241a790c48ee30554887856d0ee2102c9934441930a07b44ca429d825a2c72031c44100c62dc4031829d26ad1d7e39d926c853b018c14e8b668d4312fc2f5937c8d2b0f2c8c19236853b0a74096885300c61a545c386a116fd1a8e25f90e88d430374181806316b6241c2ba852b138e1a8c9239075028a099c8a4886b10ce224443c86a113991a8e181806316b6037448389c70a5615d41c388fd028a4524436886711aa21e43af86a18b7e16f434986a30d4206944c1c1a91f0d23f61818ec7112f0d3c75446958606018c0aa92471d8e0e1c7548335144a12f434a485380c604b414e8a8710a6225c9238145170e2d6c8a48869109a03748aa8906912f214c1c380dd170e241c5ad91550aea4dd442448538606055492390c5070e4224887869593ba2e1a0f8c5710956424a096c12d03e211045af41f18d2a04b42208b3510a6260c22081f10a52264472e88b91096225c8a989ce912f4f4c86989c890a71a54220812d166a214c1bf89fc90a711040f88a7f0e36214c5a980dd1ec623fa429c52927a64b3c5a241f1872a1cd40f84695825a11040318b70825b225c6198c3110a604b444b8c3b0d2923767b2848c8d2b41d41339247028a4f4c3998b6316a2237425793690d2a23f43bc88b90a5a49545b24c3b872a23769e98b5101ba2372618c8971665214e44b8852981b195c4d74c07935a26944c385dd095e07b25fec657052d225e585889702592f963a388c10f8e04aa53dc81b0f45225e44b88a70cae28f49e98b0e94bb221c8fb48a78ef22c6244bc06316350a5e44b88a71106224c8ad829713991f263e4874691db39d4207469590ce224c2ac89cd0ae21a3c3ba448b856e44da208c09f0daa0af4789440f81ba23da14ec063167907c61a78a6283db1c6c9b6412d825a30cc52e8a7b17ca04b43bc81ed072a1cd4717835514c507b60f6837f13461c6447641ed8a5225f45008a03275227dc4fc8657095a15cc92889210e82103c208829703e207b414e88b9117e22dc43388930f1e21542ac89cd0dbe13ac34a848b1e51297653d8be5025a1de40aa8f3f0a5229741bf89a3135a261c4d78719095a177417e865723d129760aa8f3f1402280c9d489f70bba195c25687411cca22e44f988af05f629725f2c12d00c64d5a53dc12d267929760aa93bd16963b1c1ba83710f2a3b4c1cc801103ce4c145f249218e821f26737915a825b1de4031812d0f9229744904a678a5a147c4954a5d96862d9490b8719095a278e32b8a68924304b4429c06316cd1f26599812d8ef204b23b8c52f1241113e42a88b6825b0374096844f00c638bc3b881450f92214c5438a7b20d629e23e4c7c90e3623b23e4cb5b120e2d342b984af0a561c9c52e47719c5e278c03185490606458492387130ee223b43e48a8691db14a43a288b91096434c26684af16811f265ad8907169a15cc29591cc825b03742278e2f025a1f24923412d9c5e113c09687c9828a299a096c3971c5e113c220830300c6458476383751da62cf447b87c914ee04b401f8e8904bd1f2617c80a5015e05d2096c52f1cea23043e3812d01fa2cba227c30300c605549238ec706ea0e6406e8c3b09561f244768ed304ce4ef4879805d02ea02c405480af04be193c59988fd17fa113c5b14bfd8a5a1484603444f96ce1e443a383c71172113c4498c0c8f93018c181815501ba0dd492384410f9223b63b590d08f9330ec25581551e7e0c0c76380dd06ea3b4c133924707324ef4879805d02ea02c405480af04be193c3e48a7710a630c454148538a5214ac47647c98606055476380dd06ea3b4c12f817503461e5400c801117fa2ce4481852b099a214c3e48ee697fb193c181815506ea099c5fe929d18612ff60aa830306ea099c5fe88f6987705549238303144a1dc48494c31a56a13341e3884f089e2244606c40b20c92ff65fe906508160fac2274bfd912a22ec73a8b3c94bb03f452e85588b5311cc2d448a5a2d222925f7c07b10c21612531c30914c6495a031c06316212d2e00a9396965308ec2a3875294bf212c8a84a5b883e036c9c84a2f98624fcc61e49e3a1c2046c00a82ed86221e52031c4411626278c03182ed06fe4ff2176c77d1405018e06e89e300c60bb40758b17060628bca0293c31dc928be3be8b2885db0bb44f1877d16b1) (ReplayFast.packedGroup 6 0x2f9a494c929126215fc4954839a53620e2497c9350ae624ba4efc03b07ce03d41808f7e93b72aec1c48a769393053c2b749c5822a42ba4e0cb5b0aea2d9a4dfc80d11a126e6397898a932703040618710931b020404281c893170c341a24985832616ba4bec1910749245e09e81748b1b178c2c692b091db02fc0ba458d8bc61a2c23d8209055a1b942c648bba0fe022402d9192912f13142b5486d8e2e303a2c6c60b055a197474344418bc609f4343844102aa499c1b982dd0ee6067c80344418b1a11023a8cbb11711163613e849780ce08241584487a58e477a220c27d0bc61a2c343847b200a10aa14ec58d0a3e163429688f884ff018c3c0889704fe03ac93a427f83da146c3a88897053a09fc3a4844101d6121c4e289c1136e26e42bf88d48883125c5fe429d84fe0c2403184b50e76461c07484dd144a0a741eb8440892f03ac44b4487890e245a13fc30900c6055413f8edb06ea0dc424b8f588b1b2cbc29388f684ff05541ba87950b1a09fc523452197322d3429089068ea3018c3c081ed1cce1d2444b80eb0ea227144df8715181a146c2ee897d0e86444445b83c709ba12ac25a80df102222ec17e898a8ea307b4733889701d61d44476871506fe037c866851b10da12d49c348ed8e9241a244bc99d11da399c93a874920d2225c48bc37f140523b673381ed01ba236a470cb950a5a245a46dcb0b0a5a23ca45dc52711b521b65bf852706fe23822c6c063211206d42eb45818d222dea0f7c7370c8907b661b8581218607b4387870906220c240f784dd01be03a443693c507d20ed41d990db0b1a1e3628a90110a1d07be2c080630a6a07b418490c3186e21b40f78e750b1907be86180630b0214d40f6830910da1e3499c81ef259521b661b89f08f1b03a40aa8a268b1b4b2c93a81ef8bba0dfc45d41ed80c61e048618c370b0216343c681ed0e9207bc93a931301be1d1c45c88831dee0f1c26e8707096a26141c389c8888317cc0a6816f02e244f49bc8e5c83df430c436878c83db1e34861886d0b02430c2c6878d0e92277c61b92750bba1d1c42988b903de220c77b83c709ba12ac25a81ed088226344c589930afe4b42436c37f18191e3661b9275218630dc031877b140e21b4501458d8b02018c29a90c3186e03a426b877b0b1a49d43c685dd145a1d1c42988b9116e07bc4498e61138a4c5c14e89bc8f1b433494088b9116e224c730927514324c5c14e8a108b1b018c2c0858d0ba61dec2e78c3101d2150429a90c30e7e30dc1b08f29029a1e3455288b9100a224c93a90f903d607bc78d836f04ce311c4e6478da19a4ea494088b9112649d450190cd0e7e0d844908a0703d61a4c78d8b4a8b1b30dc93a85dd0b1a430c39f858121a2135c0748a2d10a607bc03185410a6a38bc26b80e9053a1b1433588ed1c4a1e344ed4a2d853a44522c6d0c30b02018c2a0853521a238bc2c684d701d230dc8669281116e39845168a61147e28d4532829d0afe4bfc52c4a2da186160461b90cd0e7e434403185410a6a38bc26b80e9053a1b1433588ed145a3892476c06309ae419c47650d18b02018c3a490d120ce438287cc3170df60bf454c50e18b1a018c2e78f28a11f099c84750db82aa15ba861cc3717fb2ff49ab4e5d893a3972618c063096e05543ca801921851636031815524b20dc41ba8edb1862163487950d1836a05bc86249df82aa496461890c493b7277c34889daa1874964861856ea11f102c33d506b80fe01f41d34a278e1e289c2b7506789ae136c0b891729e531e5486281750022006403e808509b610cc226806c9e370e9c03f82cf05b2013412d4ef9886e2332777c3b308093bae2ee86749cdf098c7e3825c986f03ac2c0488595661d022c0c581060649d403187811109301e07e8d1c910b39bc2c0830906060bec7338885186e39d2442cc07110a12bc1bf85dd1406278432b871b23d139be7378580980f301c4be45818b023b963c08062890f225c24345818b024e9a4e4d09d20d11606733858113921d247724ee9881e0c7a5a5cb4b06dd21b634986571e1245f41c388b910da0dba772cee516313b9e25f91a507893b9658b8ee51366269438a84af13c53b9644b8b1c9daf12bc2568b4093932ce43a489c898771a4c884917c9393268459d8897167d160673381550e923b1c1b88375063e0b542c08c3b069e4faa2c0c15506e20dd416a80631cd6291c2c7839321261c1c2c08aa51172212c4e44aa58e8a1d1c38c871b0cae2a922c0cb390e92160459f4e8987962e2a73ac0630ef60c243878155212615bc2c7858d0b9a10b40ba93eb002601fc0364c3786060c44387806302aa424c2b78a5b0b9a30da737c303267939ae2c5910e9ccf2ff458d4e6591064c0272ec5d70b224c342294c4793821a4c4e24c3b80c602142c7927124d530c60a6908897fb1dfc0314b7f86fe282a5a5c2671399297638f857f096644043ac4a51810216c2523c06302aa3b6c044841b0b1a49aa4eec399029a0dc24e7c3cb17110a5e3288691052d127624e849701111d263bd806380c61d224e4d40d144910be217936e80c7018c8558a50938f01b40ba49958e6e1c444c8c5eb244526165a5836f06e23b4c0a6918c930717b49ef4941a20e006a47ec15506e123b61b8879506ea0cd489e406380c62c422acc57f0ab1160638a815506e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb27efc09d1fbd4e4e6c09392a893178432d860aa3ef03148fb4ebb805a3aeaa23c02d01e9102623b83bb0811002e3c583f300163c6247cc8f9034e258a5b4cb691212069c4b95445876a4fa22dec46d08c216f2838c5e120e1510e785825aa883108c2b7543f826650f605e811a9f831c5c7e0543b812e3de40225439a86230c4532543788b6123aa1ac03d042d50ce1ae820d1db516fe29185bea86317ac1fe8648a85f08349c08e830c160ee401d942d81a2006aa15c70b0ad615bc1e193e8a28b45143ae542988f210aaa13c70f0e12144a8aec6970caa4572a12c69322223bac21b86d8a84717a432254219cae13722c1c58300f51dc622f818b0ee1507e1c38219068950762f19070a83710a42b453c9898214527a2d2c51e8a49e2981c09f08be3c52448c5dd110e22449e485fc8ceb4c0c33a5419807a4a62a0bc59b208550562aa8d3e89a3212c268540d850609d4031540b82e20572319c6330b55501e22e84e31ff1501623183b107e1500e062927a80df11bc223806f00d6004c01a921508594ff6340928aa7f7178c34353f79b860c946fb5055811a41529fac28f00a14fce2f4907aa7df0c241a4516f82aa45ba8f8c08d23e14f869f0834ca0db1c24383815520da424a9f5c21b0c49391668f8e451931231e23581cf118d4f96340842ca7c30e1c43553df8d1e2ff241dc57510754f5e386870506913246642862119214f3e441889321aa4f264e681eb278f099c15653c580d60aca9e1c4d70e214ef683d827d257921de38e88769057117441542e9857a0ba21c7c183071d4eee03384549d3f067c74f51fb812247ea8cec0bd233946d61e091b484e3060c13848c78c42231c8db5049824620ac3e088a300120004824402f805e3bc29dcc2f3040a09929d4c03b1d9603c29d0c03b07cd4e760588f56a733106c2b4539785a24472465c8cb22f94e562ba8eeca70f01fc04086caa6f3020c04286ca9eb719947ad9311841a4b2e0738e749eb74b2c7ad806704124c427adc7811eb54dd685f8e7d08994dbe08985152272144a9b6c11306914da61a3823706993d6e7ad8a1ea6af02fc95550c382160d2278dcc311e353d6e96586652702018c2f1860907c20f647ad842321b6131400d4f5b80c64b2c33285e30c120f641f083dd26ae153c33285e30c120d8c9c08165254e4e4400d815106ea0a0c05e899326d24bcc2d3936d0e72430c85c8f5aa6db101439e8321066a34746a88e071c36051c27387cf0f7e469a9b4cf1b218a02140cf8eb30a2d4d5e96586650bc618241f083d92702033c00d52cb8cca4e04965820905e6184430582b30e1a1c142f2803721ae407a9a5c739045e4892036c0a100d94d062f283db0c114ce694c856ea66f2c5434e8b16a66b08f41a653338e1a1c141a35327844e07a2989c63d0e213f66332928f0bc208bc967820f1fb14c160cf83a4a5974b2c50f50458ad215bc822819901114c06305870d0e0a4ba601d901ea5c711bc25152cf8e721922965c6650f02018c2f186090c16083c0ff92cb259b0f6c86b52cb8f02018c2f18665216e429430490db145a41a41e38b1b1de622e44259270a58f02b4131527193e20dfc93852b58bce080430552ab807603d25c4c30d02c5295e52b8b8918391bbe37786109eb73d6c1d3819102e94a9e00d8151273d4a9625f83c4a53b0c24532486d8e76501a391c72310d9288e511920d14754a6e0c890c4a523500c9775289860243a2940cb0b0a3e2c32939c58b219549c64d0920d1349374e35786869b33064479481c89977374c65d8d98a4db30dc37a526782c605d26eac5ad2436366e0cf8370997b32f46ea8cc10532367265ecd9b05220a7c65e4d9b996a0a546cd4def9b56335c14f8deea4ab30c48c2525188e616ba926c70727c948de32381ef1d49488e0a98896a30b12f48c2521783de4eea8bbca3522ed482e16582d10d0d262603e8988a3ef065408c51e9807a18227f0c0271fc147360ec828aa32706540628116a31b2b5c2948ad0a30310c42f283b50c1d45ce16a828ca2e30f04215516986920d148b0c19b023116362f1858c90a3443478d885094a301f4528513ba77e15ba367c2dd0d9d44e623e8402a26f146c28b92f2a21b0c048c25103883e113260ccc190685440673e91b30de94386262815321c243e69f4856ea1c315ac868c153003543360a7856aa1871abc84d40079a3a325c6f28dc3000e35e2461c71511863bca858c0d50405422639c906798621c42802c3b31cb92b36566826b17013e669ce93949eb30d247a7c0c90e213ca603f807d07493c6e39d92e89db7182c386831e9ceb182c2f285e71ccf035400d4e5d860a0c1c00d4c31861630c2717c0371f31311e0428402986f01fc04086ce8b1b16343434c31861a006a606c47309452ffe9e7890d0a5e2e42432c71510c90b8e16382e297fb1c549054be7896e05c42b74be39b8a32646f38d1f000e35ea5f0c1291e9d2ec65658389150d2e262bb8bfe92572f844954b5b822e145a5a6d3c917312c0e5668379140d280699b8a0096032c0c34e8b008a430a742904b4b8e7613041868710954b15c42434935926a2e6a532c73b1df92986033845294b3043c1a14a47992e3dc46644a3f8e1e0d1251ac54f21621512516cb1b144f2c2c2948b10926b14a45de49318376175a495cbe30afe) (ReplayFast.packedGroup 6 0x21b2727d09b28b61a125d8ce4f1761554e3bc8f5aaaa312d4a4a48c386124efa2acd5570e121cdc461955b2aa2554c77985590e0e1c2439b88c30e624efc5a8455989661562461c73711862d0aaa9c0df1f31230e4618ad691c710a434248c3aab6554caa888c301be03ac4714a3186f228c2aadc7372ab622e45a187130e8a147c599555b90962ccca6c9556aab30f1c20593ba91870e2417f80fd0a4e230aaabc7371685555628f925caaa71ce454953bfa126436c6cd93be95ff0de457f55518e622ef2aa7c19f0b5d553613e868a866b0cd43b283a6aa97006c2f882852a93108c3455547889a1154aa2c0a700d129560c680bf14a9550e3868705068955061049070aa73117c0c5887ea23f0b7488f540b817e502a88ac09b2a71444e4738909071223ba80bc09d202d2efe5df911522262f5aa9fc6c50d9a11ec345513f889244fa78ec1011e3a3c7a2c4c5b90b1154f6011950a826f04dc08c553b851e0b9aa83c2b72a0d129622284a48fcb073c010950b03ee1f943cf5539857a1ecaa9bc45d02f60494271878a9f8b11747e2553581160112a99c5e30c1d54c60be81b0aa5f0ecc90e512d82fe44b27abc0b31ead54b63409470aa571dcc5284047808e040aa94c56b0865549e3b68710aa4b0dc414646418c7219043884eaf82123abca0253138c6e4c4a745c17f1d153d5e1688f56aa4702540948042808f3c740235521a27a0a32a8fc4e707e9547604c87aeaa37066c08f4f51815e3d42a8cc45b075e105296bc6d525ad0b8e23382e29e9f031c7a74e8b88be3a2a7edc19f0ee61a047ed551782fa0aec43f551585821ecaa89c4750ee6170c2d75511a0460852876cf7f21d9543e0ce8118aa1b0084a85c0990089542604f86d70925541e14882e6a94711e4a515505818a449aa81c09f2a030b1c3c25349888a4d228d3c5651d7d21ce43988449eef469c7bb8146a29718ac8a54bff81be03e25a6cbff1699442e25a910a97d314b42978be8a9ff0bcca5b54fd96be14a459a54fb94fe0e2456154f989f613c438854f7930e265c1c489b28d8f1b1c1324bb19af231cc0938cec970f2ec45c354f5986242b2a79c11529e31cec28954ef86fe0de44cb515796622c7c8ab8b2ea47f48fc47754ed8246041a872c3ad21c9451e0469146a9d700cc07b54e9807603daa1bc437286d3e0604c84931f02010aa11c157248d3cde35794228f173cdc3c594e780120fc2a72c375032e0dba0dbc1b70bad538e0f59214a9c3032c0ad4f3180423cc2a6fc4b526f953761178262a9b712242e054d9895a147c266518f841a4a3a2abc09f28a11036206918f0aad3e5e00f8f9728e9535e384870d0c8553566b881231a314fe639793f8a4971c2492554d3827e03c2a68c82907e1533e0b381aca8e720bca3954cd89b60faa324c739045e19243868344a99742fc73e8452a993006400b8312a98f3c2c15954c585623e4c15954538ade514c2b4496f92de25cc962896a94a7017c15882b304f202cc529801aa70b4e1477b50bd88ae114c1e3840b2179530ea60827917d9530600d8159273d52fe1eb841f08a952f62f1801704fa0c4483d8feb06ea11ec0ac842aa52b0f8c94a54bb84fa4854a5cc2b126b302940354c238bce0804851491787ba476c9dd8c2308de245c9ac82092145245e1ee91db00ce49640aa8175122e064c7a554b7840a0ab2a5ac165296108860e7822090bb209442e54b39f2e501240ec825103941662259058a963024ca028439239d52be3d280528fdf02643f7493f8872233249dc5290a5a24ea497c2ef0456098a494c929125e24faa56c7390699442e8d98518a07f177c348865522153b661b6903f1db1238e1bc88e2a957016c15954a985c22242a53c4f51d4952961ce8118a9470f042b08432a943264c00d549f868a0d240cd8f59230e0462a4ec56f244e15a2a4dd0b3255d526613c83749faf00447eb549784224792a4ac3dd09b93c6e78d801aa72f12049cb526b884649aa6cdc1991b35524e39886bb0c89524625e917099ef06040bc818519ed31de04b8c769b6f26cc4d592c5135d0afe16182bf056e36da63bc09b013e31da62ec18102f23172a47c5b9035d01ee04b82b700f5523600c801117d9522e25a94898e76521e08785148a3b15d48ef44eb8e3e13ac3ae406d895a1c7c7ae85770a3a13aa015c02b00d9425625a9094a90b14d4a41c03b09b9455e2599156a9031a4c33b547f890251b26e9c5e91ba551f63f587ff05c942ee22380332175225e05f8896a8f70d3c80d449b89361132a3cc6af20994e7616b939c947f1c1c51f49838e6e260ca18801aa8ef2dec562838915011e162358784a3a7008c1d7843b23a651d60468044a8e705f404e87b8a8e30b5c146546f8cca41e27f4c6cb1fd21b323f0c025053e1f848fd47ab8fca1eaaa36c2dd0d9520063ec88009c9f393c09481231a39317e62f81290246345262fcc5f024a3232a35c01501dd51a600f8050a8cf02e4081546581720522a31d13d050d518623c85652359517e0cb836b0199517623c91aca8b70ee41f44ce382fa338aa2cc7d90361515e1d8846307e5515603e808509490326064811e921f138c487534988de4d22a27c00f289d514e0cc815a823b067408e545183a20a443fa544f802e0fa2a26c019002e0c4c7bf544b82ce009402948239046)) (q (ReplayFast.packedGroup 6 0x34c071801a8fe305e43f8471d8e3a56daa33c19f2a25516e234951ea8970274a9b4c4b82f653b238fc71f189550ce047944a8b97064c2e5406f814e01ba7dac0151f693e263858f8884ff17d413f41ed8bea07b28ebc46323ad50c621b9518843702cc10d508388ba3fe21afc35f21054ff639b9560a76f04fc4624137831e04da926c77328fd3aee0988ebaa42f17a4a4951e1803e51d28dcc539291546de39b9430a36b11ec9fe47238e7e1c8a883c1732aed439625a94849e2f065478b50e18cce50ca82cc0a720b1277e76589dea08b1cec8da4dd588f2375281ec4bd20893d661868f588823118420844438776110a7dac00f21c13e26261924c825b4f4c0964f1982523ed2391c7150e45299e2948a669de30c2c88343ed8cda0fb25cecb9d176615dc5d546c78d8e098a76ac4b501be478244ec565276d20be01c8ef08fe3023ca6746a981de03cc01d90c08af30604a33428b852a51a2039c1d9017a00e400d82d51daa066c83983671e42516c08c402b850e55bc1458087242e100a005c02b00163322015c1cf236e3cb43cb87f1105e1fac31082c708d60094049950b1e32325c0398e1d28fa095c6f2400b839e46dc3f8882f0c423f146ff87eb0ffe1fa43ef82c703d608642bc8e0f089212942fa802b014a231c0058005051e07da015cde504b6027c36a953b005515e61d888c6894b00dc1da844907d1002e31091b91e5a1e5c3f8882f0fd60b1c2358fc51bfe231c00283b12a16383c64b913f04ae332470e8093001643946ff889d00e6384c05985790da20fcc1d88e0f08de12922bcc07521ca37fc354866d26923e24707407380e601d444e88410da640f4247849307e60fd43368435087215e41d58e0f27d2386aae7c5651d45573616b868120e5232616388c8a4931c1c924515f83161d5c8af55758e0a1c34aba55cb81d2035c4c855c99206069c4b6549b879614a4a4d44a98a5e12a477f55c7895a4d42ae2c2e1090a1b7a5f2c0fd17c9349e07e8d26a4cb0e249904f6ba3e615a20b4cf6b02d24992aadc1932ab509a63338268ab870bec457531f8e6a3cfc1848395263d44268848742ab83120436555bf8bc2428a99cc1212b613f661e384d29bd32bfc1f44c078a4e301a62acfd926fd18360ff860c98a70b6c13142d985b239541b74c518e1e0c24185815b267131366ee8ccf052a37a2624cc49189a1a746284c498d261a5c6244c4f989e31543488c52a9ab535464746eb9afe348c0918c9c87ef107c1ec8454843711d43754107811a007c02187970f7620940c484692406139c7888009020e086c1fb547d853e0244a3e55bd8e6e1452addcc19022d2326235862111910a2e14582870bd2021c20155b981c250b2adbc5df0d3a1892adac17f02fa232aad9c4230d161a2438587670ad152962ce90cca49f1cd41a294a5069139963498e651ded2e46345868505ae1b32452c8a50db120e641c924f172156c626d9596a99b00eca6655af86aa0d3c07955ad8bc24df2ad5c0af039125fe1bc897eab53145405e878cab4f0a140f455a582aa1e52ad1cd611a0a048c64242d985b208caad0c197074d0d4e1a9901aa06f12d426e803b07d2005c1dc83b30a1e14540ce8133022e40dc8c3485186022142acfc2ff115d56762cd84bd2131208e01383cf1046014a8b1c5d90dee458c343559baa921c2ca205589aa861912a43d0290d154dae27c91f6a51303a426d936a8b630b740cf877302ea0e940aa92450b621e047f14fe98246049462c45b185ba067c3b98175074a05549228fbb090216c41b581510612566c2f486af230e1a2c944849d08ae00ec94c823103d23fa41aa9588a0931174824523182f606b27f4c73b06121dcc16e8481069248c47f4850322954a2639d9171233610ac94489f50a76521aacdc2dd033e1dcc0ba83a502aa4914240878128d9047627c811c929b2bfc2f98edd002203ba3dac7b5129956661c189a6ab2f00ec4fa83eaab2b013c14a8cba9903007c01280271901564e8118400ab23004400a80f0ab1f005400c93db21220faaac6c0e701aa2642ac5c03b1fdd562618e90fcab0f00dc7f749cd8d26273242ec4690b6e13841f8885d0a6156161c48b1ca1ff119487f51d1aa1611748e85583806605d2ac0d051280955fe0c881c700fe0e7a55ac0c3156952f62c885d708e2145a721c27d297a11047214fa59f4a1b3c1b7557d86ba433a4a0c30125122502abdd0870422183aabcc0bf02b945e60199178aaef028c93b5575a0461012ab9cb69038a35e2ab8ce5d0e213bf639b822f1dfa2964087929d0e1e1c3428985151e5211f40cf83fd01124224167804b0072096a8d7c68b056211ec8d74c3f94ae30fa2c7c58f219955be00c828705160b5c90c50f7804e023c0b390f7029155b609f927c8c1b421c306556b84fa0ac2ab4c4890db1559e25a84b926954beea3c8dd31d0a470a086c10d06124beaab2c6af27e53fde35a8ff6aac70f2c2fd435186020d4485055618bd60ff43214d559bf6376c1b28d54aabf1be4266511b840a51ea613c4850bad305e55f837d12c92bfe00b801301dd2bb623c911a949f2bfc5274a3194622bb2608c57318212bf657e8a4497f32fe42bb8c169837306c42c8c26a28302548a053b783324eda5c4c309171155763438432aab73ad42d755578e0e1c3c1a3545b8bde) (q (ReplayFast.packedGroup 6 0x552434485e91fc5517e84c926b0e16517a849c1552126039c4eb545f88465524a2f856caa372e647448bc4a83747fca0d801aaa330fa4a2081592a95544e8148710a9f70c4418180eea9f3034477454ed841a41e2a71c6bb27e5533e0739462a9430f2c585549383fa103c2f79450a917016c9f24d758a4a35d2a31d269212609e48ff53f7831a05bc0e04f6d87ae137278ec0971e39057e1b5815e9e83009414c81d100a23d047b6539389ce415a733c0e71ccd4d4e05e81189e9f3d3c08c4785858e1e12884c3ad079d231e1d688c697cb149c5f24eef84220aca76ad3030db139f6256959e992b31cc64c85b91929390622e83f09aab19546aa4dfb8f02153267ac0fd19e9355638b8d549ad348541d24d558d224422696c067056532ee9fb8d1c99670c0c47e4c4d8cae1c6c8844b058d221b62517ce4109ce34b24ebc70f23fe0a141ba49d584fa427c1b9870d0612067c799907a93a71c441b6946293a31a1434582d728c5266e16a87268933126424f808884d314f43968268931f4d14975468d9326136441741d78bce075c305450d802e3f4ca3d450588723e321d4c2b31da50a4616982ac83c3090c0f0948b00620ecc77784030a1a14140438081009a043c783823283c300c41d9824704724d4c11f9493291639547779139080639f485f8fcd2202021c0428233002a07840f1958f1daa1a3425a853901be1bfc28983a90e5a0dc409c94bd05220f745df8d551c4237ec71286710eae2c12148cfd7208e4ad41488a2f13a227544c7899b13ae45744e94a2f989a28bc58b4291a72635a4a7b959519760a44659548ba92600c41d982470472522c1149468a92700c41d9804d01023acc20186390452460aa45d1e507d54d4e018948b009a00c411383b3045e006c77784c1227204fc9a9548b876600c40408c31080610041188639102924ae4958b3e8ac3158423c9170a8ff1a14a3f52d18b724b42439cfc110e61ab27b2c46b07e91ab623082bd0daa1ab2325c73b0a2a192c387881490af1c6442b486d88b610e42468f6500a920564368f1a871f060c1c78365102a1f340a5548582ca49eaa3fc2d3055d514638891ff898a130c00d4d3781f605ec67b81891a6d40fe8ff88269f83118436a84929d3b136474e440d8bbe1a442064d399096557a69ac7431172224c88482910ced226638b8691113234c47e09109117e51443c7809f0db134c638b903e99f7553423d907a99e30b84a714ce98bc64aea66fc179030233c2633cc6702f206046744c679a62337a62dcc5d18ce05ec62d4cef8be209ec3434047824e011a671cce3030205ec0c38d3499c7338c0bc818319dd338e6718cdc99cf34e467d817919cd34e60c0817b1a7151d60c49302a7cb09f41574f6b8e163dac991539588f64f9282bd08320ae40ba96bce9b03dd4b4622d809d225a3ef2959c19706d25382827c097057a11ac7884f79812e3de48274785811a1e12617c07d010a129a600cc01185d4a5e2ba8573175141be992906f27554846524908095532aa474d5183805a528286cc4bd0a253e565df866b1c39071e0c881c69e5f118496b4ed187424e448624e538bd253e26efc2b70f65313e05984a68a4b137c7cc8bbb0a4a246a005ce1f1b42384c703800b1b8531266248c4e9b9b475c7ca94049aef0f2c8c195629aeb3e645d34d738e121c343224c2588a648442264bfb80ce425a57ec27b0be24c9a57dc27b03d12bde211904c95e7564c3264af1a92a1c2c8514aef896a14e48dc946907661372557c40313892ab623d842a955709dc3444aa9a272192a550cc31154111962aa846517dd2a9e0fd92969003026c172880103612a8639d8f2f29e92a3e4259152949f178c33392b0948b090416982aa94870b141608db0947705e42084a399ae635d46398d591aee0eb401491d094670bac1788088946357245b149efa08e096a4adce5504660b6c9fd49518cca4aca3aec4f92082432a3a8d4fb16e51c9e384870f2a4119ce063951a8a831c34384870f227a0b4ca388644889f150429c8ea5080211f4a34830506160c3c38690d903ca1a340f086730022256c2a181db089e293c28d85410a723a94200847d210251a4182830b061e1c3486c81e50d1a1c2420281e1244a193c339801112b6150c0ed844f14622a841f7917d116e21543938a3b06f22bd2393c4b30afe13a2227c70d0e121014912864f1d4a100423e9081042a146c1f787271da24a3c22788570e8222dc7308a8f21021d443ae838915a51d763ae93950eb6306c3498bfa8ea328e41bc8af2889f1c6422787410ea222dc730885515222bf42bb8f5d09da0c946e647278c9e3a94200847d210210141f787270e32113c3a088b71cc225444f78aa9155e15dc9688661155927be55f8e6113de0de452249ef87123d724a8cbfb184a2aac57b83891dd91c9e42b89510e4d256e38494750ee92546387895114660de45774951a70a0f1c937895b13de0df44a8495b87020de44ad472794260de4578444f8e3212cc2b98741089e13a2339c5391d4a100423e870d21b251a40f2868d061e0c2c18285430a360bec1f78aa714862f4c5d38a9b0e4e19ca521c54321022bec1bc8a42954f15042a18bba90af1c6c38a8aa68ce712cc2b984e910ae219c4578e530cde19cc6ef4c2994ae30a2a3ac085010e4e44618839ea8d3) (ReplayFast.packedGroup 6 0x26ee1058ec712f302fc07848d58842551a37dc979070228422abc5570db1157e1e591108ab7156c998855b14e61c6c56e8a6f1626565458c95d91ec222e44498b95070e41d4133827d139a2c5a2adcb132b2a1bec4dd8b1314de29cc38d814115ba3d845cf88b910ce2c6458789f106fe26745ca8387071a0e2c2af855b162d157e1bf8f61117e1e3c34988d51daa31322adc27d257a0dcc1b7840b0f0605142ad855f01be15c458691930a6a509a37dc9bb162629bc5398add0df656545cfc1550e363d8445c8893163227c41bf899d172a0e1c8b783730816099c13e9065162d2e567b088b71cc20e8c96290c90d1e2c549f98b168df7565438d8f6111722c645878b0b13e212bc17e84d1115e17dc37d49bb96262b740a08303172a055407589ba972b03ac539871b161e2c2c06e8f6311e526ee6598af7025a43144dd819f212607b257bc155060632cca678ae1833e431256ecad716352b6e29a901c95b3162c86c4ad791e24dda56acb9d0aea15fc5cf48f191e22b4e0758a1e91e329cc0a0947514de2b4c4788a1f145a2c4478085bf0ae215d45868b0f219612f482180dd15a123c63c088f095a723c40a0947514de1e04ae98ad710d616fc2b8857515a62b5425e90cb20862b4406e8a1e95a3153c8c985118a2e14441fe90be959f0af47d148f1a6ee287c07588f1143d26ee06e852091e34ddc58d95852bd623c4af6837b14de26ec5688a8d172e26d41c4909d1e12232c5678b9495a329cc58c83891e121a3c38a92af24ca42745848b1515ee2c5a4ddcbc3152a26ec1c4909d1e12232c5e08acf8d1e15c4677922301ce506a537c141163923c60a08ad915a229bc29680dd11e129be537871b15c22b748be92af11722b3c85983c715c251d4a8c909d00ce45ec56d55eba6ee5614af555ef8d1e4ff2af5d5eb2bdb037458588f30a5a2c6aaf5cb0b16361d1c45c884b2bd3454c58755e783420222ae8c6bd0d7e0222ac2d595162551d65399585156d5006184819906e12b7e98e834c937b408c7564999aba22b7a4bfca1106fe26f20d2c97f133105063bc8777034a2574aeb814101ca2c4caca8b1b034a2574a0088f30ef6071458881a70a5e12a43a38d911af20e0c4608255048a1f1c43e8d6d1ace170415c94750255575625a8994ab67225c3545401834a0504a008b130eee2c64aca95b2ab8b524c53155b392ba56cc1c080e513e156ce58d851b0e8e230443e88b911062574479877b0a9a2c4425a81a70b82536c1c08485161227c418180ed0dfe17642fd83c701b211344ca902908162c549968b16a80306949bb53939e9e0d0a9bbd5d5156d385e388937709aa1132666ce0b199a388470b8d212726380a9c1c5a301113e0e2aa8dcc834b1ddc0d24ba1a70645320d2c14101be05040d293ac849724542938ba0834b56cc0b2828f16262c6458d88f32b2a1dec588852f0e8e22e444181a51612019c5da8b172ad64f94124824a834b14bc3a388c110fa22fc3c794012ad2536c36f85bd057a069478ac1a91e29376eae291da84970a3c336956b27ca538c13e824b046a2efc3358ddb1936371c666801f011a3e0aae4c51b1aea12d426e80e91f7256a262fcc5f1ad92666ae48998abcb30c41a455e3a36e49baaf0d383210146fe11491beab6756cc50f4c47988e3c82800c26120020972aeed20f04b556ce075814098a70b4462955678e16559a579c70b0e1e2bca50bca1715bd25de507838112ed55de03195d8939f454c4e749b79cd226daab1c1eb2a6d3bfeaef95d882831de40a08b0a976b3bdc8ad83c703d655da0a0c7770281279e0aa8f3e93c717bca084141abba2574aec838113e2050488d8a728283279caee895d070227c45898b190ef628b4aca8b1b2ac62ed4399871b0e8222e4460888310961f1c43e8eff2b662c5c4f1915b095612bc0f58b0f1d52166c09981410a2556ce4ae838113e256ccaec4eff962228b42a788f3034e04ac8a98eff01f62c3c2b890d8abbf0c0c1ad90ceabbb1dec5da89e727a62c4c58d9595162228f458755b3860609f484f95b327cf5394abc4bb5961a1dec5da92f327ce2c6aaedc76920f54f9e25687191632195c3a09351162138e65eb8b8b2a3638e45dd4bb5a5e62e845da93e7178957664ae83831339575e1c089f093cf1de44f35555aaaa2c22aeac37d12b95556aaa8b0c93cf1ddc4f340cd819a15b24f3cb1b13ce2c62a43c26705c245b24f3c77b1626195c4f38a2d290e166c5858b11161a12b438c93510e81521e58589e7156e2c4caea877b0cae521c1be8b1112ba1d1c03388b926a2220c85984ab0dfa0f1c2b485fd23b6106c0f58c4f05655756585956396261dec5848b1b145a565437b8b1091131bf4ab146f78796526c37b86f9111217ea71cc4891c714abe97e92aeaba7463456f55d186fa25ea50bc379142d279e3bc877713cd25fe1bd897eab930dfc4f649e796162c3c589959513cd56de03382b0a9531e3ca5486daab2b2c6432b8b1aaaef476c9dd8d2d016619e24f3c4af16361dec4f38b10aac313d4323555f8efe151a99fc015267d546655b948786f62672801c3d707be546202cd44102b24264211836b290e1a24801849f00b2114a95ec27d257a5532aa5c155229a10a49cf516fa2de436aa9dc70f21b554de1ad8ea8aa3f547c1b594409f5f12047d7551f8846)))) (q (q (ReplayFast.packedGroup 6 0x3c1f1804b0c9e4d04304870b0e0a20ba734c64f04be099419892a705a5335e2f18b4a997b067c2d649b5976224a44da4c55841a51ea4daccd7194a34a48f88d56855301a4154926c809300ac02489b50c9e4e041068e830c16179427693a0936b1cfc4da802a98871cec9b749b7856645924dacf5b266125469f48a4890a3310c157404b8c9e184430583e3210d012639f802b1eb6193c02488512b5e00ac327873f1eb6012c024885112a2083407949518056193c76d802b0c9e012c39f8f5b009203cc428c3dd218e525217bc3d90c11080e10185e510a1071e327810b8c220f6484840498096012439f802b1eb6193c28d854f0a9a4d041ee873b0c2218249ba80391d82421c08992e50ae24da41c3886b1639012e015804b04121cfc3278f5b285e4592025c02b12a20f841ec864f2702006c08583550e7e012c62a85451eb6182c38293332186071c11f83870c9e41e462a82f70dea1a3c4da8ba91cd22e6a4dac73f25e621921d4c4d316150bde39f92f30a8a112c1d482ab197a26dc4da41c784ca050c17b81c692a31cfc025802b18aa151432786110c121c34382895127aa0d5484390c3021608ac11c8143068e3c3c0c8928f8932115a62ac64f26820f743048a358bce51a2025c02b009608c629c9550809700ac024810f0e7e3d6c327804b046a18241ec83e1270208c432542358bca2aa2025c02b00921cec39f8f5b0c9e012c1ec83e118624e043af8355003608ac85084c1046228d4982819f093208d424086cf0bc6263a11ac64f0dea0bdc7cd82f308f23092118d0bf1d02440417b82f31849012e087873b009200ac39f864f0c221824806870b0e1a17943af9369045608d48808a35033e126437a84810d9d0126015864f0e724dfc94785e1007a0124118802b18aa0124a6e802a80931cfc015937f251e00f42f0864f29e6012c0249341096a4222a79d37f251e00f41ec8c31007a17840ff881484634d049128231185953769bf85e10c9e0f649a540498e720f9c852854f236e4ff41fe80490a1d3b7676e8992958b27fc1bc8ac4935726ac1bd8ac4a95b3b745a554a586fa2b12a4ec37d12d150e606e87b4a8273dac61253e180c617bc40a402b80562c4a49bc0dd2bb1248e49b852912454f6607587b4a6fb0e0c4d5402b8056194c58a4c15896a1462600cc0118294d7691484792421497e25e94a4a42312dca4e51dfa6a60d228c1c1150341456603e80810b593dae03e9158989b12dc3884c2d9cae42224c1c27905591ed63da838306fa265a455c0330565195e1c88393011118fe387833b0a3116fea418c2c89db03b4a0944eb89ba0f5ca3444e9889a561c22944478e1618e428c40498c7e18dcade8115067646147aa402b8cae13a401589f100961de4276402b8cae13a4025802b11e614bc3c08b108057195c3bc831509d62c7432b84e90096193c39c822f1e6e1cfc588804903de35cc3238c4d0056153c27e834d070e21ac2ba8b0f245248440cb95cb01f100ae39c822f09d2195c025864f009235cc3238c4d07fe07bc2f6870b16223cdc28994f302263e6c4c886f5090a0cbc5878f6b0056127c1998e6e865f1c542ba887a80571bd43858f6b0ad2111c24f8a491e720b7c983802a80932c4432b84e900963bcc45b8e610e2a193c11791b70e7e1a3c3ad8bfd0a3a0e1c2b88b0f0092153c2df88aa809312f4327822f236e1ce4289898318620cbc02450c9a1ca14d41f4901c989b15c428493e0938b1bd473d825e930712f4813935c915712d4327822f0e723cdc9149211204e4b944e2898301d2056a42dc03d27b1012635c86b7045e193c1a1811501123e6c02494dc8b7f30c4327822f06161c3439c803923061ba412f404b845e1ce432783552872012c01c826089db08bc39c864f10b513a632b87790f0213a2275c7810cad13a611787390e7e193c27484eb0a9a3e642df84ed10b70c041a790c889db3e643278a0b09da28322dfca1926fa16fa275c4e9045e0d542758a19141628343278c4c8b7f0d3cab944e9845e193c2748f99163a2c4458684ed9de622dc42a8e610e2a16fc38f8577070e1a3c6b9864707de52b407d84ec89d30c5439f885b0c9e08bc1aa88ab163a2c3458584e92ace2c3c99888c3143d299e4b483831351216e32b877910b6299c8ef8ef31172212c58890d316194326864834506923ca40cd8f691cdd477e484925f169d216e32b877906aa08bc3278b11161a216c58e44eb86aa08bc39c90c30c9e13aa77ec19f01113b561aa8efc89d70c0407089911da913a6259873909d615fc38684e88caf2c4c32b8b1890b712b42bb85230e7213a4386954306920e1c07d806c89d31c5439c92cf0c8a0fbc34784e910b6477aa67cac906f2280aa13c1bf223d504e06c801a92831ce41178355218603844a044eb8afe12cc1a28349070e03ec27550c3861a430a9bec73901ba0c04327850d069e51ec1178fd3068a0d248db9160989b1ce42df8c4d0d1e0e1cac4526581d2435a8bdd17b15853e8e7d18ac2a2f70dec4d4516f857654e286cc735072a571498f50c99d52082c184864f0e7208bc1a480bd1dd2264481192ce9f470de44fe4f01817a0d2276ad2cf20464d2a677cf5922d132ce11381fd04c131362bb852317f92f0e55a937c9783103c5cfc4bf13292e5645b8e611172224c4e694132191) (ReplayFast.packedGroup 6 0x44c351840ea7bf005c1fe93de8aaf0ff492c43898e361d0445f878f1172224c49085dd213a1a4c61d94810712155aad0d43f1a550e5e1cc8397011126ee4dd8ea8a85b0d6c72e942ca7bb10649d1492596762d9449293dca93b08a4ad04ac3a93a2b0a16fc27505bd29369bc95c1149956f65a294d9166956be031917a8e3f1a4c38f542da85a005477454f986b653e2ad0c27903d156568df8e56ab1302f40a151bf84f246faac3cd19024e323a799c1971e6556161d081c503415546ae78c02a0eb491c83a814d281a0222a79c061260d53be0ab94dd0ada1c3c6cd54dd82ae15ba148c29104bd4f1600881fb27894b9e15e8f789807366c8624939980603f449c5157a2ae2ce238cc7170e312fe606b908697eb2fe42ba92e697e33b940d2494397e214b44a1494797ea14b44a3537d862202fc3ca4be9a6fa25aa176c15905d929c61819316855300d4154492397d2248a4aac95506fa29c2566c37b158126ce56689b29fa73f4c8af54bfa4be12f49118a4ca92f06940f69286a7bf12fc3c6538d81ba039c55a95a8a4b31c3c183878ca2bf0c7c0738e5c9db7067c0cd8516983f29b41bd898695af018c0d2497392e60e0c4d94873813e21ca428c85113412a8e236915e838f0c0c75481c72b423b1a428c37b157519561bd8ab8838f0c0c754907306dd044608886550f022a8c08881c710a200ac39f864f00c64c444784aa3838e0444aec88518056193c12ed4ff040a0bcc72a82b304be09741ad8f0a8e331c6438d8aa2838f21440e3811116292146998873f2aa6044458a8653162518e642882ac8a8306947729164822318e408880eb0222537431c802b0e7e193ca4b8ad7060603b42ad87810a820bcca7f8205056609e406c8f0b1cae57544c8825f0a9a1c4431e86f520b21372088d4dd00561cfc08887812a82156a088c63929ba4cc450f8edb29de07ec1038e5703d6307c39f802b16262c5c2ee8111297e49bc9c683c71172220c2ff41119db62c440a08b1d24b200ac39f855b0e6e037c08895c927bd49662b8857524b22c3aa77c63929ba4cc476d802b0e7e156c179864f0566037c9bf4c1f80561cfc31c94dd2662287c76d855b05e605040338d2d260e07ec86b83d7183e115c37381109db7193c95a8edb2682435aa6ec639275a5762a5fc0df1ae94bae2f08737096a14d4872901d07b655c2823c3db060a13b281bcf0b04bd307e1eb94bf08aa169c52441118e6e307c10381fb05e61de4015873f0c9e4ff437a8aa727224baca3483610222262405f90c48223193c9d28737093e126473781111b36111a60fc2f300561cfc32782ad056609e49bf80df0a7213ac823903704c913ae29c84b509d5302660f857318113c3e0cc85ae8c7318e4aa08f0ea92b018c4d7c9af06f62b229a1c03b01e13c3e9d38639041a3c3a779c20d23c924c62b88485126129069068a408c730504015873f0ab618e439f8ef323d71e049794ef3961600ac31c88570e8a2ff645c884b29b22c3231cc1411de62ff49a1873700561cfc327855b15ae0c0c10282f329fe0acc13c80331e162ad45e1825f0c7218dcad486f50b9e153a779cbfd1de64d0a2a0c2052bbe0d6ca7f8541063d3bce015873f2bbe2b5a5fecbfd1de62e6c50c891d16e600ac54e871b0a5a1d148f888b90bf247aa779cbfd1de61cfc5a6802b0f02156a779cef3162550be159937f9e160d841324ef396163bcc45c884b0e2a27c48f885f909a52ff658e8bfd00561cfc2ad878114592ff6589802b14e61cfc0158ef311722b5c2ad87150c9e2c2c4f88b1707020bf42ee895d115e12ac2578b0f221e436c096857114b62ff4af78950a6874d0c46d802b0e7e4dfc8bd855b13523b941c18968a74b01fc1168e6ea6ff00ac39f8ad703da57629a1d3a7268600ac9b7c73f15ad4d0e1ad83031d5207f410580d113222f0a936c9910c891ade35b83ff0c8d442e11c824d069139a605e950e99af47dc9b4404981020be2015c02b00921de432acb15038f195458c402b805617840248735038e08bc327820f0c1130b69fd8feb0d8210aa49dc99301e1083e2f091c5076648920e3d36f041e00ac0e38c5512752566132833104bd071e18a80490e6a00ac66b81c7185a0f8c1ed8c31230e179c3029087022642ac4ac876b069a53d4121823d055a39a49984959841e00ac0e38c2d00920f8c1ed8c31230e421c0898735062a442c9a18a1e9013166c40441c780921dec616802b041e0c549b78959038e082493641c78e7e153c01580490e6a277c1ec81c726031304621495980562564861c20921552566087835526de30b40158cd7041e0c54024873526020f841ec81c729ea430c1ca82d324da56dc4ac53018056193c980536f8ef20122199c33304c930b6015864f0c22182438685e503fe012439a811326d20e5410494ee942b0f6c616420f841e00aa49dd3a5142901260158c55009224ec015931baa824e9a024c04916312fae8ff85689277195458a492592762fac297892499af1cec32785e320f2403466b92b1270207fca0c90ed076e0c244e8526d939619544bf420f8c9e178411791b7169649b20ffc20f03fe006a936c64f20e24e04107801aa3e31d1445c884b100a4c6c18b50c781864aaa848c5e50bce13b278dc3d91e353c3e2f0864f0c1530b62f083e3185901263c080489db7)) (q (ReplayFast.packedGroup 6 0x36408d82670e3204443a088b9112612a42ef86770d3a1de40e287e5121233d45a747e58bbe4f2c5b444a98ef222dc73088bf12d62d1c5b58b6112022dec44884a90eae3d7219ac2b31e161b441478781038a15345188d5b1ada359c63c82b92256025c8f740f98e7e03e41b095ef129e1c6494692f7041204443a088bf111e0aae37d81cf8bbe34c43488d5504ce189417082ab0432510a07cd5ef041217d4147894f0e3204443a0873f062a036408d8f2f1f6a07142a68af109421f945188f5f07b60f8c2768e5d09b20c7c12a824504b252dc9e2826704f209cc89e807d01f20cd40e788551562255c0d3890490ab34c44aa41cf916e215445c8893039e4eac4828b65034e23e49ff8964839f24e40e747e59ab636346bc824504b2359c3f28c789f6b3cbc3bd873d1ebe0f6c1f186031cba313462887109ebf0364076957a9e5f4d0495a84ec9db33d7c5af4939920225ac0d3893895af2b5c8b24ed7860653e211ac5e104693a761c99400888f1c14223463f8e1218fa659c34f19651bde29486f69cfb027c7e0428b811a0a2a2c4c45f0b11267e04e899e92db02744b64dfb812a41220cbc4d9218d057e0cb815e98a30edc74e45cb8162172a5f2c0171f692f1e0a08bc685ef179417b499b86ce266a339c3390ce52f0626b9288972b0dac76c4b51857251f25a2d1af0d0d2c8e00b904495c30c346284ad189023f6a563c2bd1e5d2aee01195809513026ca8b4a5f82fe405a2c4c17f0b11267e22e8ffa92db05fca4744438e5a110a4b4d0b122bd240e59c890314be2d224a7c94f0e7e00a41b081110cc237ec70e496786fe261a4a7c029263657ba47fd5b7211e4eea47ac94f11be069c4fd412b80763ffa014c029126e1cfcaa0911b2bbe2b72014c12b005223d4031951891e317ac3e4c5ed09d900a601488f50c1b03ac46d40298256044401489ad0c1a07ac10687c922f5183609580290f6a1834838917a8c1b51ec2fa88f0805304ac01481110606572447a81ed0c1a082c763815117811836181873701ce563406a87470e222f0c45c84ab1096133459a865d2b1e183247ac12b2bb11f1e3bd8a88825757b4014873f12ce57c45a6802912da57c44b383032a821cdc08887471172230442587c711ea2d7c4b488ff166a1334255812b0e2123d639f8111005225b4af88747117223043e3884b12ce5644181911b2a821cdc58592fd22a61334255871112ba2aec09588f5133e23ea095c73f0952069c0954abb92ce25b4ac8830322365504591899f16a104ae2b8812b01f63a6a4cfcad125e22b84032930692db081418180e72b1a03548df4967860603b4ae24029822200a455d8029133e55da4a9d3f12bf924ae46b838311b123be4a98383130d1f8eacc89668f13268c1bec38312c500a6aa0911b00524dba0f9c8d706fa23ba0e9c96706fa2b02014c99f1f320c0c1b1911b2a820a3c4cf831502221d1c45c88b71106212c433889312da0594075958d271656f455e87891dee456c2ee87e3078e00a40f981d103a64194408840b09564eec86d87111dae455c398892a92db04443a388b91096446c4cf896d161a53644b08b3314ee23dc0d38be4957b2d8c59c90d3169125b610283032a82267c08880ed01b256544c887110e6225b455e8b5f12d22d1447f8ac716e525b60888b6312da2e044818b49158f15dc2544abd840a0c0c07680d91322565438887130e7e4e141e39364933f0444af8899f15771ed44d68abd24722aea55ec739060208bc1a78345069203548b04abb8f6a4e2c3a088b910962b1c8bd865d0bc250241e380eb172a0dec55d8ecd15792e564d08ecd13452b1e9c587411172307c3da85dd01d62b1c1bd8abb27e22af2563c9a1134639f44cb49ad935a0dec563499fabe2267c14e8a6981d657624cfd5fb2be204444cf93431de62e5413f938b166a2d142568a68972b3bcc5ca534381d6267c9a18b95abe20444afc8b9514cd4d0e10695be972b1e0444d95fb27161d045ca877b12e5267eafd95f10222267c9a181ed27161d0445c884b2b7a3bce32e8ef2a68757ec08895ff14ce19742f0959128124df49a155ff92be4e2c95795fd93420e0c4b055fb86061ce4117834f24ae0d241c99352933f03acaf895d892bf257c1c1899eabf326b41c1896ca4731cfc91c80eb0a4148e6afc837d2472149c46b55f991de149c55e55f7abee4abc91d55f795720df44af55f5958e0df44b648f18e7e23c2af9c70715e557c6aa08781223657be39f855aabd708b4175825aa527017c9494ad1897a166ca0b8ad124814bc60788bc3017e02f48628d9b1d37153c74d4ae18e6e0c0c3c18ae125e24d7600980650076425a978c73701e22f0c00b80bf017a43140428595261a3a6c2e794cd08992b8625e858b24e62b84388919300ca00ec74d85cf08ad2b860788017017e225c57094c2a37f2f0c8df89949a4b53949784d15840a433c1828d071ffe0194631c2b318c60ac2683d5b71a5a318e175828c839f34946808d151a0e318c15d81cf2bd644aa07cd211085a021407c935cabdb550488d936eabd7484c10f55e780760faaae9c7670ed2579aae7c5210a9638729d0c7111efe13649d055c9896a439406c89948cab19544cf49db93b62cfaae2c0d92ba950462f5941097532ea428f8b9aab8312f44ca548186021ce41a7822f0692) (q (ReplayFast.packedGroup 6 0xaae1558389043e03e4088871b05261d0445b8e61117e1e3c44788b91126212c01481cf0b020e349588e830e1a0f1c01d8f03210e1fd459d438d851e00a40888899238e095477794b70066099cabd80bf24e61dec1c68a9522a60f9a44cc28f005204441e3877b09a60e322c0c7411172212c39f858125623a0c38683c700763c0c49290870feb2cdc91d80bf26e241ba2c0c20d1616153c7ec91c70c1e095411a8eef006602f484342ab8712087c07c8111052600a40e784b51ebe3cbc1f183db01b2180c72e84ed1dd21bfc12a94b704ce09e438d87411172224c72d93ab0fe90a4e0e7821f0712083495183c700520974149871b1e0657f2149c20d254219949c085e509d9087e0e791650222073c1c4873f041255044f9871b0e8222fc447836105564bda0e7c1110e3616043a088bf0f1e22e41c480f9039e00a4075821f11322414088871b0e8222dc73088b91126212c14988f712730c0c735915312132d5498b8b5c85272cfc4d08b3b166e30ec149906e920b018c47bc9af135641bc6aa89b3052645744cb48998ef60444031871b135e21444d585df0d224cb483786db08160a4ca0b8997134a12bcacf421f81d6083438d8741116e398445f878f111e22e4449884b0e7e0a3c965821f04da0e3444c82551fb242d244cc0d501d63bbca5b806104ce55ec1e390b9241a40cc5ac83e7a7562d521c6c71b167e2cec59b8c3b213a4d1c1c6893926062c12136c783043f083496580eb0e661dec2a7821f04aa42d44b4831f0766496210fc0d501d608347778d2d00c255ec9ed83e707664e320e7c58107121c6c0e7821f04d91fd65bd9477213909b639f836102221d0445b8e61117e1e3c44780f91396069483483630d2630ec84e93470db20b841c38571013e07544bf865d0e6e4e947128ee1270e1b2c8c98e6f07fe3b4c970851883ab177c837862503aa1fd210fc77b15ae073e39f836102221c6c2c08741116e398445f888f1172212c1c480f90412550433b82e1043e23dc13681cf14062ddc5c2837911324a0c9f18ac8839f073c61d8b7a913324147b18b5884db1c6c47b895727a657a210fc1110e7e0d8407c83890412550433b82f1051e1c6c2c08741117e223c2fa890907c60f6c02688990d8a1e0c29a8da11c3a325c86b8e1f048200840e68a0106f2370c0fb82c70fba1fcc796826d043e37643488279299d2266aa082090e7e0d84399889912af533c0e78ac491ef2cec0e78b36913312d4484934511230f8c966458187121994988873f07122fc4256c6650412550496589f287130e242c08a67022212b42c0838922ca00a43da8be911360d8c44c4581871212b42c089a916de525c0148b6b20de0a4c6aa426b84d641ba256c4ad071204448b2802922ca1c6c0a08741116e398445c88930f6a2fa45388972895b0e2438d8111095a00a43bc85810e8222e445b88931cc22dac5b98a7122f516061c488f6895b525c1c4cb130e360444256802912ae05041c482f30e82224445f43898e361d0445b8e611172224c45f8a9507121604a544a9596ee2e145388e5a92af12b410289570e360444af782f31a5a1c969578b08895b1c6c088873f0e8222e4441915b03d62a54088871b0e8222e4441915b03d603e44ab873f0e4a12b44f9c36112a912b638d8741117e1bec25692f68e4b1c6c3a088b91106456c0f58ef7078e224c42588b7255e177447f89f3164a1c948a9837909562c8455c90db27a6102c95b8b2c92af2c2c4ab8a690e362c4c08880f90e8222e44418ef7078e2b6c39f81410f06044445f802905e6224644893371639255e4ab949722c925ae2d2938292af04444b581110e7e255c54ad5ef14f30bcc330942e92af1cfc1b0895712d707ac38d874111722014490935513f9255eaf7895585e619da481c7df01fb1e6402240f9822203f43a388b901f2240a4a7c2551a5907d654b8a991aaa07d49d5425d8cca0972480ca9702822a549e7869d153923de39f81ed15b9215649085dd270a1ff60f583c711fd0b361668232895b1a44a5441f584ce0b84a5b40fda71603e408887411172212c07e8a7729b229e207ec0f90e7e04442a580fd00520d8470e86610cba57ba07ecb0d11e603e49c581110e8222dc3fe873f0a9603f442a95a1049e12b433585f5162a0c549c58741117e1e3c4478b1903ea50f468044ad8cca1d0445b8e611172224c58584ad162a479c17d814126de4c5c58e47fd8e7e152c1b0885511ee240446f84ad129d1fd614987f483eb177c49c8d310d22355458281d11a6a027c17287fd03e9253e2ef87249273177c34f93ea81f303e453949098412235e30793b10bca499207cc0f911ae4eb247ccb7f1345235e07c894f0e3204443a088bf111e1cfc58b8b15161a23cc075836111ae23d6af78b190412073a46bc73f0f02153442ad43d180d1f9669894871aa919de15682b31caa510a254d091214503e607c95d8866b1e04af740f9929e1cfc07c82f3066a082433282b304ba4dfa19ac73f066a0d8425481c50a9a35e447a92db287a0e0468e896301fa235a254c78101f10cd607c82f3051e253c38c81110e8222e4449873f062a0814a7f82671caa0acc78583350f0207142a684a9150219dc3bc87e48cef356c6b68d6718f20ae48959213043912a607c820505e61cfc3c0854d062a253ca7f8e55066a) (ReplayFast.packedGroup 6 0x224c1478363220a12c4006840b08aa537402f808905ea09d4156455f9126039491d830301c203443bc8b3f262e2cdc5cf8995003612f44424381878e1832118c23122ca08c41c08169013e1b6456b8231a662027c0b48381022208c429d877b0e3623bc3a1451d80ce497c25e83f7025a1e0c399859b248219bc911807f2a4220bcadb42318e360e04088874303a614740b4809f0abe074c04f81690a3a08c439f8a2d0e4919be033881902a6129ca6292c1040203e22afc23116761f94aa08b368a8314e480e451d870257ba1f6c5dd22221ff48ad412d897a436c52d812c870315043c0855f013e05a40e9871b022208c439f9553257e4aa42948741117222dc73092ad07da1de498483811dc612bc28e883b0cde570a1c0c9f9070225921f6c4bd0ef24c2433d8e630ae20fb42b4467b8d3a550437d455f8222027c0b481d326621c6c06f87810abe1d0c45c867b16be2d4c51e8b348cf7224c39f8a2d10a9157e92f881905ea34b40f5871b0e8622e444188051096224c8ad94fd13fa2cd433d8fa283a7027c0e986f701ba039438d81112bfa257c2af890114cd1b663bd853b0e36044483489cb0db21d0a0e9c09f03a61bdcaef93768def4cc40e9c1d302d21c6c04f81110e7e1bdcaa987430a761dec08888ef96322c7436cc8b71cc222fc3c7869327da24c436c46f796121bdc38d81111626528488846f7813e160606f84ad81ca4cc20e9c1d30b0257621c4c8510a5212b20e9c6f70b020e2404f88ef0a52577c0e948ef81ca23ba37bd3310b030e2404f80df144d0e2604f86f7071223fc2c0890191f21ed247fc09f01ba160656b8389813e1bdc47f80e50b021c6c0888741071222e247fc5812661236658f920d1641160638d81110e821bdc04f87250b011f8e17a94ab01111c9645c884b013e033c06d84d3078e421c95d46f7813e1c9446c86f72b5e299a37bc11101ba257c3f186f701ca57f246cc8d90e4a027c08888f50e360394aef95f691b30f9c392c11111b21c9233dd355099a454c0f584ab0dfa2d4c92f910f21b6166420582f5278e19ea392c71b16161c9458948d991b2027a47cc20d2a6d003677590650586003247bca090a3e282a46cc0df2661226603f952490cf1cfcaa941698ee205a444c88f7013e1c6c088874311720d6c1068ea925021ed41c4c35b07111e262598b0e82d30cd40b44389909608448e38ea9078e134c91d41699ca222643b8871b02221d0445c884b11ee05a43c494d92bf905a638d8899022239443a088b902d2027c47b884b07122d0c59780e101a24b541e3957a871322643b8871b0222027c47b8e510e8222e442594d911dd05a6088871b1ca21d0445c88f9161a1dc44a98b0d2bde1dc447c81111132027c38d8e5111b21d0445c884b071256f43a088c110fa22dc73088b910ce44449f883c7166648ec0b480e116621de459f8f5d0aee0e1c43d94c3090a440a47cc89911ef039404f48f5abbe2b0a477d5df247523663a188b912c64fc44b048998ee24cc2442c30f04f21fd69f383748f8f00641798aa713051dc604f81110b021c6c5fe87428c1b07ac0fa458181be2c2a256cacd134d0f9e06e809e87132c4c425955516150dfe25b90f924510df67ad8782813f2c5c53984ad07ce027c46c837f11be03ac495409f8712027c297852707ce1c6c0888b1106fa2b6c3bd90e507b6267458e8743117222dc4498e6106fe0dec4f88ab725d639743b8437d93460dfc4fb80eb06f90e2604f852f0a4e0f9c38d81110e8622e44418581071203ac3c48adb078e3bdc53343898e361d0c45c888311f20e2456d4581986603ac3f143e791e60f9c256c8db013d0f9e2c0809f0a4e0f9c256871b02221d0c45c88b711263984306877b1ebe2c3458e904725d64ddc3b8d3171629183619a8581813e14bc58844ad813e18341f3c8f3013e14bc39f83610e3604441f382092a8227cc3a188bf111e23d458a43e7866a2c421c6c54f0f1909b67518a4884d7428c10fc0e917f103e68ed929914c1027e04f80f9150507d66ed8d2c81f3027c0fa80f911dd07d6088809f043e07d4014820515022a14992869120de22fc133878f22d60ab210fc1f5013e16020fac09f01f24b6c4f040f9813e03e4088821f005209b41c681f50ef6221445c88b71096224c73083e7130e2a14540826b14d907d61c6821f04da00a404f81110ef6221445c889303e90f9e075893914ed0e363c0826d813e0e343b883e7013e087c01480f902221cfc102826d150a2a0438b906f095a099cadb4771813e0e3404f821f0b0300a4088825d05e61de44428901117112b653e8a7714fe526c53a43e781d6087a1c6c063183d087e04f821f05550e261e38ef7250d0aae4b389e0843f0a3c04f811113c2239c1558a850e8e22fc45b878f1cc2087c3e38693187642749a387710db1087e0888a850e8e230443e88bf0f1e22e4449884b051e29f41c48a7725aa34e48f884cd043e0f1c0f586fd11fe29d21c4c1110e8e230443e88bf0f1e22e44418a7d150a0a3c1bc821f14da29d448b8bb514fd0aae39f84ad14fe177439f885303d629e44f94293875a474210fd261091255a4a6d817f0dbe16f415e8f1483ab199498841cf9dba03c204fcb170556044438d82930e8222fc3c7888f043e00a40e7871b0f6a226c5f48363160a3554348809f03a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ca268c12b09a21ed418189ba8b7b0f24a3a8dfc89a304ac0e2874b0f6a0c0c0e38a8300fe16f454e8303038e3aa403f85bd05de07f426882d904c619a4485c00d16351d2e09587b506063aa40e381fd041a082c06c84ed0106021c72b8a850e963db486095e121da16bc39687828e97242c8d1874b0f05242e84085af0a6e1e0a268c4d111d71cac6f148858e1e411c26e423380fe08ca0f9c3a1038a51d4a6a88f282c3198c3c1412b838a576486782050e1e1c241818ac30df605847ff812b079a004c019888511d62ec40f948eba87a3c84ad4808508063a5c56e4885874207144428ab0879712841d0947529aa242c4868939122a0f2c71348859e4230bc2a384fd2326137c1d081c528ea257451c8d4902ce330a37dc20512aa19849dc4161abb2433c181870f060a13b453f82050e122b0c1d083070e1a07140b083f90236169c54a8bb11d2e1d4c88989290cee28dc44282411b021bec4754ac3918a3c2c477c0ab05650fe6ad483bb07f20ff45c84161abb2433c18383030e1e0c1407684ed14fe058410287830a6e1d3408d85a72002561447794c704c923be18282eb05e223bc1194abb8efa153a55cc72d2b512ac6a3a94d503e52a765d8892a953720e454cc3a128ea37da54bc07f1501270e65d8a7291ab0f5c46a48fb938623ea473ccbb11cd185e00b811b0a9a2ec430b4a7f802e29fa54ac3a11aea15345d89113146d2a2e041807d05f12a160ae90c49507464c7e18370946f169c4948e3291df574433188ef1ae525ee335897b200112c651b84b095030a1c42c4a7f8852514a53ec1891aa529e6493854914db169c536498188421a2a4a3c981128d29de0b9845494eb220c93c4a71a27615aa536ca3d1c35111e2238bc291ff295c47f4905a4be241481e4a5b812a2aea52bcc9b1afa048c6904a3794ae296c3288a371811296e5fa8c210ae6303a52bca570ca2300252bcbf5186928f652b8c3f185215cc6094419883210942174a0ba0461452504c5ef0e1650b4814854f1885242654c89091515260e89c84031306144a500c519026a143a4fbcf3b1d26145a4f9c03b20092786488891d138715d448949b39b3a37b46f580212b0126a62258c2f24cd10be21780170861269626d93a89347182c8f28986934317a45e1495f87ca257a4cbd1ad172126562f494de930f1c2c38285e5046a311cad44983810a3c824bdc2cd04c9258e250896292cf03ac1f24965995a3fa4658496392362e9c54d89531a4d25862508ea508e2115402e84a692bf57bc4abc4a11c71254e5eb8b8b09122eea49cc919121612244894931897213b2492c14114a120ee88b883a922f47dc1a1462f8c5e096a484c4891525241621280888a4735d47ca43c98a460f22480c5a711ff24a471048558b4e215247acdc3024e341230dd51d0f5e02346634617abde246a30ac6150c2e186c70646159b7a18546e4457f979e2e8c2bf8bae91e354cc94c8fea91df5744116904d1113109c04448858942086c90c4859aa7e1a1a42ac60d1c350b5e16b8286907720147d9953e900b40a434347fd9b22329c0918d2a8fcb00ec49d4771811a02546574725811e3c8a14ccd95196e0a646d846fb9bf2347c1928dc48def094470e46df802e004c07846318c62564a36cc3d9216919ee18194508cdf0c0439c91de8c4725ec1c189c28c1b2b545ce92971779148e91a85228bbf02540d845bd81da0132268c30311e24f0a258c4b109a1157e38683c48a5320e45d3897b17322eec48d8a9b034e4d3c8a8452397962f6228ec4810b5d13466028c3d0afe306a258c8591822306a0e5c31f0072072a1f3c4db238d0f368e3821102550f265e88bd4870319442ed8d7686ff421c6189186866b177c34e928309c2188a18bc4b706fe0ed42b74231a1d2264484441f59a5a56dc0e9c2cb2a4104b6a0b9241083e434204fc2f3045e198481b82b2801b29cc04f800d2bf20f9c04f800d24e9027e00681d3025a027caef95f483a70034096928c82d30554a15412d801a1c6c04f811102d22df43b880df1672074c06e8a130e860bf445c88bf1ece2014425878f025a0c5c5ab81eb095e4c2c0fa41d3801a074c3b8809f0a761dec5c0816916fa1c6c08882310e8622fc45b878f1cc255045ba923312624bfa118c00d013e037c59c8b2716da0f2c38d81110e8622e4441888909a1074e006811102d22df404f877101be2ce45b185290e361d0445c88bf0f1e04840b288c110fa074c59393510dfa08c45b684af16ae1cfc28e4231910642cc1c085fc83a71224ab494db24c21b7c2de82bd02fe3c920b4c781001a027c0b480df16721c6c088873f16c614a43a088b91106074c593955326a22db437e84af16ae497c40c82f51a5a07ac2fe41d38e36003439f8111013e037c59c8b630a524abcaa98b6c82d300345a48781001a1c6c04f811116c6148c3a080df2b8e2ce2006c00d02d21ed40e9809f11f208c20e9c00d02d21ed40b4800d14ce1c6c04f823102221d0c45c88832ac6456a0b4c3e70461003604f81d30462003407080d12af60f64a16400d866a57bc04f816903a608c406e871b02221d0c45c88b71cc2157c3bc88f50e361d0c45b8e611172039439f9111078e0f341e48a2d001a44142578c1711260c0c0708885220a034455a84af132a2422006c819097a4ddc441915b03d6) (ReplayFast.packedGroup 6 0x553c84988548b7b021c622455f897e4ae20e3c1611d5204ac18190cf00c63f4c0249219041a037407581c687832a0c1b8816f1762239a195cb3522a62d4a17dc30306e241d40b8816f0169071e2a78b4d12bd012609581611fa60c0c86780630bde3aa410581fd01ba03ac0e3877d05f60cac36688c500910cae74b8bc30a8d0bee0958161038e1df418190cf00c6198c366832b06e241d417d817108ea45d2195cfd505ba311217dc12b02c203ac0e3877d1d5208341f286630d9a08ec7e98303219e018c2f780dd15060dbc83a91b508fe1b1c9528694838f05840958303219e018c07580dd1506153c5a687830d66071c34782fb070e41ac88f88c51762246c432891c85f7058475481fd06060b6409580dd01d62d342a78a83138505860958fd302560cac0b0429796022c1a0b0c2fb0782486409580190832058414b83a1085e37f214bc12b05f60f0490c800d170e438400c841902c20a5a20cc2051a0d0a5e3a8947729ee525414b89ac82c30bec0b093fd07823bcc0958add0bd6242431783b312c211321e0c3c1083225521e0c3c1077e0ecc20c94090256203456e441982560f0417d862f078610642de442f935e26b434889aa88330efc34243c38cc61b2a1e0c3a1025623a400682fb07820ee4217841901d6438406e8b8718920f0a20cc419025510be48487828833259c1e0c3c10796433ca8c43cb8e1e157a1e1c54f169a38da1e0c2fb07862344484812b00320f04a8c820501ba2b0c16643c185f60f0c468890921c204ac07588e907425464867820501ba1c2456183c11072151ca3a83c91c6d0f061e083b5085e106492f8f211466096c5228173079523461da83c311d20bec0068b87074212844688c4912a638c2474c2fb0bde1a1448682fb0bde23a4484895582562554a8c820501ba2b0a4aac019138e0b32486c2fb0bde23a448483b508520f041d58019025624344aa825101ba23145618a9692ab128409580eb074251d44e08954938f0814a8c49c181ba2ae441c49559c5a327c7158e290046474426f85a70c1a38ca486c74d11d1242633192f891d30ed44288adc91a31b2c37cd40915b91b2e32e8adc85f704ac7e9812b05f60cae3be86f885f70bec095847f0656234436286cb0c5a0b4406e93a491a30efc317847f1722203607583fd1d2e03742a3432b82560bec07583bd0c5e0e84406800d0d8a2e1c1fe832b12a9203617d83b3101a21461069532901b04ac06e880d02560bec075801921f60ef4009854f169a40047ca831b204d203617d862d0cd518be1dd8fd285f704ac17d862f0efa1b847e982f715b918be31782fb02561e0c870880d0d8a198c39580eb10a200ec1f5812b05f618bc3c1880d0d8a198c39588511d2e03ac00b83b707724e8c04380dd149a151a428c6c5089a3f4c23a85eb27452036870880d007603ac1f582d78032005c1dc82d7040a03e410d8d2c901b4eec3adcfd30bde55bc4c0462f85f618bc3be812b05f618bc37ccf5b15b918be0958fd30842107c36287830cc61cac486432b8ad215bc2408f0e85f70cac87082fb0256546486789670c5d1b3603f80810d991b1e07585470c5e0c7c10580d50d8e29fc7e946c7a0521b12317c70f0e1a18ba195c12b01ba0caa317c3c51fa50cae095832b01d62d3454c432b9fa204aa024cc530d9a012436342fb8256037409580eb0c5e433c384832b24b220e417d432b8a360bee317812b1fa60064a9694ff040a11ec17d8e870ced0bee317812b1fa60064a9694ff219e1c241028ac310a20bec1da91c701d611ec8c8840b0d1e198c9d1924b056210a410c8173079603ec1958b1d0df21c84549890914962a42195d47506561d6c58e432b91a22704406832b11d1270646788d1109620341958a93151a455454848518c5e04ac7e983b5238e2b72317c12b01d611ec1d0862f063e08344e0943d0a8e2b743be8e970d9a0b6c34ac83913851956ad78851135a1a5432a49c1a32204ac7e9862f063e083456e83b514fd18be09587090c5e49640758a9a8c5f04ac7e980eb23222704317847b0a9216bc2d3877d08524de2317c70902563f4c07583c1002e11ec1c68abb0c5e1b34362808308523d52317c7091fa611ec33193a308523d548ac831b1516231431749c1825603ac2a3870902563f4c1e08013002e14648c98f3b022e01f44e34759979e2f6c3298bc68d7327043ac41c78d5e1ae40e34a7f8e5a3b9a51cc429078904ae0958eff26ed18be3178264946f330c6478d9f1be637d40129054937719ac5df8c490d8a38fa4bdd4b9055925562a292f30b4e28f4719490d8bd63afc9ee42cd84ca0b3413042d78d160b5c3424885ab0e37da3a5ce1d0962386a37dc3870cd3299c4b9889b1e8a2fa230bc1a716cd0f362fc8ed8825704ac3bf812b0f020f34754820d07cf156c58d43cd87ce1ed4095877f079a2b722abcb87189237f21f3c12b0f6a433c1f388850a7f1dfc56e44d1a0b251547ab82b287cf1ed4095853f07ce2b720f9d04720f904ae268820503e63ffc01990cf06062b0c37d812b0aae1b142dec3a10b79155e8678303060a0814af5861683e7134486782050e1e0c0c56186fb060a04ac0e280ed09da07cc4428f6d0aae3a5c33b82eb26b2185e14682b08aaf0c144bd86170e12155a0f9c4d1219e08141818ac30df60c1c3c185370236)) (q (ReplayFast.packedGroup 6 0xf36024835d2bb20ea43c0806f11a20d6c2a7812b074e2acc3a288b91096226c58589cf1e050e9e18183a90d6a3494340804906ba0d6c3c0854f00de1be4373844d08a6562c7e6805d0e7a3fdc6cd8516825757641d4878111a201bc024835b06061be41ae80e701aa239c814868502561cf48d14385a432239a144c35d0c450a0e3fa81e703df1e541169578828f241c30b89708257375485f851680df01241ad83030df20d8c1d4835d062a04ac006806f02ca07bc147820505e653cc3c084cf15ee03ac159958d02e22f0c2a489270b4e28f46948d57028e1f2c1c241ef80de0ea40958ee480df0ea4330830300920d6c03781ef040a0bcc1598f0b0066097c31e93130c6e565449d41ef825601241ae800d0c4501be095800d07521984024835b06061be41ae81ef040a0bcca7f9541099e0acc37a82750f023c2c019905900de45e412f84991b3653bc2238d750a9a28f47258dab1c7617e45b841ef87521e040f7422d81060a24a7241ef860604ac1168049074e07bc18e804906b60d742a6828307521984323812b001a0c0c06c80ed079a42048608d9b08fa3e6c4e243cd8a9a35d40e286f9150a169c51e807d1b9e391c7268d8f1b5634a402682c708ce22cc65241ef87521984181812b045a46dc3e481ee874f01241ad835d07521984181812b045a191c37c854f074e0c0cac886df0b7a10021d3c66106061cdc35b91b703de4b5c38585ed1b3628947cd85ad02b2103c00d802d04bd0a0e1d486610c8e04ac024835b06061be41ae923707763a943c085ed2aa213b474d412b87ce01241ae835b0752198435794790bd248dc11e87811ba60a1411b83a70a9e2d34ab286f521761214121853f06061b44095828311a2039c47389a12346215c1e64283838a18bc5b48d5b1b2635b46588c791b0e0a7c973412b80920d741ad83a90cc21abca3c85e9246e08f43c08dd3050a08dc1d38b4d0dea121412182832aca14fc18187150256234407388e71342468c1e6c5590c1a21ea095c54f169a1bd485d86d10c5e04ac4328cdb1c7a36bc6f88ca905760a7c7bc412b8e2a153c5a686f52176121437c812b070e1d5c1b8887b017e49ec6f789a6874f0c0c4ca80d901da24c42a6929909b904ae0e286f50c5e2d342a7886b0cf226241d383cd025519e623691dd093223ec0bb8c5f23962b3c4b244cf84f223a21d4c3a9001a0f9e33c804883d3178c0f488f087532c64024835d16362c7402483e70a7e2acc10690790c9e1d0c45b8e611172212c1d4825510a20f1c1ad803b101a03ac06a88db12124f6c696890d13564b144ed9153099e12ac854837b157d2436a7b8db692134a6484d868f28ea0e8a406d475258a52944b743a9963201241ae835b07ce14fc428820d20f2193c44585e30606203458d8b1d15661d0c45c884b00760c0c1e3890907460e1c1b880bf00360f6c46d83a8921300ec347869721364a6406a8be891d308141818d2505d60ab2473c30300920c7407380d51cce40a440648d18606055460190929137248c195488b8606081413e921505d63492406d5a7050a08946924751859a1cf23a5c8b91136299c53a8be88df3464c862819b06e11b662f6949c845b08b47698d248453399c2f48228879b07147148d83079a3692365c4db0c5d1b1e85f8fcd0d0909fe13f8bc48d230d7448545bd810e16f49b142298452569a33cc35d16350f9e024835d07cd197e6408cb5004231620e3c1c7136118be36f95e68ab7146c80e8d748aaf468c00d411da3260474914453f841a50721fcd25128250f0e33c84548257153c5a68e34809301243c0812a85b747fc2b541619c3a35f40928d20825704ac7548049041a1dfc1f3412b80921dfc0b0812b0d8a00341d08556825701243bf812b0a7d0b362c5941a825704ac06e80490efe04ac07582cd0a42152c54c42cd82560c6c06e812b00921c3c384862f0efe05843868fd300260c1c18282330cd654cc36c83b3132e0fe42e2888a84670b34800823311890586024877f16360584181907d00921dfc2ad41c786f62b2a0b0c1c720fa05820e3c12b01ba04ac7e983c30e1a01243bf81c707661be20e3c3c329ae492c16d865f262a04ac024877f270e0c6c18381c7023623140068b870742184c48394d502e628da32fc3c3063601243bf907915b9071e09581c706063aa47e9820b01aa2e7a0e3c0490efe071c29fd07d15b9071e09580dd02563f4c02487370e1e071c18393fd07fa46dc16d8a4d29da14fa317d0330b163f4c1dd9329297d071e32e81618a7e01260958161060603ac7548fd3219e03740318a830bde012490c81c70d0a109c8d1862f0cbe1df439e465f82c20c0c09580eb1fa6037454190cf00c617bc02481c70d0a1a546ea83bb1576145a317c3bb0cc24ff432f92d30c8e152472c823907832ec447941c7825605847e98303219e018c754820d01ba03ac0e383c10c5e1a4434a85a710721d2a34ac155098610a42b74691878204ac0b0830301ba03ac3178e97124e433c0318fd300924864754820d12bd18be1e0812b01ba03ac2a343c187820584181812b1fa6433c03185ef0abe03ac754820d0092071c06e8b4d27fa3e521e0c161060604ac7e990cf00c617bc075855f01ba153a0e3c16102560c0c86780631fa617bc06e8ea901d6094411d81c70abe151c41c83c10b7a) (q (ReplayFast.packedGroup 6 0x4ea480f92990ef6426c25086c104971dbc17d41f187b613b2038c069041a0034428806f0f6a03ac9ed8ecb01ce01c20f6cf7f240d01c64789299050e1b0c84d406987ce07b4034866100521de40248739045e3cda034c24b03e21cec1f380691d520c040388ec7017e082c0fe801b234a07b477281ef2066298c1c390ed0ef200ac39f82a901ca42042ad85fa855301c40f8806907ce092c39d8a63070e3aa41808ec7017e082c0fe801b20462ad40f68779005625e4a448a010a3617ea125c07103e20c0403483e71d5207f41168ec7017e082c00d81ed0ef2092c3c08ee503de107c8ff829d87f215a2125c3e703e207b403487790e4601c475481fd041607ac015829d01d6039472b82a90a36092c26e83c70c010aa653387411172220c49090d517910a76038806903da3b941f381f103da01a43bc80711d5207ac01587810e461cfc979834114cd01a603881f103da0f9c14e832b07260394075873b060203b406c806924fa551415483d7234a1152154c01b081e089c1c48cb280d30364076877901d61cec18084cd07ae115ca3d8069055208ec7948344899b0c04774439383da1e040f8832b0e7607b414e830107ce1ed406e80d5063e039c77481fd156a2aec50583930dda045493e892f09310e4e8d284e886574f640f6873f23d607b43c0807103e20f9c1958301063e07ac015917b0e461d0445c884b1106456c55e43898de2096a14ed3d905390d063a088b91096220c49090d518162f7c92e8bf2853b0a740f5807103da1ed43c083890ca901c614e81fd00e2133407581d480e324dc14e820b03fa0cac0f681f100560c0419083e70e7e0d0432684cd01d6395c038867109da1e0406c81c50cf23e642a686a307261bdc31746a3922e0dc2317d3532af218ba338d3d9099b0f9c0f8829d0682193449b802b0e7e14842a58e1d099a0f9c0f8829d0682193449b81ed04a219c2266c73f07ce07c4195829d0682193449b85212a321c8c0f581ed00561e042ac87411172220c42584cd113519c639f854b0602072c3c081c51539193610581fd06021cec40a83490bde044c2074341926e0a7410581fd065607b40f8802b06020f9c11d82390c9a03ac72b86710f0213b406c81c50bde461c388834114ae240433cc351283610a4a6e86b30b5d19c69ec864d853a08ec0f88937041607f40f6802b06020f9c39f95cf102a1e0450446438cae0dc231ed1ff147118de1c994228c5f169c4da46198456133a2edd0291029133e61593050ad50d4681488e300350cae3bc81ec853b51ec0f8c3a703db29a40f683a906020f9c0f88739045e00a42f48f59053a33bc3518ee8853b00a411787390bd23d641808345070e4d7c0cd851b00561cfc06e80e114ca0a74195840f2926408c9798ba9099e193438a868f0d7a5744a959427184e2292195c301068a3aa47b48350853b1dec97941f183da0ea4015830107ce1cfc19581f10d8a24dc14e873b0bb63aa453194ad1dd23b148d2866b0ce223822edc3a907ce07b40f88937053a1cec1958301063e07ac0fe85db0c5e251c4d78619135518be4a18715175a24547b18b928c333d14a0f88768bb7461497690330711147e8119488899f2e5c28f8ba483e30cac1d483e703e20ea418083e720c6133c0f687b5053a0ea40f6830107ce0c7c0fe87350a363f4c40a90232646164c1c444cf87520f9c06e80e101a2133ca1c432b83da146c1d4830107ce0cac75481fd041624dc14e8815156a17bc62190288ab31a547e9432b83da0ea418083e728720a7419581fd041620542f78fd30f690d461a4922d04b507b61d4830107ce07b41a88739045e00a42f480e5293d0d461f3835103da3aa40f583a901d600ac2ac4351a7b207b2195d47b075107b61d4830107ce0d4406e831f03da1ce4117935f068a066ca40935283db0ea418083e706a20c7c0fe81eb01ce035406e85db1cce1894015862f03da569430c88b910960caa317c02b20521a5440a87230e8222e4425832b110613362fe90d50dfa212c2668b368c4b1cd40f88f3f072a278c66b4619a2fa462462045db87520c041f3831f03d600ac9878883135e45ec93c89aa86a30ea418083e706a2176c11781cb26bd176e1d4802b07ce1ed475481eb0ab3156438b8be88b7b176c3124351875200ac18083e701c21ed476b80d1099e0d4439c822f214e264481183870c9a1a3c784897286a30f9c1d480e10f6a03442678ea903fa07ac76b802b06020d440f785ef102a16f230bc48117210d461d480e10f6a0f9c75481fd23fe034426781eb1dae00ac18085bd0e760d440879023070e42bc2fdc571119625ca2dec7230ab31d2c3a044cf9d520c0486c44478e6620221f3c34f00de1de41a795ee879b039c06a9029063a0c0c39886bb0452408c99d82450c850ea603787792bdd0e9e3bc806e870b17bc39886bb20464cec11d864284bb41b40aa89d70e21075607688d509d904ae1278237242d01be024835d075201bc095820d28de00340e3812b0752463c12e412b809201bc1ae8adc80df01bc024835d1116242a037c3a92bb207541d495d91dca576407583a90f0201241ad835d169a0f34024835d2bb20e1446883a90f0201bc1ad83030a9e0f94095868f0d6a2cf46928e5516e23a246e584d316f2213c42485db110e39842fd87590c321ae21c2c3a70709) (ReplayFast.packedGroup 6 0x34403481cb01aa3aa410581fd060603748678fd313ba189408b83070e662ad44f1902300c6164c28c430781a2072c18180dd00d2433c7e98ea90c4a00a410680eb074e092a0e5c06903960124182d11b2a310b16397877f165245a2144cc2b12fa05d2119c2dd099d072e3bb80d100d20a2407390cf060e0c14384870f040a03ac3bc80dd2236072c0148ac30466471c4f992990ef6318c1c6854f220e05c4a1e8bb10ade0b120e5c0d100d2072c1a08049060251ec07380d503fa176a1a0c77903961ccc06880690512446c10290cf01ba039c3bb80d100d203ac1a081cb04660c1c387885113e60e32144c7770551071e88d81c683970344034802903960d041d4804922360c0462a80dd28f60354144877d038d0a261f288390a8e255c397828927f10ea63bc81410682072c068802921c2315406e89270a9a50f44b1434180d200a43bd804922361dfc0e34289847645a20e5c0eb01a301a4014828906063aa486781fd041a082c0e591ff07ce0124068873b102a0d0476385f320460ea44bc94890a7a188a1d4c28900d20f9c02480d10e760c0c75481fd041a0d0486794ad21da00a492d862286830a24181806907ce0124754820b03fa034440a873b0396524c0ac83750d063eb2068c06905120c0c867802906820a240348ea90606433c06883e7009208340f580290c461cbc37d8a6287270f94a8d89ba86831df431140d1875201a41f3804905123aa410581cb06060e4c397949301a20d021d4c06905123aa410581fd060600a486783a90c45072e03482890606433c754820b041a07f40f581ef03960f9c02488152052044c856838707261df433441cb851201a47548303219e08340f5839307ce01243be872f03960434abc86fb06e1072e1f3806905123aa41c981fd04160c0c86781ef075201243bf85a70e5e1df410681cb0702071411c823b11fe12c4722892a87cf1ddc1c943a98606036472b90290e224dcc394806e87270a240348303219e0bea144c069051201241c4d11b0f690e06024830103960d221a0c72f0602072c1a4823b2abe4fe2195ca81010e265a18ec63d00350c6661683b51fd50a263bb825884670c04182866b04650a0e141939b2b2207ba034c31d051201a4965834f05af05040374289869e0d6c03780690512050479793a91d050b164a5891f128a24b4499893d129212cc2b9840c84970b5c5c1407196e219445bc406980d20d3c348406984aa093c1a7806f06ba092ca5b82b304f609dc162805b00c20c64883817101d6035473387792052278ca1f807100d219aa162c24f0496095490a835d04b300a44cc424b848a093c1a7806f058a0c0c14480e701d6035481495a71cce092c03491a304b21ac4342425986ba19aa125c34f00de1de41ae824f058a0c0c144834f00de095412c824501ce035481495a71cce19ac07380d520522144a3783b50ef606dc84d84a104950bee0148622851300a414442d796e214845bc8b2b07022cf2162c35d055300a40e342818026004436186c1050e10ac3454069a03e2142014c029040a446c0349071075101a6034802922360e9a0f9c27b01ce399c90c842105ae4eea0f8c01b156a02f428940698052446c03495ee83d3168486641b7884e1b0434241a1a97600ccab540718ec21d8c3b2868503422222034c02922360034037820510a241e42f1807109520f641f0942d1cba433c12a8eef1a5a1124034893a80e300a4102911b001a41e432785e310a21b1ca37806f007601c418f81f30e1e1c24182830712b64a6484d868f0d8207c406e84d105020b8451981b70b4a28020dbc73f0e3207a428d92f30b2e06da140c20513de3bba0f8c029223600340378851040a01c418f830500760c1c94c909b0d1e1c2438781f320f2193c2f186c728de1cfc33b82e10ef62d341c6871903d31d0445f878f0db62c62038c029223600342f1820520f22144037825506323bbca5b93a104f607c485c80698ec2426a014c06900e214fc014407180d23154034820d00de003442890790bc601c41ec83e11cba07a475482452b4e006c05f899303f31d941b841e980d20034428807107b20f8472e820d095241e432785e30d8e0f1ca37806f0bea1cfc18a87b512d203743bd8255048a09645a6854f1cce03540f481cd05020bec26f959d0dfe12ac3c882a900ba38bc0b98171227e426c36087690ece02240bb82c503f236a46d58d3b0aaa2e3a162cd6d191a02544d941f998ee07e46438ca318d6329464f8ca118f20b142dc846483f3008448181f88553567436382a920a61d9c22989f713510bee034800d10a201c41ec820d07c2397473380d520f225a412281e905020374037943d05f601740b98171227e426c36095d285f701a410680dd001a214403883d907c23974a1e8e67039a035483c8969048a07a4327806f0e7e12a43bd8b4d28de1d1c2a7825904aa10d42f186c7078e17d4154868f0d82414c3b487670ec2114cab884851f6212ac3c882fb0656365c6d58d011906369c8e58106865722fc3c787e10dba2cea17dccb11982316465c8cad23fa3342154c4350d0a111415482fb0fc236bc6cb8c830f0a369a17dcdf1191a37ac6da8cbf2a010aa666d8cc118b233546699503197101c6034820d001a51bc2f1907910a201bc03883031d5223e412a824504b200ecad381f11d96)))) (q (q (ReplayFast.packedGroup 6 0x7bc38d87411172212c014927085f70334a998029034a055434a877b00764e7c4eb858f1da10b7643380cc85af22e442582d7045a2b949068ae285af2bd49068ae6858b2be49068ae885532904514422d917e1e3c45c883704590a0650d920d143908962f18e5512b6089442c41fd8bc6265c042811703fa145c240909a819b0034838946f050257642f182a9058a108c8ee954d1722120404280cc858b00342f19533058a5762154c00d0bc654cc14083d92bb24b2415482c5a6ee09f45a242a988464774aa4827b003647fc2b790990196549a14ec2bb10010a0e040806a85030034a9995d926ee52ec01b956a839f54cc2f193db1d96073c3618281050e23c2116c43f2ad2102c116427fa97a265a12cc5d7090641fa125c27b0b1908b6347909a845325ec93b807f0519082e56f8370840b24642968b9683fb265ca2e808516b507b639e81ec83f32e6c296891c83df193c83c8110839f4fec84d8287010e46b20e3c27b168904ae7bf80d481db01c415680a50561039e03e8d8481c342fc8d9868881bb397c98e851281ab3a9c81240718d861b04044406fa8361d9c1a840698942384a02ec71b05fe1e4a024c423288215b4385876723b900a6014804900d20c0c02e911b069e1ce4117935f28f602f4a40916901ba04d474b862280bb01bc3bb806f00d20c0c02480712822035402e80e1040a1b6473340e1809201a4181806f00e2504406a805d01c208a43a440e180d23f4c1818049081e04ac9d740d580de01c4920806f01aa01c40348303097a1bfc2cd8049232605643bd80ed1d350176024806f00e201740348303009203540e7828281ab0124398806906060d6caef8ed701ba038475480190bd60e1433d81ee80e30124037873100d20c0c038958d01ce035412e945103fa1b643a440d580d201240378731060601c4ac6871101aa03ac263805d038e1d2403441c780d20c0c02483cd070a3aa2038c06f0092017417d4069809201c4034877700de52041a94069860a01a2076c0ed2ba901a6034806e80e30124038835d0e563a5c3bb806f060208bc9af80bd026a45a2038c04900e201a403783010e7208bc9af834503360e9404382dd038e2bcc4a041c786024d7c39c81c680d301a402441c7838e0d120e7c53f0281071e0cd866e80e301241a7806f00d30aa402ed5410281012602e835d00d21dfc0248fd300e20c0c2af957d068101c6182807080930174034872d06ba07e41818ea903fa082c55a807100923b5c29e851e809301740fc877700d21cb4181835d1d5207f41058ab50e22071cabe90e100920e040e7897904760dd43a986830d96551a0e3c05d06ba01a40248537096a03647b68ee880d301741ae81c706063aa4038806901d6037406a82c4838f01741ae90e1009201a4038911b06021df439780dd06a6039c06a81fd0efe45a43ad823b1fa61ddc362838d085e169c71284b11c4501a60388069038e017439780e10602446c1ae90e10092406c0fe95b92b16468caa341c780e201a4116824b038e0172034c05d0e5e0c0488d835d0092036407680e522d2089c1a9823b0ea6136c034424b8efe0172116c77700b907e61c48070838f1cbc1ae854707024fe411d947a80e301743bb806e80bb012401480710606071c88d8c5528f607f4105805d102a07e4286902904fd083624c86f483ab1274229405d80e2071c1a7911b06060124106878103aa3f4c031921908421acc373845302e2017432141d5838e0d3c038911b041a1de4024878128f6082c0fe830303aa07bc763822d23fe02fc774841f053907560e38071041a1de4024878128f6082c0fe824b1dae486435981d50c6e47fc2d7909883ab083402481c728f60d3c3c0911b03fa075497987790052169c51e85451c35092e0e3834f041a01243c0911b28f607f40ea92f300521de410580f10a9225e4061944114d9083603881c728f6082c1a78c5522360c0c024802903f20374075850d1fa6189413f9029243210843c18b91090211d42a5917502e6175a0fcc029038e446c31141f584fa1fd20f9c4bd0dfd071e16b806f00e20c0c024820d11f2092c3bd8ea90a9e071c39989a3130e0954122860f0dfe0f843f28ab51a5a569c3a441c780e20834754804900de1dec0e381f32596253c03141f380e223e4024806f0ef6092c0148528838f01c41068ea90092092c47c806f0606214483c85e307b20f8412295a71cce25e40fc893a80e300a40e38071060e012412c873303e60aa4102841901ba34b40fa80110032345412a84bd1cea579c5fd4071805201c40e3c1c700dd0e368ff841f0ade15a44e4817124a2114a038c30704b2012421a8029062a1de40f982a9051e081420c80dd00ce34b40088d150ef6094c12a823d0a922e0c4938e7500e237446d68ca719b244ac012808d0f5601520f9c25900921dec154820503e656da183c0eb04b1092e10684a8839707b430740d1811225ac1ce918280d3155caa3404980d203440e583031d5203ac7e990cf01ba07f410580d504960c1c02482c50efe4f821a0c5ef00c50c1e3bb824b81a201a40e58ea9041608340fe8303219e3f4c0758029060e012412588150bde3b941c9424b80d200a40e58303219e3aa410680d101ba03ac1a080630f02092a1a0c069060e03440e580eb1d52083401480dd0ab2092c3c08a78860f) (ReplayFast.packedGroup 6 0x17bc4c0428589723db213fcc4d1c2d096606b8bc0849700a47e7422d85922a8a04ec09d1d15016602c951f28bd08960bc90f6840b279c46141ed896a1c020e7d54d19f610aa0e5c27d20f65394ae88858826751cc1f840db896e43047788a1480bb41c402e406fa5322faa02ec05d060a07b403788d707c60f6c618873521ae179c9d0406f860a01bc0f6805d0052036c50f860f0bca4ec43088395254e018415482b281b707b402e8029143e1cd41ae406f80de036c0148ad680df01740f687352a66178c0e7806f07c60f6c61887110682395a037c1ed2a66017439a89df2a663b2c9ed81cf0e7e017418281ed0ef2178c36380db06aa01bc099851b040a4bca099d53303961de41e3802903de1d1c09983791172212c1164205821e522428b82fb2aad01be1aa8121051e54cc0b282ff00de151497980610062291a0e7c30501b607b4a9985e30d8e54640e5c05d2a661cfc1e385e30e6a00a40f783090882279c1ca832b0e223b2c25581cb09960d540e741ed81b607b418240db8ef6017418282250496036c014820504b2235c13f8285160607bc01487230e8622fc44788b71cc2533c19a81ef0e461d0c45b8e610052234c9a38c3b05c20ab4133906f0afd0a1602e822501b60c1406f820504b2235c1f183db18622f9425b858f050a421c00d8227271e09cc84682f9240205c4159427f87b60f8c25a853518860b1212cc30911ae0f8c1ed90d70bce09e49934205aa320174112825903de00a4102425980ba0c1406d8adb21ca035c16242058e461d0c184827f20d107f6049886c81db00a450f40db8052287c06d928101da0894182805d061207f48c080db04961b1439f82050a960a74307957505be06d40de85d50b9a120c12c42df81da0e0414ec029040a0d4a12cc2590cae28cc11582de840b0c14112824b01b61c8c0f787431172212c076805d061207f40dd8b1906aa048414785b30d8a0f246bf82051736454c5d942058746121c96f818b053907f60aa942b06ea183c13c8285007647fa076c029034a07bc11280db25020174014830906b5036e06d805d0e7608941828029034a07f430786110e161c342f385e518c6018400d8113188617149728403010e021407683a5055a09041a641fda7b63b2c95581bb021e14eca5e85ab18c6018432540db80ba1cec1258225060a07bc18480db06fa146c1e492e90c1e1c2c2f281fd188608140fc908700c24b0c96f437d860a39ac11280db2302017439d837d070a0e061c08b1c870b183c2f2870b0c2217d42e98c43210e0184159825504ae325c6648e0f23a637fa1c0c60f0bca179c12581ef060a01741128381254e0e1c1e483a287031844030958305620acc1b582a984aa0aa21bec05d06bb0c2497440db860a0174184873b044a00a40f7835b11b607f4388875f044e036c55a435ba0d21d1c13fc8b71cc222e44499275262e25fa125c867060908963bd95330bc60c1413f835b049608921adc05d060a09fca8c832baa660f6c1f18c310bc60cac448427f805254cc13f83539d964aaa13fc77b0e7e0c142f18f5b00ba54cc0dd827f06a6037c9404353860a54cc39f85e31eb601740dd827f01be00a40f783c7143e1d1c45c884b088241a499e89cb12fe4834766932123da2d0213fc73b021e14ec56c827e866b2c745868b17066a2c521a8ca350e2108a60198228869f056418b42ab8a720aaa1a0c22715f50cae11395a686530e54a60931e860f0264798430580524cc217fc5e30b3612f4363917685f73f8c2b08684839f296485083090c7e166c0e742f985a61c9c146801518310b7625a83db18860b5e1f182c587b60dfa155c4b5212a46e489c83db09b9071e25b81c68553183c30882412a850a162b794450ad50a0625a948315fe310c077425d9316543c1a141fd821e14ec11a41c797fe29c2066c19d245101760068029143e0174066802908820aaa02ec05d001903b614693db276101760fe80cd2a66178c12e805d038e089202ec1fd019a097439f805d096e54ccaa9878303d20a0407693fa8503178c13d822484bb54cc1e380cd03fa110402e871b005207bc39f82812aa61d0c45c884b05520de48c6822d85ae0b120fec00d019a00a4a9981fd04ba0c6411683e307b6069414290d6845b54cc12e81ef0e361cfc02e946f0e8622e442583c7005230cc4e58a2d045a2362154d285026509760fe95330bc60334014828101d20f6c0d2939104b90a060fe953327b63b2c01d806e83fb017406681ed8e7e0df2099c8b91096288c140822d055101760068133019a1dec17f851b05ba1c6c01481ef0e7e54cc2f1844104961d0c45b880b03fa41c44cb86c7044a3b2ca3a805d062607b417e85910651089694a92cc80bb146ca3a89ed11ee01742c8931883fb04cc066877b049611042f1953305fe00a439f907111223b2c46d831301b61d449d04133801a1dec06685e32a660bec16e80290e7e04cc8388225132e0cac043808127b60be406f83612bb904ce06682dd0bc654cc17d82ff0a360c148388ecb132e021c04082f9250254cc2f190710d8e265c112859103fa145c098813304b50bee17d800c85ff003417f80cd0ef60b7422089e50052280c83889eb140e45744ff42ff801a1dec06682dd00520bfc0d28305aa660f8c1ed939121ae178cad3907104490bfe17d9533078e)) (q (ReplayFast.packedGroup 6 0x8ac113823f02ca0a3402287990f3e1e944018fab2a0e33246ec8b8d1ce6030c1028854851b325c04b80e901ae13a472b94212242383c42a8ba10a3a0a1c70f8f471bb108fe39f854d1f3200ac70e823b1b4209046f28247192e086e19081c52ae635e4ada80f310aa0334354851f1a3a02dc78e419983321de40cc823f05e6086c3be854d1aea0bcc6f2828f14da1b441158227192e025c0fa94f323fe08142678df705760b9c3ff879b051a565c6ff802300890a3611391ff040a430406b91210ada14745f3947e847f4d6c0cc41f59aea15340e281471af10666117852307521ddc11f822f0a4607d49fc85470e5e0664250828f0456089c99881652b62135c07480d7062e03341de8335040a1b1414683c9099e32746ee8e0d1a4638646fe8e0500460264160845d030e1eba18bc4a10b4e17ec2cf860d2a2632647008e150676008c04c80451c8a1e6488387a500a2332a0fac1990942091c120823b266207d42a388391c2624e41598b8d02e602f45d841f5845608bc0cc8247048208ec9988165044e03a406b8e57003607d406682050ada133c159839302e605c43628317079232746fe8d7f0dd63814011903483eb089c11785230332091c120823b2662035c074801b0bf607d41a3874d28410d1e39795b11efe0cec5d841f5a20e0aca0ccc22f0a46089c1fc93f903ea066411fc23f043708e4a6341f58a8e148c39780e901ae56c400d80f9185e3d2c1c64199845e148c1fc93f90a8e1cbc1158aff0d96135c0cc8c2f24a24d4c10d8aa71d82176c1a383a5112e07d210dcc2f045e08ac132929304363ce41e18033054a03bc34485da83332bfc0e285230e5e0c8422b803301de28ac61880b7017a264c2ed909f266606641d29305096218340bb8c991c02347c722914087f308bc291872f0456089c120823b1a5a03cc57f83f9185e4d4c15980331cae03bc61885db1ad20d1a1fcc227045e091c120823b1a5a0fe457f840501e60714291872f0456113422b80331cae03bc61880bd1326176c1a3867d242a06641d293050c1a05dc64c8de71b4639147048e230042413a1fcc0f3038a148c39783df032e03bc2ed819907f112c66be84b11af5148e2a685228bf7169c2508939125238521fcc5a706421b2c1ef83f9016e02f405f8bb1070a24a464c8de71b463c7468f45db861a3b7a2ebc3dd0c2117165a8821c89531c1c25445a59b7a11a46e245a182f605e468e91f71aa1167e2d386c5079218347114519a11a3da415744bf897e4a9428c84790b5910fe21f87828a3b01bc4e4851c836f45cc0db908c871b019c9dd838d02ea2e248d1443f887e15122cbd53318c5164e95a801b0426042a207c5e70402183a0fdc1fb041255042078c6300ca421c9e8801a83f707ec2f18ce925923c6a29fc73b0a7d10fe39a8603087d155e1448556877b437c2048405077a15a206dd0c101b60b721a8c4b72182520c1ed8c3106a1164612083e6881f003c00b81130982103ca7a458f8e5e196c8fc91e50bc208bc8e28f59076607fa2bfc6090c1600f440a456d8e160334999861927ad0f861ec83e1186110fe1f184d507b6419a214d20b10750e7639c843e872710a41ce83928abf476c53083c708164a42259ce652ab219d21e1c3c309410bc62798fec83970c2483b84b3213e0e442a481cb05e2522a2acc6511152448a2abc72f045e3a5c33183431372550c324864509fa4de408c45498bde05448148aa700c255aa2a1c22f0052119487e944704c114fe186936c8863468c21841fb861607ea296c9b9276514a68fb856a8a3f12dc066854d2b66520c7b5955b009a2ec2289c72f09531c2c3878cee819b47dc06684a888ff4d849af8343249208cc6b9433581d2035c814831c833312dc0cc909928821c347b591f71d220d1c19a8ef485131cbc3be8663045e17a432286bf19de0c2438792cf08fe00a49a58ea500262bfc4e88ffd20020a8c1538fc7051201f49c9450d9e52405492484ce884310849dd44e9850a4992232c30d017a1192268c00f29061c3c8b444cd861241da213c739045e109a265c5ef15510f9e39a83e6898f44f44bd44b386120e5483b44ab8f8e006a0fdc1fb15f9066684c91dd2a9251047b5819924c512a625b8a70890f150c9fc4465845e4d7a22ac039042d10fe9af80bd22d110be1848230884f198479b441d8de6114a20cc81d2211103e55083a5260a0214557440d8e7614ec0878e6d0a26164c76a43f99cae006ca8983d72432108488c83ca87cf0e5492b43e5802a0c2c1139168879b0ab4169825a872f0ea41cb8305001a019c17993e50bea4dba1d4c029274d0e9e033935702e90e8e13d95b6873b185c342437d8842006a1aecf6f23c10126024837d0e160d721cbc5f52bdd01260aa80488727488ca0d4389896e167c9cc4385870a29f467043858302061468f438193ea4aac84b437d8846436a1aec42323ba49ac0aa94ef1f5d01c603893bc86b703a4aa5435384fa55ac032805f053a4e445f694e5072e01c420e86888683108c25e88191f5a42640cc834108a6017c0448ff715550d063738aab09310cd625b90031d9d0cae40d8fbc80b3108caa692bd0e16016217fd1dd21321a3c55242298452318a17dc22f0be50be62f4908885bf00a450842c5a90637a426e42a9802e4c020dbc5ef036d084610892ca853b) (q (ReplayFast.packedGroup 6 0x6f60678592819b00340098153036604840338435051e06d4adb8d2d05963e84120954116f24e740668c9d228e333a066cc91228e03320dac0cf0401054e1ec85e5257503366628621196d004e0a980cd0032005c00985d501f1033601481530baa08240de801500ce114c0a992c1036a11dc23c847b23b60f743bd82ef18c655043bf939102a203342e982a9017a14841e48b0d145e39320f4c2550482002a0dec06708a6054c0da841b23b60f741c041b5837a06d47a485cd24460804a62415385de263421282f70eee0fac219826100de4b045a6854f05d64ad42c991ff02a6488c0f4876b2b560724060889922d90bae8ed80670c0e34b417582550482550436494cb00150fae0338019002e004c1ec80f9276a0f0a17bc2ef0f060bbc4c684250cce0bdc1f5442594c202c41bd43eb881e26341f58432881f199c2c943eb931a131491189850b96064c060872d23b656ac38886051a590e9e81580bf00ce0e9c1c0840f02aa165a1bdc4a714c10cbe4ea9268865b09d415742dfa0ee09f4386885884871594a14423d875e10ec87f8a7b00a508662398efc83df04fc0d4c4db2555069626a83ea820f00a450c8029047a08dc083802b1caa0694156897e834b00a40f78653141d041e38a8029047a090c11b824504321d0c45f88c1111e21f40d2835506620cb419b82df0e3a284c83c88df13fa16f434786a70d2e1a9450186f50f0212144fd852f065e27e421289eb0a5e0dec2e09367034605fc0d487571e26041a212c8fd060906964ff800d20f227f400682190e2a1d0c45f888f1caa16f43478687055a1c342f882d903491046008946a880b3a7c2d843fb8d3e10521fcc6d3091d0fd604a809919e50f967fc83f51c0a18846dd43278e420c9c4df8eec879712d429b872d24b60f6c4c195a8878b0d5c8534213822239c2100c2130402006a1dec7050e1a4cd499943938232495408b438d8e223a9c0659418868f2f345ed869d17a5048e09187ee843b0ae410e409b81360b9614f82e4867702f47bf882e866b406c955431789fa046a0efc1df001a1ce40ef800d0e7e1984ae58317066a03a48448781045e578a19ac66103be559c006431783be00341178661062e572c322866103be003411795cb259e17d47dc86e910b50c5e39f81df001a572c330831707be0f5cab39088862f1984ab380e90cc208bc96790890776126c1eb83c507fa49ba0efc4270bea1cfc56e80290cc2077c39f8781072e037ca3c8dd306c23874475854d25f6470c27a910e83bf198428d85e90d5e51e46e980e92242077c91b42ff824a049c63d42ef8efa554a162c5011d590b0603191cc842f07640148216851b427c386954c851312d41ed83e3131d098603383f71846499212ec5070a023a9a123c43d1d1e3f1211fc72d0ea508ee3169118812302446ef422788b610dc458422186d20c4a0fac36921dd06de3dd882509ce11a4a7392028333008c02187ef012a3592083cd6b1a1e048c64540cda5360dc2037c98d1f6101a603f9008800f0504083873f0a9a3e6401581991b86033464b84a91c3a0c8400386130cc23bc4182816508ca01bcacb90fd171a37fc32f8da1199207d421a843d00d101be1ce830908ca15340378854800f041c0158f990e7e15340cc8dc3019a12a470e8007036d033670e83211e16095c1288cc91bca368415c85c4800f148c2a684a91b860c84066959713ea37fc2028e07075a23241108e1f0dca096c00380bd21f903362a68855040a0332110d19d02de0d0c0c88a7110a906de0798f990e7e15340e28d791db20b140798f990e7e15340e28d792ae61c8c01584dd29060f1c10d93850e0a28c417f823e820f05040cc8321020e06dc30987391d2e0f946ba8dc314da12a4232839d0d520c240b2806f2b2e03d487e8b8d1bfe00746d08cc92a3610d40fa9447192d07d6110808d295e1fa2037d48300de49ba0dbc107033206dc6ba81f514da12a41028a16819b0c84a4180cd0686133c794808305de01340e48006836f041c0cc872f0efa144c1f281b701e6089c78594471d6223b2113c2270efa1cbc1f281b71072381cacb8dff075a370c07983210476232470f86c503962154119834304ba14a20dbc72f09a2137410d84e901ae435c8909169061206dc037c0cd00de3bd41a141b78772167c4cb868b010a06dc296421b95fe03bc6188f00820f06642a6872f0efa041c14485570cc60e74386924b1ae648941fd946c820f06642a6872f0a8e041c123802d01ae01348b4807f00fa0c2410d4247820e153439781991d7600b457f95e4820f06642a68513044e1cbc1f2877d0a8e0c8412395b1047603a406b801b22d21c3418483cb04c2033419a842506861b14286954f1e52020c1759229079207245f181711b9232747068d230dd6041c66742618e9a098c13084290b3d091e0cc854d0e5e2bfc11d8247154e3b0478042478a9a1d34130423b8e5e0f943be845504b62a2c296935327de3da2113d575080e4dcc043808504370e942964199845e066439f85230ef2066439f854d1f3200ac70e82470482379411d822f0a46089c147821b056605cc6bc86ed0b42384c37084111c3d086e39f854d1f3236846f28c970056086a11fc73f0a9a3e6442a422783321cfc2a68f99005638741238c970476368401082411bca025c11785230da2) (ReplayFast.packedGroup 6 0x1fc21c83b104a2365401291fb053e1e8c7ce881b15120adc20a8db91b6219b494586c913361dbc32e914b1efe069204dc0a7015a32dc642816320161e643d28797104a1fcc04d8dc9015a32140538cb7003e02c46b080b31b66022c0d5807500ee05fc0be817902f637146dc8d3f1a0a16c48209505018a500c1b18db1029e36fc875843b1b2a36ec0a18fe51b7906de0b281671a7e02fc90441ab816636cc0538cb7015a321404d8dc902c61e643d281b7037606ac6e1879d0fb202c46b081bd086a1b8c25085b302da3dca0dec0b3258d06ee8a391fb051e0a546ca95cd1b6106de6df81bb036e36f20ddc1ab1b861e5c412809b1b9202c46b080b31b66118ca029457151213843098db91b8a1b9c7f141b79b7e026c6e480ad190a029c65b80b304c654bc371862d1b761b348e981b58bea05020d5c09b1b9202b40588d61016606dc0da81bb1b7e06ac6e284f50476098a0ddc0b301623584056809b1b9206dc0da83bb243a098a0d5c0b11ac2026c6e481b7011602cc6d980a7196e058c3ce87d90f2e01f489682bb056e36e46d881ab02ca059c69f80bf224906de0bf817d02f637146dc8d0509f2519a0dacdbd0f3a1f643cb87bb02c6026c6e480b11ac2029c65b80b31b66022c03e81b508c616946df81b709be13e46828579020634fc05b927b02ca06aa0dbc5c3113a406469f41b58f2e20943cd8a89012236e46d881b509be519c6e281b71a0a04d49a941b587e23fe4a0283ab1b7636fc222939482c702b464280a7196e007c0588d61016636cc03e81210252568c09d8dc326a602f426f84fd09f236f42d28dc502fe54d43cb879b104a2a240488ff907e236e46d88dbb07560bc40f3919e813702b464280a7196e007c058808b02c6370c0dd8dc50136010c06ec1212b4613e4734409b813636f423581bb1b8a02cc6d982bd01623584045879701ba21fc0bc8d3e8137058c6e181bb1b8a026c6dd80b31b660af40568c85014e32dc00f80b11ac213d40da8ea51b7e119c21d882d1a7e037480541bb82c6370c04d80b31b661a3c05680a7196e02c46b0807d08da05fc8d488290f3606ca0dac0ad0162020403e81211fe6568a0d9cc8520160484ad1935309be13f41f28dbc82c702cc6d982bd015a32140538cb7003e02c46b0808b2a461e5c0b18dc508da05fc43f4163811602b40538cb701623584642801f2a461e743ec812901ba054e69f816702f206aa06ec7990f4a1e5c04d8dbb016636cc15e80ad190a029c65b801f0162358404580dd151221fc6dc817b1a0a03140a7843b1b7e1594a018f1702ca0a2c1b58db0829f0154029829502ca449c6d840dd811602cc0538cb701ba020403e807f08d6119c6de8dbf0776466c8d38565093a039c8ac90bf1d66140490b8629132620ba06ec79f100636cc15e814e813702cc6d982bd015a32140538cb7003e02c46b0808b01ba36f4235809b1b86548c3cb879f104a2a2443f88031b7205fc0bc817b1b8a34fc6828143029f0b946ca4143818a050c26f850b0a060fc41d5882e8287031403e8ff50ce60cfc8768f7f03ba3a9c3468563267d026e06e8dbd08d602cc6d982bd015a32140538cb7003e02c4045807d0136050c788812126a6568a0a1c0b11ac205fc0bc817b1b8a34fc682813526d5026e0588d61013605fc0bd8dc509f2341204dc0dd1b7a11ac0598db3057a02b464280a7196e007c0588d61011601f443f87fb1e220484ad1813b013613cc27f81131b2a136c75390ed06364aaa06ec0b31b660af40568c85014e32dc00f80b11ac2022c91080dd1fce13f46e295a308da05fc78840dda44202041d98eb31d0202cc6d982bd0d1e02b464280a7196e007c0588d611b8604a406e8fe51a0a050c2338dbf088a39e49a4858b0bd2128432286592331050e0bd808b1e2103760568c85016235846e1812909be02cc6d982bd014e32dc045807d1b8a16dc236817f1e4e2fbc0b281670aa2037469f413b9e42568a085c5dd00ce42f424284b281f31b1471240cf82aa09f4197405d84120172024c04900c5033600591db14c20ed4af3401398620d2a005c497019a002c81580bf01f2019c009820107b20fdc9dd91a306da30e4877401385de002c81580bf01f234b4135810b019e4f34843860f07b2095c00d82790025033e69682cb001640ac05f810b04d6033407c806702ca0a3c0aa814f2a4212f42b3825703aa09540148667074e15149798121148d0336005902b0e0e125c1048d2d059603340a780cf083628ca067ca611f3e15a2066c2ef092e002c81580bf0e0a4b24104860f07b2006c13c8d2d0216095c13580f90027058c78b807d010a30e4014825514c20dec1d385cf0285002e00985e301f2264c005858d0ec21a1a005c01301f20334067898d05de1094340820900260bbc06680f9019e263421280d71a5a54cc83c8a4f2a82095412085ab088a3a4c5a6800a81f303e42f192c904020e8c00d40f987b21082066c01300ce1dec2ea858d22ea09dc83f4013802604bc09e81b900ce033422991db07b2033c10095b7258203e41398aed036634b47c9847708f6164c1ee81bb081e44dc0f440cd8026054c066866703790336009813b0272033209dc13b0025033600981bb2aa6054c0dc812100ce05941478261036a0334696826b04820f0c1f08a65087e4bcc52342618026))))) (q (q (q (ReplayFast.packedGroup 6 0x15e04d8dc1011601fc340824723f636540ec90732a5a0a3c1b581d500ad091e21a843d272a0ed46dd41e981363704045848d0926542421a84390da2371c12b8dbe836702cc04d8dc108be022c00f814f0f4e21042468435087210f46df8dbb076a4e546d8829b02da01420a7c01f007e068c04d8dc100fa20a43cd900b2a460484ad1813b1b8602f49a984df0e7613cc8418e411b760eac26d882f066902ce04d8dc108be022c6e4814f1b6602bc0558d61190a02cc6df83b1087212349688841107e06cc41983fa816737240a78db3015632140578d610136370403e80b303d21f0c420883d0f3606cc437900b0d4e162409095a309be4d4a0f4c14f1b6602bc6b0817f0156321404d8dc108be022c04086990d36091c6dd81b3108221c42468587086a15448d641b380fa20a43cd8f6528b6402c26f8d0502424d4a059cc85003e35840bf809b1b82117c045807d14be1ecc3cb883d1052548c2468dc3086a06cc01d80b2829f026c6e0845f0116020403e82bd0daa39f404e8841107e20f46b0879b0f4a21fca9c8f43015207cc0c48db91a7e32140dd8d05003e402c6df80c5029e048421a843d022e47dc6dd833f29223a9ca0c40ad80e636f46e2809b1b8202940518db31ac202b40f48dc9057a1b5404e41e99b7e0284642809b1b82371413581e91b7509ae22f80231df107a66df80a31ac205fc0528db30142321404d8dc1010201fc0f48db1056e22d404e86130da21b343648feb028107a601b8dbf014635840528db30142026c6e081e903e60a9c130cfcb042d07ce642950d1b2907a61d8817f0136370422f808b010201f403f87970f3a1e844128a890fb2211c7c583f11b72124c30984df09ce1b4436686c91a0a06c43b7867f02423d3a056c0a31ac205fc0528db30136370422f808b015a1e5c3d0879b104a211c6ef81e9091a39f46d883ab086a4e546e440ad814635840bf80a51b66026c6e0845f011602b424684932a1239f421a86d11b8e372412b8db1056e377c0f9882903d1095e9ca90530c56468a0f9c0a51b66022c04083ad0f6236ec4ec8037034907a604d8dc1014a36cc73e8dc908be022c24684352322124c36880a31ac205fc0508c85010201f41f888a109be139c3098d0520a61b346d8875500f621842c3855122e210ac38880170e6a047a056c0a31ac2026c6e08841107a20a452f80a51b66026c6e0808105760af415b8db91b9236c434080ad085a00641d591a32a5a22843b786131f4902b60508c85013607cc6e04073813637046e2845f03d201cc6df83bb015a32dc05080a5190a36cc15e82b703ce37246d88841272a1e6c0f9c44903e502b66e281e900e636fc04d8dc108be02b43d387ad0f36211c0f38db3015e02ac0af8c84815b37140f480731b7e0eec0568c85015636cc15e82b71b9236c49ca8681086a3afc8fd8d95112e4b62056c0731b7e026c6e0845f04ae36cc05780ac84af079c42082518f364782056c0731b7e01d404d8dc108be022c040815f0f2e1e844378847091a10d421e8e85015a36ea0eac1671a7d057e6b0801f007e01f40af40738136370422f807d03aa210441f879b10661e940398db3014a02bc0558cb71ac2321400f815fa016548c09095a31b8613f49a940738136370415d82bd056e36e46e48db100e632dc21c91fb1b2a07640af8dbb007a09420afd21f1fc215442aa816502be34fa128c0810766006c2018eb30c6a264a039cdb10136370405080a3190a205ca8681212b463654153807283e754f46dd41d581363704045848d087210dc65b8dbb014a36cc15e81d483d3026c6e08dc508be011465b80a1014a028c6428db303d239f4a8481e71b92371c6df952f044e36ea0f4cd61013607a46e041e781363704045848d086a079a0f4ca5f1079079e742809b1b82022c2498e7d2a121b446e48dc70c5a464420481f30d99011604d8dc11b8a117c0458081008a34140c4887f0f7220f443a848d086a10f421c8dbb1b7e3a14056c5510b0a137c82d4045813637046e2845f0116020403f80ad1ac202a47a88c851b66007c02288cd0f4210f44238dbb1cfa0756a848dc92a5e371a0ddcc85003e026c6e0845f127d02b604d8dc11b8a117c05684df14be026c6e0808b107a123421c81ab9d4a36fa056cdc502fe026c6e0845f011621fc5f7883d0aa2123421a84390159058e0db8dbe815b3a146df40a7815636cc04d8dc108ba02a46b080a1196e058c3d18a891b721eb4423881b0fe600c404581ab014e37140568dbf0762475c20a85510cda491492685b30da23a52056c0ab1b6602a46b080a1196e2a246dc83b5037a36c40dd80ac814f02ac6d980a1196e00c404d8dc1015235840b187a30fe606ac3d6884708ba022c2dc817f09221b4405341bd8d02266ca51914b236106ee01287f30136370404082b721ce20b452f866d1a7e37142b284328357026c6e08081086a10e46df81a5876a4e5421683e91b6219b430390e71b29058e01880b1028710d421c8dbf01670ed47bd40b1a3f602b61288d94814f026c6e0845d014e36fc09f8031014232dc0548d61015636cc04582511b2a009414f80ad0f4601547d5843502ca2692056c3b50136022c544887f1b720adc6d893950d02414c4cd862b0c4e197413f8fee814f00c40508cb7015235840558db30136370422e808b0102) (ReplayFast.packedGroup 6 0x1bd458c4005814232dc0548d61009e370c02b809b1b82022c0538dbb0062001421a84391b7e0ed42b0944528ba090c2a88d3f02ce05e40a18149016e02e4a898d050a1604c4a8741438b761f2c3e981ae800b026c6e0845d015235840278dc300ae01f44cf8841107e20a441987a5018a00141f884df09c634140989352818b028465b80a91ac2022c03e805302be05940b38551016355e469f40a7815235840508cb701363704045843d004e267c420883f105220843d294072212014c68284c902ca48b2027c057009e36f40628cb7029e029c6dd809b1b8210f40558db30286372436a88bd163220fc37a87a50161050e04d8dc108ba10f40c08db90116050c922952b0b66137c2468e8d210506060548d61015636cc04d8dc101160aec0be8a891f0e1e8c36b80b11b8d050e013809b1b8210f41d6845d0aa2050c69f85651b7e487c6e6883509be20840d281b507a1050e013809b1b8210f40548d61015636cc0458167105a089441182bb016e13246dc8405005a534a053c14f018a32dc04d8dc10062050c0a780ab1b66031465b809b1b82013c6de845d011606046ca91fb0f5a211c45e848f1b921b5c0538dc68303053c0558db3018a32dc0278dbd00ae026c6e08181034a05043038dc70dae229a0d2c0a91ac2026c6e0845d011601f47b58a510b661544246883f0f9a20cc3d2815f23ae00046df8565036e04fc7348d3f18ce05220c0c4f709de3dfc38886052999053e0628cb7009e36f402b8c850192053c040807f1ac244746d991e10f321e941508f8c82a736cc6ca81f31ede47ea0a7c0c5190a32dc128843500ae031465b809b1b8210e46df843d1b760ed41218d3f288a1584040807f009e36f40648d61223a36cc22e8841029e12240a988a72265054e27b84f90e22341433e8181235237220a7c435018a32dc04d8dc100ae10e46df8561009e36f422e808b00fe54242498e7d1b8e1b446e49191048e452c388876d2a7d032665b8c85003e026c6e0845d0116068c0a780ff01ba1e9c3eb8835108203246dd8153091a1fc421a84391a7e05b6a308dbe82a7026c6e0808b0b66039c2a8815f087236fc2b2815282bf022c03e805323ae058a064c16d2025031602b80a1014632146b080dd1e7a026c6e08057009e36f40508c850146358407f80dd012236ec0528db308ba022c04087970f3e1e844188803108e03142478493086a16cc0648dc7115a36e4aa787550ee6372430a86ac81ff137c27c8dfb1a0903262d988250fe600dc0518d61014a36cc04d8dc108ba2a246dc80c905d23722064c081034a1dcc6df8f6b09be5012062c82500ae013c05080a301ba02446dd8d61014a36cc04d8dc11b7a117436886d50dae37246e38a891b723f8c309914b1f16135485c8dbe8123028c6b080a51b660284642809b1b8236f422e808b010201fc01180c52096010c30987970f421e6c40d884701221b4436a8dc91fc61b246dc866d02fa5454a188db10d0236fa048c09b1b82209484184df014635840528db308ba022ca1b84931b7e16cc44e8d3f02f22a2488a8ddf1b7237240de8db0809f015c0408091009e32dc062c0a1014a098a027c08100ae02446e38fe71b7613d404d8dc1011610f40628db3015e02ac6b08c8502be03246e4804f0812459c6df876d286e1b4474340c988c20fe2027cdbb0136370421e804f1b8e015c045807d204e18ec0d98dbf08a2116c24685b31ed6039c3bb86bb0ee615442b18111068a34fc5ee80c9153e089407f8d0482bf21043cd815e8367115c2b040c580ae026c6e080810122371c27a82e10dae437cac98b190c761bd2048c4f50c62437a02bc09b1b82020403e807f1b8a117c02b85b90b6a35846e180a920ba02bc6428cb71b6601cc6de80910166031411d84072be63aaa062c4fb09e226f2059c09b1b82022c6e391e10dae43d2048c05700e636f403e807f0102026c6e08dc50b72358482e8cb70b6a370c21a8439087a36fc6dd91f320b6394c85f407380fa01fc040809b1b8237142dc8d6120ba32dc0548c85003e02bc6d980731b7e02cc24480911b920af4a1d8dc1087a36ec6d9828f053e0a546ca8db1007a0982059c0731b7e01f403f8081013637042dc8d6120ba32dc0578db308be02cc147829f052a36546d895cd20e6372433682bd0daa2b1c45e857b0d562112059c07d00fe020404d8dc10b72358482e8cb701523214056c35d1f1901ce04d8dc10b7235840578db300fa01fc040905d196e02a4642845f076210e403985050f4e1e8c414881b280a15cc20940738136370421c807f051e0a7c14a8d951b6241cc336841504a220d202bcdc500e636f40568cb700ae3584054809d037636fa04ec0a9190a007c059809b1b82117c4668091815e36cc0548c850136370422f808b010201f421a843d048e46446dd8db1076a46b415b842d0cda02443fb89d90ff21e6c3d887b7201607cc0c28d05024200f469f80c50725024614a82b704de439c0e68d95283209440488185031234fc0628d0480af02cc04d8dc108be022c040817f00ae027452f87b30f6220f40a789d9091a321421a8439087a02ac6df8dbb1b6600c436b81a51b8d015e059809b1b82117c0d98c85015636cc15d82b71b7236c40f48841107e20a441987a500ae36fc1d88439280a43fc20984e71a7e1544682836b1e2d)) (q (ReplayFast.packedGroup 6 0x40ec94f404780021c2404d8dc11fc240bc0b28167051e0a5469f8db1172a489a018c0310152358401b8dbd09ea14246e181251a0900de0028dbb014232dc013809b1b8210f426f9083104e20cc3d280c48063137c0028dbb0136370464280311b7a008c149403189ea142447a400589be026c6e0800500f201dc230845d08b637246de8dbf2a5e3f9c2848dc71b86341401b83430062321447a8046806336e41d980010136370405580311b664e4436b88a728e9011e6e380010e1a1c24387809b1b82022c040807d00fe32140a18d6120ba447465b8db3003e1b5c023943b01720a3c14a8d3f0293274c6d84143990a026c6e085bb009e1e5c3ce87bb0fb2228c2bc8f73016e521469f404f9e7a321201bc09b1b82001422e8dbd0a1234147f38dc308c23724a978dc709be052464288f5009e02cc6b087c50b76218c299802b1f75001626f80010136370403e80050286370c27a84f91b7a34140a7815f190a00dc4158d610f82171c2bc8d3f25660da40fa81b90b3636620afc14f1b7a0004045807d015602a46d98d6102f61e2c15e82b71b9236c43b983672119053e090800100fa01fc060803b09b603d41818301073d050e00280010a3605246428143025223d46b083391e75052628d80010e121c3c04d8dc1015602a40188db31ac216ec0a4851507664e4461891391e1a184c3aa877310e637220a4c0010e121c3c19c80c70a1204c43c641438a36001426f80010136370403e8c85009e35842dd81431a0a0ce406385091b7a00ec41587d9103e14c4264814902f234fc1b491ab03e905267ef8165005203da0a1c51b009e358405981338f8203fe3ce8f3c8167146c0278d6109be00046258579064243c469f404f89be0004040807d00fe417465b900b0f2e20943dd804f1a0a15e469f836903ea166c615404f89be0004386809b1b82020419c80c70a1240446de81bf03723904a02957f20d63eec1d58dbf06ce490caae400589be000438687090e1e026c6e0808100fe36e40278cb7000a3584054911d190a36cc15d80570306061c69f8d050a1236f4059900b0f2e20947209405075636fc121838d086a054a059c12123260c248184057990a007c04587ae800b36e40008005190a00c402b80a79b8600a406081ee80af001464280ab1b660aec0be804f196e137c000809b1b8201f42dd87250242049468285091e4236f461883ab026500160be804f196e026c6e0808b003e00dc0028dc2809f026c6e080a1014632146b0817d006e3c646e1403789ea03fc6de40058b7604a47c795228003026c6e0808b00ae013c6e18005190a029c65b80a31ac216ec09480b31b76050c0a48001006e548c6dc879d02fa51620a4c46108ba116c6e48dbd1b7e14042838449232900de0a180a7196e02cc6dd8037009e370c0028c8501463584094809b1b8216ec0528db300ae022c00095231f021e8436886d50dae211c6e48dc7091a3f8c21a9135229500060a184df016636ec0538cb7014635840028c8500ae026c6e08001004236540a48dbd1bf634142858503067505260a184df014e32dc0518d61000a32140278dc300ae022c2848d0502f6011a0a1c0b31b76013c6e18005190a029c65b80a31ac204a404d8dc10b7602946d98057011601f40a18dbd08ba05246e482bd0daa39f4a258f81107a34140108a8910fe3fd46ca8db902f202f419f8d3f1efe20bc2b1940a8293029c65b804f1b86001464280a31ac204a479e809b1b82050c6de845d014e32dc0598dbb006e013c6e18005190a028c6b081290b7602946d9805701161e743d087d9108e54249178dc70da20524a988db88293020403e87732a563f54926914b1f7e158c4eb4143816636ec040905a8167013c6e18005190a029c65b80a31ac204a404d8dc10b7602946d98057012206643ce87a10fb2211c1138dbf03ce01dc2ef40a7800a32140278dc300ae026c6e0807d016636ec053812111ea422c6de850926a5029e0598dbb0286020402b807f014e358488e8db3000a321404d8dc12016451c3cb87a1051e0a7c14a881b108e36546d88f3520e637243368681286236fa059c1430102015c03f80a71ac244746d98005190a026c6e081492016451c3d0828f053e0a544238d951b623cd401e821720e6372430386810166116c6df41498286020402b807f014e358488e8005190a013c04d8dc100fa048447a9353017a142c2818f7f105e054a0a1c08100ae01fc0538d61223a36cc0028c850136370421a8439087a36fc6dd83b5288a51741218d3f02860a840b58f7082870014642804f024223d401d8143017a40a20a1c07d007602f41c940a7800a321400f804f1b86015c04d8dc10b76548c09487990f3a1e843d287d9108e1fc469f80a71b76050c21a843902d9050e04d8dc1011601f4029848d08b6058a053c005190a013c6e1801f2a461e8442387990f4a026c6e085bb00ae01f47f0822702c500160278dc300ae026c6e0808b00fa02840548cb71ac216ec0538dbb087a00140b281671a7e06dcabc8dbf0aa2116c195921e800b028465b809b1b82029c6dd843d000a36f40278dc3015235842dd80ab1b66015c0458fe10f521eb43ec8847091a125445e80770dae37247ef8dc7024a08ec2848d04814f00146de80ab1b66015c04d8dc101020ecc89c8401058a14046e390270dae) (q (ReplayFast.packedGroup 6 0xc241808033050e016c0774031800637140178d61013625b46e04025800637140178d61013637042dc845f011600c424688430fb225b40178d61004a01f40b28167016100c604d8dc1087a36ec012809b1b82020421a8439235a36fa017c0250006371452a8d3f030a000401781db00fa01fc040905d196e02a4642801f015e36cc04d8dc10006371422f91e10c361e6415d82bd056e1e946dc8dc91b62266c1b382870d020a3c2828dbe805f01f403f808120ba32dc0548c85003e02bc6d9809b1b82000c6e2845f011636548f0861b053e1e6415e82b70f4a37246d8850500aa091c6df40258006000438785510ad600940b2809b1b82000c6e2845f000201f406592b302b636e41b68309031636c40178cb7014202940518c851b66358403d85b90fb2177c090813a805f00040128165019601f40ad836d256636e452180031b8a062c04d8dc1011600bc64280a91ac216e401b81b1024200b4a7d402f813637040018dc508be007ca8e4025813637040018dc50002022c0178cb7004a358405480af190a36cc00f80410b6a01cc6e18dbd008a011c682805328ca34fc018804f00a236e48b787a280a709443e7404f800205bc9594047818e13f409b4045800601cc6de8dc5013637042da8dc3000206140c4818b1a7e34146dc833921c501060128d61015200bc65b80031b8a010403a8045037636f404e8dbe8083022c04d8dc10006371422f802f196e00946b080a9190a02bc6d98041008e36ec000858509be013c68286731b720aec02b404184a221c2012c02f196e026c6e080031b8a117c000808b00fa068c2dc817f008236e40128d05008e36ec027858510ea1f6c0d695a3024a029a027c0031b8a020426f84e70189011e21e88dd1fc101060018dc5013637040178cb712da00de0018dc502fe026c6e085b908be022c3e987db10de211c2c387c3091a1d543ab86d1087237249c38dbf0d02290c43f402f813637040018dc508be0004045807d014a028c6d98d610b7200140128db912da2a243e94025818e05fc339833909be045c2c2812110ea1f6c0d64005813637040018dc5014635842dc80a101163414ad192310fae1e6c02740038002001401b8d61005e000c6dd8053190a011c0118041000636ec04d803700a6011c64281990f3a1f6400080051ac200bc045802501ce16cc0d8402580ee32dc01b8033000203040018dbb00a6011c048809b190a06643cb881b004a37042a8921f1b7e0eec72e94eb01de113c8604077800636ec04d803700a6011c64281990f2e206c0128d610002370403e8167036e34fc6df80cb02ba154490f4053804a000c01b8d61000201f40508cb700a6059c69f80cb29c240ec0ae802d01ee53ec09f90c080a72574012c0031b76026c6e08025014232dc21e8efb161100960b280031b76000400280371ac200bc642804700460102001c00100f232140538079190a028465b80ab1b66000400280371ac200bc04d8dc1011601f42dd802502ca059c0db8d3f1b7e00c4a70845b03fa0d8c1b68003091636c2012c0ad00f232140508cb70002001401b8d61005e026c6e08fdf0fb6211c029802507660ed46de8dbf0872267a029c09b1b8202b401b8d61000200140178fdf0faa1e942dd8079190a028465b80ab1b66022c7f8805300ee10e41da8dbe805f05f40bd8db90ce63412012c0a1196e0004384870f004a3654060802e815b00dc6b0800500021c34384807d024204947a78d0480f300dc6b080050136370404080791a0a02b46e180b3018b416c6de40b389c637ea056c001007e00dc6b08fe71b7a03240528db300f234140bd809b1b82117404580471e7a1e6c6ef8db1000a1c3c03e80ad1b7244546e4899b06ce227c56840ad807e00dc6b08fe71b7a03240528db30136370422e804715121e5c02740798002001403e80c7023e0c0418583090ce636e4a8780371ac200ec09a91a11862370c03c816529d20f6c908892480f305f404d8be11b81011e01b800500021c34384807d02423d3cad14037800a0004386870900fa02a464280371b76011c0908f4f11ea171c7c24047806e36ec040807f223a36cc03e905d196e02a464280010e121c3c04d8dc120161e5c3f98047086a10e46df83b527d219b4060803b003620bc0f28d9521ce36c203bc00100fe0a3c14f82951b2a36c40ed803d27220a1a023d00b0f321e9400f80010e121c3c045807f228e47ec029828f052a36540b28db103b600f4125828727220f6c18192dc806f020403f911d1b6601f482e8cb70152321400087090e1e026c6e0808b087a00dc8a3828f053e36540608039105e092c1d585f523a900de03e807f0102417465b80a9190a44746d9800500021c34384870f02423d3c47a85c701ce030401b828f053e0a546ca8db103b620bc76082870d2a0b0201bc09b1b8210f4056403180021c34384870f00fe0a3c14a8148800b000404d8dc109be00146dd8031006e32143f787970f3a1e8441287bb10361f6442390831b7a13d42848dc31a0a02cc2bc8db91a7e061c06580471ac229542a88565243e36fa023c5bb1ee6089c0b2927b1b7d00de01880051b76137c000809b1b82022c03e80ab014202a401b8db3196e35846de843d09ea14246e18d050b7605ec5638dc9005a011c3d387a90f7e217c3ec85790a6248c469f84c902ca) (ReplayFast.packedGroup 6 0x3702017c0031ac204840128dc10ba207140b280031ac200946e085d1000a04840b78d3f006236ec8f1802f196e0014642801f011a00946e080011d22129c6e2846f008100c62e884db157601ba017c0251b82000c6b08121204100960908001005e000c6b08031038200940908f0b000635840c78c850ba623d2018c02f0006358409081c4805f009400181731ac10096090802f1b76011c027808500aa321447a803b09b600941d9905b2bce3acc20184f10bc255c44c981a8804b00bc6dd804700aa321447a8d0509b6049c0018d61009e063469f80b9032236e40c98dc5006200940bb8085196e024c6de84e700a236fc1da80532bce2c3430190cb225e19b41388db10d02372482f855d05921d5c5e78f4d17662e6c30f861d0646154c3814053996e000c6b0804f031a34fc0c98dc51b7a01540238d0509ce01446df802f1b76321447a84db007602e40c88db90062009404280930242371c029805702ca3cac3748a8b054636c202bcdb91a7e03cc07895910dbe491c06195292a5a19b41388db080ab00bc6dd81210002483a028c4391f05013e02380031ac2013c02840539b921854369822c809f00c40018d610242013a028c8f51d623212027c5d32b55011e0018d61233a000c6b0818f02423c840018d61006200bc6dd8cb7024200049078045190a007c01d84df076e0ee41da83b3221a36fc6de94b51d79011601d853f0e76063c00d8013059e40b401493f7032e1dec89e9006807f137c59183b31b7e52c46de403d8076143c417951302a610d4a224031805e36ec0908001241e00bc6dd8029196e024c0018d610242321412d8263003e542c01e86070f321e9401888f5233a3cec75e81970e7605949fa824a806300bc6dd826304b6181c0149338805f32dc0028c85087a54f43cc87a51fc20e0c7c6402588c2117c6e493971b89000e0018c85000b048400088c48007068c090803f0252568c6e180bd0006001427e831702320e740428406800b000c01f81a30252370c06e8dc52b4602f404a81211b7a00c469f8047000a007426484db245236ec01183ad005203bc57f8033196e059c11e8823087a36fc21a8e771b81007601480f2800b00a40cd837102ca020c6e2817f017a02540d48dbb004a046c9278321147e0d1486687130e5e152c69f85a51b8a068c0ba84c902ca066c6dc80831b7a05fc04a803f005e139400e8005075a008c0cd8db9010a05fc04a804507e603f40ec8d95039a00641d68db910261e1c88483d3017610d42fb85f9085622347be8dbe808b209c41488130f66442415d8435225236ca017cdbd0046025402240259b7636e469f85a51b7a02f426f84f309fe009465b8033005e544c89e9524808f00fc0d181291b8603742d28dbd2b4602f404a81210232137c01481a91b76008c022d0511ff1010611e8dbe806300fc0d181291b8603742d280031b8a05fcad180bd012a04840008195232647dcadd84df006e32dc0188165034e4c740ad91270aa2195c6d88bef0b0a0b0c4308dc910863edc23d8dc11b7e10e42464037913e05c4a058657103249da018d1f709e6137c8c98dbd017a007c0188dbf006e06a46dd94050876473a01bc4df0e7636f418f8ea70072080c876824b1b760a3c81f8ff8806347dc27991930e7602f48d1882f063e47dc26f8195017a00040d48dbb1ff2209c41487a50f663f8415a8f391b81000e01f81a30252370c06e8dc502fe568c05e80950242000438787090e1a000c65b801f006e0c8419c830906160c046dc81a91b7601046de85a5008e00c469f8f17208206548fb904302ca241479c84df008a20bc6e0829920ad00c600f8dc502fe02540b3823d006236fa023c083056a3d3c3d984df10523fe2018c1451b72007c6e28031008a00766d88a4300390116143952d051e372402882c90fcd010627e91f71a7e059c11e81aa806f000c65b803f034604a46e180dd2b4602f404a812102763f0c8c9943d062e020c69f84df1b7a16940b380319a7e36e46e280251b7600ec26d80f506360c0c72e8d9507560ed47a083f11b7e36c441385550e4e20cc3368416804b0eb47cb83f080071c34384803f034604a46e180dd1b8a05fcad180bd012a048400080330006066c0ca8d3f004a50f418b803100d63b0449d94fb214627a456e40318b4a36f426f8db9006600040b2802f03ca006c1d583f110521ecc15d82c91b663724152900e805f36f46d88f2b2a2a0024a684025832a34fc0cd8db9010600cc6e2817f017a0c84184830b060230c408a80ef0756059416d80051b62290c1b2801d15d615546df83bb1b7a16948a1401d86ca15f41b2814b071e1f442c1400591ca0a1a001c0330e1a1c2406e95a3017a048409d8f4f06720c2418583010026137c27e8db901de03d41d58dbd0b4a09641f888292a2a1ecc6d882c92a5a3722000c07d00021c240178025196e028400281650006048409d83010066086a001c025196e028464280031b8a00bc6b0817f013637042dc808b1f2100160128cb7014a36cc0508c85000637140178d6102fe026c6e085b908be022c01887d70fb61f643cd884700f654246d88dc7000a066478f80431b76365400e8607054e085a002c001004a32dc0508c85014a36cc04d8dc10006371422f802f1ac205fc01887d900f636c40f28005018e01f403f81210276)))) (q (q (ReplayFast.packedGroup 6 0x182c38586110efa0d5c2c7872f0efe0c54039800f1d96002c079929f04d20434538859e80e700ec843403f8cce430c308877d06ae0c242c793810efe0c540318795007e02fca74403f879201ac012804b007e167a037c4b707123cfc761923d02b2055c13a8a53011101ae3bb80f880d30d5c2c74065807600cc37782b280bb53244f14059a27a0ac202bc02b142d0156a0793fe805f00bc1364053a89a4662028c4b70ad600e4510404f8c2218242f281fe809347a430540478612082a022ca130d3a29aa017c029005e1e040249164807f0054176403d8cae0dda018d1f726d640e2017c029008200f401894ef005e01643be806700be02249bd800d265500be179803d0062019401f8067005e010415693c10052056455383d725b9010601e803100ca00fc0ac806729de09e413a801b0932440c1eb8029253d00fe2b7870f293247fa01ec2f3007a107c55382b3055a019413c801a807b00f4211802f2946107c20d8565002a003c18894c11b360dd487982f504ea017c24f82b3251e1de43c08ed1007e553c92a873b022602d430280d5049a08e49b0403f8f020c446cd800f002a53043bc8ed1038a261406992550e761814ac5403d805e107c20d85652056064c17a8d2d22da3b2401c82750036126406b80cc805f00bc9298569098600c403284aa806353bc229841d065a1262017c05900522922016c1550d2627347758267081654ec1ba40278d26042a012c537047d008e005805c803f00cc05f817101dd002624087730d9d00161b59172800700a407740018006000448980e501be4afa000c01f1b7a009c1d984d9000a37040128c85013200246e180231a0a000c00085bb0b6a35846e2847d032644e42008eb309be00b469f85790f821e748058f1f196e36540b9825d28d2070a016c03b02de02fc5fb9226804f009464280051b8200246e1801f1b7a008c68284c9000636ec86087ef0f2e1eec01385bb005e358426f8046804f000c3f787a1108e1e7440f8531044e137c0d54025805a00042c0804c804700246e180051b82007c6de80271b8a16d4001891301be04c40128c8500463a92013cfe521823ada012cdbf1b8a42045d5931d2829008e0048dc3000a370400f8dbd0992000c26f85091b8a16d44898531025e207c07f8d60803f00246e180051b821324001800107de008c26f84b5008202f401885bb0b6a35846e28eb103263f240978f3b0a16321465b81c3004e007c012816501d236ec01f8dbf1862011401e40418082008c25a84df0012370c0028dc107de000468285170a2a15c439d8733009e3214758802d009a358407285bb289628345de8a9307160bf4193404f800620ac05987c11ac2011e2bc8a551a7d010601184df0012370c0028dc108ba0fbc00180010082341428b859d0b32022415a944b1ac23ac46428099226234fc0b7927e808300246e180051b82000401885bb0b6a35846e28193025e0722018c02309be00246e180051b82132400189130a6204c440f882b1909008e0048dc3000a37040008b0d09c2138c0118dc51a0a038c06980e501be46740ce8ff51ac216ec5068031218212dc5708231176e01042d781c7177a11e42408dc90d3a2ee47278059184901060a0873506a100c62d383e71e0900be2dd85b51ac2371423e8e98804f420c013843d0831008e27084e31b8a39a46824009801210d40178539006100260028dc109b636ec2648003001214e409f8c8500461fbc3cc881322120f3c6de83af035500260028dc109b636ec26480030002244c4628c8500461fbc3cb87990f76204c88483cf07aa36f400483af0bea36fc0a08ea5294e247426f84fd1b8a15ec0818d048063000c479402f89b636ec0028dc10992000c000802f1b7a4edc7528c851b7e008c3f78437075e00c2017c4db1b7600146e084c900020eb401780df026a04f409f92771a0a35846428cb70046048c21e8031a3921e62017c0030a9a1df449c400580060004002802f1b7600c46df83af1fba12846068dbd1b8a42040208047161a183427387771a0a04d42a640478a721de44f040419b8a36f426480031b86138442e8b0d03da3582018c00500024b8a017c00500023f7401d898900d212842518f3908ea393c3768dc70efa191c30a811116f10096a59900a800b10d4002802f027a00946b0402f800a370c142802f0a82430410a8dbd161a138c2708d051b8a06742d4402f850a370c00280d301c610d4264844b09b211141ee8dbf005e04e40988d61006211c473f8e811d661bb4373926c806334146e18dbd09c60ec4001814110ba2c346e68dc5291214542a884730e123a842d68d9b15b900be65b8003000232140208dbd0762118c0a0900b0f2e209440d83f123ae137c27085510b4e3712002c435099200040028d61004a370c0178e7b089611146428cb71b7e007c0188dbd008311c49024031800600041d884632a4621743cb8dc5104a3a441f8877d0a4900be26e87070e1e12d406184a9023634146e180032a22243c6de4025899255b426d8c851b760254011800300861e5c3cc87bb102644241e78dbd07560024238840109be13f44518d04800b000c00284451b7e172c26c85691b8a295469f85551221001693e800523c63ec2002c46f14ee3ad2001c0010242000c6b08005190a00bc47a818f0392000c6b080250baa) (q (ReplayFast.packedGroup 6 0x3c021873b096a0cdc7a9804723760dbc8608031227a13f48d192ed09da00bc323939500de46d2033c06515b6044c0078013011a010c25a80eb09ba03a427e84f90132019c118809305660bcc02b409b8566470402b4093822601fc7e4801f0126026c1ba8371054a0cca04dc4df0136382c7018c9b1c22296c6be40939ea60dc404980568137024c5df4067811a010c39d809b00ce10c204dc113001e010c39d84b505620acc0e99389085e09e4976409981d20454089800f011a010c39d84b50135019656d81150226003c04680430e7612d418284dd01d213e404c806501373134a3195c10ad248a4976889f00b102668ed93bb1a5a11bc3788c4e80cb0c14074807f096a137427c84fd15b6019412a811315b60c1407484b509ba13f427c807f00ca3d4c075808d0566007c1b88ad280cb0454089800f00260234021873b096a08c4218866b0dda1b841798483055a0f34a0687e2801f02348c385e5001e0824032811306fe0b5c308803304aa0aca032c08d230e08d429a8209001e004c021873b096a47643088245254609541a68783055a0e6c1ca9520809f554c077803900c9003e04691870bce004c02182090132003c1f190e527aa013c0198c63056616443c14099811a12d4ad691870bca08241bf82a90a6a14fc155807f0026010c04c824109b6184204cc2090bca179c13283cd043e199419487828027023439d84b50026043c1ac83491e0e2bba009c357011a1cec92d8f7f230e14dc25a94830052025406b87770036077489e81e300260ab415893d7059e007c08a9006812b007407740118022131a049c2f300fe0a42022cb79052e0de4022408d80520232048c58b1175010e0148043011b0c2450f408b86fa006c2758aff07ae4eea044c687155a1a2a03fcf0b11de013203ed59d06821e0a025c09705723ae410e40438e7600a48c385f10bde010c03e801b01d24ab2021d1870226012c06b801d15b61cec01491870be217bc03e804301121dac03f4089a30e17bc4ca92e501120382021c029132a461c06b81130e7642b41de834d048a010a044c73b0052461c2f885ef00fa022413b899525ca100c042808b02261cec1d283bd26d20aca045d1870bc60502044c0d7003a003c8c385ef132a0224972840326ea0a0a044c0d7003a2b6c39d8029230e17c42f7807d0d0648442f1808902824562044c2a501ae007456d91870d0609dc4ca8029096a49dc26e844d1d220864376804280ff067c2f785f1074a423428c8f291ed2021c019889f197a006cacd80d70c7101f625a909f04fa51a405f801f105e0ac2021c73b096a14e403f811315fe14dc29a870d26d20ab433f804300fa4b9203fcaff105e22ac077407d8a721c3403e86f5090a1cec3bc84cd0a6a071429b851b09be15c427c9227069a42b4671823705660ab4019868301de02dc03f802b163501fe0e2832100fe362467c8eaf1b1501fe0a38b69020e1c541bc887b158101f626d900d0a6e14d402bc1410f05010e27a91010eea1e0a01ec5a30f0500861798782803b008401e84db003900f603f81130e764f24154803d0492010a01ec73b002e003c00a81f100fe015c010803d0b9a071202bc113061a1cec9b4403d804201fc089873b27920aa40078029002e130400a81f108fa02fc18680891e16010c12793f92b5a092ca27805f054e00f491f805700f9022639d8017001e00540f8819f02264f2423e82a900fe008418680f30112022c06d87810ef232f2045c66109820054a1a944f055e409c16a820c8113003c00b84c102261cec9e482a905f200540f8830d249a022c75580888117003c00b82a925ea0fa2044c73b002e003c00a81f1033e044c9e4847d07ba50d423293f9055e09343b590f3016a17243c1407f804200a407984db0502119403f82531e1626da03fc30d005203cc14081130e764f242608017001e00540f8847d045e0d340cf8eab04be28cc8b2407d8ffa0bfc03e404389820c34320853e8043005400b94691d963ea402180210242044c05b832109be41c41aa82a919fe04f409f81051ab204cc63f4043801e005403f402186aa07ac010830d022642b429f8017001e2a8400a873b279207c423e863303c2067cac48089015e0992010c30d022642b40f58015002e51a409080bf098202dc19084df0a76533429e813d027e3b2c21a8b4b0c0625640108c6118e631a408287bd0f4a50cc62b905908924184152856f06ea02443b581fa804310d405f8113016e0c8426f802101161dc402187970f321eec3d2810519da3384a198caa811707ac5a58603061a044c856801512b217d405f80b70642416483082a5051e0dd404581fb0ed607441c2808c8123326c6498c99192a31a401585551839023601081f70fba1f7c3dd879902020fd4021408b8642375c6a18c89060e342a03fc3e10c0a2052028c59b005200e4275812d00a101f6632812919f101ee3288b1880f301e494080df00f212b4940407991e6149c586407780520d8203ac02b0e85001e1ab80290a6e001a039d25b05ba0f2a017c02f12a101ae0658220809717a4265403f8ab62d32012ca731626009458d932f062a008c9d3402593ca0c24333872f270200942f1900d26e601242bf945118a100961ab858f0efa199c3bf83c900d6430c308803f004a012c2eb834f0b3d00fe01f86672186) (ReplayFast.packedGroup 6 0x12e400780e9003500260048397161200342fa94a1231657bc9b7899d2aca2c52008c4b70d2a4efc074939080130a3c1d44005860a0006008800101d2037c004800301d60054009800528ea0e8403b8c8f1bee48fc44281291e7635c2002c4b50026137406b800101d2037c0048003000a0ecc3c6870906e23b6c862401381ae000407480df0006005c00280130bde553413e909f13aa0eec1b98fc323e9004e0088012802f14d4008800900061e0caa98adc802b3ac402680a102e9004692d80df000612d439685372b520ecc06b80eb000203a400d8005105e44f4adb8053289201ca000c0df000612d48c980e901ae05c400085370e5a496c28a83b3003620bc02c400181d6035c074800900060044000899129be00540068a16802b03a406b89910e6e037c8c98155029a4e449ef83fd0a6a136c25f4001802a2b6c00080090f05005600a800102de037c001919309b6005c3358bbf02c223ca00bc4db002a05bc06b80e901be000c8c983db040201fc1e0401581be000c03b4011800200243c180d701d240a400080eb02de037c0019193001214d456d94bd002209f413d83130036022c16686a1132d004606f8003232614d40b794bd01ae03a48148171096a0abc3458805241644842888f33291a1654048400185e6035c075817101d2037c004800300220abc00d90dd0f021df402780770002486c00b8a4900290006075817101ae004415780030efa037c0278009051e000400bc27d15b9000606f877d00ee1e0486e80e901ae006c075816f02e2464c00a836d0d420b640008017186e1b847374017801a01dc36880170032348c1928a86803300341a340179a32330c6fa8de11ae237f40bd808f0572119c7894015801a5324a388b870d4201146fe40098012007406f80150006005c00c8733005212d407480d7003e006c417922a8013007400a8003002e006439984b501d2490406b801b105e0e8c004401d802e4dda00cc02900b9005e00a827d29c61ddc3bd8733000612d400b807d06a60a74753803917da038427590d70ed6007460a4017802a09f400b909f06e61c34aed4017802a005c9e9800f0ef61de4250877729c611045df866b0006037c03b8029051e464c0a680190e1a01ac0e7907b2a9a01c41da87671d0a016c6664019802e005425a85490dfd005e00a94e30006068400b853900323b047218140803b09f498e909f06e60c441cc8116803314e408e8446802f1ccc25a801503423a9c00b92410b7e505a00bc01504fa12d426e87f50632466438683b52a9900563bb80138006242a008cf750565003e00c80098be209ec044400580364e44a4c40038012000c007808d00861cec25a812b011a004c0078003000a2b6c01f81eb230e17645898b1b0056214a004c003040e08bc046873b0006004c0088015022614fc88580d7003a093c56d800907fe1adc01e92e480131cec0468113069a14fc0028adb038a000c25a800f049213748c3824f017e17648748ea703d6004c0218321002e1e0c0048021054e45cc0209096804302fc05b8613051e0dd4010889704665582010c6d109be4c3465e844d0dce008467b8d3719b900860108c7d18da31d463782e318e100860108d5d1ac6357c15f8f788043008411187ed0fd61f043ff810919d6025c173402185720b1c6b740178006010c028839b212e017c0684015811a5752008c4b5011a43a439d8003000a003c00990c907d200fc417800f011a461c2ec800303d6004c06c80d7265600ac42989768013051c76c821316d10016046880f237212d4320875e800700142a08002800b0014001800f1fae2bba002c003021e15041ef802e8007000c007803321ca004c98380568007003c04680430e7612d48c3800500063c1c17d4003800a000c00d80d70609000e00180110e7602341a69187000a003c25a85ed227a100c15880870102021401b8141200d000e008873b011a0d348c38005005e2b6c0078013008612d460a819f0ed61e0c0048015227a0ac415682cf1f4e000a004c09f0be500160469187002201fc01780430e76006400b83ab0bd60efc60a8021069a067c3b58003000a45cc7b482ac800b1cec046834d07220d8c56d8013182a1dac3c186d1008600240cf832109be0a3c0b287e308b211cc4c682f3055a00140188f770076351c69e88c91a8900ee63b803b1e260ae415e8d408077319c62d817b009634ba018c03b18ee00c46738c67008e2324672404798ba540466f403b9a2e34446898cfd118e340a018cc771e260ae415e8d0880430234008873b00fe461c1df8c15234600640178adb001e004c021832109be0a3c0148aff02ca4eec01083631d3a00ec8a6940b00b605cc0188375237630349318f77232e0cc46918ced1a1a28ec68d403b81360ac2018c4df1f5a46ec79f85ad066226346a78c691a9a352c52d8d32804308ac63182d300b60ab44b58020805f023439d84b509b61454a7883b32272007625a91870462572c00e4011801e023439d84b50226004401d8f7f07d2006c89e95b700520252008c0670226010c39d84b5005e004426e875d26ba000a008c011045100be046918700ce0194089800f008600bc80d841101de253401982b104ea0acc56d81150026010c25a84dd09f200c4abc931f237a1e0c19e86b705e900c69148005214d00be04691870226))) (q (ReplayFast.packedGroup 5 0x29bc5888005162a00a450f8001045e000c331847f01f63e241e2838700122c34102806d12e90026000822f0006198c94e854280030c1400680030e5600a44f8800b1616000458991f90cb6178402483db06f22adc14490d703ae083a000c029143e002c5858a73005227c417e8011163a1c8458880030efa2c640048b1700c617743498001161a15dc38f917f119e102c457914d0f110026006800b161600a44f88a73162200442f48009161e42ac000954d161a102c06f805511e5002e01489f114e62c440088b1d001a03b40058b1321560bf43908013100e0072009c01910d2225400f8b0f095e004c977914910220e1c2058145110221241b992bd002e099c58b85ff229e0f1c9dd8b08803f000c3be80cf163200b458b401da156213400b9354803317642ee8b17019e4fccaa68b0f0d1e102c9a640178992000c8698b0d06be23cc295915509a62c3ca5085f90efa033c5848b19004e2c5a005c0ed099200a44f88011163a0034001865b0bc242ac001877d1632002c220801b214a42dc86d40138aea004a006cb15000b0c1400a8005001a006458b400d80061dfc00280151632005c006801b962e2c3c5028b10801b00542508b19001a000c00880050c2600541e486c51c321d3c72483a9002a001403d8b1304224ac40b48a1e80332c6400b83a900162c4c03d8026800b001400bc0111639001600a8b190d2e0ea400c8315000a4b144678a1f2662220c2208b1324f233c42ac400580320c5400b801516321a5c1d480110c260e1c50f85b3000609f416f9077277a4af41b9808305a21c34188830f217e486c0a2921527ca506401a831d17da2c3c2218004803300a44f8401780061dfc58840158efa000a009c4af228900463bb8002801b2c242448b10800b297458640039636001400188b71cc222e444183a900520044182800d1636287c13e8441162600142668013070e55ac8b181eb005617f2002c305001a0ea40148a1f08822c6c00295ee8027016c03084cd0612195c84f8cfb02a240a2006c029002200349984011802217d4537400d8052287c01493a7163600440068003116e398445c8893162e0c2498b87151106044477b88bf0f1e0fb45848b15284a52840ef8b1880232c4c01493a700524cc40118b1a800b2c4c3c08004800700ac3a38079002200a400193a6802300ac3a38a270ef601d438b802b1ec22dec01587471ec2004420681f8802300ac3a38f611269003e547855f10f24212004c1550d2a00441ad80e924be3b42002c5f50e7e0c14006839700120ea4002800f24de513c7eb8add00261294a0c956a802709f495e828d1e661a22007c4bb096e) (q (ReplayFast.packedGroup 2 0x29bc5858009161e0c14009801516320ea400680090002000c1ab8e970a36006c2ba800e8027000c3be802926620ea400080290396287a008c005001600040148a11064217d400187770049002e000806900050026008800100060d5c0018009000201a400485f5000200a41908005004a2842004c0292bae) (ReplayFast.packedGroup 1 0x61dfc0028b15001600240008003001a121c003400d8cc6000a003c357000e3a5a004cb110022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36146 : (runProg 6 (evenMask 217) (s36146,get4 s36146 0) p36146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h64 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s36146 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5348 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1813 u67 67) u100 100),Z5796,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7745 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,(R (R Z5438 u32 32) u96 96),Z1062,Z1062⟩,⟨(R u71 Z2023 71),Z6798,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2761⟩,⟨⟨(R Z514 u3 3),(R (R Z4833 u32 32) u96 96),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u121 Z1265 121),Z5579,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2226,Z7211,Z2226,Z2226⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5649 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2415,Z7456,Z2415,Z2415⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z941 u3 3) u20 20),Z5374,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1903,Z5831,Z1903,Z1903⟩,⟨Z2632,(R Z7766 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3824,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1090 30),Z5474,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2077 u100 100),Z6870,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2839⟩,⟨⟨Z546,Z4859,Z546,Z546⟩,⟨Z1341,(R (R Z5600 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2246,(R Z7255 u28 28),Z2246,Z2246⟩,(R u57 Z3031 57)⟩,⟨⟨Z754,(R (R Z5237 u32 32) u96 96),Z754,Z754⟩,⟨(R Z1601 u96 96),(R (R Z5674 u36 36) u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2443,(R Z7527 u28 28),Z2443,Z2443⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3691,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u84 Z1003 84),Z5394,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5856,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2659,Z7829,Z2659,Z2659⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3863,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u7 Z1143 7),(R (R Z5514 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6988,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2865⟩,⟨⟨(R u74 Z588 74),Z4891,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1387,(R (R Z5617 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2281,Z7331,Z2281,Z2281⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z805 u96 96),(R (R Z5255 u36 36) u100 100),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1703 65),(R (R Z5694 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7592 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3427⟩⟩,⟨⟨⟨Z290,Z3729,Z290,Z290⟩,⟨(R u84 Z1020 84),Z5412,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u84 Z2699 84)⟩,⟨⟨(R u74 Z480 74),(R (R Z4787 u36 36) u100 100),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1182,(R (R Z5531 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2194,(R Z7178 u28 28),Z2194,Z2194⟩,(R u128 Z2909 128)⟩,⟨⟨(R Z650 u69 69),(R (R Z4981 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1443 u96 96),(R (R Z5633 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2332,(R Z7413 u28 28),Z2332,Z2332⟩,(R u128 Z3242 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z5314 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z5753,Z1757,Z1757⟩,⟨(R u121 Z2535 121),(R Z7688 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R (R Z5353 u36 36) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1817 u67 67),Z5806,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7751 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3782,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1072 u69 69),(R (R Z5442 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2044,(R Z6819 u28 28),Z2044,Z2044⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R Z519 u3 3),(R (R Z4837 u32 32) u96 96),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,Z7226,Z2233,Z2233⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z723 7),Z5211,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,(R (R Z5655 u36 36) u100 100),Z1566,Z1566⟩,⟨Z2426,Z7472,Z2426,Z2426⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z5379,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1914,Z5837,Z1914,Z1914⟩,⟨Z2642,Z7772,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z365 71),Z3829,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,Z5482,Z1114,Z1114⟩,⟨(R Z2082 u100 100),Z6880,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2848⟩,⟨⟨Z564,Z4868,Z564,Z564⟩,⟨(R Z1364 u28 28),(R (R Z5605 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,Z7287,Z2254,Z2254⟩,(R u121 Z3045 121)⟩,⟨⟨Z776,(R (R Z5241 u32 32) u96 96),Z776,Z776⟩,⟨Z1605,(R (R Z5679 u36 36) u100 100),Z1605,Z1605⟩,⟨Z2449,Z7553,Z2449,Z2449⟩,Z3376⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3707,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1007 84),Z5399,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨Z2663,Z7848,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R (R Z5518 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z6997 u28 28),Z2136,Z2136⟩,Z2874⟩,⟨⟨(R Z621 u5 5),Z4899,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1391,(R (R Z5621 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2291,(R Z7353 u28 28),Z2291,Z2291⟩,(R u128 Z3102 128)⟩,⟨⟨(R Z809 u96 96),Z5279,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1720,(R (R Z5698 u36 36) u100 100),Z1720,Z1720⟩,⟨(R u128 Z2488 128),(R Z7596 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3439⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3737,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1027,Z5416,Z1027,Z1027⟩,⟨(R u7 Z1995 7),(R Z6769 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u84 Z2710 84)⟩,⟨⟨(R u74 Z484 74),(R (R Z4801 u36 36) u100 100),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5548,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2210,Z7189,Z2210,Z2210⟩,(R u128 Z2913 128)⟩,⟨⟨(R u30 Z655 30),(R (R Z4985 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1485,(R (R Z5637 u32 32) u96 96),Z1485,Z1485⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7434 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u128 Z3246 128)⟩,⟨⟨Z859,Z5325,Z859,Z859⟩,⟨(R Z1761 u100 100),Z5768,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2544 121),(R Z7696 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R (R Z5358 u36 36) u100 100),Z908,Z908⟩,⟨Z1888,Z5815,Z1888,Z1888⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7757 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3801,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R Z5446 u36 36) u100 100),Z1077,Z1077⟩,⟨Z2054,(R Z6841 u28 28),Z2054,Z2054⟩,Z2826⟩,⟨⟨Z532,(R (R Z4841 u36 36) u100 100),Z532,Z532⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z7240,Z2237,Z2237⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z739 71),Z5216,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R (R Z5665 u36 36) u100 100),Z1590,Z1590⟩,⟨Z2432,Z7484,Z2432,Z2432⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z5383,Z958,Z958⟩,⟨(R Z1922 u69 69),Z5844,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2647,Z7790,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z369 71),Z3837,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5491,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),Z6942,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2853⟩,⟨⟨(R u74 Z574 74),Z4876,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1372,(R (R Z5609 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2264 u36 36),Z7294,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z783 u32 32),(R (R Z5245 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1672 1),(R (R Z5684 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2453,(R Z7568 u28 28),Z2453,Z2453⟩,Z3384⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3713,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1012 84),Z5403,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1973 u118 118),Z5869,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2667⟩,⟨⟨(R u74 Z469 74),Z3883,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u71 Z1165 71),(R (R Z5522 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z7005,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z2878⟩,⟨⟨Z631,Z4943,Z631,Z631⟩,⟨Z1423,(R (R Z5625 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2295,(R Z7358 u28 28),Z2295,Z2295⟩,Z3117⟩,⟨⟨(R u1 Z817 1),Z5293,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),(R (R Z5702 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2498,Z7628,Z2498,Z2498⟩,Z3446⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3753,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1049 u5 5),Z5426,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u71 Z2010 71),Z6782,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2735⟩,⟨⟨(R u74 Z488 74),(R (R Z4814 u36 36) u100 100),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u84 Z1220 84),Z5555,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2217,Z7195,Z2217,Z2217⟩,Z2923⟩,⟨⟨(R u74 Z683 74),(R (R Z4989 u32 32) u96 96),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5641 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2401,(R Z7444 u28 28),Z2401,Z2401⟩,Z3256⟩,⟨⟨Z883,(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),Z883,Z883⟩,⟨(R (R Z1787 u3 3) u36 36),Z5778,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u121 Z2551 121),Z7729,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5362 u36 36) u100 100),Z917,Z917⟩,⟨Z1898,Z5819,Z1898,Z1898⟩,⟨Z2622,(R Z7762 u28 28),Z2622,Z2622⟩⟩,⟨⟨(R u7 Z341 7),Z3808,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R (R Z5451 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2059,(R Z6845 u28 28),Z2059,Z2059⟩,Z2832⟩,⟨⟨(R Z541 u67 67),(R (R Z4846 u36 36) u100 100),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u74 Z1317 74),(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2241,(R Z7248 u28 28),Z2241,Z2241⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z746 71),(R (R Z5223 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1595,(R (R Z5670 u36 36) u100 100),Z1595,Z1595⟩,⟨Z2438,(R Z7502 u28 28),Z2438,Z2438⟩,Z3352⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3675,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z999 84),Z5389,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z5849,Z1928,Z1928⟩,⟨Z2655,Z7808,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R (R Z5510 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6967,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2858⟩,⟨⟨(R u74 Z583 74),Z4884,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1379,(R (R Z5613 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2272,Z7306,Z2272,Z2272⟩,(R u121 Z3059 121)⟩,⟨⟨Z795,(R (R Z5250 u36 36) u100 100),Z795,Z795⟩,⟨(R u65 Z1695 65),(R (R Z5689 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R Z7588 u28 28),Z2463,Z2463⟩,Z3390⟩⟩,⟨⟨⟨Z286,Z3719,Z286,Z286⟩,⟨(R u84 Z1016 84),Z5408,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1977,Z6727,Z1977,Z1977⟩,Z2693⟩,⟨⟨(R u74 Z476 74),(R (R Z4771 u32 32) u96 96),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u71 Z1172 71),(R (R Z5526 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u74 Z2171 74),Z7032,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z644,(R (R Z4966 u32 32) u96 96),Z644,Z644⟩,⟨Z1430,(R (R Z5629 u32 32) u96 96),Z1430,Z1430⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7401 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z843 65),Z5304,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R (R Z5706 u36 36) u100 100),Z1744,Z1744⟩,⟨Z2507,(R Z7648 u28 28),Z2507,Z2507⟩,Z3472⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3759,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,(R (R Z5434 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z6789,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u74 Z492 74),(R (R Z4829 u32 32) u96 96),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1232 u96 96),Z5563,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2222,Z7200,Z2222,Z2222⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z707 7),(R (R Z4997 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5645 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,(R Z7449 u28 28),Z2408,Z2408⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R Z888 u20 20),(R (R Z5344 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1802,Z5791,Z1802,Z1802⟩,⟨Z2576,(R Z7738 u28 28),Z2576,Z2576⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,(R (R Z5349 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1814 u67 67) u100 100),Z5797,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2589,(R Z7746 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z330 71),Z3776,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,(R (R Z5439 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2024,Z6802,Z2024,Z2024⟩,Z2764⟩,⟨⟨(R Z515 u3 3),(R (R Z4834 u32 32) u96 96),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u121 Z1268 121),Z5582,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z7216,Z2228,Z2228⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z719 7),Z5202,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5650 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2418,Z7457,Z2418,Z2418⟩,(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z5375,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1905,Z5833,Z1905,Z1905⟩,⟨Z2634,(R Z7767 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z362 71),Z3825,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z5476,Z1103,Z1103⟩,⟨(R Z2078 u100 100),Z6874,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2840⟩,⟨⟨Z551,Z4862,Z551,Z551⟩,⟨Z1353,(R (R Z5601 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2248,(R Z7256 u28 28),Z2248,Z2248⟩,(R u57 Z3032 57)⟩,⟨⟨Z758,(R (R Z5238 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1602 u96 96),(R (R Z5675 u36 36) u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2444,(R Z7528 u28 28),Z2444,Z2444⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3692,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u84 Z1004 84),Z5395,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5858,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2660,Z7830,Z2660,Z2660⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3864,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u7 Z1145 7),(R (R Z5515 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z6992 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2866⟩,⟨⟨Z597,Z4893,Z597,Z597⟩,⟨Z1388,(R (R Z5618 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2284,(R Z7333 u28 28),Z2284,Z2284⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z806,(R (R Z5256 u36 36) u100 100),Z806,Z806⟩,⟨(R u65 Z1704 65),(R (R Z5695 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,(R Z7593 u28 28),Z2485,Z2485⟩,Z3428⟩⟩,⟨⟨⟨Z291,Z3732,Z291,Z291⟩,⟨(R u84 Z1021 84),Z5413,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1990 7),Z6760,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u74 Z481 74),Z4792,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1198,Z5532,Z1198,Z1198⟩,⟨Z2198,Z7179,Z2198,Z2198⟩,Z2910⟩,⟨⟨(R Z651 u69 69),(R (R Z4982 u32 32) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1447,(R (R Z5634 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2334,Z7415,Z2334,Z2334⟩,(R u128 Z3243 128)⟩,⟨⟨(R u65 Z853 65),Z5318,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨(R u121 Z2538 121),(R Z7692 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R (R Z5354 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z5807,Z1871,Z1871⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7752 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,⟨(R Z1074 u69 69),(R (R Z5443 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2050,Z6830,Z2050,Z2050⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z522,(R (R Z4838 u36 36) u100 100),Z522,Z522⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,(R Z7228 u28 28),Z2234,Z2234⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z725 7),Z5213,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1571,(R (R Z5661 u36 36) u100 100),Z1571,Z1571⟩,⟨Z2428,Z7477,Z2428,Z2428⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5380,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1919 u69 69),Z5840,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2644,Z7778,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z366 71),Z3830,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),Z5484,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z6907 u28 28),Z2083,Z2083⟩,Z2849⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4869,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1367,(R (R Z5606 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2255,Z7288,Z2255,Z2255⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z779 u32 32),(R (R Z5242 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1659,(R (R Z5680 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2450,Z7561,Z2450,Z2450⟩,Z3378⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3708,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1008 84),Z5400,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1963,Z5865,Z1963,Z1963⟩,⟨Z2664,Z7849,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z430 65),Z3880,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R (R Z5519 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6998 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z2875⟩,⟨⟨(R Z623 u5 5),Z4901,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1392,(R (R Z5622 u32 32) u96 96),Z1392,Z1392⟩,⟨(R Z2292 u100 100),(R Z7354 u28 28),(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u128 Z3103 128)⟩,⟨⟨(R Z810 u96 96),Z5280,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1729,(R (R Z5699 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2489,Z7608,Z2489,Z2489⟩,Z3441⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3738,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1032,Z5417,Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6775,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2713 u100 100)⟩,⟨⟨(R u74 Z485 74),Z4806,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u84 Z1209 84),Z5551,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2212,Z7191,Z2212,Z2212⟩,Z2914⟩,⟨⟨(R u30 Z660 30),(R (R Z4986 u32 32) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1487,(R (R Z5638 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R Z2344 u110 110) u125 125),Z7435,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R u128 Z3247 128)⟩,⟨⟨Z864,(R (R Z5327 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1762 u100 100),Z5771,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2547 121),Z7714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R (R Z5359 u36 36) u100 100),Z909,Z909⟩,⟨(R Z1893 u5 5),Z5816,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2613,(R Z7759 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z3803,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1078 30),(R (R Z5447 u36 36) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2055 u36 36),(R Z6842 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2827⟩,⟨⟨Z535,(R (R Z4842 u36 36) u100 100),Z535,Z535⟩,⟨Z1282,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z1282,Z1282⟩,⟨Z2238,Z7241,Z2238,Z2238⟩,Z3018⟩,⟨⟨(R u71 Z740 71),Z5219,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R (R Z5666 u36 36) u100 100),Z1591,Z1591⟩,⟨Z2433,Z7485,Z2433,Z2433⟩,Z3339⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3663,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z969 u67 67),Z5384,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1923 u69 69),Z5845,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2649,Z7791,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z370 71),Z3840,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5502,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z6949 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2854⟩,⟨⟨(R u74 Z575 74),Z4881,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1373,(R (R Z5610 u32 32) u96 96),Z1373,Z1373⟩,⟨(R Z2267 u36 36),(R Z7297 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u121 Z3056 121)⟩,⟨⟨Z785,(R (R Z5246 u32 32) u96 96),Z785,Z785⟩,⟨(R u65 Z1689 65),(R (R Z5686 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z7578 u28 28),Z2454,Z2454⟩,Z3385⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3715,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z1013 84),Z5405,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5871,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2668⟩,⟨⟨(R u74 Z470 74),Z3884,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u71 Z1167 71),(R (R Z5523 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z7018,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z2884⟩,⟨⟨Z632,(R (R Z4953 u32 32) u96 96),Z632,Z632⟩,⟨Z1424,(R (R Z5626 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2308,(R Z7359 u28 28),Z2308,Z2308⟩,(R Z3121 u122 122)⟩,⟨⟨(R u1 Z819 1),Z5295,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1736 u36 36),(R (R Z5703 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u128 Z2499 128),(R Z7633 u28 28),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3469⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3754,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1050,(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),Z1050,Z1050⟩,⟨(R u71 Z2012 71),(R Z6783 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2738⟩,⟨⟨(R u74 Z489 74),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1221 84),Z5558,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2219,Z7197,Z2219,Z2219⟩,(R u128 Z2924 128)⟩,⟨⟨(R u74 Z689 74),(R (R Z4990 u32 32) u96 96),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5642 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2402,(R Z7445 u28 28),Z2402,Z2402⟩,Z3257⟩,⟨⟨(R Z885 u20 20),(R (R Z5341 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5779,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2556,(R Z7734 u28 28),Z2556,Z2556⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3620,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z935,Z5363,Z935,Z935⟩,⟨Z1899,Z5820,Z1899,Z1899⟩,⟨Z2623,(R Z7763 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),Z3818,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1084 30),(R (R Z5452 u36 36) u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2070,(R Z6846 u28 28),Z2070,Z2070⟩,Z2834⟩,⟨⟨(R Z543 u67 67),(R (R Z4847 u36 36) u100 100),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u74 Z1322 74),(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2242,(R Z7252 u28 28),Z2242,Z2242⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z748 71),Z5228,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1597,(R (R Z5671 u36 36) u100 100),Z1597,Z1597⟩,⟨Z2439,Z7508,Z2439,Z2439⟩,Z3353⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3677,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1000 84),Z5390,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1931,Z5850,Z1931,Z1931⟩,⟨Z2656,Z7812,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z404 1),Z3860,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1137 7),(R (R Z5511 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z6972 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2862⟩,⟨⟨(R u74 Z584 74),Z4886,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1381,(R (R Z5614 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2275,Z7316,Z2275,Z2275⟩,(R u121 Z3060 121)⟩,⟨⟨Z797,(R (R Z5252 u36 36) u100 100),Z797,Z797⟩,⟨(R u65 Z1698 65),(R (R Z5691 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z7589 u28 28),Z2472,Z2472⟩,Z3422⟩⟩,⟨⟨⟨Z287,Z3722,Z287,Z287⟩,⟨(R u84 Z1017 84),Z5409,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),Z6748,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2694⟩,⟨⟨(R u74 Z477 74),(R (R Z4772 u36 36) u100 100),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u71 Z1174 71),(R (R Z5528 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u74 Z2177 74),Z7033,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z646 u69 69),Z4970,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1434 84),(R (R Z5630 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7407,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z845 65),Z5306,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R (R Z5707 u36 36) u100 100),Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z7650 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3760,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1056,(R (R Z5435 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z6791,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z493,(R (R Z4830 u32 32) u96 96),Z493,Z493⟩,⟨Z1235,Z5564,Z1235,Z1235⟩,⟨Z2223,Z7201,Z2223,Z2223⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z710 7),(R (R Z5000 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5646 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2411,(R Z7450 u28 28),Z2411,Z2411⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u84 Z891 84),(R (R Z5345 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1803,Z5792,Z1803,Z1803⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7739 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R Z5350 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5799,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2596,(R Z7747 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z331 71),Z3778,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,(R (R Z5440 u32 32) u96 96),Z1067,Z1067⟩,⟨Z2030,(R Z6808 u28 28),Z2030,Z2030⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R Z517 u3 3),(R (R Z4835 u32 32) u96 96),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u121 Z1270 121),Z5583,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z7217 u28 28),Z2230,Z2230⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z720 7),Z5207,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5651 u32 32) u96 96),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2423,Z7458,Z2423,Z2423⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z944 84),Z5377,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1908,Z5834,Z1908,Z1908⟩,⟨Z2635,(R Z7768 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z363 71),Z3826,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,Z5478,Z1105,Z1105⟩,⟨(R Z2079 u100 100),Z6878,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2842⟩,⟨⟨Z553,Z4865,Z553,Z553⟩,⟨Z1358,(R (R Z5603 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2249,Z7261,Z2249,Z2249⟩,(R u57 Z3033 57)⟩,⟨⟨Z765,(R (R Z5239 u32 32) u96 96),Z765,Z765⟩,⟨(R Z1603 u96 96),(R (R Z5677 u36 36) u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2446,Z7535,Z2446,Z2446⟩,Z3373⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3694,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z1005 84),Z5396,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1951,Z5861,Z1951,Z1951⟩,⟨Z2661,Z7831,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R (R Z5516 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6994 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2872⟩,⟨⟨Z599,Z4896,Z599,Z599⟩,⟨Z1389,(R (R Z5619 u32 32) u96 96),Z1389,Z1389⟩,⟨(R Z2289 u100 100),Z7346,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z807 u96 96),(R (R Z5257 u36 36) u100 100),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1706,(R (R Z5696 u36 36) u100 100),Z1706,Z1706⟩,⟨(R u128 Z2486 128),(R Z7594 u28 28),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3430⟩⟩,⟨⟨⟨Z292,Z3733,Z292,Z292⟩,⟨(R u84 Z1022 84),Z5414,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1992 7),Z6762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u84 Z2705 84)⟩,⟨⟨(R u74 Z482 74),Z4795,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5534,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2200,Z7181,Z2200,Z2200⟩,Z2911⟩,⟨⟨Z652,(R (R Z4983 u32 32) u96 96),Z652,Z652⟩,⟨Z1461,(R (R Z5635 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2336,Z7418,Z2336,Z2336⟩,(R u128 Z3244 128)⟩,⟨⟨(R u65 Z854 65),Z5320,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u100 100),Z5759,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2541 121),(R Z7693 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3575,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z905 84),(R (R Z5356 u36 36) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,Z5808,Z1879,Z1879⟩,⟨(R Z2610 u122 122),(R Z7753 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3786,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1075 u69 69),(R (R Z5444 u36 36) u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2052 u36 36),Z6835,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z2771 u125 125)⟩,⟨⟨Z525,(R (R Z4839 u36 36) u100 100),Z525,Z525⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,(R Z7238 u28 28),Z2235,Z2235⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z733 71),Z5214,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1572,(R (R Z5663 u36 36) u100 100),Z1572,Z1572⟩,⟨Z2429,Z7479,Z2429,Z2429⟩,Z3328⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3649,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z950 84),Z5381,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1920 u69 69),Z5841,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2645,Z7787,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z367 71),Z3833,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5485,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z6913,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2850⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4874,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1369,(R (R Z5607 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2258,Z7289,Z2258,Z2258⟩,(R u121 Z3047 121)⟩,⟨⟨Z780,(R (R Z5243 u32 32) u96 96),Z780,Z780⟩,⟨(R u1 Z1663 1),(R (R Z5681 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2451,Z7562,Z2451,Z2451⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3710,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u84 Z1010 84),Z5401,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5866,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2665,Z7850,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R (R Z5520 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z6999 u28 28),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z2876⟩,⟨⟨Z628,(R (R Z4924 u32 32) u96 96),Z628,Z628⟩,⟨Z1393,(R (R Z5623 u32 32) u96 96),Z1393,Z1393⟩,⟨(R Z2293 u100 100),(R Z7355 u28 28),(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u128 Z3114 128)⟩,⟨⟨Z811,Z5282,Z811,Z811⟩,⟨Z1732,(R (R Z5700 u36 36) u100 100),Z1732,Z1732⟩,⟨(R u128 Z2490 128),Z7624,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3443⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3739,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1044 u5 5),(R (R Z5418 u32 32) u96 96),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1997 7),Z6780,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2719⟩,⟨⟨(R u74 Z486 74),Z4811,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1212,Z5552,Z1212,Z1212⟩,⟨Z2214,(R Z7192 u28 28),Z2214,Z2214⟩,(R u128 Z2921 128)⟩,⟨⟨(R u30 Z666 30),(R (R Z4987 u32 32) u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1490,(R (R Z5639 u32 32) u96 96),Z1490,Z1490⟩,⟨(R (R Z2345 u110 110) u125 125),Z7440,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3254⟩,⟨⟨Z871,(R (R Z5328 u36 36) u100 100),Z871,Z871⟩,⟨(R Z1764 u100 100),Z5772,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2548 121),Z7719,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3608,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R (R Z5360 u36 36) u100 100),Z910,Z910⟩,⟨(R Z1894 u5 5),Z5817,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2619,(R Z7760 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z3805,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R (R Z5448 u36 36) u100 100),Z1079,Z1079⟩,⟨(R Z2056 u36 36),(R Z6843 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2829⟩,⟨⟨Z538,(R (R Z4843 u36 36) u100 100),Z538,Z538⟩,⟨Z1288,(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),Z1288,Z1288⟩,⟨Z2239,Z7244,Z2239,Z2239⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z742 71),Z5221,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1592,(R (R Z5668 u36 36) u100 100),Z1592,Z1592⟩,⟨Z2434,(R Z7491 u28 28),Z2434,Z2434⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5386,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,Z5846,Z1924,Z1924⟩,⟨Z2651,Z7792,Z2651,Z2651⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨Z1129,Z5505,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6955,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2855⟩,⟨⟨(R u74 Z576 74),Z4882,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1374,(R (R Z5611 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2269,Z7298,Z2269,Z2269⟩,(R u121 Z3057 121)⟩,⟨⟨Z788,(R (R Z5248 u36 36) u100 100),Z788,Z788⟩,⟨(R u65 Z1692 65),(R (R Z5687 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z7584,Z2459,Z2459⟩,Z3386⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3716,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z1014 84),Z5406,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5872,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2671⟩,⟨⟨(R u74 Z472 74),Z3885,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u71 Z1169 71),(R (R Z5524 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,Z7027,Z2164,Z2164⟩,Z2888⟩,⟨⟨Z635,Z4961,Z635,Z635⟩,⟨(R u84 Z1428 84),(R (R Z5627 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2310,(R Z7360 u28 28),Z2310,Z2310⟩,Z3211⟩,⟨⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u36 36),(R (R Z5704 u36 36) u100 100),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u128 Z2500 128),Z7639,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3756,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,(R (R Z5432 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z6787,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u74 Z490 74),(R (R Z4827 u32 32) u96 96),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1224,Z5559,Z1224,Z1224⟩,⟨Z2220,Z7198,Z2220,Z2220⟩,(R Z2927 u118 118)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4992 u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5643 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2404,(R Z7446 u28 28),Z2404,Z2404⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z886 u20 20),(R (R Z5342 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5782,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2560,(R Z7735 u28 28),Z2560,Z2560⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R (R Z938 u3 3) u20 20),Z5365,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1900,Z5821,Z1900,Z1900⟩,⟨Z2625,(R Z7764 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z343 7),Z3821,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1087 30),(R (R Z5453 u36 36) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2071,(R Z6847 u28 28),Z2071,Z2071⟩,Z2836⟩,⟨⟨(R Z544 u67 67),(R (R Z4848 u36 36) u100 100),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u74 Z1328 74),(R (R (R (R Z5597 u32 32) u36 36) u96 96) u100 100),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2243,(R Z7253 u28 28),Z2243,Z2243⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1598,(R (R Z5672 u36 36) u100 100),Z1598,Z1598⟩,⟨Z2440,Z7518,Z2440,Z2440⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),Z5391,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,Z5851,Z1937,Z1937⟩,⟨Z2657,Z7814,Z2657,Z2657⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3861,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z1139 7),(R (R Z5512 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z6978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2863⟩,⟨⟨(R u74 Z585 74),Z4887,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1384,(R (R Z5615 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2278,Z7321,Z2278,Z2278⟩,Z3069⟩,⟨⟨Z799,(R (R Z5253 u36 36) u100 100),Z799,Z799⟩,⟨(R u65 Z1700 65),(R (R Z5692 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7590 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3424⟩⟩,⟨⟨⟨Z288,Z3725,Z288,Z288⟩,⟨(R u84 Z1018 84),Z5410,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1984 7),Z6749,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u84 Z2696 84)⟩,⟨⟨(R u74 Z478 74),Z4773,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u71 Z1175 71),(R (R Z5529 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7173,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R Z2903 u64 64)⟩,⟨⟨(R Z647 u69 69),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1435 84),(R (R Z5631 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7411,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z847 65),Z5308,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R Z7651 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3762,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,(R (R Z5436 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u71 Z2021 71),Z6792,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2757⟩,⟨⟨Z503,(R (R Z4831 u32 32) u96 96),Z503,Z503⟩,⟨(R u57 Z1239 57),Z5565,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z7204,Z2224,Z2224⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z713 7),(R (R Z5195 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5647 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2412,(R Z7451 u28 28),Z2412,Z2412⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u84 Z892 84),(R (R Z5346 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1805,Z5793,Z1805,Z1805⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7740 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R (R Z5351 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1816 u67 67) u100 100),Z5800,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2602,(R Z7750 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z332 71),Z3780,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),(R (R Z5441 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2038,Z6814,Z2038,Z2038⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R Z518 u3 3),(R (R Z4836 u32 32) u96 96),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u121 Z1271 121),Z5586,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z7223,Z2232,Z2232⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z5209 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R (R Z5652 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2425,Z7464,Z2425,Z2425⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),Z5378,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1909,Z5836,Z1909,Z1909⟩,⟨Z2640,Z7771,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z364 71),Z3827,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z5480,Z1108,Z1108⟩,⟨(R Z2081 u100 100),Z6879,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2843⟩,⟨⟨Z555,Z4866,Z555,Z555⟩,⟨(R Z1363 u28 28),(R (R Z5604 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2252,Z7283,Z2252,Z2252⟩,(R u57 Z3034 57)⟩,⟨⟨Z771,(R (R Z5240 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1604 u96 96),(R (R Z5678 u36 36) u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2448,Z7548,Z2448,Z2448⟩,Z3375⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z3696,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z1006 84),Z5397,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1954,Z5862,Z1954,Z1954⟩,⟨Z2662,Z7837,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R (R Z5517 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,(R Z6996 u28 28),Z2131,Z2131⟩,Z2873⟩,⟨⟨(R Z620 u5 5),Z4897,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1390,(R (R Z5620 u32 32) u96 96),Z1390,Z1390⟩,⟨(R Z2290 u100 100),Z7352,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z808 u96 96),Z5277,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1712,(R (R Z5697 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2487,(R Z7595 u28 28),Z2487,Z2487⟩,Z3437⟩⟩,⟨⟨⟨Z293,Z3735,Z293,Z293⟩,⟨Z1023,Z5415,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6764,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u84 Z2707 84)⟩,⟨⟨(R u74 Z483 74),(R (R Z4800 u32 32) u96 96),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1205 u20 20),Z5544,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,Z7187,Z2207,Z2207⟩,(R u128 Z2912 128)⟩,⟨⟨Z654,(R (R Z4984 u32 32) u96 96),Z654,Z654⟩,⟨Z1484,(R (R Z5636 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2339,Z7419,Z2339,Z2339⟩,(R u128 Z3245 128)⟩,⟨⟨(R u65 Z856 65),Z5321,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z5761,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2542 121),(R Z7694 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R (R Z5357 u36 36) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,Z5810,Z1885,Z1885⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7755 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3789,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R (R Z5445 u36 36) u100 100),Z1076,Z1076⟩,⟨(R Z2053 u36 36),(R Z6839 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2825⟩,⟨⟨Z529,(R (R Z4840 u36 36) u100 100),Z529,Z529⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z7239,Z2236,Z2236⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z736 71),Z5215,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1579,(R (R Z5664 u36 36) u100 100),Z1579,Z1579⟩,⟨Z2431,Z7483,Z2431,Z2431⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z5382,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1921 u69 69),Z5842,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2646,Z7788,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z368 71),Z3835,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5487,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z6936 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2852⟩,⟨⟨(R u74 Z573 74),Z4875,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1370,(R (R Z5608 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2261,Z7293,Z2261,Z2261⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z782 u32 32),(R (R Z5244 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u1 Z1666 1),(R (R Z5682 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2452,Z7563,Z2452,Z2452⟩,Z3382⟩⟩,⟨⟨⟨Z247,Z3712,Z247,Z247⟩,⟨(R u84 Z1011 84),Z5402,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1972 u110 110),Z5868,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2666,Z7852,Z2666,Z2666⟩⟩,⟨⟨(R u74 Z467 74),Z3882,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u71 Z1163 71),(R (R Z5521 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z7000 u28 28),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,Z2877⟩,⟨⟨Z629,(R (R Z4939 u32 32) u96 96),Z629,Z629⟩,⟨(R u84 Z1422 84),(R (R Z5624 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2294 u100 100),(R Z7356 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u128 Z3115 128)⟩,⟨⟨(R u1 Z814 1),Z5286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),(R (R Z5701 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u128 Z2497 128),Z7627,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3445⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3750,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1046 u5 5),(R (R Z5419 u36 36) u100 100),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u71 Z2007 71),Z6781,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2731⟩,⟨⟨(R u74 Z487 74),(R (R Z4813 u32 32) u96 96),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1215 84),Z5553,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2216,Z7193,Z2216,Z2216⟩,(R u128 Z2922 128)⟩,⟨⟨(R u74 Z679 74),(R (R Z4988 u32 32) u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5640 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7443,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3255⟩,⟨⟨Z882,Z5331,Z882,Z882⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z7727,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R (R Z5361 u36 36) u100 100),Z915,Z915⟩,⟨(R Z1897 u5 5),Z5818,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2620,(R Z7761 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z3806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1081 30),(R (R Z5449 u36 36) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2058,(R Z6844 u28 28),Z2058,Z2058⟩,Z2830⟩,⟨⟨(R Z540 u67 67),(R (R Z4845 u36 36) u100 100),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2240,Z7247,Z2240,Z2240⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z745 71),(R (R Z5222 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1594,(R (R Z5669 u36 36) u100 100),Z1594,Z1594⟩,⟨Z2437,Z7497,Z2437,Z2437⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z5388,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,Z5848,Z1925,Z1925⟩,⟨Z2652,Z7793,Z2652,Z2652⟩⟩,⟨⟨Z387,Z3858,Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z6961 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2857⟩,⟨⟨Z579,Z4883,Z579,Z579⟩,⟨Z1375,(R (R Z5612 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2271,Z7304,Z2271,Z2271⟩,(R u121 Z3058 121)⟩,⟨⟨Z791,(R (R Z5249 u36 36) u100 100),Z791,Z791⟩,⟨(R u65 Z1694 65),(R (R Z5688 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z7587,Z2461,Z2461⟩,Z3388⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3718,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u84 Z1015 84),Z5407,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6721 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2677⟩,⟨⟨(R u74 Z473 74),(R (R Z4738 u32 32) u96 96),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u71 Z1171 71),(R (R Z5525 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u74 Z2166 74),Z7031,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z2897⟩,⟨⟨Z641,Z4963,Z641,Z641⟩,⟨(R u84 Z1429 84),(R (R Z5628 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7392,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3231⟩,⟨⟨(R u65 Z840 65),Z5297,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R (R Z5705 u36 36) u100 100),Z1743,Z1743⟩,⟨(R Z2502 u110 110),(R Z7647 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3757,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R (R Z5433 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u71 Z2016 71),Z6788,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u74 Z491 74),(R (R Z4828 u32 32) u96 96),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1227 84),Z5562,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2221,Z7199,Z2221,Z2221⟩,(R u57 Z2939 57)⟩,⟨⟨Z705,(R (R Z4996 u36 36) u100 100),Z705,Z705⟩,⟨(R Z1499 u125 125),(R (R Z5644 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,(R Z7448 u28 28),Z2407,Z2407⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R Z887 u20 20),(R (R Z5343 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1791 u3 3),Z5790,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2570,(R Z7737 u28 28),Z2570,Z2570⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z5373,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1902,Z5827,Z1902,Z1902⟩,⟨Z2630,(R Z7765 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z344 7),Z3823,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z5462,Z1088,Z1088⟩,⟨Z2072,Z6852,Z2072,Z2072⟩,Z2838⟩,⟨⟨(R Z545 u67 67),Z4857,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5598 u32 32) u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2245,(R Z7254 u28 28),Z2245,Z2245⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z751 71),(R (R Z5236 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u96 96),(R (R Z5673 u36 36) u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2441,(R Z7522 u28 28),Z2441,Z2441⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨(R u84 Z1002 84),Z5393,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5852,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2658,Z7817,Z2658,Z2658⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3862,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z1141 7),(R (R Z5513 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6987,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2864⟩,⟨⟨(R u74 Z587 74),Z4888,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1386,(R (R Z5616 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2280,(R Z7322 u28 28),Z2280,Z2280⟩,Z3071⟩,⟨⟨Z802,(R (R Z5254 u36 36) u100 100),Z802,Z802⟩,⟨(R u65 Z1701 65),(R (R Z5693 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7591 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3425⟩⟩,⟨⟨⟨Z289,Z3727,Z289,Z289⟩,⟨(R u84 Z1019 84),Z5411,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1986 7),Z6753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2697⟩,⟨⟨(R u74 Z479 74),(R (R Z4786 u32 32) u96 96),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1177,(R (R Z5530 u36 36) u100 100),Z1177,Z1177⟩,⟨Z2189,Z7175,Z2189,Z2189⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R Z649 u69 69),(R (R Z4980 u32 32) u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1440 84),(R (R Z5632 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2321 u61 61),Z7412,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z849 65),Z5311,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5743,Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z7686,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3763,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R (R Z5437 u32 32) u96 96),Z1060,Z1060⟩,⟨(R u71 Z2022 71),(R Z6796 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2758⟩,⟨⟨Z509,(R (R Z4832 u32 32) u96 96),Z509,Z509⟩,⟨(R u57 Z1248 57),Z5571,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z7205 u28 28),Z2225,Z2225⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z714 7),(R (R Z5196 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5648 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2413,(R Z7452 u28 28),Z2413,Z2413⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u84 Z894 84),(R (R Z5347 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1808,Z5794,Z1808,Z1808⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7744 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36146 ok36146)
