import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s29070 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 119854284357643) (lf 155659) (lf 155659)) (node (lf 126456052383911) (lf 7822239241346715402292) (lf 126456052383911) (lf 126456052383911)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 7674737355146901635140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 954846689523990552) (lf 1187857) (lf 1187857)) (node (lf 96768634470564) (lf 1026920777310076982) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232641470535) (lf 7674755338759085572108) (lf 52232641470535) (lf 52232641470535)) (lf 3277083)) (node (node (lf 2214797335) (lf 8486529180390187106332) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841255) (lf 8634031101774372962380) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245099727) (lf 7969930271034297679894) (lf 122610245099727) (lf 122610245099727)) (lf 3539285)) (node (node (lf 2080595991) (lf 8634040089182418419752) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 7231799291609604079624) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7674737337554715590692) (lf 1908841) (lf 1908841)) (lf 810733698323546123))) (node (node (node (lf 1613989) (lf 702645109585575960) (lf 1613989) (lf 1613989)) (node (lf 57727649128485) (lf 1026919677798449204) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 5903651734897633214476) (lf 14966972619) (lf 14966972619)) (node (lf 974935) (lf 8560262136579375169606) (lf 974935) (lf 974935))) (node (node (lf 11879587985) (lf 963853890657894424) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8043744286519220420662) (lf 11879702695) (lf 11879702695)) (node (lf 8191327264458147414166) (lf 6051225691885624573972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326247)) (node (node (lf 88520954929289) (lf 7527082322370501181480) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 963886876006727764) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 7674638252865355120666) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 1318945) (lf 8412526040109193527340) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 8560009900915381501960) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801067) (lf 7305793449980110340134) (lf 61030076801067) (lf 61030076801067)) (lf 1035920280117379083))) (node (node (node (lf 106507) (lf 756688307798474776) (lf 106507) (lf 106507)) (node (lf 128104984289445) (lf 8412679166894570913844) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912791199888) (lf 7969732107153134878732) (lf 114912791199888) (lf 114912791199888)) (lf 210014640521278)) (node (node (lf 10182981059645284720658) (lf 7527028272577902870556) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 97318390276241) (lf 8634112154473037873206) (lf 97318390276241) (lf 97318390276241)) (node (lf 103971162662587912732344344) (lf 7969849205141493235732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277113)) (node (node (lf 85232590957989897410068490) (lf 8412535045109425029160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516151) (lf 8486529212276024311894) (lf 516151) (lf 516151)) (node (lf 128108474425541) (lf 7305703374689027883040) (lf 128108474425541) (lf 128108474425541)) (lf 3244399)) (node (node (lf 6644080675) (lf 1026915279751938092) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874249) (lf 7305703361494888349704) (lf 57729796874249) (lf 57729796874249)) (node (lf 925773) (lf 7969930282029413957674) (lf 925773) (lf 925773)) (lf 963870381587218443))) (node (node (node (lf 385041) (lf 8412526029114077249560) (lf 385041) (lf 385041)) (node (lf 102266259734699) (lf 8634112153373526245428) (lf 102266259734699) (lf 102266259734699)) (node (lf 48933972254741) (lf 7969786150348663422988) (lf 48933972254741) (lf 48933972254741)) (lf 3162383)) (node (node (lf 84023517438318590189256710) (lf 8043600157037493141532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187605) (lf 981902372551442504) (lf 3557187605) (lf 3557187605)) (node (lf 122060489244826) (lf 7969741119849947774998) (lf 122060489244826) (lf 122060489244826)) (lf 3260743)) (node (node (lf 1279038238836817932) (lf 7896125290236420390952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 1053967664647323748) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118569510) (lf 8560181050895361425440) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3416479)) (node (node (lf 12148121765) (lf 963864885774172204) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 7674737322161552801800) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 8781623053369664536624) (lf 131407411994799) (lf 131407411994799)) (lf 128649974579211)))) (node (node (node (node (lf 548883) (lf 7516979211) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 8412535051706494795828) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 7010429357724455305228) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7969903274725300846660) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 83570400493592) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 7896125297933001785398) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 8781559983183671934988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3473693)) (node (node (lf 5972893719) (lf 6715389554328785485864) (lf 5972893719) (lf 5972893719)) (node (lf 855784546461073558) (lf 963882477960216652) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610177982622) (lf 6125039693076896153626) (lf 122610177982622) (lf 122610177982622)) (lf 3490135)) (node (node (lf 6375596055) (lf 1035920280117837864) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 8191029983444245594120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 8191327236412815376420) (lf 62129453998121) (lf 62129453998121)) (lf 963856087935844363))) (node (node (node (lf 319495) (lf 6346436649659320827928) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 8412634130898297126964) (lf 3288670217) (lf 3288670217)) (node (lf 16040845519) (lf 6493947545257412608012) (lf 16040845519) (lf 16040845519)) (node (lf 2023639) (lf 8781695123058330501190) (lf 2023639) (lf 2023639))) (node (node (lf 1543675923) (lf 1026904284635856920) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8634040096878999814198) (lf 12819226795) (lf 12819226795)) (node (lf 9076798001593970114710) (lf 6493974571253223391252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244331)) (node (node (lf 119307817394325) (lf 810740298346299432) (lf 119307817394325) (lf 119307817394325)) (node (lf 1414164371814563866) (lf 8486529211176512684116) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913024035) (lf 7969876230037792391194) (lf 6913024035) (lf 6913024035)) (lf 3309923)) (node (node (lf 2214797329) (lf 819749695013699628) (lf 2214797329) (lf 2214797329)) (node (lf 44535120453641) (lf 7674584199774221926408) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 8191246172719034187814) (lf 131407411962027) (lf 131407411962027)) (lf 918828887084204043))) (node (node (node (lf 1155085) (lf 7527046284777389129752) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957412) (lf 981883681256456244) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027423888) (lf 7305658327697637818380) (lf 14027423888) (lf 14027423888)) (lf 3252619)) (node (node (lf 12147957909) (lf 8633832917002489233436) (lf 12147957909) (lf 12147957909)) (node (lf 97318457409680) (lf 8412670162993851039802) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368537) (lf 7674755343157132083220) (lf 14564368537) (lf 14564368537)) (lf 3473723)) (node (node (lf 120409073901723) (lf 7896044225443127574568) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 1053959968065929302) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1044961022799544484) (lf 8560081971703559094304) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375473)) (node (node (lf 29140078370853) (lf 8412634126500250615852) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 7231979435594699227144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 630829) (lf 7969849220534656024624) (lf 630829) (lf 630829)) (lf 100063074762763))) (node (node (node (lf 647179) (lf 6863008534118911098904) (lf 647179) (lf 647179)) (node (lf 128655344124075) (lf 7822257256844736544822) (lf 128655344124075) (lf 128655344124075)) (node (lf 1531272257522401300) (lf 7674701295563557027852) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293455)) (node (node (lf 100615985504407) (lf 981870486714122268) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148162708) (lf 117655261069384) (lf 12148162708) (lf 12148162708)) (node (lf 1826911) (lf 7231979443291280621590) (lf 1826911) (lf 1826911)) (lf 3408201)) (node (node (lf 86322065875085) (lf 8486421100596199784488) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692867) (lf 5903588682303826657288) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777063) (lf 8191327234213792120864) (lf 131407277777063) (lf 131407277777063)) (lf 3441023)) (node (node (lf 1026919682631073957) (lf 1026915279752134700) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 42336231399437) (lf 8781541966586139164680) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344681134) (lf 7674737351848366751806) (lf 131407344681134) (lf 131407344681134)) (lf 1026932871938015243)))) (node (node (node (node (lf 1220745) (lf 1053968763756265483) (lf 1220745) (lf 1220745)) (node (lf 3288670247) (lf 8043618184630142189620) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 7674512144379207122956) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 8191327254005001420868) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 918817894384107544) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 918834387058524214) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881943) (lf 8191327223218675843084) (lf 122610110881943) (lf 122610110881943)) (lf 3178789)) (node (node (lf 48929945329673) (lf 8043555127638289121320) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989974220062870) (lf 8634103159368411021388) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690018337) (lf 6494019610548032061466) (lf 53332690018337) (lf 53332690018337)) (lf 3440987)) (node (node (lf 12819112095) (lf 1026913081534218280) (lf 12819112095) (lf 12819112095)) (node (lf 127008023109831) (lf 6051252706886319079432) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960348811304) (lf 7969786164642314584102) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 1035913683047514123))) (node (node (node (lf 9740061028098951421958) (lf 7527028270378879615000) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 89464347790445215167578120) (lf 8043735278220454035508) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 62127843418185) (lf 8191048000041778364428) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577650871) (lf 8560262142076933308496) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 8486529178191163850776) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 8634058111277509328950) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 8560009907512451268628) (lf 48934106603545) (lf 48934106603545)) (lf 3244337)) (node (node (lf 972861642219094152) (lf 810740299420041256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 1053958868554301524) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772475619) (lf 8781587012478017601562) (lf 15772475619) (lf 15772475619)) (lf 3359079)) (node (node (lf 88521223381137) (lf 8043600165833586163756) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933703852101) (lf 7010510420318724866056) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857656139946) (lf 8560289140584953397286) (lf 130857656139946) (lf 130857656139946)) (lf 1035922479140667403))) (node (node (node (lf 112710479126669) (lf 774702706307989528) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 981883682330198068) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 7010528436916257636364) (lf 5704933443) (lf 5704933443)) (lf 3383707)) (node (node (lf 14295474325) (lf 774704905331245084) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 8486529196882861523002) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 8781695095570539806740) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375425)) (node (node (lf 1286173) (lf 918826688061177896) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 1026940569324912730) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029942616135) (lf 7674701306558673305632) (lf 61029942616135) (lf 61029942616135)) (lf 3391859)) (node (node (lf 10773348923201055662114) (lf 7896161321232462676012) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410416455883) (lf 8191210127429340741640) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 7969876242132420296752) (lf 62129856929839) (lf 62129856929839)) (lf 1026922976333217803))) (node (node (node (lf 81605370723245044590002182) (lf 8043600154838469885976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8412553067204515938358) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761551708308) (lf 7453367388276404027404) (lf 118761551708308) (lf 118761551708308)) (lf 3162391)) (node (node (lf 117658348617879) (lf 918820093407363100) (lf 117658348617879) (lf 117658348617879)) (node (lf 3691405351) (lf 7516979272) (lf 3691405351) (lf 3691405351)) (node (lf 6510338135) (lf 8781505945485701529622) (lf 6510338135) (lf 6510338135)) (lf 3211601)) (node (node (lf 87971467575436) (lf 954855486422417448) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042054213) (lf 8190984947447971807240) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 6494001601647080685604) (lf 131407143297191) (lf 131407143297191)) (lf 702645106632753163)) (node (node (lf 88859811120682653817520134) (lf 8634103141776224976940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 8781587002582412951560) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211025) (lf 8781541996272953114686) (lf 7584211025) (lf 7584211025)) (lf 112157702848523)))) (node (node (node (node (lf 1351821) (lf 6198808653873847435288) (lf 1351821) (lf 1351821)) (node (lf 7046766631) (lf 918833285130944564) (lf 7046766631) (lf 7046766631)) (node (lf 14027448519) (lf 8781316788803793485836) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 8191291226307494019142) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 954846691403137048) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 8412670160794827784246) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 8781695091172493295628) (lf 118211661586583) (lf 118211661586583)) (lf 3211559)) (node (node (lf 5972893705) (lf 8633850937998068514856) (lf 5972893705) (lf 5972893705)) (node (lf 434217) (lf 1053954470507790412) (lf 434217) (lf 434217)) (node (lf 1585320401457315872) (lf 7969759136447480545306) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163)) (node (node (lf 14966579355) (lf 810742495758942252) (lf 14966579355) (lf 14966579355)) (node (lf 126458200178887) (lf 7305631303900850290696) (lf 126458200178887) (lf 126458200178887)) (node (lf 15638241449) (lf 7969849215037097885734) (lf 15638241449) (lf 15638241449)) (lf 810740295393411083))) (node (node (node (lf 79791760605869320014209030) (lf 756688306724732952) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121824393) (lf 8634031088580233429044) (lf 97318121824393) (lf 97318121824393)) (node (lf 101553901283135817486237712) (lf 7010483400919983849484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986864191) (lf 8560289168072744091736) (lf 7986864191) (lf 7986864191))) (node (node (lf 46732801155093) (lf 1053925883205468184) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703085) (lf 100063075106870) (lf 7583703085) (lf 7583703085)) (node (lf 53332287332425) (lf 8560027921910960783380) (lf 53332287332425) (lf 53332287332425)) (lf 3391797)) (node (node (lf 50031738724379) (lf 7822239234749645635624) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 1026938369496318038) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047258149) (lf 7674593220167616217120) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 88521290481808) (lf 8633895976193365557292) (lf 88521290481808) (lf 88521290481808)) (node (lf 48933166948361) (lf 7969741112153366380552) (lf 48933166948361) (lf 48933166948361)) (node (lf 876645) (lf 7674701312056231444522) (lf 876645) (lf 876645)) (lf 981883680853491723))) (node (node (node (lf 13758734477) (lf 7822230218754297856024) (lf 13758734477) (lf 13758734477)) (node (lf 102816082665643) (lf 98963563479092) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698586323) (lf 7969759128750899150860) (lf 14698586323) (lf 14698586323)) (lf 3260681)) (node (node (lf 1237015) (lf 8043591149838238384156) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 116554675683400) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 8191075027137100775446) (lf 122610245066907) (lf 122610245066907)) (lf 3195205)) (node (node (lf 18143888187405) (lf 1026913080728682536) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228259873) (lf 126451354222688) (lf 4228259873) (lf 4228259873)) (node (lf 56631493189671) (lf 7305793446681575456800) (lf 56631493189671) (lf 56631493189671)) (lf 3252619)) (node (node (lf 125905692598437) (lf 954857686519414828) (lf 125905692598437) (lf 125905692598437)) (node (lf 119860593524939) (lf 7969876220142187741192) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449960551) (lf 7969930285327948841008) (lf 7449960551) (lf 7449960551)) (lf 6443040779))) (node (node (node (lf 1433759) (lf 8633895965198249279512) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 954863182198407222) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 7969885229540465754124) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 1253401) (lf 8412679153700431380508) (lf 1253401) (lf 1253401)) (node (lf 3691307031) (lf 126451354222664) (lf 3691307031) (lf 3691307031)) (node (lf 6376087639) (lf 7674737329858134196246) (lf 6376087639) (lf 6376087639)) (lf 3391829)) (node (node (lf 2214846491) (lf 954855487496159272) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 7010429355525432049672) (lf 14295867589) (lf 14295867589)) (node (lf 8781695141208057757862) (lf 7969786163542802956324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1035911484024225803)) (node (node (lf 127005338443943) (lf 1053936878321745964) (lf 127005338443943) (lf 127005338443943)) (node (lf 936861435992506508) (lf 8781695088973470040072) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 8191327250706466537534) (lf 62129856716849) (lf 62129856716849)) (lf 1053959967663112203))))) (node (node (node (node (node (lf 286731) (lf 125351037239307) (lf 286731) (lf 286731)) (node (lf 1035927981531660455) (lf 7896026217641687826484) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436465227) (lf 6124985642184786214924) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488242360368) (lf 7969885260326791331908) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1140957193) (lf 963853888912949272) (lf 1140957193) (lf 1140957193)) (node (lf 96768634470540) (lf 1035927976699035702) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232641372183) (lf 7969903243938975268876) (lf 52232641372183) (lf 52232641372183)) (lf 3375389)) (node (node (lf 48930482233367) (lf 1026906484464451612) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 954875278705459276) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099679) (lf 8560262110191096102934) (lf 122610245099679) (lf 122610245099679)) (lf 3359063)) (node (node (lf 4228112411) (lf 963862686750916648) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 7305586267904576503816) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 7969885242734605287460) (lf 57731273498697) (lf 57731273498697)) (lf 819740897712504843))) (node (node (node (lf 882795696851353736) (lf 8412417942723020161048) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 2751766537) (lf 1053941275965325364) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 6051225687487578062860) (lf 16040714443) (lf 16040714443)) (node (lf 974903) (lf 8781623065464292442182) (lf 974903) (lf 974903))) (node (node (lf 14027071633) (lf 981868288093667352) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 963870382258569270) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061571222) (lf 6125012668180596998164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506473)) (node (node (lf 119307817394327) (lf 7822230227550390878248) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576050203) (lf 1026937269984690260) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 7969786158045244817434) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 2214830105) (lf 8486313016404165951532) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 6125057697579801018376) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7674728331454972461094) (lf 61030076604459) (lf 61030076604459)) (lf 810742494416699403))) (node (node (node (lf 221195) (lf 6641602569237720039448) (lf 221195) (lf 221195)) (node (lf 128104447385737) (lf 8486466143189543338036) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912791199888) (lf 8560027917512914272268) (lf 114912791199888) (lf 114912791199888)) (lf 3162371)) (node (node (lf 10537345173) (lf 7822176177757792567324) (lf 10537345173) (lf 10537345173)) (node (lf 797232803100295312) (lf 1035927977370370102) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384981) (lf 7674728321559367811092) (lf 14564384981) (lf 14564384981)) (lf 3359035)) (node (node (lf 102815008792731) (lf 8486322021404397453352) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 8634103164865969160278) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 7674638256163890004000) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 2886000675) (lf 1035922479140896812) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 7674638242969750470664) (lf 57730333745161) (lf 57730333745161)) (node (lf 925741) (lf 7231979457584931782704) (lf 925741) (lf 925741)) (lf 981884780365135883))) (node (node (node (lf 647185) (lf 8486313005409049673752) (lf 647185) (lf 647185)) (node (lf 128654538801323) (lf 1035926877858742324) (lf 128654538801323) (lf 128654538801323)) (node (lf 1531272257522516036) (lf 8191147079233580695564) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211535)) (node (node (lf 84023517546404981246148614) (lf 8412535038512355262492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557072917) (lf 117654187327560) (lf 3557072917) (lf 3557072917)) (node (lf 122060489179290) (lf 8781397859094644441110) (lf 122060489179290) (lf 122060489179290)) (lf 3293511)) (node (node (lf 1279039888305586188) (lf 8043699242826365239336) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033746499) (lf 1053968764158951526) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 7969930276531855818784) (lf 128108608643271) (lf 128108608643271)) (lf 3359103)) (node (node (lf 125906229502117) (lf 8412697176895033917484) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 7969885227341442498568) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877774) (lf 7305793463174249873470) (lf 131407344877774) (lf 131407344877774)) (lf 7516782599)))) (node (node (node (node (lf 548899) (lf 1035953265466703883) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 8486322028001467220020) (lf 2751782949) (lf 2751782949)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 7969930296323065118788) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 7822338305145354944536) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 8043699250522946633782) (lf 3288719403) (lf 3288719403)) (node (lf 119311441748167) (lf 7969930265536739541004) (lf 119311441748167) (lf 119311441748167)) (lf 3490077)) (node (node (lf 18143619751945) (lf 774711499716657192) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161190) (lf 981896875395989580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610177917086) (lf 6272613645666841002010) (lf 122610177917086) (lf 122610177917086)) (lf 3277145)) (node (node (lf 6375858207) (lf 1053934678895755304) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821732469624815622) (lf 8559964864919107715080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040680) (lf 8560262117887677497380) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 981870486713761803))) (node (node (node (lf 581639) (lf 6641584554839210524696) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 8633995059783214399540) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297862) (lf 7010456379322219577356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023607) (lf 7969930299621600002122) (lf 2023607) (lf 2023607))) (node (node (lf 1812111379) (lf 1035911484024815640) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 963870383332311094) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 7010483405318030360596) (lf 1777753) (lf 1777753)) (lf 3309867)) (node (node (lf 119307817394313) (lf 8412526037910170271784) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276715) (lf 1026937270790029396) (lf 105015911276715) (lf 105015911276715)) (node (lf 106993846205060452603936802) (lf 7969930273233320935450) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3391845)) (node (node (lf 6509830169) (lf 7527091331768779194412) (lf 6509830169) (lf 6509830169)) (node (lf 57730333745223) (lf 7969732104954111623176) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411765419) (lf 7969930279830390702118) (lf 131407411765419) (lf 131407411765419)) (lf 963864884028997643))) (node (node (node (lf 9887652997286160605194) (lf 7822194189957278826520) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1044928033423917192) (lf 8412697181293080428596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 7453232280287582666764) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 14295441557) (lf 756690506821730332) (lf 14295441557) (lf 14295441557)) (node (lf 97318457376912) (lf 954865383100809274) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311374647448) (lf 7969930269934786052116) (lf 119311374647448) (lf 119311374647448)) (lf 3506491)) (node (node (lf 102265185861787) (lf 837761896110571560) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015844192430) (lf 1026940568519573594) (lf 105015844192430) (lf 105015844192430)) (node (lf 125909249589412) (lf 8781442900588476366880) (lf 125909249589412) (lf 125909249589412)) (lf 3482023)) (node (node (lf 55528357437477) (lf 8486421102795223040044) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 7305766411889671651336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 8191210149419573297200) (lf 1957999) (lf 1957999)) (lf 918836583665713163))) (node (node (node (lf 385055) (lf 819738699897421848) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 7896044233139708969014) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 7969849200743446724620) (lf 119311307530437) (lf 119311307530437)) (lf 3326223)) (node (node (lf 118208171548823) (lf 85768350007324) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517749035156) (lf 119853210615880) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690034775) (lf 7305766419586253045782) (lf 53332690034775) (lf 53332690034775)) (lf 3162443)) (node (node (lf 88521223348365) (lf 8633995053186144632872) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021443) (lf 6272523563778688778248) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288199) (lf 8781623044573571514400) (lf 135805324288199) (lf 135805324288199)) (lf 3473791)) (node (node (lf 1368103) (lf 1053936877919010860) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 7969930263337716285448) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 7969885257028256448574) (lf 131407076245678) (lf 131407076245678)) (lf 1035940071326973963)))) (node (node (node (node (lf 1351817) (lf 126451354222603) (lf 1351817) (lf 1351817)) (node (lf 26940786663433) (lf 837768493180338228) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 7969660049559096819724) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 8560262135479863541828) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 7896161310237346398232) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 7896161326730020814902) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415303) (lf 8781623033578455236620) (lf 135804250415303) (lf 135804250415303)) (lf 3195173)) (node (node (lf 2214797321) (lf 774711501327269928) (lf 2214797321) (lf 2214797321)) (node (lf 450613) (lf 1026932872743518284) (lf 450613) (lf 450613)) (node (lf 53332689952801) (lf 7010528444612839030810) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 14966595743) (lf 1035920280788975656) (lf 14966595743) (lf 14966595743)) (node (lf 14362984647) (lf 6125039683181291503624) (lf 14362984647) (lf 14362984647)) (node (lf 15638257893) (lf 8560081975002093977638) (lf 15638257893) (lf 15638257893)) (lf 1053928081825431563))) (node (node (node (lf 9740205143287027277830) (lf 7822176175558769311768) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318121824421) (lf 954862083492184116) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192781) (lf 8781343810401557757964) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023641) (lf 8781623070961850581072) (lf 2023641) (lf 2023641))) (node (node (lf 46732801122323) (lf 8634103130781108699160) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 981884781841825846) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 8781370836397368541204) (lf 53332287348809) (lf 53332287348809)) (lf 3309873)) (node (node (lf 972865490711134344) (lf 6863008542915004121128) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466155454634) (lf 8412697199984778100822) (lf 104466155454634) (lf 104466155454634)) (node (lf 1876069) (lf 8781650062872800903194) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 725166411895472272) (lf 819749696624312364) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 57729796874309) (lf 7231871349203642138632) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857655943338) (lf 8781650069469870669862) (lf 130857655943338) (lf 130857655943338)) (lf 94565516541963))) (node (node (node (lf 112711552868493) (lf 6715425574329711493144) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1026919677798645812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 7231889365801174908940) (lf 5704933395) (lf 5704933395)) (lf 3178761)) (node (node (lf 117110136348821) (lf 6715425576528734748700) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 1026932871938015304) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 7010483406417541988374) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408193)) (node (node (lf 18143888236565) (lf 954855485617012776) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 1035953265466703968) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029942616103) (lf 7969849211738563002400) (lf 61029942616103) (lf 61029942616103)) (lf 3424627)) (node (node (lf 10773348927599102173218) (lf 8412670155297269645356) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 129206509478091) (lf 8560145008904202862600) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 7674737344151785357360) (lf 7584211047) (lf 7584211047)) (lf 1035930175722176523))) (node (node (node (lf 1302673) (lf 819738701508034584) (lf 1302673) (lf 1302673)) (node (lf 3020251149) (lf 8486340043499488362550) (lf 3020251149) (lf 3020251149)) (node (lf 972894631594852500) (lf 7674728317161321299980) (lf 972894631594852500) (lf 972894631594852500)) (lf 3211543)) (node (node (lf 117659959230615) (lf 8412670146501176623132) (lf 117659959230615) (lf 117659959230615)) (node (lf 3691405335) (lf 1035953265466703944) (lf 3691405335) (lf 3691405335)) (node (lf 53332690001951) (lf 7305793441184017317910) (lf 53332690001951) (lf 53332690001951)) (lf 3244369)) (node (node (lf 86321998758028) (lf 8412670153098246389800) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 5534689829625983565832) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7674593222366639472676) (lf 135805189808295) (lf 135805189808295)) (lf 756688302966505483)) (node (node (lf 88859811120685952419553286) (lf 1026915280557473836) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 8191327221019652587528) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210993) (lf 7969930293024530235454) (lf 7584210993) (lf 7584210993)) (lf 1035944469373550603)))) (node (node (node (node (lf 1613965) (lf 6346382606463792283672) (lf 1613965) (lf 1613965)) (node (lf 57727112241161) (lf 954862082686779444) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966989007) (lf 6272568601973985820684) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 8560226107782356140102) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 8043744270026546003992) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 8486457137089800208438) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 5903633724897170210836) (lf 122609976533143) (lf 122609976533143)) (lf 3227943)) (node (node (lf 88520954929301) (lf 774711502401011752) (lf 88520954929301) (lf 88520954929301)) (node (lf 434201) (lf 963886874932985940) (lf 434201) (lf 434201)) (node (lf 1585320401457250336) (lf 8191120065332397817882) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342687)) (node (node (lf 12819095703) (lf 7822230229749414133804) (lf 12819095703) (lf 12819095703)) (node (lf 126458200178887) (lf 7674566185375712411656) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108541542568) (lf 8191210143922015158310) (lf 128108541542568) (lf 128108541542568)) (lf 819747494782369803))) (node (node (node (lf 11342651529) (lf 8412471985918548705304) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289447) (lf 954862084565925940) (lf 128104984289447) (lf 128104984289447)) (node (lf 101553901350691461298487312) (lf 7453205258689818394636) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7449862207) (lf 8781650096957661364312) (lf 7449862207) (lf 7449862207))) (node (node (lf 46732801187861) (lf 6346436651858344083484) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703081) (lf 8486529194683838267446) (lf 7583703081) (lf 7583703081)) (node (lf 53332287332377) (lf 8781388850795878055956) (lf 53332287332377) (lf 53332287332377)) (lf 3506485)) (node (node (lf 50031738740763) (lf 7896026211044618059816) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 1035945568885276758) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 7969741125347505913888) (lf 57731139018789) (lf 57731139018789)) (lf 3342697)) (node (node (lf 88521156264080) (lf 819749697698054188) (lf 88521156264080) (lf 88521156264080)) (node (lf 57729259970569) (lf 8191102041038283653128) (lf 57729259970569) (lf 57729259970569)) (node (lf 876621) (lf 7969849217236121141290) (lf 876621) (lf 876621)) (lf 1035926877187244043))) (node (node (node (lf 112711552966797) (lf 7896017195049270280216) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 8486529193584326639668) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698602707) (lf 8191120057635816423436) (lf 14698602707) (lf 14698602707)) (lf 3293449)) (node (node (lf 47830836387863) (lf 810733701276532764) (lf 47830836387863) (lf 47830836387863)) (node (lf 102266796671155) (lf 1026937269984591944) (lf 102266796671155) (lf 102266796671155)) (node (lf 122610245001371) (lf 8560009908611962896406) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 10477894764999764770828) (lf 1035920280117641256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 401441) (lf 128650377511008) (lf 401441) (lf 401441)) (node (lf 61029808136231) (lf 7674728328156437577760) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 12148088997) (lf 8043744281021662281772) (lf 12148088997) (lf 12148088997)) (node (lf 128656686547147) (lf 8191237149027105013768) (lf 128656686547147) (lf 128656686547147)) (node (lf 7449960527) (lf 8781587024572645507120) (lf 7449960527) (lf 7449960527)) (lf 125351037042695))) (node (node (node (lf 1695903) (lf 819738702581776408) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 963870381587365942) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 8191246158425383026700) (lf 52232775721031) (lf 52232775721031)) (lf 3326231)) (node (node (lf 18143619768341) (lf 963856089681149980) (lf 18143619768341) (lf 18143619768341)) (node (lf 7986405415) (lf 128650377510984) (lf 7986405415) (lf 7986405415)) (node (lf 6376054863) (lf 7969885235038023893014) (lf 6376054863) (lf 6376054863)) (lf 3424597)) (node (node (lf 2214846487) (lf 963862685677174824) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 7969660047360073564168) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 7969849213937586257956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1053925882802143243)) (node (node (lf 127005875314855) (lf 6863008549512073887796) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968260748) (lf 5534689831825006821388) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584161873) (lf 8560262132181328658494) (lf 7584161873) (lf 7584161873)) (lf 117655261069323))))) (node (node (node (node (node (lf 548875) (lf 126450683084811) (lf 548875) (lf 548875)) (node (lf 126456052433063) (lf 8043600170231632674868) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465223) (lf 6272559594774731063308) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 8191246189211708604484) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 83569326751768) (lf 2214731789) (lf 2214731789)) (node (lf 95119165653132) (lf 100063074910262) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038939215151174) (lf 8191264172823892541452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391773)) (node (node (lf 1677910025) (lf 1053928082228723740) (lf 1677910025) (lf 1677910025)) (node (lf 135802505322663) (lf 963882476886474828) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610177982670) (lf 8781623039076013375510) (lf 122610177982670) (lf 122610177982670)) (lf 3408215)) (node (node (lf 6375596059) (lf 8412697174696010661928) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 7674521149379438624776) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243913) (lf 8191246171619522560036) (lf 62129454243913) (lf 62129454243913)) (lf 837755296490422283))) (node (node (node (lf 73735) (lf 8633778871607937433624) (lf 73735) (lf 73735)) (node (lf 7046766629) (lf 98963563282484) (lf 7046766629) (lf 7046766629)) (node (lf 14966972615) (lf 6125012663782550487052) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 8560289158177139441734) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 8412697165899917639704) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8412679167994082541622) (lf 16040468655) (lf 16040468655)) (node (lf 9076770979996205891734) (lf 6051252713483388846100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162411)) (node (node (lf 119307280507017) (lf 7896017203845363302440) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371814629418) (lf 1053958868151566420) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 8191147086930162090010) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 53328528777241) (lf 8633886968994110799916) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852103) (lf 6493992579054663139336) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164155175485482) (lf 7674737338654227218470) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 819749693805658123))) (node (node (node (lf 352267) (lf 6715389545532692463640) (lf 352267) (lf 352267)) (node (lf 128104984289417) (lf 8634040095779488186420) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912791199888) (lf 6272640659568023879692) (lf 114912791199888) (lf 114912791199888)) (lf 3187075)) (node (node (lf 99516339658901) (lf 7895963154052764991516) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318457409704) (lf 1053942375879884854) (lf 97318457409704) (lf 97318457409704)) (node (lf 119311441764505) (lf 8560172037099036901396) (lf 119311441764505) (lf 119311441764505)) (lf 3391803)) (node (node (lf 120407194837147) (lf 8633895973994342301736) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309487) (lf 1026938370301657174) (lf 105015911309487) (lf 105015911309487)) (node (lf 127558718603460) (lf 7969786161343779700768) (lf 127558718603460) (lf 127558718603460)) (lf 3309935)) (node (node (lf 1351717) (lf 1053936877918814252) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 7969786148149640167432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 827469) (lf 7305766433879904206896) (lf 827469) (lf 827469)) (lf 100062001020939))) (node (node (node (lf 253963) (lf 8633886957998994522136) (lf 253963) (lf 253963)) (node (lf 1053944579064430763) (lf 1053941276368257076) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1531272257522515988) (lf 8560081960708442816524) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244303)) (node (node (lf 84023517546408279848181766) (lf 819740901605031964) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387137825643986964) (lf 1026938369496236104) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410617757850) (lf 7010555464011580047382) (lf 120410617757850) (lf 120410617757850)) (lf 3342663)) (node (node (lf 88521223397525) (lf 918826689403387944) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570617411) (lf 5460866824533992112136) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 8560226086891635212320) (lf 128108608643239) (lf 128108608643239)) (lf 3383707)) (node (node (lf 15369347237) (lf 8486484153190006341676) (lf 15369347237) (lf 15369347237)) (node (lf 5436448843) (lf 8191246156226359771144) (lf 5436448843) (lf 5436448843)) (node (lf 131407344877742) (lf 7674728344649111994430) (lf 131407344877742) (lf 131407344877742)) (lf 7516782603)))) (node (node (node (node (lf 9518817198302440800262) (lf 1053967664244621323) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 22542605918217) (lf 8633895980591412068404) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 7305577262904345001996) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 8191291225207982391364) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 918817893310365720) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 918834385984782390) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748119) (lf 8191291194421656813580) (lf 119311441748119) (lf 119311441748119)) (lf 3522845)) (node (node (lf 2214797333) (lf 7822194198753371848744) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974220161174) (lf 1026932871938179148) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609909481630) (lf 7674566195271317061658) (lf 122609909481630) (lf 122609909481630)) (lf 3359067)) (node (node (lf 10805829787) (lf 92366493712424) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 5903651732698609958920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807456308923179341512744) (lf 8781623046772594769956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 85768349646859))) (node (node (node (lf 1122313) (lf 6715371531134182948888) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 918833287546896436) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 7453178237092054122508) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 8191327257303536304202) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 1053925882802733080) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 981884780768084022) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 7674566191972782178324) (lf 53332287348821) (lf 53332287348821)) (lf 3178801)) (node (node (lf 720660063086346376) (lf 8486313014205142695976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276699) (lf 8634112170965712289876) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 8191291202118238208026) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 87046200935750735069642768) (lf 7822239236948668891180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964745) (lf 8191093033839028895752) (lf 48933166964745) (lf 48933166964745)) (node (lf 129207851638955) (lf 8560226090190170095654) (lf 129207851638955) (lf 129207851638955)) (lf 981879282806915083))) (node (node (node (lf 11611021453) (lf 8412490000317058220056) (lf 11611021453) (lf 11611021453)) (node (lf 1044931881915957384) (lf 8486484157588052852788) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5839167571) (lf 8560036924712169029644) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 117110136316053) (lf 6641602571436743295004) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318323159184) (lf 963872582355566650) (lf 97318323159184) (lf 97318323159184)) (node (lf 1794139) (lf 8781587009179482718228) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 119857371906203) (lf 8412553059507934543912) (lf 119857371906203) (lf 119857371906203)) (node (lf 105015844192414) (lf 1035947767908532314) (lf 105015844192414) (lf 105015844192414)) (node (lf 127558718357668) (lf 7231979448788838760480) (lf 127558718357668) (lf 127558718357668)) (lf 3506545)) (node (node (lf 55528894308389) (lf 8633995055385167888428) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 7674701293364533772296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 7305793455477668479024) (lf 62129856929895) (lf 62129856929895)) (lf 963872580610506763))) (node (node (node (lf 647199) (lf 7822239225953552613400) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 8043618185729653817398) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 8191210129628363997196) (lf 119311307415701) (lf 119311307415701)) (lf 3522835)) (node (node (lf 118209782161559) (lf 1026906483658915868) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148048020) (lf 125351037239368) (lf 12148048020) (lf 12148048020)) (node (lf 6510338139) (lf 7969849206241004863510) (lf 6510338139) (lf 6510338139)) (lf 3195211)) (node (node (lf 720662262378037388) (lf 918826690477129768) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 7453115184498247565320) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 8781650066171335786528) (lf 128108608413863) (lf 128108608413863)) (lf 3506559)) (node (node (lf 88858040197222780681601030) (lf 94565516967980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448781) (lf 8191291192222633558024) (lf 5436448781) (lf 5436448781)) (node (lf 1076488969238724782) (lf 8191246185913173721150) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1053954470104891403)))) (node (node (node (node (lf 1613961) (lf 128650377510919) (lf 1613961) (lf 1613961)) (node (lf 57727649128487) (lf 8633913994989921583156) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 8191020978444014092300) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 8781623064364780814404) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 954846690329395224) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 8043735279319965663286) (lf 4228243499) (lf 4228243499)) (node (lf 119311441649815) (lf 8560289126291302236172) (lf 119311441649815) (lf 119311441649815)) (lf 3309861)) (node (node (lf 48930482233353) (lf 8412490009113151242280) (lf 48930482233353) (lf 48930482233353)) (node (lf 450601) (lf 8634112166567665778764) (lf 450601) (lf 450601)) (node (lf 53332287299617) (lf 7453250302382673575962) (lf 53332287299617) (lf 53332287299617)) (lf 3539291)) (node (node (lf 10671579287) (lf 1053934679298490408) (lf 10671579287) (lf 10671579287)) (node (lf 15436726471) (lf 7010483398720960593928) (lf 15436726471) (lf 15436726471)) (node (lf 128108608659625) (lf 7231979452087373643814) (lf 128108608659625) (lf 128108608659625)) (lf 85769423388683))) (node (node (node (lf 9740205152083120300038) (lf 7895963151853741735960) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 92919941079177) (lf 8412670159695316156468) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192777) (lf 6051252709085342334988) (lf 62128917192777) (lf 62128917192777)) (node (lf 1908953) (lf 8781650092559614853200) (lf 1908953) (lf 1908953))) (node (node (lf 29139004497941) (lf 1026904285441196056) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703017) (lf 1026920777310273590) (lf 3288703017) (lf 3288703017)) (node (lf 53332287348761) (lf 7231862348601457147924) (lf 53332287348761) (lf 53332287348761)) (lf 3326257)) (node (node (lf 972865490711117960) (lf 819747495990444072) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155454618) (lf 8486484176279750525014) (lf 104466155454618) (lf 104466155454618)) (node (lf 6778806341) (lf 6125057710773940551712) (lf 6778806341) (lf 6778806341)) (lf 3457383)) (node (node (lf 88521290514584) (lf 8412535047308448284716) (lf 88521290514584) (lf 88521290514584)) (node (lf 44535120437257) (lf 7305658325498614562824) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207784521898) (lf 7969786166841337839658) (lf 129207784521898) (lf 129207784521898)) (lf 819754091852234763))) (node (node (node (lf 11611119757) (lf 810731500642664472) (lf 11611119757) (lf 11611119757)) (node (lf 90068884478223274941366282) (lf 1035926877187604532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 7305676342096147333132) (lf 6107619411) (lf 6107619411)) (lf 3211529)) (node (node (lf 14295670933) (lf 7822230220953321111580) (lf 14295670933) (lf 14295670933)) (node (lf 12282405043) (lf 112157702848584) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224209946) (lf 7231844335302459260950) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 18143888236557) (lf 963862685005971496) (lf 18143888236557) (lf 18143888236557)) (node (lf 516145) (lf 1053967664244621408) (lf 516145) (lf 516145)) (node (lf 57731273252903) (lf 8191210140623480274976) (lf 57731273252903) (lf 57731273252903)) (lf 3506547)) (node (node (lf 99517413531813) (lf 8486457131592242069548) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314784459) (lf 7305793433487435923464) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 7969885249331675054128) (lf 7584211023) (lf 7584211023)) (lf 1053944574500093963))) (node (node (node (lf 1433745) (lf 8412535036313332006936) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 837769593765707830) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112082825364) (lf 7969876222341210996748) (lf 117112082825364) (lf 117112082825364)) (lf 3227927)) (node (node (lf 963870386419859607) (lf 954848890426392604) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309031) (lf 125351842578504) (lf 4228309031) (lf 4228309031)) (node (lf 6510338127) (lf 7674728322658879438870) (lf 6510338127) (lf 6510338127)) (lf 3342673)) (node (node (lf 87971467526284) (lf 8486457129393218813992) (lf 87971467526284) (lf 87971467526284)) (node (lf 11953940561512800755778) (lf 5682263782215928414216) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9076870068535266394310) (lf 8191102056431446442020) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 774702701744422923)) (node (node (lf 88859811120685952352403462) (lf 8634112148975479734316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 8560262102494514708488) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 8191291221909447508030) (lf 62129856913489) (lf 62129856913489)) (lf 1053958868151468043)))) (node (node (node (node (lf 1351829) (lf 6641530511643681980440) (lf 1351829) (lf 1351829)) (node (lf 3288670245) (lf 963869282075738164) (lf 3288670245) (lf 3288670245)) (node (lf 16040730831) (lf 7010438364923710062604) (lf 16040730831) (lf 16040730831)) (node (lf 135255098540210) (lf 8781587036667273412678) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456905) (lf 963853889584152600) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8634031089679745056822) (lf 7449600047) (lf 7449600047)) (node (lf 135804116066455) (lf 7010438369321756573716) (lf 135804116066455) (lf 135804116066455)) (lf 3260711)) (node (node (lf 84122774184073) (lf 6715425583125804515368) (lf 84122774184073) (lf 84122774184073)) (node (lf 335897) (lf 8412679184486756958292) (lf 335897) (lf 335897)) (node (lf 12986944728738332016672) (lf 8560054946807259938842) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375457)) (node (node (lf 14966579351) (lf 7896017206044386557996) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 7969714090555602108424) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 8560145025396877279270) (lf 1925227) (lf 1925227)) (lf 837761893560287243))) (node (node (node (lf 92919001391241) (lf 8486258962213521129496) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 8043744285419708792884) (lf 128104447402121) (lf 128104447402121)) (node (lf 101553901350691461298454544) (lf 7969714092754625363980) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 210014640652382) (lf 8781695136252470034526) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182836931263069331474) (lf 6715371533333206204444) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 91882494582086001678942224) (lf 8634103147273783115830) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972287513) (lf 7010510426915794632724) (lf 48933972287513) (lf 48933972287513)) (lf 3522869)) (node (node (lf 85231410240267290920763402) (lf 8043600163634562908200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 1053959967663194198) (lf 4228341815) (lf 4228341815)) (node (lf 6778560549) (lf 7010528447911373914144) (lf 6778560549) (lf 6778560549)) (lf 3457387)) (node (node (lf 2617548835) (lf 954857684640268332) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 8560036922513145774088) (lf 57730333810761) (lf 57730333810761)) (node (lf 876589) (lf 8191210146121038413866) (lf 876589) (lf 876589)) (lf 98963563118603))) (node (node (node (lf 139275) (lf 8043591147639215128600) (lf 139275) (lf 139275)) (node (lf 129205167038635) (lf 8634103146174271488052) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 8560054939110678544396) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 47832447000599) (lf 8412526031313100505116) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 1053958868151468104) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 7010510428015306260502) (lf 120410684874907) (lf 120410684874907)) (lf 3211591)) (node (node (lf 1279039888305635348) (lf 92366493515816) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926021586976) (lf 8634112179761805312100) (lf 175926021586976) (lf 175926021586976)) (node (lf 65427854647335) (lf 7674737335355692335136) (lf 65427854647335) (lf 65427854647335)) (lf 3187075)) (node (node (lf 125906229469349) (lf 8412679162496524402732) (lf 125906229469349) (lf 125906229469349)) (node (lf 128657491853515) (lf 8560172030501967134728) (lf 128657491853515) (lf 128657491853515)) (node (lf 110620845065368920025317422) (lf 8191327243009885143088) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 125351037042699))) (node (node (node (lf 1695919) (lf 837753101091291160) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 981884780365283382) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 8560181039900245147660) (lf 52232775720983) (lf 52232775720983)) (lf 3162395)) (node (node (lf 1677910037) (lf 1026906483659112476) (lf 1677910037) (lf 1677910037)) (node (lf 7986405399) (lf 7896161338824648720460) (lf 7986405399) (lf 7986405399)) (node (lf 6376054815) (lf 8560181045397803286550) (lf 6376054815) (lf 6376054815)) (lf 3473749)) (node (node (lf 4228128799) (lf 8412679160297501147176) (lf 4228128799) (lf 4228128799)) (node (lf 15369674949) (lf 5903633718300100444168) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 7674728330355460833316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 83570400100363)) (node (node (lf 100067236446375) (lf 819754093060210740) (lf 100067236446375) (lf 100067236446375)) (node (lf 112713499443340) (lf 5682263784414951669772) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584161841) (lf 8781623061066245931070) (lf 7584161841) (lf 7584161841)) (lf 119853210615819))))) (node (node (node (node (node (lf 286739) (lf 128649974775819) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 819754094670823476) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 6493920523659648335884) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 8560181070686570725444) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 1026904284635660312) (lf 5435957261) (lf 5435957261)) (node (lf 96768634421388) (lf 7822338321638029361206) (lf 96768634421388) (lf 96768634421388)) (node (lf 103367511432038939215151126) (lf 8560199054298754662412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440925)) (node (node (lf 48929945346057) (lf 6641602578033813061672) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 8412679180088710447180) (lf 135801968320663) (lf 135801968320663)) (node (lf 1004422578034032798) (lf 6051252716781923729434) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424599)) (node (node (lf 4228112407) (lf 1026913080728879144) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 7969669054559328321544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 7969930278730879074340) (lf 62129454227529) (lf 62129454227529)) (lf 918820090991050763))) (node (node (node (lf 188423) (lf 702645112269930520) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 7896125296833490157620) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 6272586616372495335436) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 8781650087062056714310) (lf 2023655) (lf 2023655))) (node (node (lf 7674638256168252833928) (lf 981868289167409176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 8486466144289054965814) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061472918) (lf 6125039689778361270292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195179)) (node (node (lf 88520954912905) (lf 8043591156435308150824) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629402) (lf 116555749523540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024067) (lf 7969849208440028119066) (lf 6913024067) (lf 6913024067)) (lf 3539297)) (node (node (lf 6509830173) (lf 810742498443296812) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874311) (lf 7305649318299359805448) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 7969885243834116915238) (lf 131407411962059) (lf 131407411962059)) (lf 837764092583575563))) (node (node (node (lf 614411) (lf 774702703623634968) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 963869283820683316) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027440272) (lf 7010510422517748121612) (lf 14027440272) (lf 14027440272)) (lf 3219847)) (node (node (lf 117108525703317) (lf 756690505747988508) (lf 117108525703317) (lf 117108525703317)) (node (lf 797232803100295312) (lf 102262098165818) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384921) (lf 7969885233938512265236) (lf 14564384921) (lf 14564384921)) (lf 3440955)) (node (node (lf 120409073885339) (lf 819747498674798632) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 1035945569556414550) (lf 105015911309471) (lf 105015911309471)) (node (lf 127558718603428) (lf 8191147090228696973344) (lf 127558718603428) (lf 127558718603428)) (lf 3342703)) (node (node (lf 55528894275619) (lf 94565516771372) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 8560081958509419560968) (lf 1663051) (lf 1663051)) (node (lf 827437) (lf 7453340386469849055280) (lf 827437) (lf 827437)) (lf 1053942375476805643))) (node (node (node (lf 385035) (lf 810731503327019032) (lf 385035) (lf 385035)) (node (lf 128655344107691) (lf 837769591081353270) (lf 128655344107691) (lf 128655344107691)) (node (lf 1531270608053633044) (lf 7453340366678639755276) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 963856087936204828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148162724) (lf 1053959967663112264) (lf 12148162724) (lf 12148162724)) (node (lf 999919527894007962) (lf 7969786155846221561878) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375433)) (node (node (lf 88521223397517) (lf 8412634124301227360296) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 8781587015776552484896) (lf 131407277777095) (lf 131407277777095)) (lf 3408255)) (node (node (lf 15369412773) (lf 981879284283686956) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 8560181037701221892104) (lf 44535388921869) (lf 44535388921869)) (node (lf 1076488969238724782) (lf 7969876249829001691198) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 112156629106699)))) (node (node (node (node (lf 1155209) (lf 125351842578443) (lf 1155209) (lf 1155209)) (node (lf 57727112241189) (lf 819754095744565300) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 8560226106682844512324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 8412634115505134338072) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 8412634131997808754742) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881991) (lf 8781587004781436207116) (lf 122610110881991) (lf 122610110881991)) (lf 3178785)) (node (node (lf 1677893641) (lf 7895981175048344272936) (lf 1677893641) (lf 1677893641)) (node (lf 1107986125593821334) (lf 112157703012428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690018385) (lf 7969741122048971030554) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 10805829783) (lf 8634103139577201721384) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 7969687068957837836296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282128667113555558440) (lf 8781695104366632828964) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1026906483658555403))) (node (node (node (lf 40134926016521) (lf 756688305114120216) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046766601) (lf 7896161325630509187124) (lf 7046766601) (lf 7046766601)) (node (lf 53331750395977) (lf 7674539165976971395084) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 8191327260602071187536) (lf 16577781943) (lf 16577781943))) (node (node (lf 82814444134824463330082835) (lf 83570400690200) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 8412697182392592056374) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 7969714097152671875092) (lf 48934106603593) (lf 48934106603593)) (lf 3211569)) (node (node (lf 972865490711134356) (lf 8633886966795087544360) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911211163) (lf 1035944470044786772) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772459235) (lf 8560226083593100328986) (lf 15772459235) (lf 15772459235)) (lf 3506533)) (node (node (lf 88521357631641) (lf 7896026213243641315372) (lf 88521357631641) (lf 88521357631641)) (node (lf 57729259986953) (lf 6494001586253917896712) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 8781623047872106397734) (lf 130857656139978) (lf 130857656139978)) (lf 94564442800139))) (node (node (node (lf 95118293082253) (lf 8633850929201975492632) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881915941000) (lf 8634058110177997701172) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107603027) (lf 8781397853597086302220) (lf 6107603027) (lf 6107603027)) (lf 3350935)) (node (node (lf 12147990677) (lf 7822194192156302082076) (lf 12147990677) (lf 12147990677)) (node (lf 1466419) (lf 1026922976333529146) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 8191327227616722354196) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 119859250970779) (lf 837761897184313384) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015844126878) (lf 119854284406874) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892455) (lf 7305766425083811184672) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 10773132750418941878306) (lf 918828889500385324) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 99740291233317385788735498) (lf 7969849198544423469064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 7674728336952530599984) (lf 7584211051) (lf 7584211051)) (lf 981886979388424203))) (node (node (node (lf 647215) (lf 7896026202248525037592) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 837769592691966006) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761551708356) (lf 8781505939988143390732) (lf 118761551708356) (lf 118761551708356)) (lf 3195157)) (node (node (lf 100066162573463) (lf 8633995046589074866204) (lf 100066162573463) (lf 100066162573463)) (node (lf 1499191) (lf 128649974775880) (lf 1499191) (lf 1499191)) (node (lf 53332690034719) (lf 8191210135125922136086) (lf 53332690034719) (lf 53332690034719)) (lf 3178833)) (node (node (lf 87971467575444) (lf 7896161319033439420456) (lf 87971467575444) (lf 87971467575444)) (node (lf 55530505183301) (lf 7969624018563054534664) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 8781695102167609573408) (lf 127008828350631) (lf 127008828350631)) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 8486529189186280128556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 8560226073697495678984) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211049) (lf 8560181067388035842110) (lf 7584211049) (lf 7584211049)) (lf 112157702848519)))) (node (node (node (node (lf 1220749) (lf 128650377510923) (lf 1220749) (lf 1220749)) (node (lf 2751782921) (lf 837768494254080052) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 8559955859918876213260) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7969930297422576746566) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 8412670144302153367576) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 954863183003811894) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 8781650055176219508748) (lf 122609976631495) (lf 122609976631495)) (lf 3162407)) (node (node (lf 5972959257) (lf 8486276985408123666472) (lf 5972959257) (lf 5972959257)) (node (lf 450585) (lf 1035940071998275660) (lf 450585) (lf 450585)) (node (lf 1585320401457315920) (lf 7674611231267590848538) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277151)) (node (node (lf 12819095707) (lf 6715425585324827770924) (lf 12819095707) (lf 12819095707)) (node (lf 15436792007) (lf 7231844327605877866504) (lf 15436792007) (lf 15436792007)) (node (lf 15638257833) (lf 7305766428382346068006) (lf 15638257833) (lf 15638257833)) (lf 774711497837576203))) (node (node (node (lf 9740205152083657170950) (lf 8043537104443686584344) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128104447402149) (lf 8486457135990288580660) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553310987325458780586000) (lf 6125039685380314759180) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16510681304) (lf 8781695128555888640080) (lf 16510681304) (lf 16510681304))) (node (node (lf 46731190542357) (lf 1035911484695953432) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 1035927976699232310) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106505241) (lf 7674584206371291693076) (lf 48934106505241) (lf 48934106505241)) (lf 3375413)) (node (node (lf 1269787) (lf 7527091329569755938856) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 981902374027870294) (lf 104466155389082) (lf 104466155389082)) (node (lf 7047258181) (lf 7010510433512864399392) (lf 7047258181) (lf 7047258181)) (lf 3228009)) (node (node (lf 88521290514576) (lf 8486322023603420708908) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333745221) (lf 7674593206973476683784) (lf 57730333745221) (lf 57730333745221)) (node (lf 925803) (lf 7453340383171314171946) (lf 925803) (lf 925803)) (lf 837768490630152203))) (node (node (node (lf 13758603405) (lf 7527082313574408159256) (lf 13758603405) (lf 13758603405)) (node (lf 90068884532267569981440010) (lf 1053941275965521972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 7453250294686092181516) (lf 14430150867) (lf 14430150867)) (lf 3227913)) (node (node (lf 954862087519273109) (lf 7896017197248293535772) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12550840499) (lf 963886874261880904) (lf 12550840499) (lf 12550840499)) (node (lf 1558295504352788506) (lf 7969714098252183502870) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178821)) (node (node (lf 15944730714125) (lf 92365419773992) (lf 15944730714125) (lf 15944730714125)) (node (lf 516129) (lf 125351842578528) (lf 516129) (lf 516129)) (node (lf 61029808365607) (lf 8781505950983259668512) (lf 61029808365607) (lf 61029808365607)) (lf 3539315)) (node (node (lf 11611218085) (lf 8634031084182186917932) (lf 11611218085) (lf 11611218085)) (node (lf 129207314800843) (lf 7674728314962298044424) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 7969903263730184568880) (lf 7584210991) (lf 7584210991)) (lf 102262098051083))) (node (node (node (lf 1695889) (lf 8486322012608304431128) (lf 1695889) (lf 1695889)) (node (lf 3288702989) (lf 918834384642572342) (lf 3288702989) (lf 3288702989)) (node (lf 118761551593620) (lf 7453376395475658784780) (lf 118761551593620) (lf 118761551593620)) (lf 3277079)) (node (node (lf 117659959279767) (lf 963856088607408156) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228309015) (lf 1053968763756265544) (lf 4228309015) (lf 4228309015)) (node (lf 6510338079) (lf 7969876227838769135638) (lf 6510338079) (lf 6510338079)) (lf 3375445)) (node (node (lf 1302559) (lf 8634031081983163662376) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 5903624711100845686792) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 7969759141945038684196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 83569326358539)) (node (node (lf 100617059377319) (lf 1035922479812231212) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260804) (lf 8781623031379431981064) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856913457) (lf 8560226103384309628990) (lf 62129856913457) (lf 62129856913457)) (lf 1035945568885194763)))) (node (node (node (node (lf 1613973) (lf 6715317487938654404632) (lf 1613973) (lf 1613973)) (node (lf 26940786647049) (lf 98962489540660) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 7453160222693544607756) (lf 13893198023) (lf 13893198023)) (node (lf 974951) (lf 8191327255104513048646) (lf 974951) (lf 974951))) (node (node (lf 14026940553) (lf 8412679151501408124952) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 954863184077553718) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571270) (lf 7969669061156398088212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309863)) (node (node (lf 119307280507029) (lf 810740296735686696) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405152774043533336) (lf 8634040113371674230868) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1585320401054597152) (lf 8781415875692177211418) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408225)) (node (node (lf 14966841503) (lf 810742497369554988) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 8191075019440519381000) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181459499) (lf 8781505954281794551846) (lf 7181459499) (lf 7181459499)) (lf 92365419511819))) (node (node (node (lf 92369178460297) (lf 8633832914803465977880) (lf 92369178460297) (lf 92369178460297)) (node (lf 97318121808009) (lf 963869282746941492) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027440332) (lf 8781370831999322030092) (lf 14027440332) (lf 14027440332)) (lf 210014640652350)) (node (node (lf 10182981046451145187346) (lf 756690504137375772) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 97318524526761) (lf 1026920778115612726) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287234073) (lf 8781397857995132813332) (lf 53332287234073) (lf 53332287234073)) (lf 3178809)) (node (node (lf 85232590831888008332066826) (lf 819747497601056808) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516155) (lf 117655261151318) (lf 516155) (lf 516155)) (node (lf 13134550210374361710628) (lf 7010555469509138186272) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162479)) (node (node (lf 2885984291) (lf 963864884029227052) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 7231916385199915925512) (lf 48933703852041) (lf 48933703852041)) (node (lf 925797) (lf 7969903260431649685546) (lf 925797) (lf 925797)) (lf 837769590141796363))) (node (node (node (lf 253969) (lf 810731502253277208) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 1026919678603984948) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734814781461) (lf 8781415867995595816972) (lf 46734814781461) (lf 46734814781461)) (lf 3244301)) (node (node (lf 84022336846697872777953286) (lf 810733702350274588) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187621) (lf 116555749425224) (lf 3557187621) (lf 3557187621)) (node (lf 122060489244874) (lf 7305658333195195957270) (lf 122060489244874) (lf 122060489244874)) (lf 3227975)) (node (node (lf 1279039888305635340) (lf 7822338313941447966760) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 1035953266137808996) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 7969885240535582031904) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 15369314469) (lf 8634040091381441675308) (lf 15369314469) (lf 15369314469)) (node (lf 128657491869899) (lf 8781532959386884407304) (lf 128657491869899) (lf 128657491869899)) (node (lf 131407411994831) (lf 8560262124484747264048) (lf 131407411994831) (lf 131407411994831)) (lf 126450682888203))) (node (node (node (lf 113261375897744) (lf 918817891968155672) (lf 113261375897744) (lf 113261375897744)) (node (lf 792728653582860428) (lf 100062001168438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 8781541968785162420236) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 18143619768329) (lf 1053928081825988636) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 8486457149184428113996) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 8781541974282720559126) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490133)) (node (node (lf 6375612447) (lf 8486466136592473571368) (lf 6375612447) (lf 6375612447)) (node (lf 125358554316997) (lf 7010438362724686807048) (lf 125358554316997) (lf 125358554316997)) (node (lf 9076870067985174806694) (lf 7969876235535350530084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 756690501989793803)) (node (node (lf 126455515512999) (lf 7527091336166825705524) (lf 126455515512999) (lf 126455515512999)) (node (lf 114362968211596) (lf 5903624713299868942348) (lf 114362968211596) (lf 114362968211596)) (node (lf 7583965233) (lf 8781695118660283990078) (lf 7583965233) (lf 7583965233)) (lf 1035947767908483083))))))
set_option maxRecDepth 524288 in
private def p29070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10477947538b0239da3a7c0a11cb11d2e0bd8f2e8e8f05ec785474582f63c023a1c4051e211cfe1df8e70806b009401a4031804a00c201bc025006d00ce01280328073009401c413d808604f20f6c02903d9095602282548283010c0a0438b80560e2a1c4c02b0711012e020804a8797011c1e5438780560e1a1c7c02b071d0e36015838c83e300a40f841f5805207d20f7c02903dd07ce01481f281cf009c07340e1804e0382071c02701c5039601380e481bf009c06f43c9808e0f221e6c0470799095e0228256879f011c1e7473d8eb61d4a399c75b0e651c1e3ad87068d0b1d8434247378eb21cda392c75d1e0d190e3ae86428dd71d7439f46d58eba1baa057c6d5015d1b3636a86cc8d7b1b5435e468d8daa1a32391c7250e451c4e39287128e131c9438446ff8e4a1bfa345c7250d151cee3a5873c8e6b1d2c39a472d8e961cb2325c7650c951cc63b287308d9f1b3c3a3471b8d9e1cea38cc6cf0e351bd636786f48a571c6429547398e321d12394c7190e711a5638c86948e2f1d0c38b470b8e861c2a360c7430d811b663af86d88d271d7c349460f8eae183a336c7550c1d192e3a7860e8a571ca429540af8cda02ba006c64b0019190e321800c9d5b00a4756468f815a009c3474f37813e393279ac0a31cb5046e0c7811b01dd3b760458edc9e67063c09080ee9de3060c01482ff1de13c161098f049e63142c286845b09c93c160458f049db306044edc2f90d3d19f627889da8cc31d7433e41ad811e011c76c8515035a1982797c0a901f6037a796c1991e453cae0c7807e8ccf10942bf40718cce01c276cc4031db13ca60528f27883201fa791c0a50ceb106c03f4665804a01c401286610cca1d743ac86530cea00c479180de9e4b17e421c4f23840e0bbc0fe4f218c8e194a784c3631e113aee75d80709d5b0a4c7564f1f814a3c72376c75f0dd93c7614f807e9d7b01c475e80e09e3701c4330875d0ca600ca78cc2a100fd3c560c180431e293c5e17f869e9e2b02b417f8eda9e2701dc1654f0f880600941b18f0e9e230094787c3a907113c3637784388cd719ac0384f0b804a03fc0704f098b460f3a768c0251da13c1e33080709d5f3abc0f74f05820a1a7a3a8c7610ea2183a499c33f12653c0e012820d00613c0607f808904260a3434f4eff804a0eec0194eb98a2610f234fc0251dfe1c6434f81ed000e3ae277fc0250cb600c275dcebb03e53bf613582c28d571c643554efb80fa111a77cc19d1def124407846e58d9e1b92331c66300e13bd633780bc9de70094041804b0066197e32b865e9de302b406f4eef88aa13ac2694eed832e3bae151834e84a701141294ee98ece1b163b086c48c9f193c37a4ee7854207f2772c7670e1f1d8438746698cd201c237cc7090e4a1db2361c7610df1194632886c29dc71884278864086a7065c1a94ee185a60d0c193466f8cde1d7c32a4edf883a01fa352c75d0d491a6e3ac869a8caf1d6432b4edd8052084c0184edb804e01c475e80e69db3024c0384ed78eca1b0a76ac0a303711abe03d83528d4f1a9c35782bc9d573aac15e4ecb8ebe1a9a75dcebb0d351a5e0148eca8c9f01c4327866a8c8b191434b4ed38cca01c2768c0710cc21916322865300693b3e1af80710712199436fc7590dbd3b3634f87190dc53b2e0e181ee9d930d8c241838e9d8f009c04582291d8b041475446af8ebe1aba761c41700fd3b0675e80708d671acc0384ebf8eb219d275ec6751d771d6433246b38cce15ac06f464d8c9a1aca338c75d0ce104fe013813e9d6b009c04480ff1d5300c40388ea90ca51a063a186808db73ad434b468f8302037a33fc75d0d2d19263af867e8c8f1d7436d41ad8c8a1a3c0d6413f815a01c433086630cca191432386490d1e19fc33a81ad027e13ac07046778cee1d0c34e4eb981be00c475bc6711d6b1d743294eb38ebe19ba758c64d0d3d3abe34f80710c9a19a2756c1c303d93aae03886ad1d531d743304ea7855a07f21a6c2ad03fd0d2e1a6807906953a960d285189d4703b4187405180a20ffa09cc13902b91ae63b086b89d4318941c184849d3f0b541744e9d80fa143274dc31913411b4674885188ca319443684e998c46190274bc0c51d2b0b5c1744e938a2e3a4637c87610e3d3a3e22b84c5018e11c23a9c7530c1d3a3634386fb8eb61bea745c7130e4a1b2a744c6f70e1b1d943864e8781420b0a742c4851d071bdc381c7650e05098e15582629d030aa4130476387aa0fda224c7630eca1d2221fc43f00ee112273fc4af1cfb11342314e7b866a0ce415482629cf3107c1ef4e779cee2fac1d38be29cef39c45f783ab17c139d615e86970eba1ab2739c07300ee142a738c3bd074a2f9a737c3950c5a0e4a736c6e10ad71d0c33b4563883e0e542b1856b0c3939ae16b82e6894318b42508e69883e0e52733c41f0725399621083de9cc710a403f4e618c22185c2514e5f8326141a72ec6270c6d146e201843a837713b428d41b5837601cc0da4e5b8836111a72cc2cb1caf01e40db4e5581420b22729c6db0eba1bba728c2a50bd5393e20f83d8894f129c30984a08a13106c22380730a1506ce0c981b28a0b142403d85049c9b10642234e4b88320e52724c4190725391e30d81e705cd1cae3b0872a9c8b15c471f4e438eca1d8a720c2d3067a0c9271fc2a70409) (q (ReplayFast.packedGroup 6 0x197c0254e2b855201fa6ebc5b11cf102fe1dc8461017e00ca337c0a9015a2ff205fc66f017d37060138ebc9b7f01dc03a85e89a2b0a2c0df826d04a930f620985510711204e03e81fe9023065407b480b891e201621283988fff05ec76080e4859b0cbc74042c5859a01d416247f780b605d23f9ce430c791f7e17b8ce08fa7113425684648df7113437d479189e23b8c3bcc5190e231c8c3b646fb895a3b8c23286c78df61da2343c3411d3109f606282e884f7116c270415f82be1fcc13d880504fa1e447d484ab04fa1e44343868d0df61c1c3938711034a1de426387df0fee13c42268e7f0d8e145a388c68d0e4e12ac28f8e2d0fbd057e13e87910086010413d84ab0986132440287f70ef213c40d28ea502be0fce342871e84fb09ec13e83f30ffd1b1e2558621090a0e743ef43f3900a12ac021804709da1354388870f0df61c1c38f85190a2e06ac3bc84c9098e1fcc3ef87f7089e39fc310839d090909f6409827d0b7e202a13ec81307e602c4363827d0fa51b1e4028043008a0cfc19486c70d9a1bec3b785b71dc620443fb852f04f612ac31a84c30a8a1fcc1b3846884fb051c40983f30086011c020827d1f9230b23f5c2a906a11ec62618fe88f4314842d743f39026010c02285c307e61ec40b98175028e06843e9833f06521b14369835d05660aec14381d70f410fce2e187b100b61faa13ec16907e6010c023804504fa0f5427284e31a2a185c2d782ab085217aa3f5c5c10fd509ee3ef827b016230f440288131b7e1fcc25c8fb90ffe370438f86c308d216dc1b8836d1022202c3f5852f0a960f5400c83fc9b8320146df87f304f602c43ef84b91f721ffc40984351f86010428f8517034e13a4278879109c2137c3fb81690c52322c24f8417072936fe3ef8805102610d461e846f08b2115c7dd87ff0fee1c3c27684b31f7d30f613e8c3d0fe60ddc7f3880a98eb016c1434c3d84fa09ec05887df100a12e47dc8fed0ffe0f541f9c8110b6e204a13ec7eb0b82204a13dc27b0fbe0fcc3f988050972010413e801b102610d464587bb87de10fa13ec27b0fbe0fcc3f988050972011c7f687eb085e10fc715427b8fbe0fcc3f988051fde12e4023804518ea0dc41b6880b0fd61eec6df83fd04fa09ec2a68dd71026166415d87a08f771f7c1f987f3100a12e47f78c751c5a0db43f580410f760ffc20b8447014605d461e81a70f211eee02d83f10f2201146e08ccb04fa02ec3dd4c758fbe0fcc3f988050972011c0208e0918ea204c21a8e0b1fe30fc421f4fef8f62170c4094fed808e010464183f51c5638b621a8812992318642a543f39fd21ffc023804108ee11c422b8fbb0fee1c3c27c871f1fda201428285171c5a324421783f30fd53fb625988049fd713b428c4fe988b211c23ddc2ed0f753f9e2df88129fcb116423a4fe385ae0baa7f0c05b1fbf051c0b94fdd8c620c32239c45708e53f6e2a380210a893f6622b84709faf051c7eac3d509c93f4e1bb854a9fa318c4076830c9f9f097419c4fc98b8216dc7e44fcd80a60fea7e5c52f0b5d3f263f583d510213f1e19f83289f8b0f5426f4fc39f721ffc225845b08ca1fdc7e0c6c309e23efe38f85169f7b051c27044d589da13527ddc043008e112c22c84d70ffd3ee602180471f4e113c38886fb08c93ede154834e8de31b643784fb581a211d27d9c0bb02c13ec676b86829f5f09742d84fad8a5e151a7d5c2d706653ea60218041034e057a7d3c44f09ad0d4e154832f06a53e9601486e30dbe3ac4769800303dd3e8e023840f0e493e8604a807e9f3f0d8c1d78f9d8712141e7908034892f10940c6849709b2141a7cdc193014619d27ccc08b045a0eec01a4f978a6216ba7cac3a307123e4e79080329f233e446ea83b91b993e461d183ad1ba13e3e644855b18ed3e362808f8b88b6137a7c4c19502953e1e2fa85510bb93e1612082c69f070bdc06f4f8185ae052a7bfc18705fe037a7bec0ef01ee124409a4f7b831a05940a546a9877a1642353c26d037e1a9a191c29303860c8c17f86a89ef306440dc4f7785460b227bac6db03dd3dce0c8834e8d531aa412b4f71837a3c0c36d81ec9edf0b541734f6d814a0b2a7b5c4951c913da60cd807e9ecf197437a843c9ecb06740774f6385f2037a7b0c52f0a893bce14981c3008a00a476986690d361aac7794f5f854a0b1a7aec4cd02813d6e1a7835105b20ce2731c19f1cc53d6628a84369eaf0d7c1c34f558d9e1a827a9c4291e753d4617781f29cc70ac4731436b86d6074a7a7c5310af53d3633b81f29e97106c2864f4985f21a3a7a3c2d10649321e63b8555190d00362b5800c9e8b123c1c94f438ca600d27a0c3bf007139d614685530bee39d40f74f3f83de1a8438d858e9e7b120c0734f0d8e4a3c3279dc2b10bd50d2617783489de707b477982569e73195c01a4e77884e0e52354ce770d513cbe1af83889e2b0ac4788c42700fd1a9e14586a704a93c2e158834e9e130be4783cead0cee1a3a780c7090cd93bce1778ec986420d2275dc10f00613ae617783509d6b00c475b868e9d5f0ac41a84e778d363ab2188c0ff0d1d0c261848615062139c60f98e599d9a0e2209fc185027d1d960148eae8ec300a475d4645805619123afc17b1d69128625084a28ebb101c75c475b808e3c223acc2991e291d5e2068ec88eab) (ReplayFast.packedGroup 6 0x3dc099510d89c2186c19a8fb9003a0a1a2d2c0790371149629285d90b49442e19f8acca2130dc473f4af795ee2bea2bfc3930afd421e25680bb034e421c3e9510781b2121a882c02107fd440e25c84ad15cd44061bd90ff83ca152a87ec313158543ee1898abea1f3174c7dd50f7831a01fa87ac37b07fd43ce1ff90f180420a1a3ffc0270ffd43be0f28286a1db0c644b950eb963a12cc56d4b1f89662c7a1f9c4b9095a28720aec1a70a3e0fcc0ae50e9854e09a2441c4b9095a220a873c5b70b72240a872c313153d3b861a18ee11dd218fa665c5b70b722caa657ccaf1996144c66750e38bb2298a870c2ab0bd1437e86f8a5d0b6e297a86fc5bf0b72299286ec18d036d411604690449efb06747be4ed9842e3b6283ac61f20e94146046905093b7085c4ed4fed80523fb2716c08d1c59400626290009f0f104c7c34e75842a39d2782c28d1e0941962169064a0c30ebc830503d830a40f27fac4131fe93ee61518fb8a1b7064c2864f85814a3e127c1c1871f051d76048875c8eb7102c3ad475780561d5a1e4c403079143660959094a11f066484750858332421232fc2af0cbd435e0cf8eae8e97009c3a544d9833213622b2c5652119098e2d48262a1ab0a9c13050d38ab61912868c14709c5433e0a390cd89c2186c19c50cb88524326155807ea18f10947a250c58866145a861c2d9061543061508202a17f3c6c0028ebca17b0be48554f9d9f3a07c285dc6190af542e607f857ca16f022c32250b59d6e00ca859c61b061d42c61198ee6a15f0d7c1c550ad88460aac2d585e68c8b3e7432250ab837a082c0f65033838640ca854c6c308c92c4685490ab0b8216fc58850aba1522d842e28b18a15316dc2dd85b91625275e4eb85c31661403e8078d26a14f429c318862f1009429e212861d07260e542b790a6a0cb0ea483e4af78ba6173c57b4753a0ca1d4a836c23f17eb0274165473fa0ca2fbc39f8bf491db288456d80bb11d941968369064a14f18c424d830ea14b0dcc1b88950a14701bc03681ed214319dc072509f837a0a640f6509d88b2138284dc19902950f261b083e3079142662b38e768097020c0258030a12f13740a75095813600fa849c113011200c2848c3b30a760dd2847c42109b6142a2f2c19b06a1178e2f1807d0bc9423611d908b854207fa0e9c1bd03da074c3498698a0a7027482950478ab6411a844c44f08c5421e361871f0a3d419e0de9066a10b136c0a6508385de0d4a736ce6d071d42060c4907f8906038283ed07d076a0eec70d507d9c020f04703507b8a8a185c23a5079972e2e6c1ce8b98a0ef0e745c25061874e4182327c52d0a8910ee327843aa0eb174c2af50738ba60d047dd50718116084c1468ea8a0df194c018506d875a0ea41d78e30a0d7070c3b2469785261a5a7b8c20d1ee140063189000a0d300241c7506784124132801d0030abd35666ac83a91ab5419683283bf07823882832ce170786386a831c6e10dbe15ac769800101c141861d08bd6a0bf14b42a34dc18c2e1844252457d85323c5a2bcc57d0c2215e25c6c67101bd2dde1ea85ae96eb016c1ff4b69830237025b3cb6716ee2d940aa8b7496cf2d9c5b4815717192d9e0ac815316cd4176171853e9f3b002c7ce4f95889a3a82713c35f1f2936ce0848b7c96e704045b94db196fa03f45bb4c9b8226043c0828c9a81cf07d433b80e69b53389c6d88da90aa236ca713d05d1c4a154c713505d8aaa156c71e47f38fe61c7280ec3412039416e3b687230a2d3a0e2438e8308c532460f18c9105cd4166296857a9e0318947808ea0a0af1c0c38e50558dc61ca42c75053848a00fa828c659075200ca827c5ab0b5a15d2826c28d0ec9276e08289da8c8b19140f7504b86be0e7c1c35049837a411e14d81eea08b10dc79ccf390de5410e2b68ffaa083177c2988574a07f01dc03a85ec89b313640a7503d899e050281dc181015a039a81cc027031219a281bc187015203f47c1503589b6393a819c29303e940c60c380e6a05f0f447c65013a0261772816c4230b4e0f6a815c137064d40a6814902b104602e4479502b816a02ec44b502990c2237405b8a34a04f116c26f8e69095140960c88e2aa0470f541fe50218c62127a80fc4ed09a13dd602d828288cf058c746846699e33dd401a4ce399e20bd4671501d99de0be46cd501b8b2e081280cc66d0dfe118a80bc5cb0c7d405630c82e6a0271ce43345011994a05546004701889e119235ec6bd0e013e7e2058f9ea01f33040ab8c6a9deb020c77a8030a01b349c6a9815518d51cf639e8768a0170a9c0ff4eff9dfe402675b80dea00f0a8411981fea00b25cc4af836f12a5400e3028609090940060768457094612947ffc42507293ff6022828b0cd13fee11b81fe9ff300a40de86429fef103c1b1855b071d3fd62ad838c9b8302b46e04ff384f60f7a7f7c047081a1c927f6c29903163b4a7f3c20d037a073a7e4c0c905d9041e08380e49f87065c197814a9f77187c31f4fb981423e4e0c8807e9d8302840c9807e9b27109c1cc4bc7853e09e41304bbd977a2f1c10b8d92977b08ac108822917790f9e1f383e318153af67c983869d4b304c0838bfa89a73b942694cff814602546084cfd99fa33fc2a98cde9c5b10141d48507071932fe1468291197d197e2b88204827b0604056813c8097))) (q (q (ReplayFast.packedGroup 6 0x28c76f4139889e02dc2328e8d0271495e1528ec0a4ab069c28c525389da3a62928c07900f617a20eec1dd20293f7607691610c363f72927c3770a89493600d8286a49718bc0fd91929147228c6e4835b1aa549260c681b890d30cfc4345247833e0d3a922d20302e9490e26f84e51f1a066403f52418c5e15ea91fcfb70322065c0b845a580ea169291ec18d029d48ee00e81749d470b64751523983221faa70ac4e90c8136d600f801d0a9535de70a8de69883007c1764275833e0cd2138c26f1b6a31841388d7884df09bc136827518b109be620826f1aed3856708863b1c290b0e03e82c2a46f0a7c15285b0a46b0a7c130444580e61112919c19501e148c62978fdaa34346846a242c380ee0b0a917c19501dd038607080010e4948b6154826884ab168c12a522b8c360ba2914c30f0616066c078522781da3a8c1a68fdc9db346b42724dd389062da26e7c1051db12f0e5e18dcf0746374a912c07f0a0605142705223867e299a499c341126548867be812ca43f37246bd826d1b75487603a8073069d405680a8546a437106c2205219855e07fa90bc16702d204d2838c02920e13ba6217851e86530cfc3208ee906512b5e0a281af02dd0fce1f98ad7145d485622a84f91d41484e0768395094d484602d83faa41f03b4184520d818a0bb2905d0210c62482630d830a94d70cfc1a08a6aa40f015414348a386aa0d5c6a2489b867e0c92449c89b114613e444e48839106224a6a3cd4706aa0d6c6aa4d479b960d5c6a350bf805642fa5decbbd045e08ac10c8baea40b474c48e83171055480e03b807b037144fe0d8913ea40305c40948172a3ff064c0cc8170a3f30cfc87c50cd885e47e27adc52f04ba16c48ff8147219a0cdc158819f1eb547fe8fb852f23fb09742d885b508460f628fdc315141d47e61b684b91c1547de2979100a3970f6c8684cf3a39628ba316c62d0aed2e0667a8b81075233ca7b2c4a51eca127a8fac14709c947ce03a807306a147c6126801304912cde227844d166d47be1518350a3db188431e86f98df2121a751c6311d4547ae04985f905223aaa8f4c01f07fd479e1b9837115a9479618c898689a7188422a84f909a619028f1c31b115d2c1627c8b04a3c32ae41898a58a3bf015c0ba51dd89863f623bcc7790c81476e2638636a1eb43d44f84897912e28d2452d1db114927c64f885b70b7a16e44f951db8636292a3f9c7f30a31476627684f1166d19f6276867ca3af031c8eac4c908e1406e123901b049d226e27684f11135474e18d8313063220b28e8c31b1169473e04d8174a39b0c4c54751cb86262a4a8e4c16f002e05c28dec2af03f92b5e2598a1a9127224c56b84b5110112c68de8ae3096222128e3c0770a19471636b84e4a38712f450f51c1814606e4222c07b088946fe1b383f6a37b12bc25e889c912712cc25f8892a37712e47e08e7ea3733a4c84451b789e244b28dac01b02e546ce1b39088a3630c4c55951698b9e450287ac9cd229e051c8b4805721ea3cd40b847eb86721fac19a46d788420f6a321c6430dae0dd280fc52d0a913efe2768fbf203d46be0ef854c93af275c2db85bd13b143d602b90f4a29f015c1bd914ea35b10842864a19886610d450c4eef9dde13ac7df51aba356215425a8a1ca35712fc259885aa35313c42768a3ca34f467419a819102dd46960688476a347468c6fa85151aa9468e288850f1aa146862898dd8a33f354c6f985131bf146760b78173012a06e28a7d14f07f9466e1fe8099088d27364e685bb0b7a16dc4e751998b2618da8cbc62b099218da8cac457098611ba8c9c57b0aee46462138392a31f16f42db89ec89af04dc26b518d86262ae28c5c313063621ca8c3c4c9230d22ae18d88aaa313131c88dc5971cb92c662cc863693f3113c88d46d1895a1b424e6c9f90b82170c4e649f9963217244fc49f1a312170c2df89f0a3132d842e389f8a30f031c23b514b89da452a8c2c3411dc5460e02b83fea3030ef41db83ab1c0145fe27c8b38a2fb1864199517988b245e28bdc62d0c3945e6237801f1fd145de25c837108c545d61ab8518a2bb07ec8ae5173890630528b8c7290dc545be278863ca2db18ac185516b86f6153244bc31b112d1d4e39187090dfe188422684f10ea545a60a384e10c3639ea8b3c37b0a95459616c91638c5e0c3a306c60d05c9458631880ed0945457e19d8332a2bb18bc861515b85660d728acc41707b51b4627886d10fa5455e30c9100952b0d0454a4b33889e11345995155985630cc31d8c30a2a7105c2235151834e068c454514f87be105c1ff514d80f60d42412c1a71049452e2788b32a2930aa48a3c197069d3efe3878fbea28b01ec0a75143885a2dd28a0c623068218fa89fc1af00fd44f67458fa6a2770aac13451398c2e184424f513786822832306c60d08c944d60518446a267108c2f451318b2614b4893512f8b3207642a6464f8b26193a896c61f0ba618f2596cb2d166144ae1a3830ca253093413c824aa24f189c2ba4b2d8ba62cb2892c3190626251a891c5cf0bb22be2890c29913b5447e2e785d9165d220e25d8882a1c7173c871511d889e407a3a9c463090a0e7428b473f8ea61cfa744c44f1d123e9a88dd01f1d133a242314b3b89f22cea88cc3131569445e0498f0ca22b0c644c85113850e444614f8268a21f) (ReplayFast.packedGroup 6 0x10940cf82a91c560cbc04d8bff02f62fec7c48cd504c109962fb8553042a0a3473d80450086000c6028bfd1cea07bc19782a904d61a8413286cf0b3a177273dc28d00521d943348eab03861ce41358c050bba0b34740859d065639ea78bc4f7087933c60018cf09e0b064c21285710ace300c60b828d042a1d047cd807f1822026c5b283c11e1a3c146074f0d808e100c7684f05884a064c3a0807f01362d942b88c031cce126c732cf0517f51d06158873786aa3022358cbfb1d4a3c5a353cbfd02ea4212340c4050d4e1d0437586df0dde0e24792800b06be0f843408c0a8d4f0a442fc84050bba16740bb8e6509b62ff40c1818118122fec156830306a11a0621082910bf2101496586d709b616745fe8021030605e40c08c0118122ffc5fd86811806156c10485dd1eaa07ba340c1770bf2024c156830300fe026c5b2822926461a9c95f8c048cd70d8c607835f1816002400286ad182e0a442fc8093080a00ac33580710cd23c3436786810d560f842dd85dd0a9e156c60186b1182a4b2c84784cd17fa00840a08c010642345460290d5201609ac10391ea8d63024c148863b181200541568b651ff63b4410f8c008d5b08ac2fc829101261ab415e8551080a1ac43a092ae8d6317e414880930d5a0af42a883a70e6e171c2c646ad8aa20e9c14885f90126101435886ad0d6a1b7c37586f5187a0e347c38f25087a0d8c278859d07c2303c36b8c14a657196c01a53299c4e4c9e0108c0aa64b301c991c2910126081c1d485f9080a00d432d865d0c9a1bd415e85c91e4949ee103823d0486300c600927b26430e7498fc01518154c761ad8c06a637004c1058c00a6330d6c5ff5317a61e0e4a98ac63b18114c4e2fa85f71822301c1518f28a623156c1af8413071d4c3e24d8db38c76305266bc409011a08a42fc8f6700713356027817495932b245ec83a91c152b261ce83a317d522c652d831b116129ce19f8ac8919f0d0419f8a7089270d0419f8a728917124c245861c919b23345ce810519ad233608c8db29037206c66a88cf0172233266ac0b5016e266a40dc84b103602ec4214cc98ae2364a1f5c113020a33521f4c3e319920fa460843e387d60f8c607530d851e3b4279cc08d1e724a9a985c0ff01c94c26008812ea60f05ec23f80e4a60b101428a83a508794c0e05486b2a54f0f8c9535223a016401c1424db18672065c19948199b62206283ec33f068229ba6d8c1ab0346231a40cc839034e206264dc34124451b1e363908896e7326c5b98db097bb0ea41ce8bdca0230ecc70b41bb8e2206ea2bac6150c3215d2683c1fb049932962c083af20f932863158636986b40446504157986a341c0ab8ca4986f055c61b50bb8c2a42ea980cc010a76302a97fc1fb0af6186418552fd88b6139a97dc37d21fd4be6735801d1d294bde523843514394bd626d8e5ea5e706f410681f0a5e33c8401b52ef81420a1a583c5bf0b822c1a976c0bb11f54bae04b8174a5d314c42d852e785820a1a972c48f1ccd426e22c84e52136137a971c3811d0936065d483ad1b01151e0ec8546a5c30ddc23752578852495a868c3d521a109d60cc8274a5bf116c1ec52dd921a0aec4ec52db8c6203b425246f98c421be432052d9889a188477184f1095a1be296bc01f08dd3a1673e844d1d094b560768130a5a70bd4869520985563a32612c15902a63092869c29903e53d3e30992089ce3155414c8e709a3b01140218d1c9cb3104c8694ca788320e624dac9b51805328e2f48f4f0bd5072e20981ca936b328c0aa8ca6839b302c6018c0d082606f40e5c35f073e39620e4c1cb141207244da41cb839a072c4cb52d1845a00e2967c2b10bd14b360808113022e2e1a965c42107b14b2610f80309383170c2df89c096e704340d08c9b16e54b1e0228043184d0c8e6048bfb17fa300c1918c04a58b06f40f7527585f249d2961c09f007d23a647584ed11d1468e04f8447001e10fc20b83fca33f468c8cf52c18a5a164c2a352bf854e07f295ec09d05420b2a8ced19d031e05ba40ec2e3021a056440e52bb813606e295cc41f07354ade16a801d05d149962aa926507114ad67d283892567001400587649e270a947898e50a5631594803854a9eb30e947ac52af8b8616f42ee45958a5a1652956c5d509ea18f2101c2af04054aae0768132a55313ac28c52a7880610e2952c6190a8d4a8e0fc807ea543185c8e2d1c509c11cf639e8640a53f186c30a84a28ed71cd43b545958b2a151a85bc28d216d25ae2e0896aa53b16dc2dd896ca5373e6c20c849ea533097c12c90f4a52f06340518ec2a52b06340a54f2581263c92949c56d07294a461f19090a51f1044825528d880a11fc825528b813e067c33a5289854e01fa943c40b06c60e1a79ec1891e794a162d590e0a50714bc2d846e98d861ba2940c08b006949fe2988faea4fb0b64187527b882606f472c52798b560f6a193c2d1064d49de2268484a4eb0bdc6cb52738746383a938cff91e8549be3618e7ca4db3ebc12e917ca4d715c490c4f0585f23c12934c05b07f9499e2d5913aa4cb089482a46b3804e1aca931c2a5059104fe021813ea0c7009c831526185ea427a92fc55b1fee3b340f94e598ab63964823525d876a00ca75ec0ff20a20ea42b5874700123af25b4c04316d1496e28b87110c8149660ea82e69d1b)) (q (ReplayFast.packedGroup 6 0x3c1460353418726303299fc40101da03a41c98c0d0822143460a4f1f851a0a4c6038f1f18094cf60768121267a304499c8c091c9230342098e750562306299ec0ed080a100c606933b9cce303a99cc35717fd3be60918ef8a66f03e408c8ef918254c861c48c3d0a9e155460c8c03047248627f2c12b03264aea2e8d3210ba13bde0bb817b17f6049477b45d18ba24c727accc13024a3be22e8c09106c6100c04e801507ce3f9460a90530ba205f40bd817918122fec5fe81251826398c7ac8c190de61b7c943838908f2156c408908b8606300a2e8cfe5182a00541f38c0b01220d8c0158403008e422c1c486dd0dbe1bb43798ed307964a9c144859d0ba2306499ac4290bd1422e21683c7002a0fe41f382450a9e004c4a88c010416422c6014fe5802a0f9c04884030a2610dc37986df250e120c23d8bfb18260494829468185120a341488c030d023062104c209037a0a340498429084630546078fe526314c8e5fd812518253f960238405005649ec7f286e30dbe3ac476981ed03120bbc986cf3317f53f961b18fe50712155460b5291a4f600ac6038093043e00d432986470cfe4a44601828d037a3e1c0f68c1905de10a42118c15181e3fbc9438189030a11e45fd881117f94a4693d8c070126087c01a865d0dea196c32686530c8e1004948854f260e30642148423182a303c023928708f2120c23d8bfb1826048c077923306062ff4604818326194c1e603821f01260a4499285f920160af41368c04a52310040498f0f181e108c60c85f909e713cc21e5265813633fc5b2927b043e3e628b9c0f717f5428e6028c01180e09fc1368221122941a604d809d1cf74c745ff4e53843a394a73ac4111cf63052729ce751806042483486e10dca15ac32e930701ca2ffc02f8187031200c46048c1516ca0ab404d8cbf2516398c60b8e53182141a673a8c03021241a45b2808b075a4b24329867101c60394004806d070d41a683484130822306460a82af1cf61cda834d04b263d39d6084828d05f241a40de90ab1832428c34e86a10cfe15ac372865301c60394004805f030e06241c380311812305493d8b65056239d2766ccbf1806436400a8c1318160a341088ecd1e4b004c6004ecd85f204240de90ab21461a84372904a997f0f8c60c82af0d0315a411e81fe87c7172c3408cbf17f645cc6038ecd01f241a4601823d0d02172c65f8bfb22e6301c76680f920d2300c0958c130826026c00a8c0b073e412c37086df0ad61bcc1f182ef05ee3a9c60443e381ca05dc0c3818918123054156928b00fe304421083e31e4941a614884132596156c17c81f30d3a1a842b586e520d2038a8b9c681082600541228c0b21b2304c82586e10dc615ac758917301f24994601829b0ab60be40fa800701c5499612292bca2e7091484a4ecd813600546058681002630047668c03047a00fa8b8c59d1a2a3012766c2092622156c3718eb1209132fe60c86810136048400a8c0b0026300401f8245047a3ccc6038c03197e0bbc9888ecd215542468298c069cbf3c64378cc0326360732340c4791cbe11fc24186f11826305409590530836301c3408c109fcb0d8c2059287071211e43358c190ab6300c11e90d9182611fc72f466b88f219ac3788e5fa6462fea378c47908fe120c6098c150256005472f8fe5099519ae23c807b0852305423d848318262fec09580f08a770d7c93d84051ca6415429d8c0701261804848855518060abc335838722e2108c60792a70de24a428b8c09b1e5601fc5fd819322e519ae29d835f0dba1b649488c0f0dca1974371872924f63e645b28e5320aa108c60386010cd616327ccc08d006919ae2a88c190aaa300c15786e50cba1b7c202802b01263e643358b65013601fc0bb81911da60a3c6045091a2e20e2282ace53002a302c1af927b080a004c6009301044a499460182392432153c82a83889ca70054605835f183217d400990911801152604d801518160d7c7298c07002630042a48c190bea424611293328a934c046008c0b06be0e04255858124f610141529257182a11ec1c386dd0db24a448488c0f07c2108c8168f2b0a92129c572528d8126180421e4e538d5a3064300927b01264a342148423182a303c23d92a71ca64a1a946c6ad1832180404d927b0126101494686e30dbe3ac4379843d0a1e30540c9807f05120aac1578c051806070c2aa821503dd4a36202928d20962fec23c9323831e04840784681802a302c1af86ad182e1a0486c527b87520e7498f8b648d0349ec9918b648cd7153c0238c0f008a301435690ad183113ce1d484130e863c3c1c6866b181e13cc3408c14a66715446059301074230f48b8d1710b194cbe1178036a07b0a9c0d9c073059504f68748321065e2ff4337903d0d1e04f460a80f9020205440d98bfe8ecb41ac602932f16ca0d6c60382a3013a4ccc5fe80430ec21d9417c81bd17f630047b4823f04f20b0a999c2a320d630141979146a0d70114835532f8052044c997906f008a010c1778c0526630d4c5fe532f8e4a194c849532d808a011c6028c0f082e38aa837c1f30cfe41ba965c209255f084c8428c00a3d73e1c842c01316c93e1e049829b04263d561d48e5884cb023c0bf82649d03027c7314e7b880a39d69458c108d9f39d460286970d421b3c2ee859d0b46303c26d8e789ceb) (ReplayFast.packedGroup 6 0x3b345fd92af9e660bbc90dc01321563002829c2b1059514ee29d931ea09b0ab40c88013002a30046059053040e08e411e8c07182e4134606835f0a76304485ece8d183217dc9995053855a07fc8298c170ada15a460683e31831414e15681ff002a302c0098c010b0241349808225203e30341d08958a09b026c0c882ad00fe10646088427183217d420f8c0f002a302c1fc83e707662b5281dc23925793d367a680e487930f2427741d3825600540099053203e074c60481912575074e00a812b0026414c60b930118020894605809d01b20cec81d8c0d03a600fc23c82391cce392418483f907d22a3a81dc12b20a6305c00a8c0b08220d7c82a83a1182239c496182391805074e8298c1700263004112809d03a600fc33c82391d62427c60150139cd2303a0e9c187207603945fe8101020a2ffc5b28fe5002a30540828b6502022ffc04d80f9007e081c0098c01031a404c6038239048a300c60b829926020c6c0e95013856618ec60c84271cee426403f81f904913ee623f810901c93c560c887369d0f109c04d90250556302403f8f2b053206345fd8bfd05fe3c5433c8eb12156300428d823f04f23a1a78ad03b08f246426ebc2450a370d5460344ef813606442778c0d07c63064158807e89df026c8128c05002630042778245180e0a4c0de820703d6375c0f686991d96345484c8c190b46303c2cb8e6889df026c8128c05052606440098c01037a07ac01f90d9002a04846098c0b17f601fc7dc82f904160ac4603827f03da30641368699039a242c349839303a211cc1b8890c87930f24601823d0ada204a1e4c41f181e106460884250802426460c83c9180e0054122931b21790f2614d8013180206f40f58029181e011c60a8c110422024c2fc801518160f9c6eb81ed0d321a8434d86ed0dea3b4c1e484ef0a353b6e2aa8553181a3c5460c4dd785de300c17c930c8e730d645ff443b983217e420480930a9e0a2403e8479262e2fec013818701ce300c153856f180a3ff439c85dd0b4618ec6078c151bae123c21d40e7830e009c17f80e71da63b6c34d800703e9039e000800301cd3aae02281c320ce4abc826443b8d6a306423c854f008a0a2403a849b09b62fec5fe802703023aac603843b24361b5c608859d0bf2024c809443b8a9e136c5fe8eab180e304c022828900ea0f8421d8e5b18213aae14482a10546300c60481c305fe445a21dc181004e17e40498eab087612fc5b4511783ea19dc81d4eab8bf2445a35acc1900ea102420a8c111cb630521edc54f18260a2400a802116ca3004752808d077e00cc329867f07b630141538c03041a4b121edcc010a9e09449a88c03054207e4603827f04da087c485429597f60c0c6044221808a15c4606802b0ad2305c040807700e601d414a8b65013e026c21b8c1117fe301c2028601051609b41108eab057a05fc35a8c150dea3bdc9828c12852b06fc0e28571181a15a460b854f010201dc1d78227006a3e7c32986550cb6303c35282950d261934603828b04da34540e882bd0b3a4c043008c1107de0f6a14ac0a518220a542028409181a15c460c429581422ffc0528c11010201cc33886470a9e01149a98c0d1c5a1d0c23c800926aa01ac14a8297181230649ab8bfb01fe120c06f8c1505de435a9abc30301ed4d56012875f0e4a2fec0bc817d17fa30241818810a6a702845ff808100ee0094022857118320a5c3af872517f605fc0d68392a6a306fc149820d03dd4d3e0528c11080a101c2048c0d182a306424d91908db71b6c01a534b813a2d940508bff014a3044040807502f603fc9a58c03269e100c2028c0f181a07fc10292b9040e0bbc23c80311d6e4c2a9a7c081013a2d940508bff2696300c07f817b00ee01d49a78c0d03fe081410382ef0062194c33880e508f20e6a9a7c0a117fe02745b280ff02f6011401280a5182202041d48ebd090600cc60a86530cae1c949a1829718124d367a98c18a69705ec14989da9d9303e407f80ef17f5094e145826d1d92094a8b9c479090645ca9a4c6470ce24d14177830317f64d1e08280e4a68b391471f8c0d0a9e15a41c684d9875e305a0d6c49b1829040e19784d9033e109471580810206301c04e8b65035a3d164ed8c02835b435416092bf201618bc180856f0c39040e197819f0206303c26d814e820710940818f451825040e0138103035a05447e150bda1b2302c1fc83e7182641461d889508ddf11e414d86ef002642f460046ef8d3a15ac17c80e481c31bcc3778ebf01c13fbe103801318021eec1058c028f7715b4385c813072913061d48f9d08cf153c2f54437813a01fa1b2c467182a0d9423d8c1302462ffc0bf867f267e0bbc07c802501020d5c60483031806085c01c865d0dea10dc392800303d910de040807700e63c7c60885130eba170421b4467982a0d9423d8c13024613021b2cc15267e009404083650752304467f80a517fe119c603817f181e011c7f79345051a422c60444c197fe0ea4260446786ca0e8c1d48c0b0f7630421b2c0ed267e191c1b28bff08ce130660880a52639119e2898ae286cb03e40d08cff0362048c1d48c130a1e11ec47b905120960e1c385836508ce13029a2c17d051e1c92790c3af045e0e247908038a687011414a8ed29e0b018c03684050806101c2048c0d181e305460c92b924ae)))) (q (q (q (ReplayFast.packedGroup 6 0x3bfe5b2822f18120bdc77f8c1916ca02240bb8eb500622ff432981990ce23054985847909063324606431186222ff27f2c35918113bfe5b280891dfe2ff40cc8fb99b663022163c279058d3bfe0568c0916ca3bfc600822705ee3ad277fc17716ca3ee41778eff264d3ee660490b11ebf0d646034f3f80f601cc5b28061052e0a741488c051812301c812819b032e067c5ff8bfb0cde305407f8f3f1802089c01886530ce21d1c840847926813cfe8588347178d199602186649e2f0a6c10d8401084a106420f8c151822303c1e0808d1e2e3c3279bc551075e4bc41c64221852e30641458c0704424d2a795c54f04093c560cd80f69e133c246048f15180a01bc03082890b02029478c8f29083a105c6068c19181e15441b18f2b16ca3ccc95f82071f3d3cce1818bfb020a3c82795c239257e3a1c7464f09851e0a747844f1585160a5c784cc071832029420e8f189d9b0ebc10d85551f393a3611c82a103fe305c0098015203e00546058013260230045fd823517fe08e40808225107604bc4ac83b30742304460685711c9215bc60c848f0916305418093149d0f08d473acbff1ce30c0c736c3571811394e1118c0087cb10141e08f990cba1bd43298647011a0f9460c85f50aa210f47168f0f181e10842788c1487cb10141e08f990cba1bd40468423181e17ec1f284389baf08f411d82370ad22d946038c011bae3034729807b25224c62729c2af0bd5375e2b48e768ecb17d42fc8741982e08ec603471b847208f460386ad182d1b7611a93188bdb08d45ff81010bda153c2ad85551832305c2e88c0f0dba027498e46dd88460ac403f819717fa3c1c8568c048bdb06f411a8bff012204040bd81f10d3a15ac072876506b6120c14d8c07182a306404e8e628b1f08e498e453b855a08d45ff817b002a4a2c6058c1506be07fc241854f0a75162e103820b043a300c2a4d2bd180d14ee73680e48a370bdc0de820b053207b41e4c69d0d3615ac76983b78002037a1d5c23526710c1e11e82a11ed908d61e48c1703a6413460483b7181a0c1c11a83ab002a302c98083a10a9a3ccc54084ef85ee2fea1d5c01503a60c1c0fb83b7181a13bc1e48c17046a300429d8c110472301c605835f07562fec0c790bc8757074c18382351802302c1db8c0d06be0f2460b83a1260213bc29d8c1103ee3e6c60a8411209a302404d8483070e1b7436c837507c218ec220841d18310c1e1e48c17076e303427790d918260eac0e9904d18120c1c7998bfb05ee24d2183c3c9182e436460983b7181a152460880151816074c8268c0905de004c600851b17f60c1c31b451b830e11fc7dc8e530cf6301c37282a1251e3e6c60a44ef8792305c1128f24876f074c8268c0901360edc60a8193084a3c6428d43b783a6413460483b707c718ec60c43b783a649ac0e9904d18120c8e11c851a83a70f2460b8c0307c6081c2778323182600547f28c15076e30347438013180a300498081c31cee46442a784950d2e2fec34c869303a209b460382f903a50ede1918c131fca305400a8c0b09de0f8c1038c030792305c04d855507420d7c20883890dc61b7c75886f30d2e301415583b717f6063c7958e8d084630446079055180e024c30092a6876f300c1f182070792305c2aa83231826005460583a106be3f9460a841107121b8c75886e10ad60be40f880071e790c8e27783e3040e300c1e48c170136005460583b70b1e304420e858b181a0d7c1918c05204a0aac6048f9b1e5630545fd841105fe39c2191c4ef0b1e304420e83e3040e026c19182a50e82301a191cc0303860a4c128841d1d1a3e6c79583228b1f13bc1f1820718060f2460b809b0a9230342138e87180a0a4c0e1858f00fe3cac0c98323832206345fd8c1518122ff4191847d05fe445c2ce854f0bd9163e27782b1054a146c604458b89de109c1f183c90136162c5fd8f2b00260a94124458b89de0f2460b801518160edc2c58013260239dc80f8109110d162e60184ef1d0e301421383e3040e03e43a08c071e120a945fe818d086d13be00a8c1909de0f2460b8c030aa60f8c103801318024c0482486a10e36162a277cc0b0792305c601855307c6081c2fa85f71822301c11f8c012602412435086e50e3613bc6098fe5182a3cdc20a8c0d07420d7c99044ef876e163a1f1cc0301360f8c60c803f0792305c2a9829b025604846098bfb04320be40f986a10e3600542a98c0b076e163c009930087c7300c1f18c0709de3034213874181363c54335c74100fd13be1e48c17042a4364609801507561554146801318024c040de8f3e87c70a9404d82ca8793026c1e48c0d07c613bc60c8c090cd6301c1228015054a3d7c86c8c0b18260e7c6eb8c0305ea39d47998bfb08fe061c7dc867b0dca42bc825840108cd39d6184818f0242495c90580f09baf15a491143c98792300c65fc23d0f750f261e48c091bae0f2460481eb0136436400a803f1826302c07c812126362fec184909905fe061c60c8935076230443778e488cd739d46098dd70cd610442028c151e6a3042335c015181632fc60183e318321a04335904b1d9a1b8c5fd8eb1255d39d66eb90d889df0f8c60c904d180639d412182451802301c277841d0412304273ac3e318320ac473a866b209a300c04d90d9002a304c605904b0dc63ac48298c07051a) (ReplayFast.packedGroup 6 0x2ff40ca819717f6302413c82ff062119de33b819d17f519de0cc8bfd033e30240178c0305fe3bc4188c677062119a62088dd318190c460178c03020e486c5b24071820e2d940098c01005e300c014817700e219a42b58eb10afa0c445fd457d805e300c0cd8c0905ea42aa188c10716ca004c600802f180600a40bb82790cde065c28d8c0884f300bc60181771ec5041e0178c030afa30240cd819709de2fec5fe81070ad63d22083c107182e15f4604819f182a13bc0cb819117fe022413c8c0d1ba62ff4021802f180600a40bb86591e06300418880709ba710542c7d09918310c460178c0300f20a4c146831084f315f4604819717fa010c0c88bff0112067c60a819b17f619bc2778107182e00bc601817700f2104484090711ba615ac60382930cb230147818279180115f62be8bfb031e4ce22bed20b005e300c17f829902ee15f485e8bff0112276a2bec02f180619e47588217005e300c17f8107182e05dc03c857d213e3ab40458c0106233014603827984f23e12083c02f1806086c083808917fe063c0c88bfb18120bfc90590bd0cf215ac758865924ae153c8694107820e00bc601821b02ee0c446068555075e4ad414c8c0909de163c75b80388623482c18844ef8322066c5ff80ff17f50c461888c0f005e300c10d84ef182a041c0188047005e300c32986570ce23fb4604819b032e2fec7a48bfc862300bc601821b09de160403d80791cd2399c737854f0622302c1dd80350ca619fc34b8c050e8239e47f9814904d11d0629885ab0aed041e0178c030436018c2778c15081a303c08383bb18160c461f78444820f0c4460c806309de30542088c0d020e3d0a277c02f180605dc0ce819f03262fec2778c088623018c037802f180605dc20a8f3f182a06740cf86b11811041e33f86610ce201bc0178c03020e153c34b81ef03e63014003831117f60bfc6048191033e2ffc60a8747081a11e499d431182ee01ec03c8195033a2ff460a840d181e16ac13483df06423d72083c67100c600bc6018177062230240838c15033a064c5fd84efa1722ffa188c1910336065c0cf8bff17f619bc60a8747081a11e495c8c0e820f1034809402f805e041c5ff8235031e46445b24107820e1d04089802f805e19c41888c0909de4ce2848c07b00e6111a277c18f09de42f283fc08f01160c8e5ff823516c90c4601786710622041c0cd858f17f63034191865f18310f8e1f18c148b1f05dc0cd8197033e2fec337907f182900be0838653005e163c5b2402f820e00bc60b823b046e301c6008eff81164b22017c107005e495c849803717fe0ebc0c78c0d17f615c41918c1886233bfc5b2810703f60bbc0179091180e08ec60b92570ca619c418890d8a4af00c401b808d075e304488bce4b1819436660482ef0ce24ce485ec18f031a2fec3478bfca1233bfc5b282ef005e022c01886530ce21cdc188c1910336065c5ff831117f540f611a8e7a9dff041c2c7c2350b1e2ffa083c107031e2ffc29dc19b1cd9041e29d90d9020d14ee0398eff207a14ea77fd28b217914ee85e8eff18322fec03c9091181a14ec2a781fea12301e482ac56d03fd041e5fd802f02ee2d949059117011242446099055020e15ac32c80309dff2fec0178eff24ae04145b2525797f608d40808bfea22f2ffc0c88c09032630540178eff07c542465b2802f01fe424477f8c18a1232d9479f80ff005e43640448177212200c40009008a123482c012802f02ee022486c8eb51d522ff414e8197181141565b2802f1826495c23e8c150332064c5fe8bff0112436475a4fb9825e00fa332c07b072500be03c820703fa081c7dc802f0cca3a1c5fd4fb981f23ee45b280131802089410e904da122305a7dcd1170ccb081c7dc866516ca04140174fb9840e42f2332c6650a9e081c0398fb90ad215b460c8c0d0a7640f607c803e8a77104c00a8c0b05de08d45ff903d182214ec1d58c08a07b104c1af8091073a41541c48c090dc2065c0cf856b0cde3cf460a4fb981b2305c7468e538456301a332c20700f207fa017c07916ca4a3c60b802f1ff6394a017d28f182e15a460c802f17f6066c0ce8fb8805f4a3c60b8569183215b4606841316ca42f40178c15033e064c8268bfe805f30342418c190a9e05dc17780e50cf61b94332838f005e001400486b305220a5c603903d18094a3e1178b649dff01e40ff8569182e49ac6068eff251e2d941d7882ea51f305c00a8013203e4c0441d4eff982e01e40fe80e917f64a3c2418c15033e064c5ff8eff1d1a4c72947c07903fa03a45fd8c1705de05dc072856b0cb24a3c5b283af006d4a3e03c81fd01d24a2e11a8e8d1cf5045e0c7811717fd495e6098ea5022a063c5ff520b82262ffc0c79191820a2fea88bcbfb031e3d7e0898bfe9e7f104c20a840f181a30549728c0e8ccb120c1c64323864606445ff866501fe1d062c78b648647302419187409b67194c3388f828e832d940828c090e822ffc0c98db28e83302477f8c1704763d7a332c58f033e305420a819717fa19bc0bb807916ca022433282911e7e1d0286cc2ef217b01e40fe50af85ee3022826cb65209a394a82ac177053a104c8298483182a06645fe866f00861aca829d0630ffe01140028c05071e153c805504d9dfe305c5b2808900f2410c7fd8c0d0a9e15a460c84132651)) (q (ReplayFast.packedGroup 6 0x39ea2b7c56f0ae618723acc32f17f91d0e14d8c19005e107478f471988f2143c2898c1317fe125411a8c0d16ca0ea494346ef8a1e0efc577469d8aa60a6c10d81ef0d421bd478b4669804e00a48458bfa8ccb10242098c111e523032004c2af040e0244017823b182e0f0433480351e32194c05086470ce22ffc089869d17f619ec00486650bd51a765ff8e6d060647ca33dcbff02f63e0c06f8c0905de47ca2f6c1870cae009c0489343180a194c32380d9005e0004004872505320a3c6018c070bda2d94332900b040e08ec60b86691e3219de1ab80a117fd19a621383e5181919962a785710e8630322f6c23920164afc2b48e8c8acb024401983a907820efc6068c17182615942b6848b072d15f6204829d1da514ee01480450122085c17a8ead0d363fb49a18c1502fa061c5ff8bfb1df24cdc7a08c1289df084c94043b7884e00bc1d5c2a5086d0c1e60181bd181a411c35086e5060e0eac60a847b09064c8a1d5cc03181a06f4823869d0ad61a6c209829b01f200a411a8bff01c2304404881cd1826049477b8bfb1da60be41db41cd802a0732183d311263d072e0528245007e038460a802f0646306400a8c0b002630041838c03037a072c6068f2905464c520e5c0e1182a4c6c0e5904718261a8409286e517f6120c9884323854a3b7a188c089022a00ca14bc1231da909e6048802b046a00545ff8c0b02fe0e747674255852e09520bbc54f02ee4234601420f847607fa0bbc02f0ab6306421482a500fd040e017823517fe174460784211e3210dc60182a50ab63062070c41b013e111a038c425046a2ffc0178fff072611e4247849b18262fec0388c030ae215b460c8c17020e0384608809f2546040a070c40901c1041e0178289052205da081cc17005e027c00a801325123c6480f9301214503860bd8027012214542fa83bd01c210f2038cfff046a2ffc0388c11020e083c60b856718320a6c98d8102841f041c0388c11084a08d45ff802f01ca040c144828d02ef10dc60341039ffe153c212839308f2126c5fd817b01d63024048906b16d230140818bfc820f01c4608823517fe10941c9849b17f605ec23c8fff0a9e01bc2048c192132305c07282f91e9903ae17f90a121a503961078f2480e308d45ff84250726126c5fd817b08f23ffc2a7802f013e019c60c8e8118120bfc03f80e5055619e46028eb12065019e11a8bff17f605ec377402f84f22d9411a8bff005e30540cf8e6c805f09e45b2810700e2304404880eb181a00bc601817700f6101c18880f90026300400a83951816153c1d9806720ce4132188c27916ca08d45ff83110a762fea188c0711822101c13c8b65046a2ffc04880eb181a00bc601807b0646065c604829905fe0c442a783991cd211e460780470ffd0c8e0178c0304f22d940098c01037a2ff40388c11046a2ffc289840701d630340bb807b05f23d2410586790cf63ac438c81f10a9e0e647348479181e133c27f4279820e01c4608809101d630340178c0300f60efc1e08c13182e0e541c990c70a9e159c23c8495182a30645fd866924160a6c0738b691812065c5fe4117a132305a083c0711822041c2038c15033e30240c99338820f041c08b8bff04f22d941918c0903362fec080819717fa00bc60182f91e9219e47588013180206f410581f08647045c99c4311805e300c0388c1101220a640758c0d01ce11e4332406780e2304404880eb181a00bc601807b0086019c5fe8195032e2fec60480e708f20e4a13cc11717fe01c46088091005e300c13c804300022ff40ca819717f6302407f90b51efd09e60388c11012200bc601817704f2305c10d8ed1053230240cd819709de2fec5fe80390ca619c47a4427981d6303403d82791832159c1ca427980e23044048802f180600a40bb920b05363c6a0e9c49517f5045e0388c11012200bc601817703a6063c0c88b6517f644846044091811a024419141078a9e03ac606807b072903ae0178c03020e2fec0cd8c09053201c4608818f17fe02440758b650752101410c855b022e306210cc2170c89045e03d807908cd03ae0178c03005201c4608810717f6063c5ff8091080a06545fe804302ee066c60482991da61a6c36f80eb024a09e4177801501e6302c23c839d1ead03ae0388c11020e2fec0c78bff033a30542898c13022e0e9423d888501d62b8a08bcc13020e045c5fd410780e23044202802f180600a40bb810717fe024410c8483182a067c0cc8c0917fa19bc14c82ff00863b4c359869b01f203fc5b28279805e300c0398013007e3004103909e8433086460480711822041c5ff840501223af45b2802f1806004c600820b05f217b210cc0711822041c5ff840501223af4188410780e23044202802f1806074c0c6819303222d945fe8c1518120234241875880e300bc6018071182e08641d58071182e041c5b2802f1806004c6009261037a30240cd8bfb05f209e40f843ab820e2d9411a8bff005e300c34e856b07562fec0808f4917fa065c73643ab83363024083831187562d9213cc54f0aaa445a047c6dd16c901c60838b65046a2ffc0178c0304f2301c146808f00e109e603c82451ed901c60838b650026300411a8bff005e300c038810117f6066c0ca819d0afa30245fe8c150d36010c3348fec80e300bc6018677182a19a403880430002) (ReplayFast.packedGroup 6 0x9e4033823d18060be4855851b0d3630249968ed280cf0c8c60c810317f608d45ff81011c921eec03342798d0241fc1918c1902062fec11a8bff0202038460a841502f63034241801520c6302c988835f18060e3c11e854f20a60bbc1004103846a2ffc38d8103005e1b746038015013a10f41d582791832305424884210936304c72f8f24887b040c11a8bff181e174460684950a92304a13cc6dd180e005460582450a0e040c01783ab183209e424a8c130f760ec44ab931b180509e620380151816141c048810308f230341ce835f070e1b7c379843d0ba6175c3ec82788757108c1d54103805e03c40928c131d1a1bc46068c110a0e0e940818c1508f62b8a081c02f01ee03c43788c11046a3a346068bff0ba2303c35386dd180e3a1c601801518160274048933d02061084104931b086e0a247d246a797fe05fc0bc86a718291bc6746802f01ee049460983231832004c60080151d0e1bc2746c125182608d45ff8e670a921c6e608835b0397072c6034549981e10b436e8c07048a005460583f907ce3fbc8284507846a2ffc28985151eb23052104c405073a3cba047c71b0dba1522015cc0d180600ac600820918323e1c047402b851a00ac048840123d630642118429181e3054023927b0a0e1c9432980352109141e0bf818917fe2fec11a856516ca141c9434209851a0acc2118c0f0852305493d804701221004017820916ca4a447688e7b82fe2ffa737cc07083e303c2128c15084e306483f820503fe081c14a808f10170f0440542958312062c14a480b808e0a442008ed0860b0a9c60a84070122401c6008765084e30641828c170782089c2fa80350ca6197433886f5087a143c609839708f212545fd8189040a0bbc9a3430584764152153c4250eca202c60983bf084a00940178c070736126c5fd8ea51cde195c153807f060a374a153c091055a0a9c1578c09180a30640c380450af91d9601780091e31083e1178223182e30042b49006801302845ff811301422ffc0528c11005a020410790c11c7e081c11d8009180a00c460b8c19269619741e0876517f61bd43ae8e659efa3052107c0751cca083c60b4e6581422ffc7328e7117f5399604080a518220f048038c01044e00e4329867101422ffc177934b0d1e30145fe83572016302416082cc860b301c2c084ab00ea08141aa8c09060a18da2f3cc0100ee01d460385e7215a45c2188c081062200d45ff821f0142301a713c65709dd1d6e17780ee8d6341fc2c7d28d087a305c2fc858e8acf305c2b38c188d532fec0c386b08cd70eb488b406780ce300a334ce690b5d1996297854a86470c8c332842d19fe39ea332cc07083a00bc33546618ad217aa2eece6516c90c8e0178f5c81130c0c98a406381122ffc016907f180e02446088063010200bc02f83231e523c8c60c8c0d182a15941178f368acb00bc23c847b01e2048c60944d3a32241fc6038091182200bc016805f1e52303423583af0dca1974997405f96ca41fc60380911822020403e82a505420a7c60c8c03180a154c10d86970d421b9402f8c0d187a0d8c1af8c0f0883302c1f1c3ef0881017e5b2907f180e0a84601821b054a30642a9829f180a1a5c33f8653054630240448bff00be03ac07c812309a6304a075c02f261e03c202fcbfb20fe301c1508c0304360a9460c8553054630240488c1100be041407584791c910a5e5b2808917fe0f8c601907f180e02446088081040e00bc1918c190aa64b4c33f8653052e304c08c84d3878600da235c02f01020244608907f180e0c8c60c8f2900fe303420b8c3d06c6303a1f1d07f180e02446088081005e0a841918f2307c510e615081fd06062fec0828439181a07fc2a7802f06be11ac60c86651c4e02447b68c1088d7153c0178569182e11ac7ae8c1088d702442028f3288730a840fe830317f60c040ff82ef0a9e00bc93590550ade306460b8e8d0cca4c4c5b28f29020a08bc60880910782159475a865b0cba2ff439486f50d52163421c8c130a660f842358c0b07d2107c26e83d888d711ac1bf413d8d4a0ab409e8c050b46134c606856d2086300468a820f180d04f63308671081e172c1e38669180e08ec95f900b05de0c0c7cb85dd17f6020409e4669855a011c159907f0bba3fec71f83030cd22fec392818117fa1bae14382cc8bbb0ab43238047005e153c2b68c0d00560d8c1c78725071211e49ab8bfb0eae05ec60a8bff24f63e6c60844d3855a0cec1b1802b0daa191c352840f008e1d6c2d185dd20fe34543928c011ff608dc753854f06060e3c5fd818109a5177620786d506c6168c1e586eb180e3dfc2a785c10bb93dfe11d834c9ec7053c5fe4c3d875e30f27aec0a506451d1e0178747054a3c8a3a3cbff180e3f945ff8b651eba300c2008747211e303c2058c0d0ae23cea3a3c02f0802143423c80ff00c619bc3a3856b0cb208a40184f5d80c601b403789da9eaf041401c4f4d8852436a7a4c42125e93d0e2ad92cb1e353c7e0c489da9e373e94959838e9e2f10646084ef9842e300a778cc091c56301276fc5f926993b3e0488f390872303c1f090349d7b0cbc6024e8185f2300a737d07f25a2374e9498c1699e3086c67887608fff109420f8c15099e303a2d3c5a70ffd2da610b8b64842b00bc10a821b180e10dc5b247ff89c20f7a2b9ccff014a))) (q (q (ReplayFast.packedGroup 6 0xdc0708185180903860708c0f181a304401b802f03523c6460141a980be009c5b28f0f0dc63ac410b869681c303846084185805e3c72070c037005e3c646018c0d00be038460c8185250a30120c2c405004e2d941d48091052608620bbc29f058d03860138b650536085c0138b6501223d52057c02716d100de606805f005200dc03e82ca806f01f460b802716ca00bc103824104763004601803718324124350867f0dca194c8498bff00c630447918417182a303c3ab8ff70aca2fea031c3a91f3100de0138b65005e0c8c2148c11182a024471683a922e60bbc01b405f8052305c0138b6500be300c0708207048230040c28c0d0ab615742ac8c190646498c608826b01220ea4202817700c63e6460a86530caa191c36a86931fce0b7c0d48423181e011c1b1928724e21204241860f039602ba0d4c55b18320a9423341858a9e06a40138b650052305c070820700be300c2a78091039a1004212841f084e30546078c190536074c60583971f1a06141df8c13092a3c7c5fd4185808e02440138b65005e3e647688653031206140c5864717f62ff4604849d09321c6424a814f065a11c4822861d07c215041bf41d3885a0ed41f48f3906c23e642e686530daa0f2a0e6c54f0729072e2dc84cf079d06b607c806780ce2fea070c05f1806153c04e8c190ab6303407081a99c963042070c0e1020f0a7c16540eb9d922ffa072c3bf0a1e3d9c7cc40e18122027460c805f1806156c606854f1cd2303c20780470536009c5b28c050386168c1ca83971ffe0b0c60a826b0b66095437786ab182640e40e94063841a06f47cc81d10d2a196a02fc54f0052423460b4029804e2d9401780290a9e038402f8c030eca018c606855118323d7408340638542009c5b283051e2d017e014802f0aa6155460c8c0d054a3c4201bc6db25e500a60138b65045e00a460c8581004e2d940178063006e300c2bc829b01ca3c7403f8c0500be0a8c022869718121a6c33f8653035200e407c80eb17f63a940c382ff1e7e33c20d4c02716ca0f0c60990c71e7e3fb460a4037805230640138b65005e3c6420081ad181a0ebc0e58c11082e106c7848c0f182a0d8c61e86e50cba07340d4803709a607c607c80ee839b009c5b28047075e0a54768808909a5072e04881a8835b009c5b282a1005e3ca460883c10bea3e6432d81038e521642031c02716ca00bc0818c030eca0a8403181a9181a3ca41828c1080c7009c5b2802f09a6018c07c80ef0606302414b81fe8353009c5b28f9f181e105c083c3e51821040e0148c19004e2d94017829b01ca01fc02f8395181a104c08140e58536009c5b2802f00fa10040728103181a3ca4212841f1822305460785f507823c3434e81850316070c5fe8c09180a0cbc5e381bd1801040e1d7864481cb009c5b2802f09a611ac03186e301f23ac47a880ee805300bc152802900fd03860138b650436089c6019007180100a60178f5d1822009c5b28423181e109c6068f0f0dca19743718eb10dbe011c2148c1508020f0404882a50052300c10780348053009c5b2802f1fda3b3475c8c08804f41a436e8c07004e3064014809d854a0b2a038c1ad17f5009e0138c17005201c42a78551181a154c3858c02811f09b415e4071804e305c0388c0d002a302c1d08029002a009c60b801318024c041128959203e256a038c027182e01c420c841f1822303c0478013002a302c1fc83e7203e4c041d98ad2811f01c40138c17083230442fa808f005203944098c02811f00a44c9841f181e10646088029004e305c009801526020fe41f3901f12cd01c60138c1700e2394c0388027182e00bc04e8f1901ca300a038c02f00e2300c36e8c07013a3c62038c071182a4c5420a8027182e08d45ff802f04ca301c151843680e3009c60b8107046a2ffc017807100da05f40bc8c0917fa4c4c3674071a07a041c017809d1e3a10dc60282a318121a5c34c8ecb038608d45ff833f04ae176c83581a900e100a636e8c07013a00a40488c111c9a1b74603802f046a2ffc0478437054639b2047cc0d040e1b74603823f180208e4601802f004e305c014809118223d7460c855320921a8437284170836303c60a8ff70eae11e45fd830701e100a636e8c07047e300411c8c03037a02741038027182e08d45ff802f011e10dc200802900d61d0c14d82990526304460c8c09180a0edc1d584291db630346078c15074e0d8c28983890dc21b8c38b8eb103e20bbc8b984ff099e4cc2014c027182e00bc36e8c07011e10dc20082391806081c11a8bff005230647ae83b7085230446068c15074e15540bf92b48053009c60b802f0dba301c0478437080208e46018029047e3004103823517fe154c824869b01c23b4c0bf8c151dee10940e68c1281c3305c60185530b96011c0af8c0f083e15e2047c6dd180e08e46018207004e305c11a8bff05120a94151829f18323024602855302fa41ac20484151822038460a4067892a03c2013c23517fe009c122931c804f40f411a8bff00ce3044048810317f605ec013809d039630642048013007e0404600808f181a1eec60182f905360f24855408f80ce30441c0808f0b160c1a0e5c067182208d45ff802f076e0eac60685d1181d019e0e583231832040c5fd823517fe027c08080e1182a10540098c0102f6009c017907f0d02) (ReplayFast.packedGroup 6 0x107c715807f18120aac0a0843b1ccd05060158c0d008e404a033c13b180a023c608802b181a00a40178067072a38ac03f839318120aac21d40678d36009c5b28025005241fc044803718060a340158c0d083e303c02386630c92084c03e813b180a00bc0338c0906a23edc1778321065e07b45fe80070ffe050209dc08900563034014803718060a340138b65042641fc012802f038641ac7fe854f0d5639a473b8395181e306403e85a304ae0cfc7798c0882070ed47cc408f864600ac6068419039a023a073c17b17fd023e0478c0f183200ac6068419005e040c0738e2b180a168c01b8c0303860224014828d004e2d9410986970d323b2c37682570642110c1f083cd099a04ec7b14103811e303c023802b181a10640448029006e300c146802716ca084c83f802f02ee41ac0818ef082ef00a401b8c03051a41fc0478c0f008e009c5b28025011200ac60682131da200bc2a78ca70cd6304c24a8ea917f603e407f8ed517fd040e0448029006e300c146802716ca084c83f8025005e1d8417782ff1d5207c45fd40e798121064017818703162fec60a849b0a19023e0158c0d1cd2153c60c808f181200ac6068e67011200a483f803718060a3423c80e7261e2fea06dc02702322d92047c02b181a1064044802716ca00a401b8c03042641fc0178e2b180a3924734854f07c61a5c7558c0b0cfe194c27783b9182612549728bfb03123052044c08902063042044c0db182a00a401b8c03051a41fc0138b650426022404786a9181210247318c18820700bc0818c19081e303c35a8ec28207036c60a8029006e300c146907f004e2d941098089011e1aa47318c0881b700a401b8c03051a41fc0138b650426022404786a9181200bc2038415081a304460c8c0f05623b0a047c401011e305420384471821023e01590c7181902260158c0d005e023c04480f0811f00ac606802f267e03dc044c49b182a101c20a80e1182100ae017802b00da0224081847901e24cfc07b402b806e300c0158c11027a00a4146802716ca084c83f802f0c8a0eb46098177011e0bbc06d8bfb01ee03bc24881231cf6305206dc08f006e3a02047c177005630440138b65005241fc01b8c03051a084c09e8323183219141d18c0b0352023c92f8c0f082e0f8a047c0f9005e11e406d808e835300dc601802b182204f40138b650052084c14681f30cfe194c83f8030830b048c0784177806e300c0158c11027a00a4146802716ca084c83f802f0112040c23c80f701e20bbc07c906e827b156c0704103827a102c2088c0f0206305209ec02b182200a401b8c03051a41fc7a180e0820700ac608841b004e2d9408183a30881040e0158c11005200dc601828d004e2d94109907f1cb203861918c18811300a401b8c03004e1772015c381005200dc601802716ca084c0178f870056306404490c91809022601b8c03004e2d940148213051a101483f83a90c8a153c7c38c19070200ac0448c09056203840818f6917f5040e0c48f531829038601b8c03008a10140138b65075200a4146821320fe3b42044c0371806070c044408f81e22fea044c02716ca0ea4014803718060a34109808903da19fc32984ee811300dc17a8c02806f00dc1568c0900cf0d5401440378052009c5b2802f006e30447618c0f011230341148066811300dc608802f1e4d019e01b8c11005e019c33a8c1480cf00dc6088029004e2d940178067075e0eb460b832318263064044829502fe06245ff8bfb024603ba044c29106c6102c023907f004e2d94012802f1da61b7c0478757071e2fec0449172811f0a4483f802716ca00947d18653005e153c7fd8c01259203e476a8f5e80cf102c0238037182200a483f802716ca019c60b832318320a44768802716ca00bc14a818b031230245fd813d01de194c07c803880cf00a483f802716ca00bc03f841d183215442fb8103265500de01482b3004e2d940178037182e08b41e0807f00ce39bc60686ad183210a42118205182a303c0478bfb01230c0c39b408f89064a1c372865d00c5019e0138b65182e0f040148601045a41fc017808f181a15c4212841f0722306460a8c0f12ba07ec07b80671015023e2a7802716ca0f04014860120fe00bc3568c190852108c60a8c0f1e1e1b7c37286f30cba1d749688bff01f206e201bc029004e2d9401b8c0d011e153c2b48c19012208a4013806316c902462fc8405004e2d941d4907f0ca6197432386f509e5023e0ff8037181a00a41598ffb1802009c5b2821f00c6196c32693071bae306202fc28b011d00de014907f004e2d94012802f0ada410c1538c01182a087c203803718320a442fc820501ca0a546098e69181e011c76381ad1d5100de0178f108053009c5b28c070052305c01b80e11822017c60182a10ada0c12033c18917f5017e0138b65042e03846088c0700be009c5b2802f00ce30040bb8c050d2e1a6433f8ecb0ca6024403f82a50546306460484090a7502460e18091180e00dc03e841f084e303c60c8efd04a905de0488177180d019e0708c11180e00dc02f802716ca00bc033409181c23044603803700be00a460b802716ca00bc103824104763004601806780ce194c33f93512092301460c84271e39019e0138b65012200bc7cc8f03077e03e40828067182503866038e4d006f038401b844681c3)) (q (ReplayFast.packedGroup 6 0x300a015c0290102009c5b2802f020600c467f80ea801730240138b6500062fec082802716ca00040018bfb030e00a404082f700c500260018bfb1812061c0148081004e2d94177800b180600dc0008033181600846008009182233fc0528bff180e03fc0314009808e303c01480211802010c5fe800105de000c5fd8077004e10b40048c07014e00ac3298671206211e41c98c0d1e7a3d2460a402b804e2d9410f8029010201dc01a92650055018e06f8eb7259100260018bfb0052009c5b280a100122ffc0fd80ff025a088c3b94033806e0004177800317f6061c0148081004e2d940318c07014a02846088bff076a03fc804803280c700dc000800317f6061c014806319fe1ce2031c2ef00062fec0138b6500c619c408280de80c7009c5b286530452040a01bc00317f6061c0138b6500ce3b1c603402b981a0f046e9400780561c9476986b30ca61a6c003803303ea0ea42a7813a805700a40528c1100062fec040802716ca000406f80210ad6302c32c925c8017000c0f58308800700a40138b65001602845ff81130122018c33f8029001602946088037010201dc03a802716ca01c417786310112300c015820705823ab40478c0505b2000c14d8c1904c6187426084991819000e0448c0300c619fc03882ef0056081c7568c050052002c04780370c6202440508bff0102009c5b2802503da000c39290c302f21d62015c0891806009c5b2821700550246014934f001500ae0448c03006e01c407682ef00c619fc014800b01422ffc0528c110102009c5b2802500561dcc7568657180a023c0488c0902fa434c14c857d0a9e1c9460c903f080616ac6074091806e03b4014800b01422ffc197816d1031023e0448c0300c619fc03882ef1d5a3014014800b178e300484f921d1811022603880290016028473a407180e202246014071805e03bc014800b014200dc013807100c6191c014800b01422ffc0528c11006e11e4040802716ca0ea42028ff5250e0e3460c8c0f0a9e42b46028293217e05fc7324089805e03bc014807503fa00a40138b65001600242a780a51822028401b8479040e38b4038c135092a3032031c029001602845ff80a5182200dc040802716ca00bc3298063180601c46098495181a0ea40448ee71d92081c01c40898052002c0508bff00c639c460140718052009c5b2800b0ca602845ff80a5182202041df8115062249749938c0080c7194c0138b65042e00ae014800b01422ffc0528c11006e02040138b650056304c24a8c0d0752044c01c402b877e045401c400b806e002c60684951826009c5b2802b077e018c608402b806e002c606849b182a1254609802716ca301c0158c030052020471386f300c63044203850f0b1d018e603802901464c62005cc070056300c146802716ca084c01b847900c6194c323867f00e2022409e81ef00160e2a044c089182600dc23c80630ca6191c0389287181e301c0158c03051a009c5b280290102084c72c8c190d4a3044202904b216e302c2a780210bcd022603880630ca619fc3238c070056300c146802716ca084c01b8479005200bc2488c15082202241c3813d0016029c0f681230eb501c60318653180e00ac601828d006e11e40138b6507520eb46088c13027a12440448c1480c7009c5b28c070056300c109803708f200a40408063182a124460983ad01b600e2031c28d004e2d941098029082201c40bf8bff00c633fa038c0290102009c5b28f1b027a018c608402b980e00ac017809101dd00ae60380370052020403a802716ca03b40388c0d092a126c60981fd182a081432f82070ada306460b84150bee03940154071806e03b407c8c070052020403a802716ca01c432992c9180207f4103823709b200e2038c647006e03b46038479004e2d940388c150822023c148828b18324d14602408f805201d479580898822191c0148081004e2d94012838d071e0ea40028cff1cf61c92038c03708f200a403a80271efa33fc93d8205080a153c1c64037805e03dc0388c07006e0244601403780e2301c01b8c0d005e03dc07880f90052020403b802716ca084c044813d18220ea401c86530a1a0d92044c071180e0a340138b65042600bc07b80f101f20bbc014808120dd01c601b8c0d005e03dc078933f01f20bbc0148081004e2d940528c110752019c60483031806085c01c86530cfe3e74014807700ea156c2338c1880cf19dc0144037805201dc1c9402b99fe04d2014c02716ca00bc014802b181a023c6088067006e10942138c15183205fc0c48bff17f601c4044818518260efc2878cd68113019c0158c0d006e109460a818901122fea038c0670056303401b8425182a06245fd802716ca00bc07c811901e212546094037806e00ac9a04037811e30440158c0d004e2d9401480371806084c83f802f00e230247158c050282153c34b867f0ca605dc24a8c1302323d020bbc02716ca00a401b8c030426023c608802f005630340388c091c5630140a0854f0d2e19fc32981031816019c5fd8189182a123c1ed807e828300ac09dc395181902260478c11011200ac6068037180600a40138b65092a126c6098c15077e143c71386f30d6101c6033802b181a061c0c5807080cf04ec602808f182202240158c0d005200dc601828d004e2d9483f8025005e019c7698047181e) (ReplayFast.packedGroup 6 0x74c18c899883a706b418a89a8839b03b406d41cb88b63f120e1c9bd035312e40d492dd0b3216fc4e941a9897212cc4e884bf109610d42558581035227548c4890d062a26b418c899b035b032474f41a98c3e174c30187491c8618fc31e9141067613a47ee89ac831312b43c841878a42181480b85b0830b00bc2bb4181948a28540bfc33f1dc505f61ab8b9682f7479c56f836f160505e62b4820282db18943818731200505060a0816d12cd05de18e831510d505b6802814106da25620a0d0a5200904f604d90248277007400c8172822f06340a6411589da1fca081d2f7147d03ae19e8e410ca20d72073c25d050902d606780b481cb03a416c912a81c34adc7b740df85aa078417340db803a02e60098130816b07847f140af815e02dc05c88de815f23d405a8a3a814f13b459f4091966a13c45a6408fa3b22d3a044c08919b204145cf4089822604045c440818c26186c186407187061582037cac9076a2f8a036c0a51cb501ae96688cc80cf115c9704065a05e3942031c4c51fb100e616c803880bf3eb48e240399f7a47d413a91ac806f067c286403584ba16d2019c3d50b6900be30c8611061500ae0ec859480530ac47c94027868221a2005c3f122b100262f185eb084616d2003c3d31f2d000e0018bfb001642bc00582ef005e300c015800317f6009c5b2800917fe03fc0038029010200d48588c01044200c460286530ce200cc337867a806b009c0048007006a00a2005c0270012001c014800b006b301c053829101c1002e0178c03000e000c5fd8029004e2d9401a8c09006e30141108c010466002a01bc035181200ac0018bfb004e2d940048bff01fe00a404080331d6a2ff201ac029014a3044015800317f6009c5b2800917fe03fc003806f00d6020414e8c190062194c2f68b8c80673f0c66a82cc805f0024003829905263024602802f17fa05d47e1402f80062fec17c80290056009c5b2800917fe03fc0408eb48057009c5b28ef9000e009c5b2802b18120a3c14e8c07041e3062015c027005e2d92004c0070052009c5b280a1180e0a341478c03181200ac10f8009180100ae00380290142301c1478c09051630141488c19051a300c037806b00062fec0138b65005630340198653269211e42418f4d182900ce0148cff004e2d940508c07005630341d4800317f602047ab402b800e0a3c604828b180a0a4460c828d180601bc035800317f600a40408077004e2d942b8839b020a11e401893490ca5001e0018bfb005202040138b65000e01b4015803319fd00ae5ff8035180e00ac014835923e6302201ac00700da000c5fd80290102009c5b280a5182200ce0198f448057001c0158c0d00da000c5fd8029010201dc03a802716ca0bbc01a8c03006e102460c803901422ffc07f869f042a045a01cc00705de00d46018037080e3054216802b181a01b40018bfb005202040138b65180e029c1098f050d3e123c752403780062fec014802716ca304467f80a517fe1d146034035805200cc2b98c10806700ac606802716ca101c2048c15183215c4153402b80062fec0148027080a104c2088c1119fe30643a38c148013081c0138b65004208a46058439180d001e0138b65000e00ac6018009005f081c1148223180e3004005c0210872302a004c00317f6009c5b2810500062fec00480e7001200e432d864d0ca6191c352800317f6062460a818117fa001c0158c030066002c603802919fe00bc1808035181a00dc600805f0dd6301202fc0290102345402f859d0bf236fc60c4037805233fc03a802716ca008460583b504120d7c2a7838703fe11e49928f4d183100d60148cff00062fec0c48c1503022ff40138b65054e125c2b7402f805233fc00480390cb61ca432686530d4a000c5fd818117fa001c0158c030066002c603808100ea009c5b2802f06a6301401a8c011d4e081411b854f182e18041e0858d0b8e0af201ac1bf04a5002600380090067000c5fd8029010201d40138b65005e01140218065000230145fe8031065e194c338834901bd00ae0018bfb015e00ac60081bd0066194c33f82f903d900ce0138b65015e000c5fd802901020414018402b804e2d940018bfb020a00ac60380af000e000c5fd802900ea009c5b2802f006600d40c0818902f62ff460a8bff19fe00e4329865d0cfe1bd401b8c0d1f0e306486b82ef069e3ab475e40378052000c5fd817b17fe33fc0c48c1503022ff40578007004e2d9401b802118163b3c30085f90ace3b7a01bc02900062fec0bd8bff19fe062460a802716ca0efc01b40398052000c5fd817b17fe33fc0c48c150102009c5b2803924f60efc6068037a18e304a01ac0af00130024014403380062fec0148081004e2d94022804300ca30145fe90830d3d00ae0018bfb005202040138b6501422ffc0bd89da8017000c5fd802901422ffc0bd80098102009c5b280251d51001e0018bfb0052020403b802716ca009460481870016301c05280a118222ffc07f800918060bfc7b88007180100260018bfb004e2d94014800b180e02845ff80ff00123024040802b0ebe00c40008db28057081c773400b801200cc0018bfb1812061c0138b65004a00a40408ec5001230240018bfb004e2d94000800b1802008460580330056194c33881051f0500ce0148075004e2d94103821303fa))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc3bc469d84ba457a34dc04905051a668bf8b4a8d2f01cc8e34695803605d2340c1a7118919ee93787668cef0d9c73e467582460c3a337c0cb06f211da335c28100320a0a317d2d708e1115627c845506160c3c19d80d90df1061631782a3054a0612331c4f10ef10a3e14784ed09f22b8a32ec05b02e1196e2f389c115e9195e2ef85e100fd19462ef9041083e3e5a2dac5b5123e0c7442a464d86322882324c0751cad191e0c780f48adf3fa423b84ef003615ba322c64506260c6c435464593fa0c5c42a4643802a092a31ed22f233915fe30b857e8c3b0c6c50f460f86e621fa2f6c5b90b7e2bea2f3c5c70b7e271a2eec3d509c5176e0a584e28ba3016c3fb8b7524d24a5c0b945b586360c6441744d780b649a40b983c709ad168e02d82848b3b172c3d0459584ba45f401a4591a46e025e04b82c88b1b16341978fd48b1f10a4798458d87aa00cc2d985311ea515d67e290d10c2e15d22c5c0b11d2915d61ea80331f86138a2b9ce6909bd15c613d922f204d15be91e8174887310e412e80350b6618646d88f5c820f028408345678746368a2b2cb8b0226336a2b0c10502022e822afc1e32029157611182171ae90d0e31183430ef115661d18d5c8a9337fc6cf85551be1126624c8cee8a770d040c44529a4ea33aa293c211174914760808b968a372ddc30b8fc484c7149c13145078b6243d227fc4831a0913ce24c8cec89df007c8da433784ba3f3c19b861905b2067c7578fae866318741988260853b0a745f792731c35136630c86150af646f42ba429da0ca0a745f344d392260c644cf44c586ee41ea260ce671f9512c671b8d931c35128e26386291631055e095801508ed054e61a815702b2054c6114411a352104452444a18c7637ca1d0c3a1202112767098e21073a38c216ac22701760b5224dc041008e30b21bac6730db20dd224cc499090611f46f544999bda11fc6fc449786ae0d6c6724481920a16ec478446b832206da233cf6d00fa101a1c3c52f070e0822224c2ab0eda46da221cb5709e22d12220d1d114bd10f608280fd16f110ee64e810f16fd10e612e8282886f07541764415884649e2209c3a9216d104627c8a3e87130e24730440f88b6128a206ce951d3e0d2a205c0af104e02ec4334407814a111a201c045008231521f4c25d25050f9e23d847d19d50f9630a86190aed0f8e1fd801b07ed0f6e97086171fa50f3e259845509d63c021e6c61f09da190209cc1a5097604e21e4c3cd0792470c51943cd90aa217c25c8858879312fc25d8a1a80cf130c03343c39d1613521dbce911fd5018e0658062875700548d141cf8d26073a1cdcb310b762c0a1c8d0e712090e3e0ff900b054209fa1c6c5b70b7628b21c5c5b703010e267ff8dc0870f17847cb42ad81020ab412b4083810600c21b2c3651a8617dc6b343658c0217d46a543638b7e28b21b0cb010b6e2c0a1afc9670b7e25b21acc3490b7e0b321a4c34910820c6c498434986320c74433433d94a6069c46e426584ca1a1a193c52f0b32151a180c45b0602137a191cabf0b722b12190c321116a16e445c43218b7e16dc4594311911e0c1e2df8890860b0afc160807e84ab095447f81a311590c0e41081ab11d50c0622d827b1f12128217fc4690d7a07ba172c33f1c290b5635e82e4859b0b34495831b10750b3618e831910c10b1e19f832685870d0c74c42bd886a10c458542ab895e1d4a153c62122dd0a761d38bdc852f131c96a421b814a086a0b2c4232509045e0b28116852b01049634195832a053a0eec59903b90a4e22d92428523189c2bf428f95c213c4575428b9cce39241fd42898b5e16d421390c884f3065c71542578c2642ca037c06f15920eb41d2839f17ad01be037825707720ec45f042579c020efc5ea406f80de380a12ac1ab104908fe0668062830329942e085c321be28ac4d28a2314ca295c21a827914c2178c2c285d30c3e08fc52284f10302095471e423f94ca174c12b823f0c060acc15d892f0b3207648978015049d08fe52b87490e9a390c3918fbb0a3e44dc0d5823f10c909e6296910084db13c492d42658e22495212bca6514ae09945278257148a18a4255863709da095486f426584ae291452b8a23097e12e44328a3901961ec2131c5230a52190a11cc4ed24b506060c08238846b112c88380808303095c5328a57144610d40c08865046a28e426485bf24b6297489b8255194108d652b84350b7e1d4c8dd8a5d0eda0d9c8db864f14c1060623c8a5703560c5c18e851d141a24bc38e8e431dc646dc0c0833b0469095e52b84b3144508fe19d833f1fa20b6450a4239948a08e452e8a650c5208fc263863704ab295c2c085990b2624bc5118a61057610d489685d30892180a11fca6514ae219411f8a61225a1db43918a23086a12fc28b42538c5218da11fc6290b2608fc2478e5c847f14b42c99059224e0abc99a42398b7e299211ad15d14c108ce31792fe845b148c2c1855e80df01bc70b4227817611a2110c01b07f5087e020802501063aa210dc41d088d086692183d72449085631492df0c39083e00f8017204508363b59074841316d42d782ab0bd5080e44184b115b2225425b8b1a83eb14b48bd41f3814206e20f8c62923b507be16882e483a70c341a6830e83870ab410241a98352070c0e985991381074e25d88471216) (q (ReplayFast.packedGroup 6 0x12741d08e0b074e380a1b7c3b1073e386a188c0a505910c0e5aa85b716ad0a7612288a2841f2f4c6fb83a91bdd077619f834114d1075612787bb049504e62df887a82330c442e085c5116904262e285bf152104160848ced020a2f3a084c10902322dfa044c13924b20b5c044876b11062c4209cc08903ba27c206ec07d0de102260da80dd24b2075421b861b0c2a186416b88ad0f6231044418017050a0a1c12d82c1011204e4035892f036a01ac013834b0c2a186c88d829d1eca1474101865f041e10fa14ec3971ffe4a7a09cc0f301de3d9403d911b072902261a581b5099604e4044829d06de0c0c64d8101125d0dbe72d8e4b09510c0e1fc8e690a390a764ad83fe8113132c21f829d0a3a123c0448597213219a2044c43f053a14741258e4501110a7621f834b1936040443f8881134a221c1b98de4811310fc1a58089004e22346f28df707762f32044c34b0112158414e81018606044c0808b7e8607334c0828b94853b233c2c3817b07d618ec5ef413981de42441ff80ef2122132c24a834b036a04e471f8a23053a0c5c50d429d8696266c2b388cf05ea0d5c83c8d5906de1d7209cc0ef2122132c24a8491245e0d2c2cb904f053a4bf464d892f027206d41814139862e29fc09c8a668f631ec406e451d8696266c28e8026860723a41818d5481bb076c06e4661896621ca173c07900e60b2206eca3f1882199417680111cd60d2c0da82e701e6132c101806b004e379c6a98ced0ee6197c107843f01ba26946f9465f8a0a224c6fc42e79882199417680111cd60b9c30c86150c36198403a807300ee0984077865f041e2722511c0271489197e28585b1095217ac32f859704951986330820f144529164cd892e944719944e446618cc203bc511807d0592406a511c50b00fe12a491b8a230729198603c807b04c20b242d8824f0cc2091a51fc0d505d928e669f8d570bf235424f9ced909c1273e1eb8f8c9393273c2e185c10b7e27224e7c9cf13e6172458949cf8b8a171c4e74a2b90a223362e185c711691bce3798b2a8a3b233428e413994f204e453e4a23849e15b412343018a060c02459ce2911662fe2506ca0d0446085c6b94a1b950a170453b429d803e0a7250acb67042e1ca2506cba904162eda4b5c96b1915276e45a83711131266e4ed899b07460ed46f449db9bca2f241d48de293a30f6410449cb876a0ea46e649c58b7216dc4c849c1978a37641d48dd4936b0e4c14e49a5911221fc219888493372f2c1ce8bcc857b10c415e496b877e0ea463c488d92d622bc218888c931f399c6c98fca8a3b41e428e810120ee2e0a4b6d12315ed25ae217843511210af604782bd086a2c124add09104363b0c7cb492f910e24ae2df8888920b082c5dd4009801216c23aec75d151d23fe5d58d870752360a46ec8dd176e0e945da48dd875a0efc6d248b99172084410b8bc491732ee41148d908fbf1f7c17c82f519d91f7e3ef8d988acb2ee46d383a91b5515862b085648acf159c46e484f9172170c42748f18832101a475c2290446085c6b848dd976e2ecc1ce8bb48acf159c1da83a91b41159e2b38da487672efc1ce8bc0853b0ecc14e48cd820a23345c0451d8a3a2e02466c3b5074633e2459c3a91c6d22b6008801305d9023e8ec8b3f09f2023a357c07d0d5d225644a8ae715ba12b45774895912a440c2578b3c912b2c7c592488b95ce2b7437d8aee910732440f18c4090d731d488885a289af1c0484480b109ad21a606481e322ae0baa432c1b119a92156173861922cd212e0f3916a908f263c2df8994904f21cc21a886a904b20247d4879490470ad44f0482198ea041c2d14819885e28b2409d1130509202e01f800f0022473a205c18f01dd02be20580af11311ffe21a8b0c8fe726a42e18a848fb3170c4d747bb854208123d8c0d5086d1e8603e929a8a5b14b41c44185854206122d3c6170b4d126e021849a86570cac916421988b6086205fc111017d1c6e0f3871a86470c8c2df85b715791dce8a88823035623f233bc6c30ced15fe309857e80a7014c97340dd86e20dbc543888b01ba2bf23b5c1d500b21d961438285057e09a23b0c1f9057e09223afc37106de222a3aec371150d135e1b384d68eb70e0493b47598b72203a3abcccb16611d4e887819b02651d1e0ed8fc88e8b16dc4b547438b6e2d7239ccb090b762d2239bc41d0bd11a668a5869884eb078402682868293052439b84e30c3609d239bc14909c91ca64da8c25186e3422048c09109da2cea392c1db0e37033c1764719833e066c25347179376172454843b3994a41845ea83b317c11c2e48485c9126d1be637c8afb0b7a271a37cc5b70b86271237ad08914a118fe499863e8de70db458946f180ee0b2236dc2c1007a093a1cdd00b0db50e361c6818086c30d842e0839a8ddf006491d46eba27e05d2371c52d23251b5637186d483a718640e946df8dbe2d8c2dd8b168dcb170c2e089ca8dc716dc2e189f48dc322e42de88508dbf16dc2e08b148dbb160435ac1df1f5915162a286110c32074c078807903361ad236dc1ff05420a0236cc91b0b7a265236acb630b7a27da367c37d0a891af680592190b611ad60ff802e8d633dcc1844197832e3c2a356c01502611aae1bb84c5003a1532354cddd06aa37e2353c0cb09891a9603b807b036d1a860d087788d3f) (ReplayFast.packedGroup 6 0x14f422f822d8e3e1d9c378422781c6089c3f7800d06ce06645938b2115be12cc116871d09e2495428b914311e9089e0cc800d0b7e15ec1b885e6801b038c30787ef0712112c11d85bf098e328429989d1011216e45ad8b630302205c40a8afb0a46187c25c800d0a7e1cbc37f8469044e02c41c88ad9052d0036076847901f20bbc171800d19ee007c64f444b8b7e183c3f7808908962bc459f8b5914b211343128e7f0a46160c229444b8112066430780e30fde0e2422589d109561dac2918583144a2ba438285ed059e0b441708ac70d3a1bea225c0890332183c07187ef0712112c3b54705889a189480c444b8a4616e430f844b144a2ba422684ad109d112e29184b90f62291c5a487050a7e1cbc37f9177044e11a42258b3711f602c41ea8fc515ae3d2c90847058f622d2425c861f0a460b7c3829019006a2cda3d8c4b90c3e0e0c2788e848e0b12e430f852308c60b8c16f870508d2406458c86f708962cdc5a4910b159a3b5c8158fd48ed72be45a38b1709721d1e37b86c31c861c7c378c4f122ea3b8a1c4c0890f62131c4e885bf0de21dac07685330b8e16544f885e707121b9c25c87470102118c4f3833b0ece0f323d8c5bf0112171c37885950bce1ec44f084b90a46160c2268625109f39f4229c6fd0dfe1cb422947ef83f6165c5718597231207ec31585330e631fbc4f8460f81c6066449789f50b7e2c9c2dc8b310c1e08ee07684c719421b9c12b823b15c11b9e076838922c24b6c73487ba8c1f2cbc56f8583109e2c8411684b309e21b9c38e83c524aa146421688f503422b245ba422d965e187c3988e4315be213c590822d02fe3b8c2e584370c1e2b2a4fac5bf0af524be0cc85bf0b2e46240fd862b0b722cc43f7c531232515ee2e389d888a714fc16f866c81c7066407185bf02f5038e07189f488a3131c7518ca1047608f411b828725aa05ac95541c7885e46ea071c5330b1a16fc2e28ad503322c0c25c87f10fde14cc588808906c60dfc07c82ef0af624bc29185830c3e118c3828b19161203b42638cf7001a075c6bf400d838e0b7c80c845108a600340714b19897211342788ea08af718ac0fd91890b2e14c4584857b0c4213c49714b1795f22d1c73f8b2e93a31604650456f8776498a0ccc0cb0cde15bc58a81990a662c420ccc4c91fd2475430b89d10d4a00ec09a40339f8a2ddc0198fd50d2e06648654b158992446a4fac5331391219622c89f28adf19bc4fa81d713ea21940638e8f0992475c88d862b1fd215bc1cb8617087e14148fe80e507ba01542f18287050a10ac78e49f58a661cae4e4866f899219ba304c9f513d646dc4ef44638e561b0c23184690c124172587c03b25552c3687181809617092c12781f7160b0b2472a92ea8f431e8489a4b0181da4c249554afd92ba0dc44bc4af783ae31d2577c1a70a3d2bae00f86ac95c7075c01d824a8d73075c01d86b895c3075c44d4ad9848a090c63a4865818e219235cc05901960de4011460d869e020222fc6c30d721cac29f860d05c2117c3a84ac9803e477a53ec05722091fde00f87f68f771eec2d74a6980b620842d18c750fee096c7b691e882933f5c30b814894cf0f4c20e83f694cb105c89a4a6181a2477a2c7d2511eba44cc90843fd801e0ff20a4c3d516ee43440a381490b1d29761ea909a94af31342ad8c7c949f37bc2ad8d9c9493075c4774a458b7e171c01a89a691df0164073476386f21d8a44dc059050d16562df85c7134d104e2e5927e806b0f5401a85950c2e104a440c2870d4a3e823afc2511135183e19d926c8b4f185c270458d8b7e2202202c363080915d63af860e880b297c2e08a288427084c20245458846169a1bbc3770a89104e2c68574880b1014209438780fa0e1a0abc01102ad09b6310826c86c717141b1448191de120234ac0c30d2926964d2866484ab176412a4a3f8c2e3ed2515c54b073600ba511c39707ba10aa50dc4570c5d27de12780150a9927a607686ac939743a4916830a935703b4097471793561c5a37ac6f5147523be2db85c111dd26ae2e185c11355176e1ea8b77006a0824214807b0bb527165358c9b0706124a4d2c01b01cd266e09a86690261213e5978b2107062b7a370c6e10b6e213a423c9c5108d25ae95c8d930b65256e44088518b822c321afc85106be2642497cb170b8a2d7a48ad2bf25d10d7e2e0835e91d3170c2df89149123022410048518b8a0d7a424c89110a2170442448918b92170c448475d862a21c22acc6f10eb90ece1d9835b0ab10ece5e189cb0765076e15881da8fff10c43ff48cd89c206744f948b58c42187c5a0488d87b216ca440cb570b8a2c3a426c88d1349076e8a3924709c102260ed8f6f01111eee21482088f6316fc3b5c5c713ed1d765ab85c313d1197e32f8a2a8ab341e46ac83b50ab11d1e81783d504111c964b58b6e821b04345bc811319550436087810d1729183e440860f110d073e0e786548de3171c2df89ec8cd3063c07b465f919a16fc42645679a9e0d6c6e245618d4a44d228ed15307f9127607b812c892300ec123443d99a60be469b443b887a10ea247c07d229902263928088886f447c59643f98aa615446cb43eb8b2e449a1ddc07500ee17aa1d0c5ab04cd02263a3808886e70dcc1d283bf17d10dce5f883ad1c390dbe1b9918106de383c1d28e0686e7))) (q (q (ReplayFast.packedGroup 6 0x2944da44d1801a1a7c3558a5f168a110c5958b51166e188411682d1055627c438782e10eda134433682a7078e1672355c00d0d3e18ac21a86ab0b2e07ec39846ab8b8627bc4ee89e3116a09b42e9835702291a7e25c90ea8cf71cac05742ff86fa4652057c0af05fd15762a08a3e815f02bc2ae859903be153400f8015161518761be8a3e8c1f290418d889e8c0b223c18d8a28815f157405785ed8b2615de82f80210c9d068e2c981df20bd02be2ae80af0a4e112c2cc8ca108be174c0d184c30a7a035c2c285ed0bc633442e1881a834702bc293855d0b323284265845f0896174c2938599036a15dc29783970bc614f42c28d6f1c520e0c44e81a311ed14f630e8884815f02bc17fc3490b860bfa1e4c5b5079212e418c86b685ff14f417f45398cf614e2057c55d036a166465080af0aba166465084cb0b3215dc29786ab139902be26180d7015e18142f681ab0dc1181665886dd0bc61b84659831b161917b62cc9230815f206c2e180ae8aef1664367455d801a15722b4ca53063622a22aec65f063626842e18a5e8a7f12ec25c8886857b28341f2828f057a023a229c4530416088c5c943e587ca157448245338db2170c2db891888c72dd49088367078e27e217fc8290636241a0d6c2ff03590d8e02d8a690042408a1acc0c706b10c1e18c818085ff0c6417f42d585aa0c6418340df81be0c6434f4307863a215a17fc31d10b90b56418831b124106b641b831b124d037e35b8922801b037c0d6800c85a31bec1ab86d080931dac4b8400d8092003430741c58632287a024c62b01be17b426386370dfe15dc02485bf0e5e179c18c8533001a166c2c085b903020b4450b833f038a0b540d08b0085ab0d8c1b884b905aa1bf4361872d0e3e14fc7f58605060e294216ac36306e212e416a41c586c61cbc1b884b9038a087453488df034e0d7436986c305ab45dc37a8607060d0b4629882d0809314cc006859b0b0203b42df893112f22bf44ae84b90b72118c4ca835f0da614c4024894f05a33a8c2b48fae8093257425c82d1067e012417f82d50162232c05c8a68809307141718a691196069c8ad80488bdb1bfc00685ed0c1f1fbc30745ed8e0a1d8c2f685bf10721d1c2f348398632291a3a3c74722111d8e3b1870490670c645174705801a1c1440a85bf15fa038c4c14815895a12e44aa4705801a1c123f7c5bf0f630c6452c476b863228ca3b1c5bf0e5f0c6451d47058b7e25e237fc57701be003435dc0cb06b3132423b8021003600541438285020e04d206fc57701be0d6235bc31b10651a7e18e88588d3b0c74431469b924a0c6c41a467b863246aa312c31d10b5165641e831b125915de2bb81ad001a165215ac2bb056a269a307c5bf131917b618c83f28b2b165424545e7863228922cac3190b29178626480cb1fd115de006848b0a660c7432f453d863a0c644214539a3560c6c41a84b3105d149e293831d0632217a293c839063624a21acc00d06b1147628e843e86b314cc1ac448b8b7e171c48d43e58aba2eb21e7c3cf07c9114e69a821717210f96475852717450f3e10e820b04462eba128c62b03f6446c2cb8309005e08cc2bb849524a203c20f7c1d700aa039a024c3cf03de07141438281009209440b18fb11e8d0f3e35b86bb1dae1a2c7a3816304a21a6a1dbc16705050b9691989f282f707ec1729233119a18ac30d9228801b00340bd80890a660e2618d90de85cb07ec0edd16522c60c2412b81db07c90036299800d02f60c8211bc31b145905ee11b808905ca05ec2ba85e70b7e14f41c4831b14490e261e7861f06e212f42e2831b145a06ac1838a51076e1bd2183c45b148a3f1450b84e90d3d05ee17282370c56003404481fb2236165c29884c3248215dc24584950bc20b641848f0b243a451c7b9909123e2472416480d703ae2dcc321800f07fe16fc06b80af02f6331429c8cb485cb08dc0068089060e15d430785bf08a6148c299888910ce22bc2c189db0c3e12e4231865f02321d9c1c488a708b600d47e282e510f90e2622783888aeb130c50d43078c560034044853303f6446c2cb8531098649042bb848b092a178416c83091e1648748a38f73212247c48e482c901ae075c321824b001e0ffc42685751ab6330c639881d1af908de11b8391060d0e2680c908905be1bf4396853e860f003404483070c4a16fc1c4853d863629621c4c31b144a0e2452343cf8636298a183c5330c1e16fc22e888913b622bc3d888a0846f0e4404485ed060e08dc29e823701121a74044800d0cf608dc2df84bf063606ac5288a472552415c90a42378112003433d8505112624ac11b85bf115d08de2c18523001a022437f85bf10ce2284315838309660f3c16782df072e11546c282371c491bfe2df88a68d3b0c6c2df8a588cf7183c312c31b0b7e298a307c5bf116d17b6006808908a6179e18d857b8b7e28ea229c5bf11310c1e006808908a60c1a29ec31b0b7e2892183c5c5060e0c6c1b14537863621fa22fd1e314b1114e22c8fc50d2e396c3b1444b915629521c8c5970a62492a1bcc37923490e261b887b0844f10d413641998cf60a9a071c7471cf900362df82270fde0034071819906e2179c11d85ec8333089c3f780e30332171c4ec823b0b722cc2113c5bf0fde0034044822706e22be45748af1144a148c31284ad0a6e) (ReplayFast.packedGroup 6 0x174c30f8cb3022a0194452405f8be617fc2fe8cb3195a32c420e85970776111a01cc033016600ac0ec817b0c56166489783270a8e465c31b83970db6178c30b8521095645ac21f801f0076006c1258765050a0394944862500be00e486e812d01b2178c1b381590e7218841b0844d1cfa406437b86df071a1c0c17082df091232ec2a88cb882b310fc2f1836702ba1b7c2e9801b0d2a05b44598c9919a235bc0ac88e682bb10fc2f1862102ba113480c85b703020b8416f8cbb0be232da0aec43f0bc610dc0ae88b30b0a170457f416d8b0a16dc573415d8b6e2b72059c0b3001a057410480b3160e0034059895b02ba02cc0b68597223612ac0f7416d89e2003405981cd02da05740fd8af315b612b412b416d82ba02cc006816d04132d5c5a28af516261bcc0e38b2a82db0574059800d02da165c88d84ab160e00344ad81ef8c42003427881cd04da145c19d872122ba08cc383875b14e507363ff843315a505b64ad8455160d0576059817b162a1324006917902ba2c1c5a2415d887e05745ab8af516be2d4425981cc82bb057442885c109662b4a0aec5050d32057471787ff15e505762828699225a38bc3b687ff0e462b4c8628aec80e3113403840b382f600cc00680b316ae2d1457a866f02da0c8459540b382ba00cc0bd800d0cde05b40598b39163a2b945a084b9086a095c27486990b6e2d0c7e283d50a36185c908841d041102ce019815d02f619bc0b6805b051603e4103800d05de02cc5298aed16462d4c257844d0b0a174c1c18071159e07bc2f18e230c6a38a2038c3830ba6161431091f9067e1d9c3b486c50e0e1ccc1638f4709123c1c03840b3806605740bd866f02da0f84006862103f628843ee87db15e62b6c2e991b7095a113416881990ece02cc170826283f713c400680330d3e10d412b81fb03de1d0a0fdc43509e2095c136833f15a10576006817b00660e440b6815d071105b60fd859715c50576006803302ba0c0c22a85b7168505760b68b39163a290447c8ae5168212e405d843502ba095c09b84e90bba1a620b6c45514a62bb447e8b2316a602ec257844d0b0a174c1c184650dfa1bdc39a816d20ea1a6429085da88ab115456d88ed05a1115627884350d3e095c5948901210e296a1c8c0330d7205ea1c4cb57168a2cac57a832189a62d7a128c389064105ee019817b0c1218ac2cc85470c6e1874265417b801a05ec2b484410c0a10cc00685690c1e179c22084f104da095c19d825082f7003401986090ad2183c2f3844100b60a2c278817b11620e448db85d3112e1d9c3b6844d0d860aac8f6846501fa221a0bdc00d0ad2183c2f3862b03f6165c0bd90bb08aa22921c8c60906f20034458800d0c1e15a427884410066182402d839104ae0684216817508da2dd2304c609006618ac2cc912f0c6e19361be84ca8c4b14145114609801a15a430787730bce0e46006860f0c4215a427884410ef2146419d871d1c8646dc128c8b1072209422f3c4b3096a221a2cec69b063218922cac59506321a72299c52f001114b6338874a88930e6470f43db8c3e1de2164c2ab0eda05fa0e6d2150e121122040c1df07b500ce0408033039a0ad62f3895c838b07144ab41cd810200cc0e683190b8626620e6c5c3121502be32689588067020401980af0f622632057c033015e020415a82c90bda0734221c6410a5a1cbc18c88390886298a296c98312f2264c269c4b908850b260068234856b00cc04080af001a132416282350bda45e4800808f0a0a0b2441c831909660ad46ee42c99306264c25983831c3e263c2994235a22a297a019c0810066170c2694185a3ca294a019c185015e00cc0e6c4c701da07342968aeb0a9500ce3048185086a02042f686410b860b242ce8319134600cc11a4641897212cc419896e8c13061421a8081058a02bc31584c90c6e164c80091790a0a170c16484b30b3a0c6415d84111bb9167648b84d189e2095a164c99d0632243a11ac67d04ad08b68768a34830b003404081848347290418c897c830b23a42e18e9a810302042cc8185034627b435a85bd16b5068e8c785c30d6a27aa0c2c62b0102166431b84ab015e465c0d184a3030a08d456f8af9144a2ba43f189c70fca113431085c9045a0b4436180b305c239f4131c2630ea108d605780810b32465c0c2862b0c6e12ac0d184a3046a170c4e142358ba61be42e18f61137e26f41b38198830b02bc04084a30b32068c3158637232e06142558235165e2d1c36a822d0cee3d8211ac4ab059208d4221c61f09e20aac58c876d0e0e1904390917485931ad44eb423593c216f435a8b48830b18ac04085990c6e12ac05791970346128c2db85c3086a061416480338c4213c4136851704ae0cec39086d50dca1c1c297823500650b2635a89de84af145c388912c830b16dc2e184350cfa145c38f871d0d86390c896860913ca27548d98f60810315640578185098e32848c4865b200203b400682c916562d7c25c861f13e21b9c22d808104ae2d4419d823d09da1a8495542c9801a03b421a89f10b861b9c4f781a908b6020430f89e3067608e20c2c0af0cf6156432d800d0d3e13440c282c916be2d142218b2b05563e54224c76d0e0e1c8437842c9801a170c4e989ef089227720edc2ab0ed906162cb911b03f6076c0928d070496061401082c900ee)) (q (ReplayFast.packedGroup 6 0x17c01c802300c601c4057406380c600cc00680490c560c2c0f292a480c700cc01c802107350126024805f01f200cc006802302a200e41358635012202bc1518f1305963db45fa80770362013c028921d0d2e0e647ad91cb00de25b40e2828f00c638d428a8d6c815f00cc006802303ca481a048c543240e01c615182cb03621a52032c285020e0a1a024c033001a00e402481e51455018e5fb875519250126006862b00be00cc011803906ce15042a18397073600547a7830921860dec0248635018604d2026c5d30331012621f80e923ae0e6c0d88123009a01241e78f130596041c03e9237050a143444a816709c20f940478091051e17341b9404980c601240e284af12f5018e320881512a501360d891d70736013445c82cb020e01f4142850d02ce13841f2831908210136032804d0b82018c2e9896880cb03e41778049038a26244a5897b131a01c44944063809a17044af819912c1017e006862b00be193c326919880bf00e429383490c561674006859500be18dc25584f1236e1db439190c505aa0ddc265405f807216541a48033001a008c0e6855d25f500360318023007200cc0068185059a02bc74784c7045a01941bf805f087e4332032c00d030a02bc1668235086a3a3c11684b902f604541b1806480c7008c01c8033001a061416681a3015e0d64116806300be0db40e34063889a06140578235086a12cc166805b09e246ec28b83670e3e2dd4361851d08ca06c40588cd480bf259c18c8a28809b110c15a402380be008c018c1eb0065008e0e0803300be00e4011863101da074c6da802fa44e0b640768297098e003c4f480b900c1008e31580330072017c01880230c6e013401790c3068a018c0078bf521dd018e019803900be032c018862b004618dc026802f072e430c1a281c101ca10fc031806f03ca0cec21f854b0cca054c09a80b1002e222c143828505963f0c34b92a1057a4a720a9c74f110101863328812809b402c958866a804718ac01c802f05b2054c187802f0c5600e416c803302a6430c1a2805f072e07040308031019610fc092811f03ca1994011804d05960f3c3a281f682a7402c1a68332805f00e431580310066017c01781d321fd00be019805f03ca00cc01c805f038200c40a980e90c56152c3328619005e272c775866a82a7402c0ff82a10cd50186324812303f607fc93e40318c5600cc01c805f0382007c01886370a86005409a874f249900c6019803900be070403180cb0c56018416c80210736006c00a830f218619d414280d91f8600c2030c0390382007c0fd8061002a04b2030c039038207ec019805f00c6032c092801b1f120364019805f00720824018c01f06ce03e4135800d05de0794018806108a60c641ab88d511b64b6446b40619182230c45f88c5038e231a018ca1516ce1ca40a981bd03a21a44349867f0caa07b40308030841300841c741fb8c92048c0ff86b0819700cc01c80cb00bd07de1d982b481970dec0f2805914560a1c1ff82a31ed9018e03180cb23a907060e0803300be07ae0f292c0838300e42ca85270692017c0e083c9039a07ac0f7c5c105a907ae01c81ad869200cc01c85b5086a165412b84e909da06b422d84df1cd2408431a815c839b149c1e485b5086a13442ce41c1807216541a485b50a4e10d42ba859d0a7213420d7c1e50a9905760f2916a80c7185c97d405f8072003402f8631030a0b3407684c700c608b405784b9035e116c20792db214e140428182d902963cc403283d502b906be0068115059a08d40c280af086a05740bdc4c701da113c7df817b078e02c414b86ad07f905ee2768e930e0105b605d82d082bb0d7c18c840480cb211c18c90de80bf003401c8185046a02bc21a81a3096618ac02f854f059a01942f0822d09e21884136844d055646ec28b85b706761db435183690e3e1c8438e82a70d861c1c2f785f30fa6121c242903701b20e8c33c8309061a07ac16782d90c9614ac0e0823105922532032c00d0072061411a80af086a068c2598065045a452c310826d16660aac8dd85c10b6e145c3b683690e3e1c8495686c30e1e1c1c3e98487206e19cc37683cb223a04564c28319149501960068039059a1aec019405f859a068c11a81850b3618dc2648454807b01947f54039807200f42518033007200f402f802b03b218c42cc912f064e4a9431b84c3003e27dc00d82c10eca04540ba9249234d04562f181b5022a117c225853d0ba616146b78c991b1e20746684115836a178c21f8361071a120436f80bb0006045465682551999045642683ed046e286421984350a6d017e019803d03b216648b5403d80be00cc01c811501da131c8c4803d08a22c3c0d781b102ba1b9c96d91611cd2109403f8305214e3cc40fb8167241e0cac141415d855a183201ed189098e2c3c32486a524263b040c981b71f4200f4143801d052d05660c681f2822b003422085c10c09017e01980390aea017c26391890476045402d845103ae1d9208acb0f0c921a9489a921303263b047d090f280bf18c40068569112e14fc02f805b0166480c89a83ff08c64844452811507aa00844354115803e3f82059c05b0fee48ec5ba80530a39017e2b488970a7e035c814805f04a10196748870080bf1dcc0da85690882017c65480650b2e194465884070bf632b2032c4411162) (ReplayFast.packedGroup 6 0x4be40128933010a00445e781791aa6044c00b80c5105a228c01387de802f021497c80251266005c0088bce802f02140bc92f9004a24cc6cc80171b92021c4514017a5f2009449980b1010a05e415980170342046c7bd87df19da349c45e868f06ba15ac36986590d0a020c0b14017810a4be40128933002e31ac07682c5029609ac806804a810f022c146811b1ef633b46e78d2680e30314038402781da03ba012c179027e004418e92f9010a05e40aa8357004e067c08d80c506ae067c94a80250c923db2012c357033e0284012820b042e2eac5c78019013a021c5b7402586ae067c0508315063a36ac5dc8d0f19c20234012804303061a3c75f809d0afa36ba043c18300860c5418e8299042e2fdc5c38beb081202b404386b2833f34ec10b8b9c82ab366410b8bce827f004445c413d802622e2042c34b25f204f40df848f039207ac79d8085240a4c2400885e5043a0aa49414085891e07240f58f3b027a06fc1a591f302f2089410885d30baa175c2e78595060e03e41f492831eee073c007825f1c560d4c15b8c610bca067c6918ddd1a8a339c0428155027d07260df8011027a06fc10e81c903d108a64968313128507260df813d045205e40e48210845347cc15885e51f71072618c82250ba6172c0df834b23e60c5415d8a0b24fe004c7bb81c91af108760df848f02f24b3c10e8211060e173c112d12523f508466d7820b0421087609e81bf03d3481409785e5055207a2108cd8d04220a8c836413d837e123c09e819106a207a615181e8842336bc1088de083d3003c009827f04e2073e1118319052d06fe1a58179037e0aa415882a3117248140e78649043a088c87a92830b6207a430c8271242e0ce210ec0550505073e0df8179054622e490282a9026a007400b8224837f0d442f2819102660aaa0bccea71dce05e495f81cf043a0b747d589331af6487c1408909062e20a40df920d179e22ec007801103fa0bac80780791f0108760e78ee702f24afc10e921f0502088a10ec1cf1dce05e495f821d001e089614082710447241c1898908843b3b9c0fe820100ea01f472e856d015e111c1aa89c0839f07f4100801300ea01f472e856d015e111c010806e837f36ec0df8dc9243e073c77f41799dce05e41148223045e00846bc4179856a05e4112821d1bbe32fc6ea80af075637641ce8015055905e600992bf1af208ac6c581791b1a35e4007828704de0eac6c385f9062a26ea15acbc51d4e0d545e7422f805a08a4111822f056a377c100856d1f2202ba15ad0b121820a846c5856d1eda06bc05742ad855a2f6411482231ba242c46bf42ad802635fc10e903b1ba10aae03581ada3a606b2153c00d152e0c4c18a8a33011225c214bc00d062a265a145cdad1c6e156c70d426981920ba2131c32f2459095626683de846b016c81183d516ee16cc30b825b1faa08d48784233828e097411942518626248a125c24b054a163a125d13b1ee908ee0ef916a846f0dec327415d82ba07942d1415d83ca47dc8a78c75053e057432e91f7028e09a211ad2111e5a137a0aec15d03ca16644104233866e433a027c04f25de33520e6c25d0a6506960d281cc84631b1c929422d9076003418b894083df00344378315106900262f182af1c7e0022070c1ef01c103a607484f2841313c482d82a683ff0c4c43341fb8b7e219a0fbc1a50a3d07be1df83ad1bd107b646e8564838f133428241c180ae0fea08ac7bb09bd02be0e380af03da07dc006864506260c6449a8a7f0b7e2a0425181c1022a2a0c01581ee822b174c2e08a8114ee04543538a7883ef07b40068313063224d42cc81f683db07b42df8a2083db00344fe8315123e170c4cc8327071502be00680af038e07b40fbc5bf150107b600680af011224d40bb81f7001a29fc0448935038e324443481e3002a10fc53b92c1112207b20fbc00d015e1fca0f7c5c3135102be18a8089062e20bc0e380af0112170c2e0890b10d22542057c315011202ba066c0cd245647520f6c433141907ae3139198838f00340e341d3898e26aa0e3c1c7150907462b9849e839b12ec01e41c7838e0c4c51241c781122574006831515090716006834a8383070450e800d062629ea0e0c00d0112255418a8a7a8367130489841b188f6120c68141af91fe36041df83a5174d06b642983151055068e4928313127506666d3847d19bd061e0088174830b1294253845b1ce500fe01f807301dd05ee48181a716ad05ce010801b1025056600682da82a7182c3af8186822b113430f84f1095a0a9c0cc91ed0ece1da43b686c30e0e1c8c3e984850a321d2c1c28374820f101c14340ed80f206ca074c3e70931039612d828481c32f2c1d28bcc8093012448782b91305037e1e083a71795032e0ba815902e501c60f9807900e102be4ac85bf12b9024691c833480e302841654063a40644d2024c2bb104500e61218286806710a433340319f6e3bac141402f8b6227c2006c0e10019008e1b28d651ade17e46a4400d801a008c2bb8039004600c43188637098e0d2403181ee804700c40068033004600e42c98049018600ba024c00d0b2600c417f80390092149c2da80df00c60b5421f86352199018e01c85270062003417f83c90359017e210850a8093003401180330072150c1a481ef10421fda018c00d006200cc0068049035e)))) (q (q (q (ReplayFast.packedGroup 6 0x11c022805518ae096c14989cf028a335402786eb23824aec6408b6d00c200846384061876a02ba000c01100aa054402080610432039412d8013003a008408a8003098e0002030c0111f16273c02a8075023204542d6821500c2032c13a815880c3273c7c58215019e0562008c055002201d403b869700c2185c26f81190b5a0452030c0110d2e01dc03a805501e2137c08c8115082a09cc7bd801d003e09ac03082c103724ae491180d684e7015408a841500ee01d402781e503ae06e495c86bd01af166c06b41b9852200340fe4115850a0a0c00e80ca81e301540a28031008e010426e8c67190a034408a80f10233030c3754115808e010460f80ff89060e4c63b40d1867e1f32008c055028a00c406880110c2e186c26e82890b5e195c0af8041008e011462b82b50082011c633827322da18d483e81dd14d612b4641401180aa051400880c301fe04542d885af04b60f5c375411580820114298815f022a0a14141896b0806317c803855b18890456298815f008e010412d85ad0dd6137c2128f8f056a312a07fc0470082011432b80ff18ae16a408a40ff87ae059472882828023051402a82e5037205d4008801d008e010414380e5059601fc19383d7183e30ec5b680ff0231034602a822d08b2475c16f814505d6116406884750042013a175c1b901a205d216fc171213a064c43242db8086011c02287fd01fa0a9c89e8fc685b31f1416ac31302ed0b3e960815e859b0cfc3e542a98b820aa2163c043008e01143eb880107863f1a15ec043008a3b5c15e8fc70f9d0af63868043008e135215bc1951c9e18a425483d900f6425a15ac00d1c7d0ace15585c10b76205a156cfc70fa90aae3f882a98b6e1fb205fc2771011000602e8001008201145b58c59017e314a151c0ad01790a5e3d2828d8c460ca213fc7bf062a1e7213bc5b7100d035e0af8041008a035c13b8c45189242b42a88c4e81af057c1398041008a317485680d684ef01042a9855518fe16ac2014273808e01046438c4a84e300343c1426f946e02244ba426b8dde481a12fc01d049d02b618b831b015a003448e80f9010a166405b823b8b7e2822056c207001a03e4056422f80b614745ba422d81a24772115c0a50a39089e03a8efa844b02bc25b866083ef12fc21a81f6843b17042e28abe829b116c0a64217872e1cfa070c2f501c1084617b82f91bd6070c6d3420f8966089a0d7c2e3035d082e50480bb11c507fe5c38bf309062f8a0fdc00d152507be46481a7131507a60d5831d062a21ea0f3cb9b042e34e20f0c015002211ca0edc4f10c420cfc0d38779039f12cc05741ad896606b20e4c313010906fe25f84bd054d06f60d581bd0b7e20ea0dec1bd035616dc2e1883f23ee20a20dec1ab0b8220c20d6c43509a101960328174835703240c38930819300344a381ab01920bb40f3899103c2122a0d5c317108106960069204807f049401f419f801a462a0c3c00d2249001e2ef800682a70cfc0a94183a2d245042098180804b1b0c387802482ef29640bb85bf14a616dc0c0832702c505de52c85c3133d058e0aa800d127e0c4c4944155801a0c5418c8a06827f16344ad410f83ca269207ec00d021e03f44a5410f8112284c1898a6e81fb0c5453740d794ae3262060c5cf041102f605e88570b82219a05ec0bd03f6218205ec867017a47dc2e18842817b0e2c43340ad863a4812042c00d015a02148c58a07063a022449f4085815a021405e80c101120c7411640bd815a003418d831d0b7e02de4a38089141d02ae006831d1271021600680b7015a021438d831d04764812042c0ad010a003418d831d13fe022449b4085815a06ac05b80ad001a02ac18d831d017a037c12984ab01ae021206fca03011224ea06bcee9085e1c7c36180d6817b003405e871b1405035e056800d087e035c50080891271035e006836d08d202c408780fd0c7a2e1400a8cf4815702dc06b80ac810b003404280aa81af12d427886210ef2003418d833f0b9216ec38d89fb132e3d6c0c040b7815a003405b831b01ae27fc2e08a0e81af02b418e80b7001a02242af870a816f06d4056800d01be06ac18d884b1402035c46980b7196206941688a05140640bc4fe8a0f086a17f465684071951037e056800d098a493c29780d5063606042db8a0e8183003418d8a08817b130c12940ad801a02b443a887b001a170c2db884510f2157c193808a815b003409c40ab801a05dc49a409d83de022442d408b801a06b2043c00f030d021604486448107083c06f8de9075e2f32038c1ff10f500b60ed9184804f003454c4025889e135a00cc08502f2366400c81550416004c6bd4019915a005c0428cc102f2366497c82dd179e009c08780251f12349c02180ab005a01c46e48edd0ca6195475986930182006400d8d7b1bce06f41b58ff880e3063c025c0a1036d00b66608d27015631ac8078ef4804f00b400b808502f2012c0aa8cc1021e009a025c01705da00b497c8179126622e40f082c4804f005c0a8802d25f20b740428179126636646608025031e03bc0138dc91dba195475980bd0156349c90b8c6b04ee012a013c017010a4be449982ed02a22f1c6dd8071004e31aa038c01905d9009e139804a804b1f7c098882c802f4be40428179004a24cc6cc8011179e009c08d8087020a37240388016804f) (ReplayFast.packedGroup 6 0x3419f87be8017000413380030002002c00885ad0b22059c8a48d46802300041d0800b0062000c8a4804118da325c64680110bf248d4631400b8002000c00590910b5a0e8421f8b77029d002e011801b0002000c91a8001000a45240208029009e144c00585f90bea18d4632400b800a01040058011098e30e42d28260809f0104014850f18c231ac2fc80108053010431d8c688047006c2d680010742000c0b481671fe200142c880510052008c00792168047131c31a80228053059c0b490d5009e015431a80290047008c005404f8a1e32b46a1804f0222003c5cd40559ac646842fc82c7002205147db8d5280a316b41d0859121aa144c288805100160154919805f234232bc68080fb009d017e31a86330e82174c0af405580aa18d431987411cce057c145805d8b0a02ba02ac12f001a2042028c5110a26014426381d306961282028c5110a2600a48d08caf009e042c0078bea809f1dd415c877c805318d4007862d177a09340af85d30355006e2d680010742000c002802902ce3fc42c8801b0a260d6c6ed401b80360b1c00881451f6e355a014c003005218a400080050b5a0e840208031191e143c2898c93187e131c0c685a5212e0cc2018c001082e111c03a826080530004002800b09e2170c3d5401b9ace008c28786351ad5002e27887fa8007000400183a10002000c13380030002010c02080450b5a002c6188d3300623fc469685911a4a17e416387d704f60ca431087fa8017000c000800b00360a7c188401b808601045328ff118520d6c610400b800616b400080430082002c6178d31006200a42c88d210bee34bc1ad8d0d02d6006c31a84771a560ae40d4403180020012005c0030b5a0004002800b00530b1c278827b0ff5002e21985c30f522ddc27687ac800700040218045052a346c0018d1f001600c468b80291a32143c002403187e2105c44685a70b61002e02280431a3e002c40385cf1011002e0218045052a002c68b850f1a3200a602180450c6a34742fa800d00220d2c68940038086011468d82950002108c2a28ff11a2e00a400192cf0bd2143c68982a51a32004468886350c023472014c2950086011400285910a26143c6888d0b1a32025431a80291a3a344c3008010800b1ebc2e1880880071ebc2de88068003013c02a803109360104023804518ae000c0008c67243a09e2000c0470062010402a800100a23222000c05d0002000c02a8031093600140238041190a017c116814f247a111461d8c810a260b6a02fc0550082011c01880030936065c633804f0002065460f8005190a03fc068405d809e00c402a83fb24d200840834051800a0142027c001000601540189145093500c60018001006201f403d8423069e013a018c0050006000402a803100ba0a540208045032e314403285a31eea017c0a74065808a010414a81951836316c72782b70806120c068405f83ae03b202ec055052a000c02e8eed0505017602a800501c900c6001800124ce00c47db804f829e001402a804300824552018c0050006499c02a8043008200c491f915500e601540c68175003e08ba018c00107b1001602a91ff0002000c02a805f029e126a001c00100aa00c4027800500be000a002c04f00860104022807b0286309c12e83de800701540008031009e010c02080450006309c618825902ca30cc00683510c7630aa001c03100060cbc7ba800d23dd000e018800300ea4a642d18021045d000e02a80010062013c0ae80bf16ea29f405a801f002a01942d18c7501ce032c73c800d0082000c00284c7231238fc0578041035e1c940f680e10f69001607c8041000601740028069133618d40ea854f011e325463d8f2116e1023e208808f0d320a3c2c382e3188502fe02783ef0ba208ac00e8c74809f011c020804507f6315c24d843904b2098c39b8c67191214240284031801a01540208047009e011462b825d0936098c6338143000200c428580bf08360aac640843306821f22018c04f008e010402a8c85008a315c12e849b04c6319c0a180311d2e000406180d7098e320c31d8c89083a178c64091890a1e058a06bc0010552023a027c001001a035c24783d88063013c018800107b2015492240d781ae0f72072c041008a317c62d863b18a1035e936902d23f9013e02a8031248a015402080470936011462b832f18ce050c12e8001018500c6018804e81870104023804518ae43842858c8900a318ec642404f80aa126c02380410002045c61d804518ae0cbc1ab8c668063000402a83dd003a039a000c0550002051c7ef823302e2030c90181470936010c0228041184e096401891cb02e2436c0a386d704f500c60a381711fbe0f4401881931f3601fc00f80508063051c0b8910d1fbd00060008055009e05140188047008201141ea9023046a0fec62b92090fed00c6000815d01ae015401840d7901a16fc40b40318496057402781450062010406b8c6f0b9e1d6206bc5b70021013e0218041008a126c61383d502ca48fc6198c2b0c7618e402785cf0021013e021804506521f52000c055008601040228001184e48fc61580110b820b32000c055008e0104022814501ae315c7db8c6700020aac2e08011867e1f5a000c04701ae01540208145008a315c7db8c6706ae30ec7bd8011009e000206bd08f00020aca027c4db0082)) (q (ReplayFast.packedGroup 6 0x286440c4029891e00da00cc315015e00a40068ab90082010c0668029040e0034022804f098e2a7c25c80171d2a0bb42068a7503c60cfc16280191145013e014800d1556010402180cd0052003454f82d1059202c474a8a74808b010402180cd0052081c0068a9f157e12e41b880451556131c00b8e9505da103453a833f0042379a022c4b30e8d010e1038029001a07a2020c3190052003450740298086003418c80290082132406681eb02aa282c0d68a0308ae0df42374041863a017c21a8043010a164c0148319040e003404588770e3606d440f81ad034e0274261806703c210fc10081e680530c64021800d0082021402f8593086a011418e887704ae06b427484ed013a00a43148570808b06fc0344041808600340228041009e12e42e188831365013e0218041095607ac0228589001a0a9c54d843509660aec2e98a930c0618a43a48e431c8e44b487c84e909da074454a4041808a0c642c4800d0082013c2e08a86809f0c642c48041087e010c103800d0b822a3421a804f06ce324438b404f801a013c8dd8a88809f003426381f1002e382c2a182ec808b0c642c4800d02aa280425c80410b8227fa021c5890632013c0328041027e0c640288065009e0114263804280a30144032c31d001a16fc43a404f86320034027822500be12fc05e809d00ca01a625c886c80cb03548ee405f801a0c74439404f809e014618c8050809f003402784b900ab16fc54c404f801a011a020c00d0082013c26380470087081c00684350086005c74a840d0b7e233c15d8df308ce3722028c00d00a1013e020800d009e0146066823a809f003402280478b7e2ad2022c043001a16fc5528a9905920b442c58a708087003411d4041840e003402084c703d605e40218869002e0b1409e82ec808705dc50584350ba60aec2e18603132e1d340ae872315de234a020c5ed001a010450188690fb10106020800d141621a42e189b6808300340d6817710d2170c4d940359b120b8c6674029862a00340148aaf0b7e2aca018c5c3136100a618a800d0632281418e8029156600342e189b10b8221a45454029801a1d72011ca51003700348d8401181423c72005c5e31e760ac40e686ae800b188c770400383b22692000c0030002001400687a4800b000400180050f46022418a8796800b000c000800d06261e92000c5c3000202243de800d06261f22000c001000a002c0d3879e8017001400582b90355002e00680050f3600040218041008a0c4c3cc834101d60d743ce86d31d2a1a14058815a800b00342e183150f910006000801b00020012001c00b0006004401182a7001a1f141898177062e03343bb40238ffa010c023804108ba3e9c16d87150d1a3ecc0b0858b02ed0046000878d0017000c000800b0f160044138400b8006002c02180471f521a0c38684d50f720c4c00687c28017000c7d4868325f20af2002c31304e1000e0028003008601140058fa90d063b5c7e3802300521fc42e287d7021e203a014c02300860114002800b1f521a0c76b8fc7000600d43eb402380860114002800b1f521a0c76b8fc7000600042e085bf004600d43e8852f046e176a011c7cb021e1fa2005c0030002002c01a810f0f0e17143c7400b8002002c00dc78101121dfc00683150f05002e00080050f0a002c366876f02fe1e2422d800306361dc426387950b821e1c7ea8301029500160018005006a043c3f385c51005001607e80030002010c02080451f8e1b2c3458809000a1e347d985c1054e29743f34005808601147e386cd0ede47e40af8177000a16fc40140038036205c001801b0046010c0228fc70fad008e00d8023008e011436486cb0e761a2c2dc852502be00c401487bc80630014407402980523ea440140298056061a011c0010f29006e001800104ee006c2db87928037010c0228fa90d063b5c2db82ac8017000402180451f8e1e12002c1e32581000e000800308b600142db88070ff213c40054003800613a4000800b0009000e00080050006002e2db8793100e3ea43418e430d0e002a001c0030009002e00687c6800b00040238045102e209434485b90e76203c29281e5059d000e26f80010b6e1e4c40381a71f5213c4341868d0ff2390c39386290fc210d40fb851f0ef612ac25c9161093e1fd43e38e69047e0c4c0c14001801a000c002801b001a000c00082d90022002c3d240118682004200dc7c306261ee2008c043008e135477292528007000c16b80cf05d10016001800121ea052400287a90b821eca002c5c30b921fc2001c00d000600040238041008a0d2c00287a70f7e0d046db8c670fae0ae46e3829f012d001600080030696010c02380451f8e0cfc3668db70ede0044161800b0009004602180451f8e1b343b786cb0e26011c27480110f8a13540bf87c31f161f02008c4e9008601147e386cd0ede1b2c389804700221ebc26a91850f5a3e2c3d540118b8616f42e38261102e0e1c4074003801a000c2748001008601140028011011209fc194862300150046006800309d2010c02280110f6e0a343da40118002000c274800d000a0c4c005c5c30f9100160218045052e1e9a001c0450016000c002800d06961efc1a08dbc800b000c022800b067e07146de400380020014005801100060104022800d069631440b38ff11a7a144c6dc40118682) (ReplayFast.packedGroup 6 0x390c76b864b02a60c942cf81ee800b022400c80d3037a033406480a919ba00140d08033115a04b405881e70c460bc40f64033800a0684044801901a608540de40058112006406981bd019a0324019800502d60412002c033011203240698019037a03340548cdd02523a5464e82e90c360bb466982fb025625bc4a48151025e1de427484f709ea00120a8c0c9193a12ac2308131002a33a2095c0c903b600ca094c0330152032466980890032034c0de80c502521a9400b90db19de033404484f1102a25ba019c0a90192334c66e80890032034c0de80cd12f624fc15382f1006604a407d8016806702244bd81bd019a0a9c22686230192337474a82e9193a0bb430d86150c3204ac2748f4d21b61cf467180330aae2622095c0fd011206f406682a712f633bc0fb84fd09f600160018137252a059c0108005183a33a414d821f08c22dfc0958cec815302a4044801901a606f406680c905ba06840a882fd05e607b410ac4ab115a04ca0f6c1a10112006406981bd019a032497c88ad025a02c406281e912f603f4153844d08ca1bdc7218ed70c9618fc19281530b4207ba0f4c08902d21bec3404169834e230a0a8c019127624fc0a489390d7e14b437d40a98112006406481e902a207a405480890032034c0de80c90fbe0be421e812b176204a435292f905da0ba486d861b203a07b40fb81690042399c6ca81970a5107a605480890032034c0de80cd019205ac21e80890032034c0de80cd02d61a9486d901d08fa25bc0bf897a82d724ec49f84ad127102a6044801901a606f4062920d015212ac05c40a98112006406480a902a3041449f40a98192022400c80d3037a03140f480a904fa186c0a882dd0fbe0be421e812b176208540b3816b038e07dc6cd42159dea311a0f4c0cd03d232f2082c7911275034e45680c901f2041421d8101036a034c265420f811207f2068c20f042a2f2c0688dea842b061c0cb8bce841f379c5e480d51bc5082e97c834a83ef022427c84ed12f505ae0b580030842436c91041ed9f124a5409641eba122158424e40c9a5f2003404480c883d30be40f3414d829a1faa0f3c019001a022416e80df127e0b4449c41e5967216fc59f41e380a2061c45141e19c3238bc06a8bec83b718840e7866283a7073c13641d180f23a720afc17f0461056e1e389f902bd04460af81111f9a056a0e6c4e909da04420e5c17f2111051e0a380028393057c1fb4179832605e20e2c3571bd506fe87d8a5e8277051c09d415d9c1238442678d2882b7056c0ae807e82e3051c0b8409d82b2042a04bc09d1aba359404b8b9a813b027405a81a5174102765cc809d1ac106ee8f9848f088d06e61898a5a8363045423841af82be05c2057c3c5015d06b61ce80ae834b0e9c0574199874a02ba0cbc3a3015d06561de80ae830f0e7c0574183870602ba0bfc4b9015d05e6266850a829f13340a7400389c2000a0b8c4e3000505ae272800282d3139c001416187a2000a0afc3d500050576280800282b7140c0014147828e000a0acc45b0005005e0448016805b02b40164157801a05e2038c00d00e105560ab909481c30384100414b80323aea0a4c019063d0516564837e80e302b40384143886a02ba032c065028a050c67e41458aa206c2032c06519fa11f47114143833211f42a98e20827f0dbc057413d842e02ba08ec00f101604740ba412f89da0d0a08cc34104d9045e2c180ae811f12f4057408b8116023a08ac459000504460e5800280b301641fd410f857e096c0eb82808217137c0014107946a02244b940ff86da02ba07dc4af015d03c621780ae81d70c4c43a406f80de02ba074cdc306b63532073c019037a0c5c49f40e58696010c535907d092613ac6d440e1a37a2452064c019126500b60e480bc800703240018a51015e038451e802d149a06b40bb402d805a000c07281eb149500b6073800301c228f4057800d140a13240bb802d1461038600180e51496039c25180e081cf000c15140e58006006c04485bf14a1006e2df80be8007000c2df801a80070c4c0068aaf1566000c2e189b102ba17045454031897e02ba011c431015d000e064802301ca000c064800d003202b4073831311c229b449e887103b62a84251803081cf0324056801901ca000c46c8a11124e02f40ed80ea81cb03240bb8313001a2ab2001c0c900060b5407280030626039a072c003019203a4528834101ca02f4057820f01d728f425185bf149503a61898003801a000c55885b7156500c62df8aae80072acc00c893d0b7e2abc001803081cf032407040e5815a032604480e5003216fc06440e581ce022407240e781d2022407340e981d2078c42a80890b8200644b140e98112006448885c30191039e00c80c881cb00644c240e18032249a06bc3b1015d03561d680ae81a30ee405740cf877e02ba061c20b153102fe00c81aa816b0ea4057409d878202ba04bc3af015d02561b880ae81171764045408f96ba173c5af408b8ba62d8201bc03702ed021673382890a620e5a041c021249901ce0dd83cc80d300640d24067810602ba032c47b09fd010e07480450086152202fc19123dd01462b3835506ae3502027c6490d4a43dc0db8091068e0cd2022c04f01120114521404f803225fa022c00d06262a9a021c3f9149d00060009302808318641344037815e))) (q (q (ReplayFast.packedGroup 6 0xc075800b00820c4c00c8005094628ec2df810680bb28bc1f9826c80970104189800b01d600142ba8b150682012c02281d302ed012e0208313000a05dc0208341000a0c4c075800b001a2c542648575009609b46f98a47091e3cec2e98e32809715d40e78a4701020402020c00d000601040058a9f0b6e16fc2e18a9d15320c9c4d64041801601042cc800d01fa19bc075404181d6002c2648b150aea00ec09e400b800a058c002800301ce15d4015800d01d6002c26481cf09e209b4717835506ae37646b18193009500ae00c800d0345002e2648575018e461c4cd8155023a1ab2001c041000a002c1a0862301d60034015862903e2131c0b1817f24b608e46f984e902b2000c085834b093e0cb42b1402b80820064002831300160d0449280fb04da058a005c041062603ac00283410056002c02e8a5f14c6045c0578a4701f6051a057c00d01d6001402083130c460d040158629098e05dc0bf925b047237cc2748159091e0e5424f405d8016010418980050c460d042db818100ba05dc0bf925b039a101202ec00b00820c4c002805d01f6042202ec00500820c4c1a0800b0b7e29041368176801703ac0208313001a117400283410056128c2cc817707e609b452380450ba601742e18e371bee002c4ce402b800a446c8c484ab02ee09b452385bf148200ac2e1899c8083001400680eb0082006448e8a0f015e128c08240af808200140bb800d0032037c07d891d0182082426881810b9604ac5054041816202bc00c800d0282010407d8005016202bc00c800d02c6170c2db908704da24244a288bd1eb624ca058c041015e02c407d800d021e011c23c800d041202fc191410f81f611e4006802b0b8616dc4d989b9041202fe2e5812a8163010400680af01f600140588599017e2adc0608ac10b860c9c4db40bf88f2060c2e9805d096102c607d800d0b7e04bc0308ab4808302bc075800d016201042db85c30b7e2aa44d783271549010605780eb000a4624251800d0b6e16fc55a812f157a05fc02081cd01f902c600c800d000a24ec0f88163016225140bf8019001a16fc2e08941126e164c0e68257128502be00c81ab001a03ac0578aab09462ae455f817f0b8a171c04a85b9152226ec56281cd2372043c08840af81f6113400c800d015e02fc55c862105a213c417085170e3e1b0c3a88e7d0a6a0d9c8d78abe815f06ac2c080fb0b2e166456180af157d051e52f8a63148e02be04a81831cfa1ba405741418b7e2502073c019001a039a099c019001a0322097c00d03722aea095c5311f2e399c1f54129800a058a075c005002e02f403880eb022716fc04740ed800a00b2075c00501da01a2047c00d01d5022e0458095086d00c60478031054d04362ba8396810315d42558081021316fc5204105941216fc5074101944e170452340fd843a04245474027804e003415380fd09e2073c1328005140103f61898a9f0b8216fc2db85c3150e2a6454e91f71359039e128893881932a6c189826e8113439451d405580aa0c4c51d8a37146a060c83985230419015602a8a9e804f006407381fb01ce009c0068938804f039c06480270112128c076c5990059039e0648313062e00140838923145e128c05e40d396562c840d584a31131033618985c5150d032600280c5801a03142df8a9e818b0c4c2bd40a982b202a2058c5b7035502ae056884c815313a4276814680eb187c310804480cf0014034406182861342024c4d903e901060a18256807b466c21f4033882e0952011c02317b62fb40d68be48047008c03080b51c09008e70681971c31006e0a1802312c9005e00280ac80272d14595817b0311001600680890032004c0de81ab000a005c4c385c3122617044348964802f022400d40058066068400280890032004c0de84c70aea22b409a8017018a05fc0b44033803202240028013037a06ac0f88575006605fc01e85c30b8206a4434895e807b00cc0bf8019011200142ba81ab0b7e25ca019c0190112001400981bd098e06ac97c834b0192005c6a9922b0c52050c3d08df28027022407c80e7000a15d400984bb25f20d2c06488ad006602c4020810103423dec01e8159000613a428c87790e3e181c854404181f2046c0778019035642440a18d5102262f32019c8ad01f24be41a580c9021a102c21d4013862e02aa002c20b0082424400988ad0192010403d839900ce001431a80d0800b001407b8005031e01ec03c8013072e22b401980cd0032032404481ab212203b42f580671472166c2a1920d05da02c408f81e90152005a009c01300660334002881100320324044854f115a010403d819d031e424407680750172034c1c9837f009207dc6cd8bd11b9637b41098df4809301ec02440d3819203a205cc6270b261b8a03ac0050082063c0ce80330026033440883670c9e0224076807b003205046a381f7009306bc00192510afd010607b8004806703cc0024013811200140fe807901ed001600c808901a606f4002801302ae07f4100807d055e01041c98635224d004e044801901a606f400292bf1f5600cc06484ab041e01d403c81d1054202e40db8d551a7e334c099847d00260a0402440b9818a02e490640a992f603ec1534033834208540d080890032033406488ad025a02c406281e903ce25ec153862301fa113423282d30dee) (ReplayFast.packedGroup 6 0x407e80050052030402f8037233e010c21484251bfa033c6f5855b047a3662021c00500220034000842d006e446c07e825308f2030402f8395053a033a01bc011000a0304006842d2236123c0e183950e3247bc01b803b00dd00de0108015048d00a62df800d000a4782008c00d000203f488d8005002200a40bb918d06260312014c035085a050c0178183039e13c4021802906ae00da014c48f00521122021cd5f100a35a201bc065100a467a008c00d01fa446c002801101ae00d604d8313156e050c5614011800a03f4000911b001a00d41cb8d5f038a00340008005018200543a94001801a0002004c10b02e2185c2d78172800300241b380110d4a000421f807700ae1472000c0090022000407e911b000600dc8df8e6907a6022a01bc0010012012c07e8005006e010c8e6404b81fe03c41534043812a0332004c0110d4a480c247807d01fa446c0028043001210b402780f102860154025841f084e10949088d771caa008410284908097004435280050012446c07e8001009e03c40a18055085a010c247804b0bc6108c1108a668097012c21081c080ab00dc1898a90809710ac6bb837f002a058427680ae8013010c00880010012068407e911b000a000c79a841d082e10642c0804f0a3e1c7c361804b008a39f402a404b813a44e427681cb0b5e10dc71d40438022480c00080fd000a00242c081a12236010c022805f009e000c0bf8f35083a105c20c8133013a44e403985af06820c8a000c00d011a0044247804b000215d400480fd000a480c04081b10262071c11e80450fbe11ec80e4081a406031c352404b801a000488d857501fa00140228183014204ba000c57501fa0014000800d006b02440224001a2360434008800d091e37ac00080031e6a107470f863b1c450006004911b021a0034008808d091e37ac00280ad0aea10043529203018e04c40d88245047a071c00040118012446c025810d0aea024c006801101fa001489a90db000600d470f80a909f2029c0818143010102a608a862e806b02340868575016a035c022809b03fe049c12181b109f200d2046c5750cd1012e049800d0022068488d8207000a02ac89a8003011a0e0405a81ad01a6048408d804b16f62eac17181770136050c51d80b7068202a45e7408da26a023404d839501a6048408d804b198e0b8c6c1408da26a02341b3839501a60484037408da26a0684046839501a6048408d804b198e360c1718177028628ec1a08deb0153057c1ed834b23e602a4235408da26a0e5407c80d30242046c5f1804b198e02340a58d830cb20b8c360814881a718a425284a702f20562055d1350156001488d80fd001a024c334839901ae33ec108911b01fa0034055800301260e6406940d78306011205dcaab016e23940c180bb198d034e86d80c515562ae40c184f11c3d03160a180468157003407e911b000a04bc89a800301360c4c050c5bf1585026e0bb814314c5024e006801101fa001489a800300be02460e7804e80bf03e410380450aea013c0a1817f018a034a027c177231a0c4c0234045805e16fc018404381f60152018caa506262902017c0d7155500460068011226a000c2d281b5223615d407e8031040a00bc08d863c806300c402188af0b7e22a2021c14302fe2262017c02f000a1f7c056882700e1004688d8005073244d400885a50406010c0c8818f001a08143ef80ad10de21dc43d806110e5010e2d2911b03e64aec037800d040a00841234011a26a00440da402fa3e63de2008c003000a0de405540098012480c89a80092406094c88d813d0732005409f4009805e18dc3098ca104a6446c004813d194e42447a580a3226a011403e841d040a037a004c637005e328430a80090022184c12980fd2236026c09384710086039402781c709f237e471c88cf022e124a027c6370c26328412980fd22360114001804f01d6233c24989c5022e3882027ce67100a042a021c02f194218dc30a80090022184c12980fd223629ac0f28043008a000c1cb80ea808b42447a58447082e042a021c253194200bc535911b008a18dc30a8009002206841cb80eb00e500be65086370c2a0024008911b066a0ccc0c68e3f225200ec95d4011869647cc247902500be02441db804e801318dc3088ca1001200441a591f3091e4094283846a8023002407686370c2a3284129911b005e0ccc19a8e3f1022063406d824901ba0042004c0ed0c6e1844650911b0ade002401d824c805f3284129911b005e0b9c06e80a11e32436c07b8399008500be6508253005e19a406d80ec805f18dc30880fd0492435401740018fbe387c6d38cfb1baa331c0c582990126000207ec5990c6e18447ed40eb81d606540cc8dee81d737ec0d28dea80870d2c02140b1803202c2067c0fd01d6033c0cc8bca81fb2f346f480d51be503ae5e780b51bd5035e1898a468117178c0d680d70116388a072c0fb039e0a9a032c0651bd637cc0d68de680cb01946f481871bc9019606b81991bc5010e021849314d601946d440df81ee0392060c0ad00e202f40a1819e817f41f40bf81dc816306ac0a18162815f07840578be503322fca057c0cf016a387a040c313154501760f180e880970084037404183ba02544674027804e23d2005c02711e5000e002800300820c4c0258341001601740bb400b8096)) (q (ReplayFast.packedGroup 6 0x3841e781ab06f60042009c0070026002600480ee80274b040058007000213242638123102203dc00980790409004e0028247079e06ac2db8745131625dc4c081810cba050c84388c88017005c00580050066165c2cc89f10026007c1cc40138026001c00b8559139227c401b8001000e0084002842d0286072401784eb038e008a009c001000e004c091811f002e00844088005003a15644e489f11e2a03dc7be909105ce06bc00181431a8e13e4017401d86ce000400984c9000e005c010800b095616642c98543058a08041e781ab0b86244c486890f009a245a009c0070026005e00084c7000a005c056865e802f0004263800b000a1664034400b8002005c00e84c710921b84005865e803b001c0008021003a048c3234021824a03ca00ec005003a05dc18989b30b862ae200ec01d000e008407b8006804342440cd819d05ce000c04b85131a8d0076003801d13e20e4c00fc07700f6021200ece6700020e5c05c8cc91ed606cc1f189cc802703d4004d0910011002e1bd8f60800f007400381df003a001c2cc854d258200540ea40078002004c26380430016001c0008013098e01d4002804f000212ac278801f00c2060c7429277012a1c2455f876d2309007e00084ab003e2d7c55d81430231007e00084ab000a025402b814321fa026a005c00b054e001c0008013098e001400e8207095633cc06480610111004e0028017017a0c4c09c8874801700042648017000a02f404785bf00e1001e01e8005000e10fc00180f102860152003c00700160004264801300c62982009c0010992002600280c10005001e005803d003a001c2168143001210b42cb802500420054321801f002607e45824025885a460a009c59714fa093a004c597000212ac02d8b7524220d9c1e38021028a020c00f87610b46014c27780cb02ca43dc09b84c7025605847448756800f002c00e803d000212ac00280032122089c003805b008a04dc02084c71e962bdc160821b045e3b0c004801f1dde05d467981a10a3e009438f40078006089c005801d0b2e00041888007098e018c04386ef049d001e00182270622424400e85970002132c009807f000e27c2009c09f0146097c096400b807a00742cb800500260144023800b037e009c04a803080af3f0473e403180ae0004255800501c600ba005c01d0b2e00f402385bf000a000401684c70062002c19e81a70626238a005c00b000212ac002851f0e3e1b0c3e9853b0185011e023800080a300040028143037e014426480c080a3050c0138057000a171c4d389e102da2342009c03d00ba017c02888cf00ca050c02c801280a3014403280598002132400280c080a300f400084ab00ca10b40a18027012a01440ad805880cb007400180510c4e165c328844703ae014a02fc01d0b2e000426380ec80bb0074524805180a20c4c191405780020014263807080a3001486f4047899203b2022c05b2402018c32e404180c602ca01ec005009d00a61c99130803b00140b18019003a189c00081ab0286000c1138067098e00a472481fd0af2328c2ef8736807707f405c40298c6a000200ec0010956001400c806902c6006c263802b00c206aa000c00d0001006e00c822880030004002802900360004002802b025202c427881cf000642440dd8f4b0d51006e000801b0aea00140b1815702fe039a00dc03b0002001400d803d003a00ce00c80450b8606aa00ec0410006000400280330832111c89a8099050e007409a806880670104001843f00020014006801900d206ec0688933008e3dd463a9269027609740194047887e158409a801d113500f600083ab007a000a00dc001000a011c1d5801a808f0004002802100760f3c0d580110082000c1fa82870b86011600682228083000401ec005016100ee0008035800a00a6233801b8162000a008c01b087e000a000c00d000200440dd800280030044001911b0052424401d8e4b006a03bc000801f002a04d201dc0290022000c21f909104a618a42ba800101fa446c01d803d00ee105c20d851d013a127c022814f00820344122805c808302fc020815c808b186c02b814c807b00440018001080e111c45181e300a2027c07480d502f900ee20c8e69007900d631481851cb6129a014c011000600a404f8e5b0022000c000911b194e00d402888a301fa00ec021847f08f6125c66c4043800a011201dc011006f000c84880f6805300440018001005242448874029806a00a4079800111460044001911b194e014406a80fd00d600dc23f849716f900de2df889e806b0044001843f0022000c0528035088e105c00a83fc806b00a40088003000203f40029091221e03dc0358113017900a600280710022000c00080fd2236081c84880290aea00ec8874029887e06ec0388029157e2b0c55c8a9f012a05fc4518323043623c4036815b1aee16bc00f91390d2a02ea014c31302ee297c51d8a63022e02541a0817f028e08c4451862902b223c4036849e802303f40068029002200d41a08046806b0d0455c40118022050c078800d00520cec1298575000203f41a0833f157e2a7c5488a750b8e05fc4dd88a3064609044774029800a003488d8035006e446c0148395008500a6014800d085a000407e8005008610948cf804ba23205da021c42d019e005403240298022094c23c800d085a) (ReplayFast.packedGroup 3 0x340038001000a002c0018125005a00fc122800f0071000e00380010012131c08f8123102205bc00380010012131c08f801103d6000a008c0010012132400880050026009c0df809523c200042648027098e001c06c84ab000a005400b92ed0205005e310844d09e23a0a00ac001098e0014168802e802716fc0a1804a8013002400340118016001c0008011007e005489740118016001c000801103b2004c2c98017092a12340244017817200ec8de807d0051004e005801103b2000425580050026131c00c8163005602c400d84d10355004e008800b03b2019a008c011258200d42cc81d48023002c00983270cca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29070 : (runProg 6 (evenMask 217) (s29070,get4 s29070 0) p29070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h66 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have good : Claims4 f s29070 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4639 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z967 u67 67) u81 81),Z5317,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1977,Z6887,Z1977,Z1977⟩,⟨Z2897,Z7798,Z2897,Z2897⟩⟩,⟨⟨Z334,(R Z4839 u100 100),Z334,Z334⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5448 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2200,Z7022,Z2200,Z2200⟩,Z3446⟩,⟨⟨(R u28 Z552 28),Z5042,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1378,Z5713,Z1378,Z1378⟩,⟨Z2438,Z7283,Z2438,Z2438⟩,Z3715⟩,⟨⟨(R u7 Z716 7),Z5161,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6756,Z1765,Z1765⟩,⟨Z2666,Z7547,Z2666,Z2666⟩,Z4059⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4739 u100 100),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z983,(R Z5357 u100 100),Z983,Z983⟩,⟨(R u71 Z2018 71),Z6917,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7828,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4873 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5473,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2237,Z7054,Z2237,Z2237⟩,Z3506⟩,⟨⟨Z577,Z5077,Z577,Z577⟩,⟨Z1447,(R Z5758 u120 120),Z1447,Z1447⟩,⟨Z2507,Z7348,Z2507,Z2507⟩,Z3760⟩,⟨⟨Z758,Z5202,Z758,Z758⟩,⟨Z1821,Z6791,Z1821,Z1821⟩,⟨Z2732,Z7605,Z2732,Z2732⟩,Z4171⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4765 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1009,Z5384,Z1009,Z1009⟩,⟨(R (R Z2078 u100 100) u112 112),Z6955,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z464 u2 2),Z4910,(R Z464 u2 2),(R Z464 u2 2)⟩,⟨Z1220,Z5499,Z1220,Z1220⟩,⟨Z2264,Z7141,Z2264,Z2264⟩,Z3585⟩,⟨⟨Z625,Z5096,Z625,Z625⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5802,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2589,Z7437,Z2589,Z2589⟩,Z3821⟩,⟨⟨(R u1 Z821 1),(R Z5252 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1837,Z6832,Z1837,Z1837⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7678,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4335⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4793,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5408,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2151,Z6988,Z2151,Z2151⟩,Z3382⟩,⟨⟨Z515,Z4958,Z515,Z515⟩,⟨(R u28 Z1291 28),(R Z5672 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7223,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5139,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5857 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2638,Z7472,Z2638,Z2638⟩,Z3875⟩,⟨⟨(R u66 Z907 66),(R Z5282 u120 120),(R u66 Z907 66),(R u66 Z907 66)⟩,⟨Z1924,Z6864,Z1924,Z1924⟩,⟨Z2864,Z7729,Z2864,Z2864⟩,(R Z4499 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4663 u112 112) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z5321,Z971,Z971⟩,⟨(R u7 Z1987 7),Z6892,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7804,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4846 u100 100) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z5455,Z1129,Z1129⟩,⟨Z2213,Z7026,Z2213,Z2213⟩,Z3455⟩,⟨⟨(R u28 Z556 28),Z5058,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1388 u92 92),(R Z5722 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7294,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3722⟩,⟨⟨(R u7 Z723 7),(R Z5173 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z6761,Z1788,Z1788⟩,⟨Z2685,Z7561,Z2685,Z2685⟩,Z4087⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4751,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),Z5367,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2023 71),Z6921,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7832,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4883 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5477,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2241,Z7071,Z2241,Z2241⟩,Z3521⟩,⟨⟨Z585,(R Z5081 u112 112),Z585,Z585⟩,⟨(R (R Z1471 u30 30) u61 61),Z5774,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z7373,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3773⟩,⟨⟨(R u32 Z775 32),(R Z5210 u100 100),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1825,Z6801,Z1825,Z1825⟩,⟨Z2758,Z7615,Z2758,Z2758⟩,Z4211⟩⟩,⟨⟨⟨Z247,Z4773,Z247,Z247⟩,⟨(R Z1018 u92 92),(R Z5390 u112 112),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6964,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3322⟩,⟨⟨(R u66 Z480 66),Z4917,(R u66 Z480 66),(R u66 Z480 66)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5545,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u124 Z2284 124),Z7158,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3594⟩,⟨⟨Z641,Z5106,Z641,Z641⟩,⟨(R Z1600 u96 96),(R Z5811 u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2610 u122 122),Z7442,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3826⟩,⟨⟨Z875,Z5262,Z875,Z875⟩,⟨Z1893,Z6848,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7701,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4359 u120 120)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4799,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1075 u69 69) u81 81),Z5421,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7004,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z525,(R Z4994 u100 100),Z525,Z525⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5677 u100 100) u120 120),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2401,Z7257,Z2401,Z2401⟩,Z3653⟩,⟨⟨Z683,Z5143,Z683,Z683⟩,⟨Z1714,Z6716,Z1714,Z1714⟩,⟨Z2646,Z7483,Z2646,Z2646⟩,Z3883⟩,⟨⟨(R Z912 u81 81),(R Z5292 u112 112),(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z1931,Z6868,Z1931,Z1931⟩,⟨(R (R Z2875 u120 120) u127 127),Z7777,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4695,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u28 Z975 28),Z5332,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1995 7),Z6896,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7812,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4856 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5461 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2222,Z7031,Z2222,Z2222⟩,Z3488⟩,⟨⟨Z561,Z5065,Z561,Z561⟩,⟨(R Z1392 u92 92),Z5739,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2461,Z7332,Z2461,Z2461⟩,Z3737⟩,⟨⟨(R u71 Z739 71),(R Z5180 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1808,Z6779,Z1808,Z1808⟩,⟨(R Z2691 u60 60),Z7584,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z4103⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4757,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z993,Z5374,Z993,Z993⟩,⟨Z2042,Z6929,Z2042,Z2042⟩,⟨(R u121 Z3060 121),Z7844,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,Z4889,Z440,Z440⟩,⟨(R u71 Z1175 71),Z5484,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2246,Z7080,Z2246,Z2246⟩,Z3547⟩,⟨⟨(R Z596 u92 92),(R Z5085 u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1490,(R Z5783 u120 120),Z1490,Z1490⟩,⟨(R u121 Z2544 121),Z7391,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩,⟨⟨Z795,Z5214,Z795,Z795⟩,⟨Z1829,Z6809,Z1829,Z1829⟩,⟨(R (R Z2767 u118 118) u125 125),Z7630,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4235⟩⟩,⟨⟨⟨Z288,(R Z4781 u120 120),Z288,Z288⟩,⟨Z1023,(R Z5394 u120 120),Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z6973,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3341⟩,⟨⟨(R u66 Z484 66),(R Z4934 u120 120),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R u57 Z1242 57),Z5572,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7172,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3614⟩,⟨⟨Z652,(R Z5127 u100 100),Z652,Z652⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5825 u120 120),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2619,Z7456,Z2619,Z2619⟩,Z3835⟩,⟨⟨(R Z887 u2 2),Z5268,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1899,Z6853,Z1899,Z1899⟩,⟨Z2829,Z7708,Z2829,Z2829⟩,Z4399⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4805,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5425,Z1082,Z1082⟩,⟨(R (R Z2185 u110 110) u122 122),Z7010,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3422⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z5009 u120 120),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u28 Z1343 28),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u63 Z2407 63),Z7264,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3690⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5150 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1726,Z6728,Z1726,Z1726⟩,⟨Z2658,Z7490,Z2658,Z2658⟩,Z3975⟩,⟨⟨Z941,Z5299,Z941,Z941⟩,⟨Z1954,Z6877,Z1954,Z1954⟩,⟨(R u54 Z2881 54),Z7781,(R u54 Z2881 54),(R u54 Z2881 54)⟩,(R Z4543 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4733,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u28 Z979 28),(R Z5352 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2010 71),Z6900,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z7824,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4865 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5467,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z7036,Z2230,Z2230⟩,Z3500⟩,⟨⟨(R u28 Z566 28),Z5069,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5747 u120 120),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7339,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R Z5196 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6786,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u124 Z2707 124),Z7601,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z4127⟩⟩,⟨⟨⟨Z166,(R Z4761 u112 112),Z166,Z166⟩,⟨Z1002,Z5378,Z1002,Z1002⟩,⟨Z2053,Z6937,Z2053,Z2053⟩,⟨(R u63 Z3229 63),Z7849,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z456,(R Z4898 u120 120),Z456,Z456⟩,⟨(R u32 Z1197 32),(R (R Z5491 u112 112) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2253,Z7093,Z2253,Z2253⟩,Z3564⟩,⟨⟨Z609,Z5092,Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5796 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u54 Z2573 54),Z7418,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3799⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5218,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1833,Z6814,Z1833,Z1833⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7655,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4283⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4789,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1051,(R (R Z5400 u112 112) u120 120),Z1051,Z1051⟩,⟨(R u121 Z2115 121),Z6978,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3355⟩,⟨⟨Z493,Z4944,Z493,Z493⟩,⟨(R u121 Z1274 121),(R (R Z5665 u100 100) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,Z7199,Z2334,Z2334⟩,Z3633⟩,⟨⟨Z663,(R Z5132 u100 100),Z663,Z663⟩,⟨(R u32 Z1614 32),(R (R Z5844 u112 112) u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2629,Z7461,Z2629,Z2629⟩,Z3854⟩,⟨⟨Z903,(R Z5274 u120 120),Z903,Z903⟩,⟨(R (R Z1919 u69 69) u97 97),Z6859,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u63 Z2836 63),Z7723,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4487 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4809,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R Z5444 u100 100),Z1103,Z1103⟩,⟨Z2189,Z7018,Z2189,Z2189⟩,Z3428⟩,⟨⟨Z546,Z5023,Z546,Z546⟩,⟨(R u28 Z1349 28),(R (R Z5699 u100 100) u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2413 63),Z7273,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3708⟩,⟨⟨(R u7 Z707 7),(R Z5154 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u66 Z1756 66),Z6739,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2662,Z7518,Z2662,Z2662⟩,Z4031⟩,⟨⟨Z950,(R Z5307 u120 120),Z950,Z950⟩,⟨(R Z1973 u118 118),Z6883,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2888,Z7791,Z2888,Z2888⟩,Z4607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4651 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u67 67),Z5318,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u7 Z1981 7),Z6888,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2903 u64 64),Z7799,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4840 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5449 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2207,Z7023,Z2207,Z2207⟩,Z3451⟩,⟨⟨Z553,(R Z5044 u120 120),Z553,Z553⟩,⟨Z1384,(R Z5714 u120 120),Z1384,Z1384⟩,⟨Z2440,Z7288,Z2440,Z2440⟩,Z3716⟩,⟨⟨(R u7 Z719 7),(R Z5162 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z6757,Z1773,Z1773⟩,⟨Z2669,Z7548,Z2669,Z2669⟩,Z4063⟩⟩,⟨⟨⟨(R u66 Z87 66),Z4745,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u28 Z984 28),(R Z5359 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2019 71),Z6918,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7829,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4876 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R Z5474 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2238,Z7055,Z2238,Z2238⟩,Z3514⟩,⟨⟨Z579,Z5078,Z579,Z579⟩,⟨Z1461,(R Z5768 u112 112),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z7349,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R u32 Z770 32),Z5203,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1822,Z6793,Z1822,Z1822⟩,⟨Z2735,Z7607,Z2735,Z2735⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4768,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1012,Z5385,Z1012,Z1012⟩,⟨(R (R Z2079 u100 100) u120 120),Z6957,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3317⟩,⟨⟨(R u66 Z477 66),Z4911,(R u66 Z477 66),(R u66 Z477 66)⟩,⟨(R Z1229 u96 96),(R Z5500 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u124 Z2271 124),Z7147,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3589⟩,⟨⟨Z628,Z5097,Z628,Z628⟩,⟨(R u63 Z1566 63),Z5803,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2602,Z7439,Z2602,Z2602⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5253 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6834,Z1838,Z1838⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7697,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4339⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4794,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z5409 u120 120),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6989,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z517,Z4960,Z517,Z517⟩,⟨(R u28 Z1302 28),(R (R Z5673 u100 100) u112 112),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7226,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5140,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5863 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,Z7479,Z2642,Z2642⟩,Z3880⟩,⟨⟨Z908,Z5286,Z908,Z908⟩,⟨Z1925,Z6865,Z1925,Z1925⟩,⟨(R (R Z2872 u120 120) u127 127),Z7769,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R Z4501 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z972 28),Z5322,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z7808,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4849,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5456,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2217,Z7027,Z2217,Z2217⟩,Z3456⟩,⟨⟨Z557,(R Z5061 u100 100),Z557,Z557⟩,⟨(R Z1389 u92 92),(R Z5725 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7295,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3729⟩,⟨⟨(R u7 Z725 7),(R Z5174 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1789,Z6762,Z1789,Z1789⟩,⟨(R Z2688 u60 60),Z7562,(R Z2688 u60 60),(R Z2688 u60 60)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z988 28),Z5369,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2024,Z6923,Z2024,Z2024⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7833,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4884 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5478 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z7073,Z2242,Z2242⟩,Z3524⟩,⟨⟨Z590,Z5082,Z590,Z590⟩,⟨Z1484,(R Z5776 u120 120),Z1484,Z1484⟩,⟨Z2530,Z7388,Z2530,Z2530⟩,Z3776⟩,⟨⟨(R u32 Z777 32),Z5211,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1826,Z6802,Z1826,Z1826⟩,⟨Z2761,Z7623,Z2761,Z2761⟩,Z4219⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4774,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1020 u92 92),Z5391,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2083,Z6965,Z2083,Z2083⟩,Z3323⟩,⟨⟨(R u66 Z481 66),(R Z4918 u120 120),(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5548 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7163,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3595⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5108 u112 112),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5817 u112 112),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7443,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3830⟩,⟨⟨Z877,Z5263,Z877,Z877⟩,⟨Z1894,Z6849,Z1894,Z1894⟩,⟨Z2825,Z7702,Z2825,Z2825⟩,Z4379⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4801 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5422,Z1076,Z1076⟩,⟨Z2164,Z7005,Z2164,Z2164⟩,Z3390⟩,⟨⟨Z526,(R (R Z4995 u100 100) u112 112),Z526,Z526⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5680 u100 100) u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2402,Z7258,Z2402,Z2402⟩,Z3661⟩,⟨⟨Z689,Z5144,Z689,Z689⟩,⟨Z1720,Z6719,Z1720,Z1720⟩,⟨Z2647,Z7485,Z2647,Z2647⟩,Z3884⟩,⟨⟨Z917,(R Z5294 u112 112),Z917,Z917⟩,⟨Z1937,Z6874,Z1937,Z1937⟩,⟨(R (R Z2876 u120 120) u127 127),Z7778,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4699 u120 120),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z976,(R Z5333 u112 112),Z976,Z976⟩,⟨(R u7 Z1996 7),Z6897,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4859,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5464,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2223,Z7033,Z2223,Z2223⟩,Z3489⟩,⟨⟨(R u28 Z563 28),(R Z5066 u112 112),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5740 u120 120),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2463,Z7334,Z2463,Z2463⟩,Z3739⟩,⟨⟨(R u71 Z740 71),(R Z5184 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z6780,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R u124 Z2694 124),Z7586,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z4107⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4758,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z997,(R Z5375 u112 112),Z997,Z997⟩,⟨Z2044,Z6931,Z2044,Z2044⟩,⟨(R u128 (R u124 Z3103 124) 128),Z7845,(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z450,Z4890,Z450,Z450⟩,⟨Z1182,(R Z5485 u120 120),Z1182,Z1182⟩,⟨Z2247,Z7081,Z2247,Z2247⟩,Z3550⟩,⟨⟨(R Z597 u92 92),Z5088,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5790,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2560,Z7396,Z2560,Z2560⟩,Z3787⟩,⟨⟨(R Z805 u96 96),(R Z5215 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1830,Z6810,Z1830,Z1830⟩,⟨(R (R Z2769 u118 118) u125 125),Z7631,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨Z289,Z4784,Z289,Z289⟩,⟨Z1044,(R Z5397 u112 112),Z1044,Z1044⟩,⟨(R u57 Z2093 57),Z6974,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3351⟩,⟨⟨Z485,Z4937,Z485,Z485⟩,⟨(R u57 Z1248 57),(R Z5657 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7193,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3615⟩,⟨⟨Z653,(R Z5128 u100 100),Z653,Z653⟩,⟨(R Z1605 u127 127),(R Z5838 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2620,Z7457,Z2620,Z2620⟩,Z3837⟩,⟨⟨(R Z888 u2 2),Z5271,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1900,Z6854,Z1900,Z1900⟩,⟨(R u63 Z2830 63),Z7713,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4403⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4806 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1086 54),Z5426,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2186 u122 122),Z7011,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3424⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z5015,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1344 28),(R Z5693 u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2408,Z7265,Z2408,Z2408⟩,Z3691⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5151,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1729,Z6731,Z1729,Z1729⟩,⟨Z2659,Z7496,Z2659,Z2659⟩,Z3979⟩,⟨⟨Z942,(R Z5300 u120 120),Z942,Z942⟩,⟨Z1957,Z6878,Z1957,Z1957⟩,⟨(R u54 Z2882 54),Z7787,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4734,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z980,(R Z5353 u100 100),Z980,Z980⟩,⟨(R u71 Z2012 71),Z6905,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7825,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4868,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z5468,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z7038,Z2233,Z2233⟩,Z3501⟩,⟨⟨Z573,(R Z5070 u120 120),Z573,Z573⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5754 u112 112),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7340,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R u71 Z748 71),Z5198,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6788,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R Z2715 u100 100) u120 120),Z7602,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z4131⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4762,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1003,(R Z5379 u120 120),Z1003,Z1003⟩,⟨Z2054,Z6940,Z2054,Z2054⟩,⟨(R u63 Z3231 63),Z7850,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z459,Z4904,Z459,Z459⟩,⟨(R u32 Z1200 32),Z5494,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2255,Z7094,Z2255,Z2255⟩,Z3569⟩,⟨⟨Z615,Z5093,Z615,Z615⟩,⟨Z1553,(R Z5797 u112 112),Z1553,Z1553⟩,⟨Z2576,Z7419,Z2576,Z2576⟩,Z3800⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5219 u120 120),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1834,Z6815,Z1834,Z1834⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7656,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4295⟩⟩,⟨⟨⟨Z293,Z4790,Z293,Z293⟩,⟨Z1053,Z5403,Z1053,Z1053⟩,⟨(R u121 Z2121 121),Z6979,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357⟩,⟨⟨Z500,(R Z4945 u112 112),Z500,Z500⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z5666 u100 100),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2336,Z7200,Z2336,Z2336⟩,Z3642⟩,⟨⟨(R Z673 u30 30),(R Z5133 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5847 u112 112) u120 120),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2632,Z7463,Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u66 Z904 66),Z5277,(R u66 Z904 66),(R u66 Z904 66)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6860,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u63 Z2839 63),Z7726,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4489 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4810 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R Z5445 u100 100),Z1105,Z1105⟩,⟨Z2194,Z7019,Z2194,Z2194⟩,Z3430⟩,⟨⟨Z547,(R Z5026 u120 120),Z547,Z547⟩,⟨(R u28 Z1350 28),(R (R Z5702 u100 100) u120 120),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u63 Z2418 63),Z7274,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3710⟩,⟨⟨(R u7 Z710 7),(R Z5158 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u66 Z1757 66),Z6744,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2663,Z7535,Z2663,Z2663⟩,Z4035⟩,⟨⟨Z952,Z5313,Z952,Z952⟩,⟨(R (R Z1974 u110 110) u118 118),Z6884,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u54 Z2890 54),Z7792,(R u54 Z2890 54),(R u54 Z2890 54)⟩,(R Z4611 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4655 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z969 u67 67) u81 81),Z5319,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u7 Z1984 7),Z6889,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7800,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4842 u100 100) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5451 u100 100) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2210,Z7024,Z2210,Z2210⟩,Z3452⟩,⟨⟨(R u28 Z554 28),(R Z5051 u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1385,(R Z5718 u112 112),Z1385,Z1385⟩,⟨(R (R Z2448 u112 112) u127 127),Z7289,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3718⟩,⟨⟨(R u7 Z720 7),Z5166,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,Z6759,Z1779,Z1779⟩,⟨Z2672,Z7549,Z2672,Z2672⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4747,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z5360 u100 100) u120 120),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2021 71),Z6919,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z7830,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4877,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5475,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2239,Z7068,Z2239,Z2239⟩,Z3517⟩,⟨⟨Z581,Z5079,Z581,Z581⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5770 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨Z771,Z5204,Z771,Z771⟩,⟨Z1823,Z6795,Z1823,Z1823⟩,⟨(R Z2745 u61 61),Z7613,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4769,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1015,Z5386,Z1015,Z1015⟩,⟨(R (R Z2080 u112 112) u120 120),Z6959,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3318⟩,⟨⟨Z478,Z4912,Z478,Z478⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5503 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2272,Z7150,Z2272,Z2272⟩,Z3591⟩,⟨⟨Z629,Z5098,Z629,Z629⟩,⟨Z1590,(R Z5804 u120 120),Z1590,Z1590⟩,⟨(R (R Z2607 u118 118) u122 122),Z7440,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3824⟩,⟨⟨Z864,(R Z5254 u100 100),Z864,Z864⟩,⟨Z1839,Z6835,Z1839,Z1839⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7698,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4795,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1073 u69 69),(R Z5412 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6990,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z518,(R Z4963 u120 120),Z518,Z518⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5674 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7239,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651⟩,⟨⟨Z679,(R Z5141 u112 112),Z679,Z679⟩,⟨(R u1 Z1674 1),Z6713,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,Z7481,Z2643,Z2643⟩,Z3881⟩,⟨⟨(R u66 Z909 66),Z5287,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨(R u54 Z1927 54),Z6866,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7771,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R Z4503 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4679,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z973,Z5323,Z973,Z973⟩,⟨(R u7 Z1992 7),Z6894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z7809,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4852 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z5457 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2219,Z7028,Z2219,Z2219⟩,Z3458⟩,⟨⟨(R u28 Z558 28),Z5063,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1390 u92 92),(R Z5732 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7302,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3733⟩,⟨⟨(R u71 Z733 71),(R (R Z5175 u112 112) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,Z6764,Z1790,Z1790⟩,⟨Z2689,Z7563,Z2689,Z2689⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨Z141,Z4753,Z141,Z141⟩,⟨Z989,(R Z5370 u120 120),Z989,Z989⟩,⟨Z2030,Z6926,Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z7837,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4885 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5481 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z7077,Z2243,Z2243⟩,Z3545⟩,⟨⟨(R Z593 u92 92),Z5083,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1485,Z5779,Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z7389,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z780,Z5212,Z780,Z780⟩,⟨Z1827,Z6803,Z1827,Z1827⟩,⟨Z2764,Z7625,Z2764,Z2764⟩,Z4223⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4778,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R Z1021 u92 92),Z5392,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2086 57),Z6969,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326⟩,⟨⟨Z482,Z4921,Z482,Z482⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5556 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2295,Z7166,Z2295,Z2295⟩,Z3596⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5109,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5818 u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7453,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3831⟩,⟨⟨Z879,Z5264,Z879,Z879⟩,⟨Z1895,Z6851,Z1895,Z1895⟩,⟨Z2826,Z7705,Z2826,Z2826⟩,Z4387⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4803,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5423,Z1077,Z1077⟩,⟨Z2177,Z7006,Z2177,Z2177⟩,Z3410⟩,⟨⟨Z529,(R Z4996 u100 100),Z529,Z529⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5687 u100 100) u112 112),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),Z7261,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3663⟩,⟨⟨(R Z699 u94 94),(R Z5145 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1723,Z6725,Z1723,Z1723⟩,⟨Z2649,Z7487,Z2649,Z2649⟩,Z3885⟩,⟨⟨Z938,(R (R Z5295 u112 112) u120 120),Z938,Z938⟩,⟨(R u54 Z1940 54),Z6875,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2877 u127 127),Z7779,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4709 u120 120),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z977,Z5336,Z977,Z977⟩,⟨(R u7 Z1997 7),Z6898,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7814,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4861 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z5465,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2224,Z7034,Z2224,Z2224⟩,Z3495⟩,⟨⟨Z564,Z5067,Z564,Z564⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5743,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2472,Z7337,Z2472,Z2472⟩,Z3741⟩,⟨⟨(R u71 Z742 71),(R Z5187 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z6784,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨Z2696,Z7597,Z2696,Z2696⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4759,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z999,Z5376,Z999,Z999⟩,⟨Z2047,Z6932,Z2047,Z2047⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7847,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z452,(R Z4891 u120 120),Z452,Z452⟩,⟨(R u32 Z1193 32),(R Z5488 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2249,Z7087,Z2249,Z2249⟩,Z3551⟩,⟨⟨(R Z598 u92 92),(R Z5090 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5791,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u54 Z2566 54),Z7398,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3789⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z5216,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1831,Z6811,Z1831,Z1831⟩,⟨(R (R Z2770 u118 118) u125 125),Z7639,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4255⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z4787 u100 100),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1046,(R Z5398 u112 112),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6975,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352⟩,⟨⟨(R u66 Z486 66),Z4942,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R u121 Z1265 121),(R (R Z5660 u100 100) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7194,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z654,(R Z5129 u100 100),Z654,Z654⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5839 u112 112),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2623,Z7458,Z2623,Z2623⟩,Z3840⟩,⟨⟨Z901,Z5272,Z901,Z901⟩,⟨Z1905,Z6856,Z1905,Z1905⟩,⟨(R u63 Z2833 63),Z7714,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4407⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4807,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R Z5428 u120 120),Z1088,Z1088⟩,⟨(R (R Z2187 u110 110) u122 122),Z7012,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R Z544 u67 67),(R Z5018 u120 120),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u28 Z1346 28),(R (R Z5695 u100 100) u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2409 63),Z7267,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3696⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5152,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1735 u2 2),Z6732,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2660,Z7498,Z2660,Z2660⟩,Z3983⟩,⟨⟨Z943,Z5303,Z943,Z943⟩,⟨Z1963,Z6879,Z1963,Z1963⟩,⟨Z2884,Z7788,Z2884,Z2884⟩,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4735,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u28 Z981 28),(R Z5354 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2013 71),Z6908,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7826,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4869 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5469,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2235,Z7044,Z2235,Z2235⟩,Z3503⟩,⟨⟨Z574,Z5073,Z574,Z574⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5755,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2479 u64 64),Z7341,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3758⟩,⟨⟨(R u71 Z749 71),Z5199,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z6789,Z1819,Z1819⟩,⟨Z2719,Z7603,Z2719,Z2719⟩,Z4135⟩⟩,⟨⟨⟨Z184,Z4763,Z184,Z184⟩,⟨Z1006,Z5382,Z1006,Z1006⟩,⟨Z2055,Z6942,Z2055,Z2055⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7852,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u2 2),Z4906,(R Z461 u2 2),(R Z461 u2 2)⟩,⟨Z1205,Z5495,Z1205,Z1205⟩,⟨Z2257,Z7098,Z2257,Z2257⟩,Z3570⟩,⟨⟨Z620,Z5094,Z620,Z620⟩,⟨(R u32 Z1554 32),(R Z5798 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u54 Z2579 54),Z7425,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R Z5248 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,Z6816,Z1835,Z1835⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7657,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4791,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1058,Z5404,Z1058,Z1058⟩,⟨Z2136,Z6980,Z2136,Z2136⟩,Z3359⟩,⟨⟨Z503,Z4946,Z503,Z503⟩,⟨Z1288,(R Z5668 u100 100),Z1288,Z1288⟩,⟨Z2339,Z7218,Z2339,Z2339⟩,Z3644⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5135 u100 100) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5853,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2633,Z7469,Z2633,Z2633⟩,Z3866⟩,⟨⟨Z905,Z5279,Z905,Z905⟩,⟨(R (R Z1922 u69 69) u97 97),Z6861,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2848,Z7727,Z2848,Z2848⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4823 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R Z5446 u100 100),Z1108,Z1108⟩,⟨Z2196,Z7020,Z2196,Z2196⟩,Z3441⟩,⟨⟨(R u28 Z549 28),(R Z5036 u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1351 28),Z5708,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u63 Z2420 63),Z7276,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3712⟩,⟨⟨(R u7 Z713 7),Z5159,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u66 Z1758 66),Z6749,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2664,Z7541,Z2664,Z2664⟩,(R Z4039 u120 120)⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R Z5315 u100 100),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6885,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u54 Z2891 54),Z7793,(R u54 Z2891 54),(R u54 Z2891 54)⟩,(R Z4623 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4659 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z5320 u112 112),Z970,Z970⟩,⟨(R u7 Z1986 7),Z6890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z7801,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4843 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5454,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2212,Z7025,Z2212,Z2212⟩,Z3454⟩,⟨⟨Z555,Z5057,Z555,Z555⟩,⟨Z1387,Z5719,Z1387,Z1387⟩,⟨(R Z2449 u112 112),Z7293,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3719⟩,⟨⟨(R u7 Z722 7),(R Z5172 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z6760,Z1787,Z1787⟩,⟨Z2678,Z7557,Z2678,Z2678⟩,Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4748 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z5364,Z986,Z986⟩,⟨(R u71 Z2022 71),Z6920,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7831,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z386,(R Z4880 u120 120),Z386,Z386⟩,⟨(R u71 Z1167 71),Z5476,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2240,Z7069,Z2240,Z2240⟩,Z3519⟩,⟨⟨Z583,Z5080,Z583,Z583⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5771 u112 112) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z7366,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3764⟩,⟨⟨(R u32 Z774 32),(R Z5205 u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1824,Z6799,Z1824,Z1824⟩,⟨Z2757,Z7614,Z2757,Z2757⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4772 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5387 u120 120),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6962,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3320⟩,⟨⟨Z479,(R Z4914 u112 112),Z479,Z479⟩,⟨(R Z1231 u120 120),(R (R Z5529 u100 100) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u124 Z2278 124),Z7154,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3593⟩,⟨⟨Z635,(R Z5099 u120 120),Z635,Z635⟩,⟨Z1591,(R Z5808 u120 120),Z1591,Z1591⟩,⟨(R (R Z2608 u118 118) u122 122),Z7441,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3825⟩,⟨⟨Z873,(R (R Z5255 u100 100) u120 120),Z873,Z873⟩,⟨Z1871,Z6837,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7699,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4355⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4796 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z5419 u100 100),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7003,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z519,(R Z4993 u100 100),Z519,Z519⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5676 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2347 u125 125),Z7244,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3652⟩,⟨⟨Z680,Z5142,Z680,Z680⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨Z2645,Z7482,Z2645,Z2645⟩,Z3882⟩,⟨⟨(R u66 Z910 66),(R Z5289 u120 120),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1928,Z6867,Z1928,Z1928⟩,⟨(R Z2874 u120 120),Z7772,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4527 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z4683 u120 120),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z974,(R Z5324 u120 120),Z974,Z974⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7810,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4853,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5458,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2220,Z7030,Z2220,Z2220⟩,Z3469⟩,⟨⟨(R u28 Z560 28),Z5064,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1391 u92 92),(R (R Z5735 u112 112) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2459,Z7328,Z2459,Z2459⟩,Z3735⟩,⟨⟨(R u71 Z736 71),Z5179,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z6775,Z1791,Z1791⟩,⟨(R Z2690 u60 60),Z7566,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z4099⟩⟩,⟨⟨⟨Z160,(R Z4756 u100 100),Z160,Z160⟩,⟨(R u28 Z990 28),Z5373,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2041,Z6927,Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z7843,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z410,(R (R Z4886 u112 112) u120 120),Z410,Z410⟩,⟨(R u71 Z1174 71),Z5482,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z7078,Z2244,Z2244⟩,Z3546⟩,⟨⟨(R Z595 u92 92),Z5084,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1487,(R Z5780 u120 120),Z1487,Z1487⟩,⟨(R u121 Z2538 121),Z7390,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3782⟩,⟨⟨Z785,Z5213,Z785,Z785⟩,⟨Z1828,Z6807,Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),Z7629,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨Z287,Z4780,Z287,Z287⟩,⟨(R Z1022 u92 92),Z5393,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2089 57),Z6970,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3328⟩,⟨⟨(R u66 Z483 66),Z4927,(R u66 Z483 66),(R u66 Z483 66)⟩,⟨Z1235,(R Z5566 u112 112),Z1235,Z1235⟩,⟨Z2310,Z7167,Z2310,Z2310⟩,Z3613⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5112 u120 120),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5820 u112 112) u120 120),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2613,Z7454,Z2613,Z2613⟩,Z3833⟩,⟨⟨(R Z885 u2 2),(R Z5265 u120 120),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1897,Z6852,Z1897,Z1897⟩,⟨(R u63 Z2827 63),Z7707,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4391⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4804,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z5424 u112 112),Z1079,Z1079⟩,⟨(R (R Z2183 u110 110) u122 122),Z7008,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3413⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5008,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1341,(R (R Z5689 u100 100) u112 112),Z1341,Z1341⟩,⟨Z2405,Z7262,Z2405,Z2405⟩,Z3689⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5148,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1724,Z6727,Z1724,Z1724⟩,⟨Z2655,Z7488,Z2655,Z2655⟩,Z3886⟩,⟨⟨Z940,Z5298,Z940,Z940⟩,⟨Z1951,Z6876,Z1951,Z1951⟩,⟨(R u54 Z2879 54),Z7780,(R u54 Z2879 54),(R u54 Z2879 54)⟩,(R Z4541 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4711 u120 120),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u28 Z978 28),(R Z5337 u120 120),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2007 71),Z6899,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7823,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4862,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5466 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,Z7035,Z2226,Z2226⟩,Z3498⟩,⟨⟨(R u28 Z565 28),Z5068,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5744 u120 120),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7338,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R u71 Z745 71),Z5193,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z6785,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u124 Z2701 124),Z7598,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z4123⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4760,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1000,Z5377,Z1000,Z1000⟩,⟨Z2052,Z6933,Z2052,Z2052⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7848,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z453,(R Z4895 u120 120),Z453,Z453⟩,⟨Z1195,(R Z5489 u112 112),Z1195,Z1195⟩,⟨Z2251,Z7090,Z2251,Z2251⟩,Z3563⟩,⟨⟨Z599,Z5091,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5793 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u54 Z2572 54),Z7414,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3795⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5217,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1832,Z6813,Z1832,Z1832⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7654,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4259⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4788,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1049,(R Z5399 u112 112),Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z6976,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353⟩,⟨⟨(R Z489 u73 73),Z4943,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨(R u121 Z1268 121),(R Z5663 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7198,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3632⟩,⟨⟨Z657,(R (R Z5131 u100 100) u112 112),Z657,Z657⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5840 u112 112) u120 120),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2626,Z7460,Z2626,Z2626⟩,Z3841⟩,⟨⟨(R u66 Z902 66),Z5273,(R u66 Z902 66),(R u66 Z902 66)⟩,⟨Z1911,Z6858,Z1911,Z1911⟩,⟨(R u63 Z2834 63),Z7719,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4411 u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4808,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1092 54),(R Z5443 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7016,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3427⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z5022 u112 112),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u28 Z1347 28),(R Z5698 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2411 63),Z7268,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3707⟩,⟨⟨Z705,Z5153,Z705,Z705⟩,⟨Z1755,Z6733,Z1755,Z1755⟩,⟨Z2661,Z7508,Z2661,Z2661⟩,(R Z4023 u112 112)⟩,⟨⟨Z948,(R Z5304 u120 120),Z948,Z948⟩,⟨(R (R Z1971 u110 110) u118 118),Z6880,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2885,Z7789,Z2885,Z2885⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4736,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z982,(R (R Z5356 u100 100) u112 112),Z982,Z982⟩,⟨(R u71 Z2016 71),Z6911,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7827,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4870,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5470 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2236,Z7049,Z2236,Z2236⟩,Z3505⟩,⟨⟨Z576,(R Z5076 u100 100),Z576,Z576⟩,⟨(R (R u28 Z1418 28) u60 60),Z5757,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7342,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R u71 Z751 71),(R Z5201 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z6790,Z1820,Z1820⟩,⟨(R u54 Z2726 54),Z7604,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4163 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4764,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1008,(R Z5383 u112 112),Z1008,Z1008⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6945,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z462 u2 2),(R Z4909 u100 100),(R Z462 u2 2),(R Z462 u2 2)⟩,⟨Z1209,(R Z5496 u120 120),Z1209,Z1209⟩,⟨Z2260,Z7106,Z2260,Z2260⟩,Z3581⟩,⟨⟨Z621,(R Z5095 u112 112),Z621,Z621⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R Z5799 u112 112) u120 120),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R Z2584 u58 58),Z7435,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3818⟩,⟨⟨(R u1 Z817 1),(R Z5249 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z6831,Z1836,Z1836⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7674,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4315⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4792 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,(R Z5405 u120 120),Z1064,Z1064⟩,⟨Z2145,Z6981,Z2145,Z2145⟩,Z3375⟩,⟨⟨Z514,(R Z4949 u120 120),Z514,Z514⟩,⟨(R u28 Z1290 28),(R (R Z5669 u100 100) u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7220,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5138,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5854 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z7470,Z2634,Z2634⟩,Z3868⟩,⟨⟨(R u66 Z906 66),Z5281,(R u66 Z906 66),(R u66 Z906 66)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6862,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2863,Z7728,Z2863,Z2863⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4838 u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5447 u100 100) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,Z7021,Z2198,Z2198⟩,Z3443⟩,⟨⟨Z551,(R Z5038 u112 112),Z551,Z551⟩,⟨Z1358,Z5712,Z1358,Z1358⟩,⟨Z2423,Z7277,Z2423,Z2423⟩,Z3713⟩,⟨⟨(R u7 Z714 7),Z5160,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1759 u97 97) u100 100),Z6755,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2665,Z7542,Z2665,Z2665⟩,Z4051⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z5316,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6886,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u54 Z2894 54),Z7796,(R u54 Z2894 54),(R u54 Z2894 54)⟩,Z4631⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29070 ok29070)
