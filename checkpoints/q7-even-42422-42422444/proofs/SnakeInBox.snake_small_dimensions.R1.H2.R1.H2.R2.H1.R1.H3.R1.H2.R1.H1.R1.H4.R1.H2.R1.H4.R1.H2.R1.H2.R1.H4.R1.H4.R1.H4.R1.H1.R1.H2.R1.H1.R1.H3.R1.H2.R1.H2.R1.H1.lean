import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s22253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126456320278586) (lf 155653) (lf 155653)) (lf 57727649128485) (lf 14966972619) (lf 1007677)) (node (node (lf 1187857) (lf 936839990213214246) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 9076770979996205891734) (lf 3244351)) (node (node (lf 10256777044239291965458) (lf 7674566191972782178324) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 32439015923739) (lf 107598678076773038304280644) (lf 3441021)) (node (lf 6375612447) (lf 1468229558850871362) (lf 7315742821) (lf 7822230227550390878248))) (node (node (node (lf 2483101701) (lf 1736788) (lf 2483101701) (lf 2483101701)) (lf 58827831877675) (lf 6107619411) (lf 3244301)) (node (node (lf 14027071633) (lf 720650709586149384) (lf 14027071633) (lf 14027071633)) (lf 12550840499) (lf 104576584816600607743361050) (lf 3162443)) (node (node (lf 2214797333) (lf 7674701306558673305632) (lf 2214797333) (lf 2214797333)) (lf 4094074925) (lf 56631493189671) (lf 7822230218754297856024)) (node (lf 10805805208) (lf 12175328519692063703115) (lf 131407344877774) (lf 7822230229749414133804))) (node (node (node (lf 92919001325701) (lf 8634103159368411021388) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 102762974726248130400518164) (lf 3195163)) (node (node (lf 1220629) (lf 5534689831825006821388) (lf 1220629) (lf 1220629)) (lf 12148162708) (lf 6241755165) (lf 3490145)) (node (node (lf 972861642219094152) (lf 8781505959779352690736) (lf 972861642219094152) (lf 972861642219094152)) (lf 1441185969645944864) (lf 135805726941351) (lf 8486484142194890063896)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 1007699) (lf 8634103141776224976940))) (node (node (node (lf 112711552966797) (lf 126458467762266) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 119311441748119) (lf 3162411)) (node (node (lf 99516339626117) (lf 693631310845132812) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220161174) (lf 1585317652275527712) (lf 3285391)) (node (lf 18143888236557) (lf 55531042086981) (lf 1925227) (lf 102265050841116)) (node (lf 1035927981128999074) (lf 1695823) (lf 7986798647) (lf 119858847760436)))) (node (node (node (node (lf 548883) (lf 116560715481146) (lf 548883) (lf 548883)) (lf 3288670217) (lf 16040845519) (lf 3187075)) (node (node (lf 5435957257) (lf 936857582399258694) (lf 5435957257) (lf 5435957257)) (lf 401453) (lf 5973401685) (lf 3408193)) (node (node (lf 100065759912082) (lf 7674755343157132083220) (lf 100065759912082) (lf 100065759912082)) (lf 105015911211163) (lf 128108474425541) (lf 3383707)) (node (lf 4228112407) (lf 118211393151171) (lf 893005) (lf 116559507521576))) (node (node (node (lf 10000343173) (lf 125358956118106) (lf 10000343173) (lf 10000343173)) (lf 96218878664867) (lf 14295916691) (lf 3260687)) (node (node (lf 1543675923) (lf 792708304429416456) (lf 1543675923) (lf 1543675923)) (lf 12282388643) (lf 122060489244874) (lf 3342667)) (node (node (lf 5972893705) (lf 8781650066171335786528) (lf 5972893705) (lf 5972893705)) (lf 11732412989545260630046) (lf 131407277777123) (lf 100065759117336)) (node (lf 2617548835) (lf 120410282221763) (lf 131407076245678) (lf 102266124582956))) (node (node (node (lf 92369178402948) (lf 8412697198885266473044) (lf 92369178402948) (lf 92369178402948)) (lf 90673421238059478307651620) (lf 118761551708356) (lf 3326235)) (node (node (lf 46732801187861) (lf 6124985642184786214924) (lf 46732801187861) (lf 46732801187861)) (lf 4228309015) (lf 122610245099727) (lf 3424613)) (node (node (lf 10404224882845128286226) (lf 8781532989073698357310) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 5033746499) (lf 9076870068535266394278) (lf 92369446043676)) (node (lf 10846928735012546469922) (lf 44535388872717) (lf 111830139851395718072385586) (lf 128654404042796))) (node (node (node (lf 918828892453707908) (lf 128658296356966) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468971) (lf 135804250415303) (lf 3309867)) (node (node (lf 6641530511650192507012) (lf 6125039685380314759180) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 450601) (lf 7181492323) (lf 3457393)) (node (lf 85837127663780156267462668) (lf 125908377182403) (lf 109412288176133265261609034) (lf 8633995046589074866204)) (node (lf 26940786663461) (lf 7449747535) (lf 2023607) (lf 112162400469046)))) (node (node (node (node (lf 1335429) (lf 116561923440716) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 14027440332) (lf 3350935)) (node (node (lf 9731940489) (lf 5682227753418909384712) (lf 9731940489) (lf 9731940489)) (lf 797232803100295312) (lf 119311441764505) (lf 3195205)) (node (node (lf 1253401) (lf 8191291199919214952470) (lf 1253401) (lf 1253401)) (lf 104466155389082) (lf 15369781444) (lf 7822122132363240767512)) (node (lf 18143888220177) (lf 126457663250626) (lf 7315497005) (lf 1376296))) (node (node (node (lf 13221666949) (lf 128658296356966) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 14698569923) (lf 3195157)) (node (node (lf 10403094675) (lf 7674593206973476683784) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 999919527894007962) (lf 3424597)) (node (node (lf 88520954929289) (lf 1071961172301299748) (lf 88520954929289) (lf 88520954929289)) (lf 12819316910) (lf 131407277777095) (lf 125354526933016)) (node (lf 12013854883) (lf 129206509461699) (lf 7449747505) (lf 1409068))) (node (node (node (lf 9887652997286160605188) (lf 126458065109076) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 96768634470540) (lf 118761551593620) (lf 3195173)) (node (node (lf 117108525670547) (lf 7231790286609372577804) (lf 117108525670547) (lf 117108525670547)) (lf 105015642841239) (lf 14967029966) (lf 3457383)) (node (node (lf 120409073885339) (lf 7969930293024530235454) (lf 120409073885339) (lf 120409073885339)) (lf 15235326147) (lf 1908841) (lf 6862963500321660567580)) (node (lf 10847144912193109418018) (lf 114912724082885) (lf 1859795) (lf 116560312827956))) (node (node (node (lf 385055) (lf 936825696562053132) (lf 385055) (lf 385055)) (lf 11879702699) (lf 118211661586583) (lf 3424565)) (node (node (lf 7822230220957885309060) (lf 8781623033578455236620) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 335897) (lf 15369789603) (lf 3539315)) (node (lf 720662262378037388) (lf 125908377182341) (lf 131407411962027) (lf 8043744272225569259548)) (node (lf 3288670247) (lf 6375989319) (lf 16577798361) (lf 112162400469046)))) (node (node (node (node (lf 1597603) (lf 117661971955796) (lf 1597603) (lf 1597603)) (lf 127555161366694) (lf 14027423888) (lf 3227913)) (node (node (lf 10805715081) (lf 5903624711100845686792) (lf 10805715081) (lf 10805715081)) (lf 1466419) (lf 1794139) (lf 3227975)) (node (node (lf 48930482233367) (lf 747685501624156192) (lf 48930482233367) (lf 48930482233367)) (lf 4094124077) (lf 61029942616135) (lf 6641602569237720039448)) (node (lf 270361) (lf 1663051) (lf 61030076833839) (lf 116559507521576))) (node (node (node (lf 1188963496839159812) (lf 8634031101774372962380) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 837765199746654370) (lf 46734814781461) (lf 3277079)) (node (node (lf 14161207443) (lf 7969849198544423469064) (lf 14161207443) (lf 14161207443)) (lf 3557072917) (lf 761941) (lf 3490139)) (node (node (lf 119307280490633) (lf 8781505954281794551846) (lf 119307280490633) (lf 119307280490633)) (lf 516129) (lf 131407143526599) (lf 112160387203096)) (node (lf 1017911383730471075) (lf 1053955576194228418) (lf 1657385143260479536) (lf 8412670155297269645356))) (node (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 11812577420) (lf 52232641470535) (lf 3227943)) (node (node (lf 117108525703317) (lf 7969660049559096819724) (lf 117108525703317) (lf 117108525703317)) (lf 135802505322647) (lf 6376005665) (lf 3391851)) (node (node (lf 119859250954395) (lf 8781623061066245931070) (lf 119859250954395) (lf 119859250954395)) (lf 14161633475) (lf 128108608659625) (lf 7822230220953321111580)) (node (lf 127005875314855) (lf 936861435992506508) (lf 958565) (lf 112162266251316))) (node (node (node (lf 1433745) (lf 936836691678330912) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 135804116066455) (lf 3277113)) (node (node (lf 10256632915856673923090) (lf 7010456383720266088468) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 33539064422427) (lf 15772442819) (lf 3219847)) (node (lf 87971467526284) (lf 1026937276495052932) (lf 130857656139946) (lf 7895981175048344272936)) (node (lf 7046766631) (lf 14027448519) (lf 1007707) (lf 126456051843126))))) (node (node (node (node (node (lf 286725) (lf 1523770) (lf 286725) (lf 286725)) (lf 2751766537) (lf 16040714443) (lf 761917)) (node (node (lf 1140957193) (lf 855777395541000234) (lf 1140957193) (lf 1140957193)) (lf 16040583343) (lf 9076798002144061472918) (lf 3277119)) (node (node (lf 100615582834835) (lf 8560009907512451268628) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124558541550665770) (lf 107598678076773038304280612) (lf 3473789)) (node (lf 2080595991) (lf 1468229559387742274) (lf 7315742797) (lf 98967321215016))) (node (node (node (lf 4630585349) (lf 119861129461846) (lf 4630585349) (lf 4630585349)) (lf 10994520702001000833058) (lf 14430150867) (lf 3162383)) (node (node (lf 14027202705) (lf 6125039683181291503624) (lf 14027202705) (lf 14027202705)) (lf 12148170915) (lf 122610245066955) (lf 3195211)) (node (node (lf 1677893641) (lf 7969849211738563002400) (lf 1677893641) (lf 1677893641)) (lf 4094009373) (lf 61029808136231) (lf 8043591147639215128600)) (node (lf 10805805200) (lf 12175328519692063694914) (lf 131407344877742) (lf 98967589650476))) (node (node (node (lf 756688309946753156) (lf 125358016593996) (lf 756688309946753156) (lf 756688309946753156)) (lf 26941055131685) (lf 119311307530437) (lf 3244315)) (node (node (lf 29139004497941) (lf 5682263784414951669772) (lf 29139004497941) (lf 29139004497941)) (lf 1482900) (lf 1826911) (lf 3514795)) (node (node (lf 972865490711134344) (lf 8191327243009885143088) (lf 972865490711134344) (lf 972865490711134344)) (lf 1597507) (lf 131407143297191) (lf 119856968712216)) (node (lf 88255274378863047984037892) (lf 44535388921925) (lf 1007667) (lf 125355869110316))) (node (node (node (lf 774704907479523460) (lf 128657491050586) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449485359) (lf 122610110881991) (lf 3195179)) (node (node (lf 117108525670533) (lf 6125012663782550487052) (lf 117108525670533) (lf 117108525670533)) (lf 1107986125593821334) (lf 1859683) (lf 3309935)) (node (lf 15944730714125) (lf 11953940561512599404548) (lf 59930564976683) (lf 1277980)) (node (lf 1035927981531660455) (lf 5436465227) (lf 7986667575) (lf 125356405981236)))) (node (node (node (node (lf 548899) (lf 119859250413626) (lf 548899) (lf 548899)) (lf 57727649128457) (lf 8781650092566125297862) (lf 3227907)) (node (node (lf 3288604689) (lf 972891876976427088) (lf 3288604689) (lf 3288604689)) (lf 401449) (lf 5973401625) (lf 3440961)) (node (node (lf 117657945956498) (lf 7010483406417541988374) (lf 117657945956498) (lf 117657945956498)) (lf 102816351084699) (lf 127558718603460) (lf 6198808653873847435288)) (node (lf 6375596055) (lf 127007486173379) (lf 892973) (lf 117659019165736))) (node (node (node (lf 13221568645) (lf 126458467762266) (lf 13221568645) (lf 13221568645)) (lf 129204361732267) (lf 14698602707) (lf 3293455)) (node (node (lf 1812127763) (lf 936823494652755976) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 122060489244826) (lf 3457357)) (node (node (lf 88520954929301) (lf 792724797103849508) (lf 88520954929301) (lf 88520954929301)) (lf 105015911309487) (lf 128108608643271) (lf 112160387203096)) (node (lf 2885984291) (lf 129206375243971) (lf 1076488969238724782) (lf 112161729380396))) (node (node (node (lf 92369178460297) (lf 119860995244116) (lf 92369178460297) (lf 92369178460297)) (lf 90673421238059478307651596) (lf 118761551708308) (lf 3473693)) (node (node (lf 83418980840616371656237060) (lf 6272559594774731063308) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 3691307031) (lf 122610177982670) (lf 3457381)) (node (node (lf 10404368998033204142098) (lf 7969885257028256448574) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13356277955) (lf 8781695141208057757862) (lf 7895963154052764991516)) (node (lf 10847144907794660253730) (lf 100344827939109294114947140) (lf 2023651) (lf 8412535051706494795828))) (node (node (node (lf 253969) (lf 666609718516678668) (lf 253969) (lf 253969)) (lf 4228243495) (lf 119311441649815) (lf 3440941)) (node (node (lf 7822230220957885309074) (lf 7010483400919983849484) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 450585) (lf 15504023779) (lf 3482023)) (node (lf 88521223397517) (lf 125908377247941) (lf 109412288176133265261609002) (lf 7896161312436369653788)) (node (lf 2751782949) (lf 5302214727) (lf 16577781975) (lf 125356540198966)))) (node (node (node (node (lf 1597573) (lf 119860458373196) (lf 1597573) (lf 1597573)) (lf 128104447402121) (lf 114912791199888) (lf 3482023)) (node (node (lf 10805715085) (lf 5903588682303826657288) (lf 10805715085) (lf 10805715085)) (lf 797232803100295312) (lf 14564384921) (lf 3227973)) (node (node (lf 1677910037) (lf 720660605190799386) (lf 1677910037) (lf 1677910037)) (lf 102816283967642) (lf 15571132612) (lf 8043483061248158040088)) (node (lf 2214830105) (lf 126458200121538) (lf 1957999) (lf 8633995053186144632872))) (node (node (node (lf 882786900221427845) (lf 1884262) (lf 882786900221427845) (lf 882786900221427845)) (lf 102816082649251) (lf 14698569875) (lf 3162391)) (node (node (lf 14161191059) (lf 7969741112153366380552) (lf 14161191059) (lf 14161191059)) (lf 3557187621) (lf 761947) (lf 3490133)) (node (node (lf 119307817394327) (lf 999917870841004068) (lf 119307817394327) (lf 119307817394327)) (lf 12819284142) (lf 131407277777063) (lf 126454038577176)) (node (lf 15235080355) (lf 129207314800843) (lf 7315726417) (lf 8412634126500250615852))) (node (node (node (lf 95117487743109) (lf 128657088397396) (lf 95117487743109) (lf 95117487743109)) (lf 11812577450) (lf 1761367) (lf 3309861)) (node (node (lf 117110136283283) (lf 7305577262904345001996) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 122610177982670) (lf 3309929)) (node (node (lf 120409073868947) (lf 8191291221909447508030) (lf 120409073868947) (lf 120409073868947)) (lf 13624729795) (lf 7047274597) (lf 7822194192156302082076)) (node (lf 100616656707747) (lf 114912724082829) (lf 1859763) (lf 117659824472116))) (node (node (node (lf 647199) (lf 720657312494387220) (lf 647199) (lf 647199)) (lf 11879702695) (lf 135804653068487) (lf 3473717)) (node (node (lf 30238650343447) (lf 5903633724897170210836) (lf 30238650343447) (lf 30238650343447)) (lf 1405152774043533336) (lf 15772475619) (lf 3252619)) (node (lf 87971467575444) (lf 1026937276964839618) (lf 131407411765419) (lf 8486484144393913319452)) (node (lf 26940786663433) (lf 7449731143) (lf 1908953) (lf 116560447045686)))) (node (node (node (node (lf 106663500726404) (lf 125358553464916) (lf 106663500726404) (lf 106663500726404)) (lf 127554691580040) (lf 1728595) (lf 3260681)) (node (node (lf 11879456905) (lf 5903633718300100444168) (lf 11879456905) (lf 11879456905)) (lf 3691421747) (lf 52232909840411) (lf 3260743)) (node (node (lf 1677910025) (lf 7674638256163890004000) (lf 1677910025) (lf 1677910025)) (lf 499765) (lf 61029942616103) (lf 7822194189957278826520)) (node (lf 88521223381137) (lf 58829979623499) (lf 13503516619794991923246) (lf 8043744278822639026216))) (node (node (node (lf 1188972292932182020) (lf 116561923440716) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 1053937981860438178) (lf 102762974726248130400632900) (lf 3293463)) (node (node (lf 12013756563) (lf 8191210127429340741640) (lf 12013756563) (lf 12013756563)) (lf 93091568025196665124454420) (lf 761933) (lf 3277151)) (node (node (lf 119307817394313) (lf 8781505956480817807402) (lf 119307817394313) (lf 119307817394313)) (lf 4228259873) (lf 131407143526567) (lf 8043735262827291246616)) (node (lf 55528357437477) (lf 1053962173398221003) (lf 1657385143260282928) (lf 116559775957036))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 65427317907527) (lf 3260711)) (node (node (lf 99516071190661) (lf 8191020978444014092300) (lf 99516071190661) (lf 99516071190661)) (lf 135801968320663) (lf 5973352481) (lf 3457387)) (node (node (lf 119859250946194) (lf 8781650082664010203198) (lf 119859250946194) (lf 119859250946194)) (lf 15235375299) (lf 15638257833) (lf 8043591149838238384156)) (node (lf 100617059360931) (lf 114362968260748) (lf 958549) (lf 8043735278220454035508))) (node (node (node (lf 1695889) (lf 999887086058979360) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 9076798002144061571270) (lf 3359035)) (node (node (lf 10256777031044749778962) (lf 720657306655916052) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 34638576115755) (lf 15772442787) (lf 3375485)) (node (lf 2214846491) (lf 1026937276964839556) (lf 130857655943338) (lf 8412490009113151242280)) (node (lf 57727112241161) (lf 14966989007) (lf 1007675) (lf 128655075131446))))) (node (node (node (node (node (lf 548869) (lf 112162668904506) (lf 548869) (lf 548869)) (lf 7046766629) (lf 14966972615) (lf 14020074998952721350716)) (node (node (lf 2214731785) (lf 936845487771353136) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 9076798001593970114710) (lf 3309887)) (node (node (lf 118209782161559) (lf 999880487445233684) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665754) (lf 107598678076771388835266596) (lf 3506557)) (node (lf 4228112411) (lf 1468229559387799623) (lf 7315742765) (lf 100066832859176))) (node (node (node (lf 4630814725) (lf 126458199326806) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 14698586323) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 7010483398720960593928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 122610245066907) (lf 3244363)) (node (node (lf 2214797321) (lf 8191210140623480274976) (lf 2214797321) (lf 2214797321)) (lf 1564735) (lf 65427854647335) (lf 8412526029114077249560)) (node (lf 10805772432) (lf 113813212455107) (lf 1076488969238724782) (lf 100067101294636))) (node (node (node (lf 83572548509828) (lf 128656551526476) (lf 83572548509828) (lf 83572548509828)) (lf 24741897609229) (lf 117112149942421) (lf 3277083)) (node (node (lf 46731190542357) (lf 5903624713299868942348) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 6376087639) (lf 3375461)) (node (node (lf 972865490711117960) (lf 7674728344649111994430) (lf 972865490711117960) (lf 972865490711117960)) (lf 4765294659) (lf 135805189808295) (lf 125354526933016)) (node (lf 1368103) (lf 44535388921869) (lf 811091) (lf 8634112148975479734316))) (node (node (node (lf 918820095555379332) (lf 126459138850916) (lf 918820095555379332) (lf 918820095555379332)) (lf 3154468903) (lf 135804653084887) (lf 3244331)) (node (node (lf 117110136348821) (lf 7010456379322219577356) (lf 117110136348821) (lf 117110136348821)) (lf 1107989974220062870) (lf 6913040483) (lf 3408241)) (node (lf 18143888187405) (lf 117111747289283) (lf 61030076604459) (lf 7822338307344378200092)) (node (lf 1035927981531652258) (lf 5436465223) (lf 2023655) (lf 126455917625396)))) (node (node (node (node (lf 1161964990027153412) (lf 125356808634426) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 7046766601) (lf 1712209) (lf 3252619)) (node (node (lf 5436088337) (lf 999913474740699216) (lf 5436088337) (lf 5436088337)) (lf 97318524526761) (lf 5973385241) (lf 3522881)) (node (node (lf 117659959230615) (lf 8191102048734865047574) (lf 117659959230615) (lf 117659959230615)) (lf 104466155454634) (lf 15571132642) (lf 6346382606463792283672)) (node (lf 6375858207) (lf 127008023044291) (lf 7315693645) (lf 125355600674856))) (node (node (node (lf 10000375941) (lf 1785946) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 14430134467) (lf 3326223)) (node (node (lf 82814444134824463330082835) (lf 999873890375467016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824099) (lf 122060489179290) (lf 3490125)) (node (node (lf 84122774184073) (lf 936839987327189028) (lf 84122774184073) (lf 84122774184073)) (lf 105015844192430) (lf 128108608643239) (lf 116558433779736)) (node (lf 2886000675) (lf 129207314784459) (lf 7449944145) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 8634103163766457532500) (lf 1155085) (lf 1155085)) (lf 90673421238057828838834188) (lf 972894631594852500) (lf 3522845)) (node (node (lf 99516071190675) (lf 6493920523659648335884) (lf 99516071190675) (lf 99516071190675)) (lf 34638307581975) (lf 14967062742) (lf 3506533)) (node (node (lf 10404369013426501148690) (lf 8191246185913173721150) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 13624713411) (lf 9076843046387410583718) (lf 8043537106642709839900)) (node (lf 10847144912192706764834) (lf 100344827939107644646129676) (lf 2023635) (lf 102266661453876))) (node (node (node (lf 385041) (lf 666609718919331852) (lf 385041) (lf 385041)) (lf 7449468967) (lf 122609976631495) (lf 3457325)) (node (node (lf 7822230218758660702340) (lf 8781505939988143390732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 434217) (lf 15772459235) (lf 3359091)) (node (lf 86322065875085) (lf 117111747289221) (lf 109412288167125515646877738) (lf 8043735265026314502172)) (node (lf 22542605918217) (lf 6375989323) (lf 16577781943) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 128656551526476) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 114912791199888) (lf 3178761)) (node (node (lf 11879456909) (lf 5534689829625983565832) (lf 11879456909) (lf 11879456909)) (lf 97318457409680) (lf 14564368537) (lf 3162439)) (node (node (lf 18143619768329) (lf 6125039693076896153626) (lf 18143619768329) (lf 18143619768329)) (lf 855786745484361882) (lf 1892455) (lf 85772107743256)) (node (lf 2214830097) (lf 126458200178887) (lf 7449960551) (lf 112161460944936))) (node (node (node (lf 1122313) (lf 1917034) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 8043744303020015894674) (lf 3211543)) (node (node (lf 10403111059) (lf 8191102041038283653128) (lf 10403111059) (lf 10403111059)) (lf 3557187605) (lf 6241869909) (lf 3359067)) (node (node (lf 119307280507017) (lf 7969786164642314584102) (lf 119307280507017) (lf 119307280507017)) (lf 105015844192430) (lf 135805324288199) (lf 128653061865496)) (node (lf 12013887651) (lf 129207314768067) (lf 7047094321) (lf 8633995055385167888428))) (node (node (node (lf 95118293082253) (lf 8634058128869695373398) (lf 95118293082253) (lf 95118293082253)) (lf 96768634470540) (lf 52232775721031) (lf 3162407)) (node (node (lf 86321931657349) (lf 7453151215494289850380) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 6376071249) (lf 3342697)) (node (node (lf 102265051635858) (lf 8781587032269226901566) (lf 102265051635858) (lf 102265051635858)) (lf 14161600707) (lf 1621353597059760168) (lf 6862999529118679597084)) (node (lf 100617059377319) (lf 114362968260804) (lf 1728691) (lf 126455917625396))) (node (node (node (lf 647215) (lf 936831194120192022) (lf 647215) (lf 647215)) (lf 12819243183) (lf 122609976533143) (lf 3522869)) (node (node (lf 47830836387863) (lf 693635708891643924) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 15504007363) (lf 3449251)) (node (lf 87971467575436) (lf 954875284410613892) (lf 129207851638955) (lf 119857237147676)) (node (lf 57727649128487) (lf 7449862223) (lf 16510681304) (lf 119858981978166)))) (node (node (node (node (lf 1089541) (lf 126458065109076) (lf 1089541) (lf 1089541)) (lf 127555161366664) (lf 5839167571) (lf 3293449)) (node (node (lf 14026940553) (lf 7010438362724686807048) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 104576584825608357357961290) (lf 3293511)) (node (node (lf 48929945346057) (lf 7969786161343779700768) (lf 48929945346057) (lf 48929945346057)) (lf 499757) (lf 65427989127239) (lf 8633850929201975492632)) (node (lf 88521156264080) (lf 12175256455500821782594) (lf 131407411994831) (lf 8634058103580927934504))) (node (node (node (lf 1188972293469052932) (lf 117661435084876) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1053944578930204834) (lf 102762974726248130400632852) (lf 3326231)) (node (node (lf 14161240211) (lf 8781505937789120135176) (lf 14161240211) (lf 14161240211)) (lf 1482930) (lf 761885) (lf 3318163)) (node (node (lf 720660063086346376) (lf 7969849220534656024624) (lf 720660063086346376) (lf 720660063086346376)) (lf 499761) (lf 127008828350631) (lf 116558433779736)) (node (lf 55528894341157) (lf 1053962173263995074) (lf 1657384043480219696) (lf 117659287601196))) (node (node (node (lf 112710479093893) (lf 128657222615126) (lf 112710479093893) (lf 112710479093893)) (lf 3288719403) (lf 52232641372183) (lf 3309863)) (node (node (lf 117108257235077) (lf 8559955859918876213260) (lf 117108257235077) (lf 117108257235077)) (lf 855784546461073558) (lf 1585318752055656528) (lf 3162479)) (node (node (lf 1286173) (lf 8781695118660283990078) (lf 1286173) (lf 1286173)) (lf 8338874188302428700867) (lf 15638241449) (lf 98966515908636)) (node (lf 819750800968704162) (lf 112713499443340) (lf 958517) (lf 116560312827956))) (node (node (node (lf 1695919) (lf 1044923082332766240) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 8191327264458147414166) (lf 3522875)) (node (node (lf 10256777044238889312274) (lf 6125039689778361270292) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 34638576115739) (lf 1876069) (lf 3391869)) (node (lf 2214846487) (lf 1630279) (lf 129207784521898) (lf 94569274638376)) (node (lf 3288670245) (lf 16040730831) (lf 1007725) (lf 112162668904506))))) (node (node (node (node (node (lf 286739) (lf 8412670162993851039802) (lf 286739) (lf 286739)) (lf 57727112224777) (lf 16040714439) (lf 3162371)) (node (node (lf 3288473609) (lf 936856482887630916) (lf 3288473609) (lf 3288473609)) (lf 3288703017) (lf 1777753) (lf 3350935)) (node (node (lf 118209782145171) (lf 8191147083631627206676) (lf 118209782145171) (lf 118209782145171)) (lf 105015911276715) (lf 107598678076773038304034852) (lf 3539325)) (node (lf 6375596059) (lf 12027736550504854511682) (lf 893029) (lf 112161460944936))) (node (node (node (lf 9463472261) (lf 1753174) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318601250) (lf 14295916739) (lf 3244303)) (node (node (lf 1204243) (lf 747672307484622856) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 122610245001371) (lf 3260747)) (node (node (lf 48930482233353) (lf 8781505950983259668512) (lf 48930482233353) (lf 48930482233353)) (lf 4228341815) (lf 108203214782563847118798886) (lf 98966247473176)) (node (lf 1335331) (lf 120410416455883) (lf 131407344681134) (lf 102266124582956))) (node (node (node (lf 92368641532036) (lf 117661971955796) (lf 92368641532036) (lf 92368641532036)) (lf 26941055082509) (lf 119311307415701) (lf 3293467)) (node (node (lf 46732801155093) (lf 666609713080860684) (lf 46732801155093) (lf 46732801155093)) (lf 4228309031) (lf 12913148743045081579550) (lf 3391845)) (node (node (lf 1269787) (lf 7969876249829001691198) (lf 1269787) (lf 1269787)) (lf 5033730115) (lf 9076870068535266394310) (lf 128653061865496)) (node (lf 56628540153895) (lf 42336231399437) (lf 811059) (lf 126455380754476))) (node (node (node (lf 918828891648401540) (lf 128658162139236) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243499) (lf 122610110881943) (lf 3260715)) (node (node (lf 117110136283269) (lf 720652908609404940) (lf 117110136283269) (lf 117110136283269)) (lf 450613) (lf 7181475939) (lf 3441009)) (node (lf 85837127663781805736280076) (lf 125907840311491) (lf 58830516477995) (lf 8043699236229295472668)) (node (lf 1384489) (lf 6376005711) (lf 2023639) (lf 128654940913716)))) (node (node (node (node (lf 1204357) (lf 128655343566906) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 663629) (lf 3318163)) (node (node (lf 5436219409) (lf 5460866824533992112136) (lf 5436219409) (lf 5436219409)) (lf 97318390276241) (lf 14564384981) (lf 3547567)) (node (node (lf 117659959222418) (lf 8191210135125922136086) (lf 117659959222418) (lf 117659959222418)) (lf 104466155454618) (lf 127558718603460) (lf 6641530511643681980440)) (node (lf 1318945) (lf 117661570228418) (lf 7315693613) (lf 126455112319016))) (node (node (node (lf 13221601413) (lf 1867876) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 14430134419) (lf 3522835)) (node (node (lf 10134659219) (lf 6494001586253917896712) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 120410617757850) (lf 3391829)) (node (node (lf 119307280507029) (lf 999890383049900068) (lf 119307280507029) (lf 119307280507029)) (lf 12819316918) (lf 135805726957799) (lf 117657945423896)) (node (lf 11476983971) (lf 120410416439491) (lf 7449944113) (lf 126455380754476))) (node (node (node (lf 42334217805837) (lf 125358553464916) (lf 42334217805837) (lf 42334217805837)) (lf 90673421238059478307602444) (lf 117112082825364) (lf 3178789)) (node (node (lf 117108257235091) (lf 7010429357724455305228) (lf 117108257235091) (lf 117108257235091)) (lf 105015642841255) (lf 14967062734) (lf 3539301)) (node (node (lf 102814874558611) (lf 8781541996272953114686) (lf 102814874558611) (lf 102814874558611)) (lf 14161584323) (lf 9076870068535266164902) (lf 6641602571436743295004)) (node (lf 10847144912193109426215) (lf 100344827939109294114897932) (lf 2023603) (lf 112162266251316))) (node (node (node (lf 647185) (lf 855760903269236748) (lf 647185) (lf 647185)) (lf 7449600047) (lf 122609976631447) (lf 3522861)) (node (node (lf 7822230220957683957892) (lf 8191327223218675843084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434201) (lf 15369789635) (lf 3473779)) (node (lf 88521223348365) (lf 125907840311429) (lf 131407411962059) (lf 116558702215196)) (node (lf 57727112241189) (lf 7449731147) (lf 16577650871) (lf 1490998)))) (node (node (node (node (lf 1597587) (lf 1671244) (lf 1597587) (lf 1597587)) (lf 96768366002312) (lf 14027440272) (lf 3211529)) (node (node (lf 14026940557) (lf 5682263782215928414216) (lf 14026940557) (lf 14026940557)) (lf 97318457376912) (lf 119311374647448) (lf 3211591)) (node (node (lf 2214797335) (lf 7010483408616565243930) (lf 2214797335) (lf 2214797335)) (lf 499771) (lf 57731273482311) (lf 92369177608216)) (node (lf 270365) (lf 1035945575865442498) (lf 7449960495) (lf 8043735271623384268840))) (node (node (node (lf 9740061028098951421956) (lf 8043735291414593568844) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 129205167022243) (lf 1744981) (lf 3227927)) (node (node (lf 12013723795) (lf 7969786148149640167432) (lf 12013723795) (lf 12013723795)) (lf 4094074901) (lf 6241869901) (lf 3391835)) (node (node (lf 88520954912905) (lf 8191210143922015158310) (lf 88520954912905) (lf 88520954912905)) (lf 516145) (lf 128108608413863) (lf 1245208)) (node (lf 15235113123) (lf 981897982156300482) (lf 1657385143260479568) (lf 112161729380396))) (node (node (node (lf 112710479126669) (lf 119861129461846) (lf 112710479126669) (lf 112710479126669)) (lf 11611226252) (lf 48934106488855) (lf 3211559)) (node (node (lf 99516339658901) (lf 7674512144379207122956) (lf 99516339658901) (lf 99516339658901)) (lf 135802505322663) (lf 6376071201) (lf 3359083)) (node (node (lf 119857237680274) (lf 8191327250706466537534) (lf 119857237680274) (lf 119857237680274)) (lf 15235342531) (lf 15638257893) (lf 98966515908636)) (node (lf 127005338443943) (lf 936861435992506508) (lf 135255098540210) (lf 1474612))) (node (node (node (lf 1216014783430770704) (lf 792721503602212896) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16040468655) (lf 135804653068439) (lf 3211577)) (node (node (lf 47832447000599) (lf 6125012668180596998164) (lf 47832447000599) (lf 47832447000599)) (lf 34638710399003) (lf 15504007331) (lf 3187075)) (node (lf 86321998758028) (lf 1026932878448541828) (lf 130857656139978) (lf 94569274638376)) (node (lf 2751782921) (lf 14027448523) (lf 1007723) (lf 125356540198966)))) (node (node (node (node (lf 872488965) (lf 128657088397396) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 6107603027) (lf 3326217)) (node (node (lf 11879587985) (lf 5903651732698609958920) (lf 11879587985) (lf 11879587985)) (lf 12282405043) (lf 104576584825608357357961242) (lf 3342663)) (node (node (lf 5972893719) (lf 8191147090228696973344) (lf 5972893719) (lf 5972893719)) (lf 499741) (lf 57731273252903) (lf 94568200896536)) (node (lf 88521156264080) (lf 12175328513094859710530) (lf 131407411994799) (lf 125355600674856))) (node (node (node (lf 1188972293469110281) (lf 119860458373196) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 1053944579064422562) (lf 102762974726246480931749908) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 8781623031379431981064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148162708) (lf 6241820749) (lf 3408225)) (node (node (lf 972865490711134356) (lf 8191210149419573297200) (lf 972865490711134356) (lf 972865490711134356)) (lf 401441) (lf 135805726941383) (lf 117657945423896)) (node (lf 55528894275589) (lf 1053962173398212802) (lf 1007715) (lf 119858310889516))) (node (node (node (lf 112711552835717) (lf 125358956118106) (lf 112711552835717) (lf 112711552835717)) (lf 3288719399) (lf 119311441748167) (lf 3326247)) (node (node (lf 117110136316053) (lf 8781316788803793485836) (lf 117110136316053) (lf 117110136316053)) (lf 1107989974220161190) (lf 1585318752055656480) (lf 3260783)) (node (node (lf 18143888236565) (lf 8781650092559614853200) (lf 18143888236565) (lf 18143888236565)) (lf 1613893) (lf 128108541542568) (lf 102265050841116)) (node (lf 1035923583082487970) (lf 114362968211596) (lf 7986798679) (lf 117659824472116))) (node (node (node (lf 13825851536) (lf 1071944680097038368) (lf 13825851536) (lf 13825851536)) (lf 12819226791) (lf 9076798002144061571222) (lf 3162431)) (node (node (lf 10256777044239291973655) (lf 7010483405318030360596) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 34638576050203) (lf 57731139018789) (lf 3416479)) (node (lf 4228128799) (lf 1468220762757849154) (lf 893035) (lf 6862999535715749363752)) (node (lf 26940786647049) (lf 13893198023) (lf 1007709) (lf 119859250413626))))))
set_option maxRecDepth 524288 in
private def p22253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3a532c3f90825298e1a58463071d298600c8376945b1b0c31686150c4a28b401d4a5f8396297632f86870aa928fe22e8100942f0a0c2d44a1386960e5a504c68d0c0927ce14189ef880e01fa4ecc283066125be048804692c30bd4196470986960de2383c351069e175a382c037139a275a381c28306650b9635686fc85bb0b742e782e48e0327cc1c046ff87d628fa37dc17d13b11be61fa84c68def0fb44f746f5813e068a379c17d142d1bae0be8a088dc70f941c0466384ca198a2b6c5f70ad915ae2fb856a8ad317dc2b445058bb214121e5c40f07950aee2ee82ba8883176c220443f8bb610fa21ec5db08790c0e2fd8302894317e425046e18bf225ba182c5fb060910ee2ed843a8dbb0c744b045078bb2141a280c5d90a01140e2ec85028d931bd436446db8dfe1bea006c6f300191b0e37b8a128c0f1bdc30346a18dee1b72347c6f70d4102b634780ac8d1b1a3c346467d8d1e19f233ac68f0ce919be347866e8c9b1a3c32646c18d861b0235cc6c30d711ace36186b28d5b1b0c35646d78dd61b6a368c6eb0da11aae37586aa8d971bac36546d58e121b5a343c6870da91af635e86e28da71af436946538d7a194a35dc6e10d7519e637086788d231be434846518df21942302c7070c091bf638286048df71bf430246f18df61812377c7030c0918be38086048b931bc42e4460b8dde1722056c62f01590036305800c8c0f181c00649d78156275a24fc5f9093d296e04e898094b302844c4499386a6264a52bc02b1315295601380910089294e30a803a94a313e400d466d8dd619b2527c4ed0af9293604981a4949704c40844a49802e0e4232ec1f30cb9283e26784d1138310ac25746858d7a1a1232ec087141d1886310865c8d030b2c4f4465984d6061417f89c10652196437986808d531a1c354463f8dee18fa314c099008901de3148076948f028c522c3f900fd290e051863787f601fa313c215008d188e03b86230c4e1bdc37986150c6e00dc07c81e7058a0772520c6950c2928fe3078a1c947b190434b4a1586922852308c61100ed28ee13289c0947313043764a37814628ca51ac6970d471be43514a3384e201fa518c0770c461bdc30a803b000628424f0c07713c203ea34cc0770c46189c37b86f30c2a1a64517c039145b00141bf4a2b85aa0cd2514c095144f09cc03f4a25859a27a2511c2cd13b528862ca8834943f01ec14b4a1d87c6286e1a483809433286403b49c9939201da50cc6270c3200ea316c62d00ed285e08a80fa942b15941d14a138c4601da508c9c30395283e08d89e8941b07b4010803694170d2c1c74a09822a02140f9825f13d327a435e865d0392001c00189ce93d3187431d89e88c2318440e746838dc21a0a334c6bd0cd11a7e233810a8d271bcc34946258d0e1a7a310c6bd0c8d020e312807680a3020c02880390c321882503c2ff0445127e2598421098a127a502c2750661280e13981dc8d6f1bfc35b462b8c5601da357c6ff0d5d2806098804893ff0ff403f49fd8812133a330c6f70cc127ee0d6852303a1277e37986588c331bcc30c49db80ee2784080467b8e1219ea4bbc0a103491bb62e4860512ee1bb2331c1ad13e2089432b86558df2198a308c9df0cb1183e34f80770c2218b2304c6550cba182430786150d3a276a4fcc62700ed183603b86230c4e182430686150d32276e4ed803a93ef1bcc34c49f5899e11ea4f9c65d0d7a1a724f8c1ad039527be1a4845d070d27b608d86e893d7021c104811b00ee188c31386090c1a185431b89e9806e000407c49e787ee01fa4f2c9e100ed27764ee807693c71bcc31b49e18c6e277e379862693bb18a429a80f893b700141c046338dee18ca4ecc021010a0454374c03700ee1ba430a46458dc219124e5c9cb0ca9275e0c180f893ab1bdc32a46418df2190234ac6f70d29274e03b86410df218924e4c9c90c55274605781088c7318e4370865a939f03e401b89cd8c66272e37b86148c631be431849c98392271e307865c938b09fc17146d98dfe1b624e1c65d00ee183c31549c1835a0722374c6f70c45184e30986e892ff00ac4bf49bf880a134a4dec1b10366175a4ddc10505c526e602b83de936f035c15082be936b066c06c81729367108c24889b181b2112a358c6f50d6126be05d85d68d6b1c2435a49ad861e0c44156823a8ce31bd433849ab836e09f411d49a984f608e24d3c279047510661d683d48823104403d8418934b003c00b8374934711d423680be93430ffc1a983be8cff1bdc33f419f80f6067a4cfc3910bd60e3a4cec69b0a6b1b8431c452b8a5614d42eb499b85420af24ccc587132f176428389958c0a1b2437a870093270ffc1c74991881201fa4c7c5cb0ba211fa4c6c5e50be9262e04c813b008926261fd8416930f027c14a448384ee16a223ec4830b9a11f24bdc34d12f526161fc898386960e424c0c3f9082d25fe04e804692fb0274022497b87a20fdc1db44b787f20e3a24ec4b70bf20e6c2c1849d12f3181435a89778e121bea363c6ff0d8d09262fc84b70b2209244bac6050cda1bac38149738bf212dc1cd84a092e3150c4b2496f8966127a4b6c0bd02ad25ae2138429003525a62c582890b79259e2fd829d064e0c5c1814965835e09e40f24963896617e4262842109390f2e2c484bb07952586144858b0491) (ReplayFast.packedGroup 6 0x192a5efc4050bae2a9c1c783910a7a2f7a510ca2110652f8604d829697bf17bc23a82e2937f11b44df4b83817a2e0a5eec07500e607245edc63901fd2f6628f81cd0cb6197c29a862501fe01cc1c24bd7835209ac0e44abf81222afa5eac42509552f4e2eb870709ef13dc00d4bd1869612da5e7c34707860e725e6c31306692f2e2988a98934f06bc4d34bc984d60b1c3084bc78132012a5e2c125010a00da012c02509fe0d8a5c4c401094e133a5bcc4f9075615da2d1c013069a2de414f8b888b43168403e85a29787172c2e88211137a2f0613981de977f00bc0314bbd805601125cdc09b17352eee18d829b0dd92e2e2918b8a974712d420f843a964b06a45d144e1964a13825dcc49909952ede2538156976b05f404589e0968f088c3348b46976726741c34bb1886a175a5d7c18b08ba03ea5d6c3d112f62c141ba4bab859a1baa5d4c4eb0a15259e1108966974f06b450849f184ca27c2506c1ed141919ee2f7867a974b00241c34ba383d22e5256fc4b515bd2e86275850c973f17442e58480968313ac288454f8d46195a2a5c54f0b96152a44fc63301f122661d68576912f01841ef489383062d02448c8911132223c0b08896912322444498163113d22460b2815f1121141e0de858f0a0d2b2e005800315952e7630a869506fd23ce2c38b5a9137107421d4895822e2252089c89b02262262091c1250246046c47946d38d3a1b4c2aa4b9b842a012a5ccc01103b928be30d869b145d2e5e2b985750a8d2e5612f8a108d03046c34046098c12072a5c9c5d10baa06e25c8c23f054e0c3a5c7c34506fd2e360d48b8b84da072a5c4c44901d91a4e34986a4970f01ec09981a4945709fc5154b85869a0eda5c1c4a502b52e064de81dc96ff126c0a64b7d831a09bc19440ab830602ac0804b7b831618aa5bcc42d06b6175a5bbc12b02152dd613281d096e700c41bb4b718312040255dc3a715752dbe1b8851096db100c2b7835b07712dae37786d70ad12da621185ef0bad2d9e273850096cb10ac25484c1090910e62e284390a092d8e1d683dc96c313b41158578879717bc23d42e589760b941e544e98b2a13a42b44b5f80c209525aec02f00d11b9e36486e68bc3178427486ec926f13942ec86ec921f243c165893696b72c9426f40df81be0b0a5acc5d3057919ce28186cb0ce52d5e060817696ab23ec0b088c696a7123456fc41f08792b3621284ae8a5314a42eb49178dde1b2c28048ff87d62b3218ccadf0ad50c0e2fd8319060523ae37786130b7523964728b5311fe058c47548e591ca245a574cae90c5d23e6583843a91cb23e40b288e496a7057c0b088ce96a309e40d781de8cf70414211844908fe120420289828607161411086f10cf60c0a5a7c1b5036e175a5a6c2ad1697175c0db831296931adc35f84de968f09743154a3587d60d241c38a350745181e0d48606968b0fbc1a48523070d2d0e2918384968302ac4f04b3f96260efa59ec3ed0d852cee0f681a903812ce606d82c2823b047407f4b378612055259ac09f00fd2cce20383949633161c58c4b3188562bb2597c4e70a090f161e283c311a12b06560837e965b236408e88c09657028404988d695930f9456483849653150c0f24b2780f20692592c6c10df92c8e13d807e815302a405588c2964301ec03c85a6963f09740d5824304492c761f9851907012c2e03e807b03be004402349e5816a043a4d4c4630c9710141ca44c187fe2c2a1e7c17d13ca03fa191c309135105a62608323009e0f3c3258168963701840bc4b1989ca140a58bc41d091210f258ac0d7057d2c4e21584aa81e302c40aa40eb81e2003c0754b118ba2142a587c27b06652c36212844896170d4c1c8437b80c209621b9c37300260dea584c5d30a212c1e35986fc960b10942254b03884a113a580c5ef09092bfe2f782e0889b108c226456d8dde1b5c2b64afd8ba2143257dc42308952be61d684ae95ef0dac2884af58bde04141704af389da15da578c3ad09512bbe35f84dc95db05442554aeb89e2006a574c6b108792b9e13d833095cb038c2274ae389e213bc00d4ae189da144256fc6d50de12b7621284a8894312d42504adb81ca0b0256cc2310af12b5e276850c95ab08c41864ad385420c32355c0e50585059e0cb81668943107c250464b8d56192a368c09300fd149e29386d10c152b460178064959f0bfc1944acd86922b2e1c08ac9948200ea563c0a10c6d2b1622e86f7133a0402561c4f30aed2b065208038957f009c0324abd816a292a55dc4c9085612a255cc0b502a925b6252896c956f0b2407c4ab581760a840aa4ab3813600ac3134ab18212043c2338144955f05540ac80bd09512726135818513912ab6203835c94a313ec52845398a7214fc2eb4aab813e2aa608881a4954f0d5c1aa85d6954b027c0d24aa38c4a0dfa550c1f714752a7e3838374953b09d414a4a0d835228344e581c89537095c1484a99880e0e4254bc29f05792a560518296952709dc14a4a9189da142a547c13103492a361638a3a951712640a64a8985fe06140a44a8786622a161998a83854e0c4a540c275148529fe04d804494fb1b0c30a803e94f702bc0874a798a2a0e4253bc70706f129d6007804494e7102450b4a71858a073a537c2d905a2175a536c283132129ae31c81ce94d30fec2684a6788ea)) (q (ReplayFast.packedGroup 6 0x2bbc1ee44dd861a26ac2eb446589ba10945fc8151095e100426887470892119439c8b0904751d1e1b5834d07711ce615684f10bad137626e86b78afe31ea26ec4dd105a177441a87390bf20dac1af86b7098a108424e88168e730c843d846b798920dac575883c89bb216c63684dd107e30b442b840f0d161d0c24588630bee17743df832117fd13762ee84dd090e1124228842301b21adc39c83210f7a122c38f4739890e1124211841b104e1314245849d0e711ade42e848b0e8d137626e83210f921edc616840f07361adc3de44dd8bf2177437e86c109ba17e42ee884515ee31c463bc40f09c12bde616883c908b17e437886b5098a258c24f8b5b0736051c0c781730332036439c44dd908a30b4207885d098a137242dc85b15ee0f72638cc2d162203640cc873e95ef017457b4c4987360b9235bc4c50d6e258a3dac57f0f692bde57b85d109e213bc624844e95d70dc41b48423091e2bec0688aeb0bce006c15685d6989717a424a85f498730ff420b4b1188a2113c2f98b10985b108c2478448983b15342a48ae5880e0e3a42dc85b0802133a488c2430b71216e5fc89a110b630e457283bb077a0fdc00c801306b20d6c1a68c4b089e31a424a8a7b0f7e1ef460e87b7098a103c488485b97f2268441a85f70bba0e64190858518722b941dd8403185a31b442d4ae586d62b9428585f318ee1122635c21f18d5216e37786f10dae1ad4274886112c6216a572c5d115c915b6153856c8d171254638466b851219ac34586dd049e087c026830d02f20c940c7834096af17e443146718bba18bc37786710cda0aec126804d16ad3226249898d8ab62632643c18f02e532162a885f4990715742fa4c5b8bf2316a2ddc2890b75320660088f9036931fe15385e90ad92f4e00d82ad17a531f60de899698f7162c3e44c79869a0ef23dac5890b161ed261cc423187131de2e8851098eb17cc28547c18b16161c3e04ae586d6113c2e984f106b608ec1df80b107ee2b940ab4c7382121212638c0d908a130e62478c388b8f19c42e382ba8adb15b418649ad866626b2031c02d012a018a637c4b30fc12b96572801b069a0f7c0b6844e84770c4c187827b047531b625984bb107d31ae192831096e710945b94c0d89e214325b9c449160a0d345b9484f8bba213c60687ba98d30a9c2f485d698cf318411d4c65896612f43b64c63863e0c743a74979863625e240ac36110293186278851098bf138c2854c5d81820aea62dc41f0ec931660308256981b0c846064c4f856a1bb261fc31d0df930763d287bd01ee1c7a606c1bd189d2a160628726897f055c5428310879b17dc25f83cc9813144c286836f15d5301e177873c97ff066427048f998aa0e9c0a88c01095617442ea830f0a220dbc3468b2290830a9c2f682e28ecb176c47c46ad809a093a346c05702ea30fc0bb45838bde041423f456d934e2fda1e6c3610b06176c37e862f0ada1ab436483cd048a2d4a2c8c5810ec906d63468c0917fe269c6068151166205d403e83af003612ac0bb89ad036a17345bb8c1c8b1b16442c7858d0f6916463e0859110811d962c285830f651a3600a8017180d193625c84bd09761d920b3c64d0d1a065c18f8313061a051c192816706820134142825498af087455f825898ab10cc0a984aa960f2c1c2204c5386a60ffc1dc4c518baa0c3a542c1571509313e2fb84e70b0231364ca850296d717dc273858116d530de03c807b186d312e4b5844908960d34624c0d100352bbe1df83f707bd1f3618d83170f992b961b68ae48d6f1adc5774c47802a056a622c2ed0f3d310e216801a9883110421d82b9087130fe0cd80ec987b105c61dc0a102e91d5618d87549873179c23d4c37847e00641df4c178636305a61ac35f0a1530ce05a815698630d342884c2f8142105a616c55709d630a2615c4e50aa6161c48b46d98aba144a2dbc6d90dca16da614c5e50a8d309e06480c70e291cbe246872e984b006c1578c23885e175a580c42f020e2c02610c29b0bc1282618d8a090681307e2ca8850983b0b8c1994c1b86de0f7a60cc4870be9305e18f8756982b08fc1388258982721e42704c1189121f4a387c1990e1d2f960d78279047d1cbe244872e8adb17dc2c084e70ad91d5618f83170ea928be0448a2e8d0307dc34041698b2205a2564c089159119ee248867a958b062c5624acf84ce2b3a32ec25f0cb91bfe04486fe96a716045f244b5896a2d4a5bfc18716fd2cee0108b3a96870fcc5a14a658146299255bc275166928560c48ab6940f099c50349fb87d6285237cc18d0df1014613489fa803f007c0284bcf87c62f3a607c13b178d2cbe2c08b2e89d315fc2744b198aa62c62594c28116512c5e25c8b168c4f026c3134bc38a5a2f0a4b7c02712dd26ae2b889aa97ff2ffc6048066981b0eec1dc801906b22bb411e4c0b8266067a604c0110026301e11d807d077130162918608980705442564c0182a212ac2ea831297ff01e403d823b00320ee25fec27d00fd298e2028a6297f7103c26e4bf982a22f524bac97504952fde15382de97eb09cc0f14bf385962f9a565cacb03992fc6043860897df073c4e5803697db17541714beb880609f42b985a48c132b2c3044be9823600f25f3c1a903d607225bac1ad16e92f961b08b2e97c715fc2c4858710812f7e5ef85ef0bda) (q (ReplayFast.packedGroup 6 0x9343eb81bd0dba093c1738b19043e013424581470dc2128426183d710d21fec1538105137617d429b847c87af0e64144831d0bb21814337824f009a1b7437786cb165e15941af83d709e1122e189817705323172126c7dd10a6321442741b78f62266c02e82330f8204ac0db84b30bb22d5c18e86db0c0a18bc37286750d6209340a7848b074e1cdc25a80c70fad122e2f38423091e30b457d80e306ca2f4c64f855310650e9e60387dc849b1d1c06083a7049a12d439b43a78bce108c61680e30e4a1a32126c74701821f7440c81bd05320aea0dbc74313360bbc3f0412b8256051c02e8b57046606dc3e1885910be0c7424f84b30d721bf42ee899b0fc506de0db89b70bb204ac0a3805d16ae09343de87bf0f4612cc4bc849e849b26dc18e824d097212cc637884b10c606f406c868b0ad6139c1af85d50cd61412126c31d0bb22d5c37886b5105a127c41341b7825617640a3805d16ae09344cd83a7063606dc25984c8836f2d5c37886b505ce0a240db82a194120c941778c7f0e5109363de87bf0e3e122c259849f098a06645a441b783321d0c24f873e825708cc3e081b70256017411989b716ae1f8c3e1885f0bba0a2425982e70fee0a9c2f48c7f0f2e0c9406c8c87141106de11988510bb204ac4db805d16ae06dc18d824d064a31fc18783110baa0a6410f82a1037a19c425c84b3109615ae06c8341892a112a150c5d916ae1e943de87bf0842178c2598bbb09ce1f22126c2a1054e17a463f83130f2e0cac10f89a701b21a2c24a89b5052a0b8c0bb817306be17d4098804d0aa2085c12682ed0ef90a8618d8b5705ce17643fa87a509660a240de86ef141219b40c7824f009a05d20dbcb5716121f9c3d187df18de0a242c286db0d661a240db817702e601340c7883f18d60d020dbc0c101b22c5c3ee412b846615ac0db82a7054204aa2b5c23310a206dc150874701820a9c14c805d16ae15ac1d3c7270fbe122c1d3456b8636176426484b30c0a19d415d81bd05ce1e92264c2ef0e850e9e2ec8bf916121c9c637819911e504ae09586c8836f08ec18981b7074e31a458743a7847600542e68313134e06d458742af89ce15aa0dac10b05c504ae177874480bb054402e81b50bce2cc421584c9095e1a3462983b905420a9c1578013069a26b464a8c2d00f203b4033849302ea04ac24041b582a223ac2e685d5086608ec1898011134e32540da84d1161e01ec03382e316ee05d202ec151074e179c21584af07521a341538a4d00ba26b44248b2702e91a365a5823a874f0544119883b0baa1094218823b00220de41d38c8b09a10e9e0a8883b0baa08ec0088425086623e44db868d061e0c4c25683a7164523e60a8883b0baa08ec0088433084a266c64641b582a206d425648eb82a22bb4430cc7b095d1f062bf87c090a316043e045078bee26545b3424d864206f4283824d0d9f19bc367484981aa01740bb483f863a0a244ba483b82a212bc57683a709a11f2e25c84b310911c961b28a4c8d931f2c175872487af10341eb466b8d9219aa40ccc9b04751fe60a88acc8b230c6c584458d8b2216323cbc23b062600543cb47b5954e0e5a3cbc019086a2d3a2f0c81909161cb22ddc07b09a116162fb8585187d13c6144831d11d50eee20083ba89d310b42eb423393361f5c158823288cb325414dc02f02ed08ce119829b02a2324214dc31b04662e8441a8b570466177423284f10f6a20dc36d86f10dca1b543cb883b0b761ed420f829b05ce1fe214dc5dd0de21b542f0829b09d1178637886d50bc213a627487f08f2f119464981470f2d16ee41f88610f7e103c2ca85ba8f2f20dc4168b570f6a1bf435c882112e6205a278c83509e2119435b8b57105a17742598821083e1fbc610883289e308cc35b88f906be2bbc5ab846510a2212c25c84f10f2d2146259882110a2316a47ccaef09e2142a428c5e918311e5e2f4850b18d20d7c20d8c190ec908ce18d846511f21e5c0a88c670466323c58785d5095e100461883b8907720ec425885109d30e6c27448f9906a11943cb815111f2323c60d851106ce293458786b71941306e02e8c1b14b205d2587c313161e0c3a650c151191e17dc2328c69083610ac288835f104212e43b28489104d1e5e41a85570aba154423286b70f2e1ec42fb85dd09721b6c3728c9f8512327651085b88f2f17743cb87bb0bee1b6c37288510b2a0a242dc479789660bb43cb423382a208ca64dc011002a3232119c465054e08ca649cc8f054e08ec649850e993309c41864c978aae1432640c401077108ce119831298cf054464084ac906f12e441b46e1883e1b82119c23b00220064119837518cd32560b981770126019a4b9c41f12e5324e008801906e920de25d84b3106d204625d881096af17dc5ab45598ab2143260dc05d18352bbe009805d06de1ce2278c4f109de2bba648c50d191f174c278823a991b03b43a34c8b87f60e9c1ea48f991f2300a63dc40109a131c625c84b310953126277851097ff103c3e746ad8d5a0f7a56dc54d0a8e075c2d3446588ca0a8456d446588ca1f5a5fcc7e1098a1f7a584c31d0f452bde526830e95df293400d814f04752486490895309b62492490c4d709aa2482575c92312a213644ab4a4d855a0abc00d485b89e206e242bc26b141921164d08c728e8f05cc52681768e73) (ReplayFast.packedGroup 6 0x2352611c2611431308608a80fe983705f422b80fe9833004c1c84c11805a03ba542c03101dd243e0158046921b2434487475d984e2a143ae470b83321c2a3afc5d7060e15f2385c1970e15055605d815482470c7c18b875e824317ec4014113824604840894b6b892613325aac4bb18ed0ad620e82b4922717645b548fb8b9e174c2a348f58bd217d2473cb5511e9058e473891302c623ea474c16311d113fe46384ff11a128f637b8a3d16fd301e12b8a3304b1301600b8431180705542574bfb84ea01fa3bac4bd0ee92fc612b809500c9105625384ca87a706a40f681cc812f0f4c04b83f70829245e520803c8b03139448b45078b02141a5ecc109002a07925e9c09502f125b6279857889bb0c2c4b684dc97770a3c12c4925850a24925dbc46313252e4613f8b8096ef109422580f1095d29860088a6090b3216400d443d881210f248dc3ad18051a4e044808512350d8e2f781050901019e1a3839f0d260d8a013c02700cd2d9e018844896b304140a0431184620c4418685d301762edc2be47218bb6177439048e382ca057c47148fd84d6073a35ac5cd0d691ffe1f98c04873708843fe839b0ffd23de13e823e872b0fe41ca416182c22322380c3f30e01058647b816111f92d4e46888c911a60fcc0d48701868a1c0244ac0211129082e105803e9697008401c486383e6218a5a4cb4f04712abe1848aae968f14cc0ef4b2f86a20dda44ac1ff006d0c160078b2e853b0a7418241218242063c0918894965f005c1bb4aeb8352072a490c92115d52c5e5258b0f801e2802584c4eb192d2bee0d7827903b92bbe04d8273052d2b3e05a810a959b02640d24ac187fe0d4c1cb48eb8a3e23ac1c04aa18c1e0e04543c00b14211c560cc81970e29287e13b8a1f09052a0e5e185108ab313ac2ac4a6987ea166a0a1c1050285294e2e9850c947f075c03f4a2f8e5e006c06682be94130ed425449258dae24922dbc5b70ad1270612f8bf08f2716243c949bb8142279a0f0c9bd03c126de29b8982804b0f0c01249b585962a824d6c3f1171d18de04e8636932b09e403f497987d60d241bf4975831628fa392c09d0e4925ce276857892c7021c01d494382a2314249fc4bb17f524f62b085a4921b0b24163890c9267174c2e582e28c0f00843038a52924b0abc10f8252924709f45a78b90923f0614567465d8596197248ec06107b90abe2c082ae91f312e463248f38636318a2d1c3590b4523be22b8bd891d708143694867858e2f5a380c5230e022e2a432c0230071218e32d861b006e000c0e5485f822a28bc29a86f30012000456046ed814227fa21ec27716690ad631786b1087a1d9415a835f18be1bb242ec10709021e7c23f48598e521cfa428c10305c502462e685cf017d019e0488066909f262c0bc46898d1224f419f89229097144c28684ef06e921262e985cb05c1211e0e981b8908b15042eb483f884a10a40ad483d83be0b7241dc03101d9208e00d814f15ed2066153824889d317bc274480f8bf617dc407480b8bf217ec4054813988e08e2408c41d10451fee49988ef048e250a3fbc9c114d212b23fac4ef06ce142a27bc54b09ee264a3f0c07d0fc11fc613882770af11f8603d82908fbf0d3400d47d984f608fa3e5c56504491f0e072844f0baa0afa3dec10504922bfc3d2c27f03bd1e8e14185aa8f3f10141c8430389720c0a3cdcc81095d1e5e2f687838e52175a3bec34b00351d1605c85d68e8701e4198473f8bde308a39ccb590a191cbe15182a500351ca615482ab00351c961fd84128e3f0a040ef46f182d605b40a246e18546006a36ec4b910211b6e60887d08d9f25ac00d80d108951b2603083da8d73041416e40d781ae0b0a35ac5d505bd1a2619b8339123919d617787828bc31cbc2f046718ce20cdc19f89248ce324fc19c891e853f00c41ba80ed053e1c1a337c5e905560b7a335c4ed046215e4335815106220a0c543466b8cd608c462c466b89da08c42bc857d080630c41db45e395da300c21883b88b0b0c8463e44f78bd61522278c1090901139e0e98b92899305442574445888a1ce225ac079066512861a58392893f10743cd449d8bee214a127c6cf049d122e03d84d2879b0d8440943bb877621121d3c4f509ed0b960a8830e85430d94227424d81820d7c22842498bde26ea119c25d168d06de24b85f48257123c57d405d846620bc119812b0b1a01745ab899b091606dc2ec858d16ae09243db87c90f460e6c18d82e506be0d8461687ba849320d425985d916ae163418e86ef0d96179c12481bd165e0d7c40b8b53185a0e9c249824c849317645ab87d907360b941e6835f185a1f720dbc5d904921edc3e487bd036e1e8a124c4b30bb20a2418e86050de219bc35a849d05421f9c42e81bd093e09241738147043e2a0c3fd42a1851212cc2ec831d0de21ad41cd896305ca0f343ef835f108e1a2c173873f03320a8224ec7d9107a06f424f86dd05ce051c10f8a830fe1122e02e882c836f1084262831b093904ae0db82330f8204ac02e8b571336122c4d987cb0926179c43387c30fc61774250859510ca0bb42fa855b0f3d128618e86db0dca0a2464285b88917266c0db823307af1d1417787e2836f08cc3e0812b00ba06dc3d889b3092626dc2ec85e70f822d5c18e8289105a12cc30286f10dde19bc33a86b50d96)))) (q (q (ReplayFast.packedGroup 6 0x1bc03983e507c60f9c1f488d311aa236c46f8ac1087a197446642d185a2223c037807507c2041408882c505a6235c1f283e307d2234c46a88df14162b0446885150a862194464861503ee27540e742d385a2223c037807507c2041408882d3175a234a169c2c514160e541c788d10a2a17b4553802305a623240fb8bee946f097c13288cd146e232a5d6c3f109a2236a168c10502622eb446b8ba5119e0b4416c8bc111a60fcc3bc828311bd2f0655384b6975b04141f283e311a6264c46a4ba586722312566c895118d04ee09d8acc973705f40bd88c1118604d42338ace8b2f165c4d8469f91b204d434f45979736165c0be88c1026a264626d88d88b2f136446d8ab3078a02341a483e313220e0434b89f70d4627e41cf825b0ac2165c46f8b478812169a4c8c40d07322acc1ec83c50136085428a80470f0e231c00881eb178223220f4c25b04ba097c13188cb1192237c0d78213168d023e0f481a904be023c204840311b623544c887a09733230409a88d893230f944c8869d13ee271c4fc81c90316061c16288c1157a230a4c8c34913222e561c0851f11b92cf6466808f03fe008401d86150d2a27545ca88c904be06a462e81c911be0b14204840311b6235459e89790316061c22988c113ca230a5cac8cd011e07fc010803b0c2a1a541f08b950a2a2bfc46f84090806236c46a897908a6117422a88c111b204cc5ec8acf05aa230c467818518452e5650e88d508062bd62d888de951f008447f4a01821e2302100c8cb118e2334128824304011dee0088019036606c45008099013a2a3a100c2010ef52a3e46c88d709b62312500c45f071e01ec02349c98132026c3d1c9b111890f3e0fe83ce8ef30fc462988da879f1de4464811f13920f3c03a825d04c2098c46588cf11be25e41c288d50a2a15cc20187a293931a6c31285350c3e306c07e80ff118a00040358189031600dc46788db111e09fc04c81e30c6e29b446e8c7f11ad0f3e3bc88c9023e0f3c4478087112a185431980fd01fe0024039837e879f047c4e483e5011e0f3c46281e3004a23724e4c8d713920fcc1f888df11b60a0462949c9890e2e3c468802b12f20dfc46a834317591de608f825f059606a45f38bdd0cb6197c29a862501fa00241bf447d83c6232404c8c0f121e2364468825f03e2231c165811f03522f9c5ee865f0c4a2e3a0f1c28512fa237c04c837d050214cc1098b5103be078c60788cb00220aa4463825111b2010c5008243118207f422b877908fa29b457a497d92fa27244608b95119a2a3c0888ba51192084c4be89c911822e544668a8f02222e9446483f30132243c4688b8f0d3614d45e382c50592233c13f8b98978f03fc0c4818b119e236c13f863716052e9613183f318be148c16581cf0cb6197c29a8625174a03f25cac97d07e62acc4688b8f0d361a7429a89c7172a04445e388c904da148c16581d1000e03f25e3c21515dd2e5610a8bc6951f02645de88d112fa231c54788c90426012a587c561163e232a547c1e90a5e148c34e89c71719272604c8a8e92fb114c4e4897d1181272622b845d1392236446d813b17360fec4668b038b62235a4bec0990262042c007897d0086235c2d88215119926461a483eb12f20e04229898b11be148c4648213181e236422b88c102622c3c085498b88a6262c4e4899111812726229845708ba236446d813b14ae132c581849693230264098810b159e043403f800f11860b1413b828304fa0a044be8043119a233c46588c911ae079c04781ad1391262e229840911b6115422e88d9118204ec085800f13151a4634888eb8b6a2332369c08900751a4663f802511b2295c4688345027602641f288c709fe081447588c9041e010c008871f0a2a1b4c1c04025813226442da88cd18fe231c468834507ca09dc21e88db08aa0dfc34b8691004a2354201807e93230264015899100160d2446a8c7f18de100c5ca851f11920a0403f4b9581320f941c2845308ae115446088db02622804567807f087a29b40f388c30502233446781851192023c5ca4991932231fe2d688de98f70814463499181320f94637838106fe147c22a88c911b60a044c84c6f81321a744e38c7b18fe31bc4664c7f813231f613b807e98f7102463bc4d511b531be03f825b04fa0a0446588c9035a147c0fa81ca97332e640234c6b841a00f2352c34913f61a944fb8b1c98cf045c4eb4c658c5a2844354800b0745318e0d488c698bf07a44634c5d811e09b40f987fe8cc707a4121866298b702745364c5387ca18dc46b4bab894e2682518c8d70a2a097c01a828514620f941f483e711a6237c46d865d118a029453688cf1756230423a89928cbb145420285430a62232446e825f03ea311c563807f11ae02644478c510cba2352628c3e3146119762028c4700fe026444785431192264c23a865d1181311e1418c3f866e233a512c8c1165a2892618ca73119e06145c488c2984f07fc4634aff8b6223324d8c33f119924260f588c68f430cfc46247538b5a16bc46b88cd04ea291a297c523068a0fcc1c345298a5e14a23a7c05502f111a622589b101e1117e234845f0bad1cf6236847313791c6e3ae873c8e3311e42eb470d8e522bfa1e4c3c90e1a1d4c063874e8e1b030c06287a087931c6c38680c90e310f1e1e48909078e235a1e4c3c90786) (q (ReplayFast.packedGroup 6 0x23240e6865b0a6a03fc22e8662839b06a45f381cd04b6097c28f88cd11ba085454a4011804a231408b8011041e26c2008c27f013a0094462817d12fe011c31b88d10022236c1a281df08ba14540f143cf83ce07ac0fe88c903f32bbc46641e3976603fa098c0251749047e10982731529026616488c0804b04c423e81f902621a444678025162e23041648784804b078c46e8c0f11b20264469802511ae25fc46881310d22233c16288c7023e230416d85f4823f062422b811f079e18f4466862504e626b456388da83f3078c63d88dc813307e404c447d8d22233c1078a4a8133237c0f188dd01320fe44be40998262078c46e8099144e04ee2d788cc826304ec098847d11ae0ff437682770eee233223ec13103c6237404c802511a6101c03f8131050609dc52588ce83f3101c3bb88cd03d309dc5f7413183c623740fc8a5711b211f4464813111820b2c0f4811111be079c46381a911de234c2d68a5b11ad11f6015862883f3237c0f188dd1192146c0f481e7118e13fc52e8b8c827704ec46c41e9919202640f488df0096078c46e851b04da04c446081f90596073c32f868708fa25fc4bec5ad11ad11f628d84ff0aa907a646481e9119a11f446984070eef0264623807e88fb078c46e81f5181e236401288d712fe147c12f88c709fe06a452f41e984ee026414b41e3813207a4469897d0eee237c46781e3119a08541ecc277052d07a604c81e91192084c6118013008d07a61ec88cf14ea0f6446781c50132012c098890911820b74166878483c729d40f183f107ca236c52c88d683c7026448788d103c623244be88df03d2262c5c7847d0d3a23044e38c908eef25f446f86911192323c10a88c7119a1ddc1fe808f11ad323e4be88df05061de44c586911192026448788d1171e1a744e38c8f119a097c23e88c119232c5c1628b02991f0a0c14b46918132323c023827f0d21323e13f8c910d23083c10988cd11ba323c469869111ae1bb4649c5af11bd3246008827f03be324446e85370a66234c4be88de992309fc00881df0056231c2a884ff040a2ea43c64c8f813209fc03f83f911ae101c63f4a6b94d603fa1ecc3d90eed32361c8834b11a1047e22b811f01fd2c0e5f388c694eb0854525c33711991dde04c877711a625f446f89f3850601fa3bbc0991646232c4638777042a233413281a903ce071452581c90cae195458f89f311be159446a855b09811dde04c8b231196231c55b81eb119a0944121877687b30f6446482130a6e2c2a1ecc3ff11aa0fe446b809913e6237c58188cd1566085448483d894970b1404c88c905962304525813114e9001e0c482cd13f2276c4ef800703a12c9659288c69757096c13982751192233c0d682cd0157074431c80aa92db237c03c83e907ea235c331c98911b50476460818b11b6060c461851508a606b446c811d119e09d4466828311be17ac240896d175623542b28663118d047612d807903120b340e8865b0a6a03fc08e8111008a223a4b6c21f0b3e25b2575c51504b600ac44788c7165a02245a5861513aa32344658279119207b45754c8d918e145410f8c21119209cc0eb88cd04a2090c0ff8776990f05f40bf89e591821d1616a88ce877314cc46e807b00f20ee4447809d17de150647588d6877306ac2a188d30a66237428a808100f60084103803b11fe185430b88d50cc2150432888cd04862c7c0e1856109fe16d41a688d707a20ee22a0c0a311ae15041f283e911a6150c46f4541813e231405188d7010218cc34a80210a2a321c4698ac90dc6114c00489e500e2099c13488cf11be14ec2a087451182045407c82c50e051d1616a810f016e1d124f2c6fb0d8623040bd817f1186233c16a89e4990f028c46b80210da6145430a89d5184223242a1853711be32062d688dc984306ac13281ed03952b9605188d707c60f941f383e911aa234c46d88df06a611d457249cb939600ea4e6c09b111e008404f88c50146235c040807902fa045464088c9190e0f8c1f28c8511aa234c0ef81e51582079c1628453006e27346104c878102026c447809f118a3204464811502fa008403d8079191a234c64381df03ca079c16280370df618541338633119e03fc16782d708a61ed2646c09f118a026c447811502fa028c46b808110be11745a588db0c2a1864361839504d2233c645ca7311bd321e00c807b072132161f183e507ce235446988db0e7a2b02640c17d04ca1a024b0c111022a0424460422384ba090c4b082229403114c22e8a00957b062c0c381811182230c4628abd167a223a580c27f002a02ec58085d70e7e17ac0f24b01802e005413f853b03ca2a645398b0098df1a543198c67058a0b54460811b01fd319e4b8896511a630de28a8384970711d446d4a638ae612bc26949af8d022322239c309170610145918a6311aa264c2538c3708e6056c2ba89ae94c70c242028b23010209ec1f1862d0d52136c46c8a6308c623441e2838f068e0e7c00c87878ac208fa1ecc3d9078a1e1a5f9c45304da319c5f988c698cf196c29a82cb01fd314e00381ca984714dc585839095972b2c60dc5150b512fbe04d807e97bb0b1416a8c6711812f1e19c88ce9783136446b4bad91b62eb446284d911ae028c4d84bad965604cc553c4d511b1290626588da8bdb08341c08a41007d0e5613389f885a7) (ReplayFast.packedGroup 6 0x23541df807b07ee0a5c22b88d6866b005c007800d05b6237c13488cb17ca293413788cf06120b5405f842f0866230416288c3014e0cd426688da866b126c22e8ac50b32215216dc00d04b6029c00a83b9080e102420188d311b6235419a81e5058a0b6c460845d12ea26744bc42db802a003412d833503ca02d405c82db05aa233c4918bf2866b0ee420388d3080623541a4840911b6003403a80a7002e003c28a83810d2e190419a82f5149a2dfc32480bd11850cd61dc85150806235420488db080e234c006825b014e005411f88cb04ce233c19a8a2b058a2b1446043b9801a096c00a807f0b5608fc46585a50772231a2d5c25b001a005c0078a4d0b561694324c53b108916ae00b82f5001a096c05380b9086602f421788c1077e230c46a85ab0a2a150c4698a3d1481003612d88c904da237c00685a711920994465826b119e19241848017001e2934006826d11be00542b88b9511b6298c2178c2508ee02fa531ca630866134a5cac8c904d6233c12f88cd001a2adc4628a3717811926464826b119e099457388ca801b232413588cf04b60cc413688df0806235420388d30692102446d8a3711ae0994465825f119a09ac4678075014e0bd418488c309362dfc321864913ee1aa45e788d1118e06a40068021111e2acc5ca4a3784da237c1fe8a36967f114c26a88d908d625e4469445f880615bc59f41b3825223620d8cb990e7a236c0d881b308be2a9a5ccc019072502ae136845d0a4602aa5a9c3e907e6235c52388d280130a0401081e7011a084446e8b990076289c30a809f0d2a18cc462812517b623045e5800916a616a25edc8c517b62f1a5f9c26711952f6e16a84b4979723140be8a1501f2233c16284b494b7062430c808d072a232c30a869500121b0c13582611192233452d888f16a62d440f38211118e23745cc8a2717370ce404f88c49733101c17b88d296a714542a186e311a5296e0d7820f16a214cc28e4a3f811a00e24ffc3e904de27e24b1c1f312c5265620381e88e0323240d488d31716197c3128b430e02236c22a845d17311c0610085ad91ae2d4c2d885ad119a2acc46e411f8146264446f8ab311a2231c08f88c903521c0452d88d28e032424380499184ee27fa093c085024e00e24bbc025111e23240fb88c90a2a009444783f3025225dc5c688c692ef197c4ea86250c2a0e04002803c91fb04cc4bb47cb842a083c2a5472591ba0bdc4634665918e008417e803a8c4f2d440ef88cb034e0a4e13487ca844b023428a8627111e1c94464827304222d4403f81df0526231c46584090802069c120802111be23541348565044a199430c820300751c9629188df081231f2313c025118a165c46a8401144e2fbc46482770a46237a100c3fb013a105a0f7c1ef04022374009862708e704c4466420183de0d4c46a8013080a0094462820111ae02341f1847313522e6c28a85410136289c5f78a33008e232412d88cb03ce2e9a239c8d7004a2644462420183de0d2c1a983dd0e4907be2028025118a1e7c1c7846311b207bc464853709b6235c04e8a3f11ba02744bf8995144e2ea427f820083df1e7c01288c517e6235c5e581ef11ba14c446f826d121211ca0f7cbcb17e6235c2028025118a07bc239825b04be2fbc46644738f3e1454202838f08a611d4460817d11fa233c0468ba71126232c23988c297972fcc46b8025118a10141c78475118205f4229879f0a2a01d41f488df179623740f782cb14d523f61668bdb11f907be0f788c697e700944628405071e11d4460817d08a61e7c28a809d17e6237c62d88cf059a01fc07f827d0c76232c64dc9c716e92fce01288c5118205f45f94c979796237264ac46b11810236044808d176d32460fb8608991f04c44474c7f86762312623cb4f047d2a2e11f83bf05ea2a2a607c08b010e2ede4628025111d2ece29b81de974b046c4474b8f85fa223a58bc6bb0d3529d608d88c094bf0fcc1fa83ef11a6236c5db88d494bb11741c24917922e231252bc021118d292e20b88d694170b2446749ad8676233a4c5c73f071d245e19d88cc91df282c468413b80fe09d409d47858a32245c1c24777808e223a348c407072d18de13488df04ba23341dc89cc8b6716cc4678637119601d4036825b0aa2028c5138a4707fa0fdc46988df11aa14641a48691111e1ddc57d81e7151e231a3bbc2d51182046c2f64691835e14722d9c26104de16ca31bc25d04d216ce46688df01460ff4513451d8136083c13981df008e23740158ba9005613fc463820f040a1e3228bc8c508fb0b545e342fd8406231a17bcc7f07ca008436986150d2a100c20488d511b60d2450e897908aa117422c851d0a2e114c46c88c10a2a008436986150d1e18fc13985b305ee04cc26c88c485ef21ac436810b17b22b3c05382d511862dfc467818509360bdc17e814b14720e720f1c1e70502084c1088533111e2334463802103c6234c1f286d30c2a198434a868f08fa2cf43d0447d919a0a042d28561163e232c4b28beb11aa0d244bc83a3093211f4460862985aa30fa23ec45308ba29020f1c0210a661034203898303c623442b086d30c2a19843478b1f11962fac46a83c707c60d1c1cf44578b5a16c446e82111199078e14084070b4907361078afe826300943d04011879e04c44678025118a045c0be809d0022))) (q (ReplayFast.packedGroup 6 0xe02192c0b5118600341f08011119201dc322862d0d5206cc46f89f913ee029c00a88d5074208fc17a8b7f06490e8646a88df07c2003431686a913f227dc2b08af3062a126c192c8db080a234c2918a1a862b0f8400b800f07460e841a383c106ee23420d9c3e1014e005420384090806234c46d88d509362dfc1a481b2832b02d446180b7001a029c00a8325030a06540dd83150c8a134c1f084070812100c31688d311b62354354849b16fe0d2417f84eb0745134e18a8645032a06ec05a88c3030a0c9400888c9017202dc00680150a82145429c852911a623742b88575119614f426985610ae6236c46a83f1093631922bac185001a029c00b81ad05fe2e9c4f8814d07d6195c24c88d50caa0efc2b082268ae307d40fd88cd17de223a269c53d0ae215cc2eb84af08ee134a2a0c5a90329117e348845f0e3114ee23a8690862b06540dd80b51186061405c80b7001a005c03b831511b614ec1f283e311a6235423a8539158114ee00b80b70172065405a88c3030a00340dd807707c201fc18a88db11ae2cac5218916862b0fc44698539153106ee040808d00fe0ff446b4195816a230c0c283250022232405b800d014e005446f81bb0102023403f88d707f20fec1fb88d311b62354291849b062a115446c81950dbe1a9c53489fb09d7158429e88ca832b023446b83fb11b60fdc46a849b0c8a052c0ae81951816231218acb45162e1be20ddc8df0376004446480b5118600340c283150c56271c1638b02862b02dc05a83f507e60fbc46d88d311aa268c56041bb91be02d400b8515037617ac18a84eb07d20fcc46b84b711a513ae2b0851511be230c0c2800d0c561af42cd4315816a230c1928011119202dc00a853d11960b1c29d41bb8a2a237c05a88c3030a0c9400888c9017202dc00680150bae13cc275853d11960c540d682ff0a82281c2a28ba7118e06ec4064545816e02d400b83f507d20fcc46d88d711a6268c25b4541801a029c33386550c8a020c0a683f307de126446989a111a914f6187823e8a772dd432d8683123d0046008810305aa233c19b8339119a2a9446242db9656028c3d1426987e6079c0e6888f15fe0844306851911b9004605c80b7002a079400888d3021b14f42a285d6802302e405b801503ca192446f851503ba02d4461800d06fa0434133888f05b600440c388db08020fec46a88d704d22bfa16dc3f3014e0054046808711ae23341fb83fb0422235446d88dd0692126c1c086a50d2e232c32086a316fe06ce1d182f50f0d00463248267111e237c1f981e7002206ca133c37d004a1f2c3d1410d817202dc00a81e50c92237c0ee807f021a223c0e6809d11ad043603f8081017202dc00a81e50c92237c1f981dd03ce02d4461800d002204340d9ca570dd1043603f817b118a2cac07ccb3515fd004632488df07e61454088810d0c1a061c46d84670365003600a825b001a03e446f801103ca099c46080b701721922133c25b05b603e446f8015001a00440f2859d00fe14cc46e81dd04ce234c03880a70a761504447811b01f72ebc2ba80fa8a83083c04e85408c7b25d4080857591b6114c268453b84b60b6c07c88df002a003400881e50b3a14cc28a826711a601d400b800f0c7a18941c08a5d070a0d241a288db08a6235446884d30946129c57c8ba106ed0cce46b8b2b0146027446288cd111e0454105401181f2237c13388d305b6003403a80a7058a0aac00885150a761674324873f017210cc46084d311b625d431e862514b9004615582c501f2237c13388d305b61584006807500da096c00b800f002a077c0f38333119a097413088cb119e15c42b982d505ae175c46a88c112d602f41a488c30aea223c0128213118a231c56b8bdd0c6a1a8c0088379073e0f1446b457582360cd652b87048667083c10888c7111e237400485b311ad03e613388d305b6003403a806d04b600542c9826f04c6233c46680f911aa0d2413482d511822b0c0ef820f0422223c46e811b0a3217b2134c8d303ca077428a81e70f96231c547888e81f309bc467825b06660b6c13488cb0aea098c466826f119e0034038806d04b6029c00a82c505560b5416b85d7118202f4461833503b203e4577888e81f3046c07c85350c362d2c463433583be079c10788c7111e008408d870484cf0b6c006826711aa16ac46f826f066a233a2d5c017002a2ca42a1856f055616aa19ac25b04ce23541ff807f096a099c46a83ff05b609a44658575002e0aac4c5426785b60034038806d04b6029c00a8399066a0b141558267119e0b54460863f11be098c46688c70aee2b0c5e181df0a3a079c447811b0042273a31fc0170a861a442178b01017d099e15582db001a005c137826711be232c2a185710b571cfc34845998612230a1dcc09d14890cd61cc82db001a096c00a81e516522b0a16dc00d04b6029c00a82db11be09bc1348263119e232c4668be5134e0c2417a88c3118e0cd40ee81e704220a3c10788dd00fe223c2d9802111ae0bdc36988d30c2a10141ff863f11b62dfc46a4335801a0b6c46f826911962f9413788cf0612230c00b800f149a0bd405382c505aa230405f8433066a234c4df89a111b623545bf864313c6275c5ee811b176d0cd600b800f001a0b6c46f826911962f94526826f119e0c2416a80bf0866098c466825b066a) (q (ReplayFast.packedGroup 6 0x231208cc8cf028e00e446980110aa202dc140811907c20f9403f88d71656028c46289ad119904660088039028e154405b828103761454460818311a60034315862d0d0a189404c83810692235448f832911960bd42b98be4816f024447d85470ba202fa01cc039016e026446740b7816e0464464853711ba150c3a988de83eb01fc0f7c3f911ad064600882cb1181046600888c1059600e2086c011021a230205bc017016e0e42086ca810146233c51382cd119102e62d88c8a816f00e416280111182005403e81e50596232201cc039080a236c00888c107c2062c1fc88d7011a029c00689dd022201ec0078045174900e600888c1001a005c007838f0722114c28a803911ae02dc4478025077202744628047008a05f40f381d7022229ac46440b7816e233400b838f085e114c1c880111182029c05c846311b6062c08085350236303c28a80111182003443188c9021a150c05d88df11860fd444940b9816e23346078017072214541c7842f133e0044006847f165a064429a861b10c6232429b820b11b902de01c88d70172028c523899112d900e600b83910a2a0e3c00888c1001a02340fa88db08c6236408c888f044e064459688cd0c7614d405b89c70c36232401c800303a1046601281ef02322312113c017071e07d446d8463002200340c8863b0a6a2cb44e3861b0366065446441f5811a005c1c784530022230400680a703160f9c4ed41b3981e219410588d1136e237205bc0b904e6291c5a980b711ad06560f98963000607220c8c0111182029c2298463165a03f20c3c1fb0c2102e600888c1014e005c05c827304ea09c446488cf11960e3c1c884530a2a2dc407cc63916e902e600888c1001a029c03f8bef0102027c44788c5022a05f44ee40b787c6237c46a85430b56169204cc011013102d62d788dc8117191c334864313be06b41668a07050e0722008c00d014e005c05a80b70172230c00880f90116237c13b828304fa233446788cb181e0bfc0c8818711a614ec46d845f11aa2dfc1f689d2830f004404588df04ee233414088c903e20a0c467827d11962a34008808b11be0a0446480b511860a0c467827d11960bfc0d68277119a303c07c807d001a029c00b865713be195432089f9044e05341f58561030d0646008808b11be0a04464827d119606b413b88cd181e0a0c467807d016a230c05c80b7001a145429c852911a623740fa85750c42072a045c0110116233413a827104e6233c46588c90322195c0ca8515058e2dd20cac1910cae004404588cd04e6232413a88cf04e2232c0ca88d3058e01420cac01100fa29220c8c0b51186004404588cd04ea233c13888cb05fe09cc46481ad01f201f400680a7002e19543208227029a15842b2818789320efc46a408b8022022c464827f187d022e0088079001e022c0f381f30eed022e07c801100fa003400b808b11b60fd40c288d314f2303c5d388cb04f62f244674185981e148c592413b80463232045c01701160fa41f988d7032a234a045cc0f01f2004405c80b7001a005c31589c70116233c07c801100fa005c53388d30a462f22045c07d00f209ec46581ad1716022c46940f9802201f403c80b5118602e405b8017030e05ec0c288db118a233c5368025156e09fc46f888f119a232404588d318ba292a045c13b08ea237429583968023022c03f8011118a2cac0c880f911bd00460c888df0a8a00420cac475096d004605a88c302f60be40ca88d50322237c0d9808b00fe020400888c9001a029c00b801500ee18ac32286bd174e166c465856115150be617c88d30116005c53c42f98322237c0d9808b00fe020400888c9016a230c006852307e60be2180c5610b3506560c888df0366022c03f80810022232405a88c3001a0fbc0ca88d30a460be617c88c502f62a8217cc08105b300943ff888e832b022c00b838f0322237c1f7808b00fe020405a88c3016e003422989a311b6061c24d80770d76131a0c8c08b0b5202d405b80b9032a233c17c819111aa145429c82d911a506462b785730322175a17cc08b0b4d0b660d9808b00fe020400888c9016a230c00683eb154205ec46280250c12223a0d9c08b0022232462f88cd17de052a0c8c2d91799022e00888c91212022a0a5c1f7111d022e00888c9011606cc46581ad07c202d446180b9001a052c469840507fe101c46d84b111aa237c0c3849b0aca18b450883a10d52146c3ce83150aba23720a5c0111192022c0d988cb035a0f8405a88c3001a029c435886d0322237c204840311b623540c3849b069201dc4fc862d142219144fb86a90a4214945bf814b12f20e8c1ce82f9060211642b18a38832306b41f080b5118600345c585230cbe2e9c31281870782236c1a4840111a9022e00888c9016a230c05c808d0376235c46f83f907f60fdc46988db09622354291849b1212022c4478085118a23f446c89771055022e461808d11ae0fdc46a83fb11b6126c1fc88df004a23140b8808b119a064408f854a8323009446288c9011a235c1fc88d30a461dcc0c887410e02231a0d9c3e10022232405a88c3001a06cc0c3817b11b623142048405004a237c469888f0a4632420d9c3e100f6004446480b51186003403b862b13f218b432289c713ee1aa40d988df064a0ffc46985230782002c5c581e718be0a5c46643c187c2) (ReplayFast.packedGroup 6 0x237c03e808b11b60144461803911a60264229814d0996235424c89fa813301dc13988cd181e0044460827f119e062403c800d014e2aa44f040778116236c02888c3017a02ec00888c1001a029c00a809100ee026446f86490812079403f82c513b606244678b01030a122a04cc0770132022c46d80910072234c00888c1014e00540c8888f10be231407a8515070a1a6c31285350c3e03e40ee82c5023603f207cc0111182079c07bc11b007d03d60c8888f0072234c00a81df03ce2bfc1088725166901de04c808b11b6024402888c30072234c00888c1001a005422980f901ea01dc46f8191111e053446a86ff04d214540ef40778022230407c80f501ee022c46d80910072234c00680a7081201dc29a863c81f3026404588db0122014446180bd01760044460800d014e005407c888f004a23140be819111be19240f282c513b9064602888c3017a005c0078015039a07740ef87970a5a147457f40f98072234c00888c108a6026404588db01220144461800d014e005407c8189119e13340c2c15306610536200841481f327743168623058a189400281e50a2a1b8a04cc08b11b6024400888c1001a029c00a88d7158e0fec462807f02fa0274447811514ae188a048c081011a01fc1fd88d68117014446180bd017600e446980111182005422e808b1192026413f8091058a07940ee864903ce237c07c8c0f119a084410788c711ba223c010811b0f0903e602888c30132024416280150116232413f81e5017a02ec32488df0a2a077400888c1031600e4469845d001a029c4f0862d04d2189446b86f711aa045c4dd88c48123022c464809904fe0044460818b0072234c22e800d014e276c01c88d3002a303c0dd8091119a053446f40998116232401c88d3002a233c04c80f90102023460788d7119a264413988df0122053628c851511ba08440ef40f9919e00e446980a70022230404c818b08ba00344ed408b8322022c466803911a6053446f852301f20044460818b08ba0034053809113b503e601c88d300222304053827104ea232c46782cd01f225d20a6c08b119a0044460818b0072234c22e8051118600340538277037627844ed814d02220b1416688c5119e027c196814f0339053604588cd04ee06ec00888c1031600e4469845d001a029c0a4408b802223040c5803911a6117400680a7181e022c4478025118a052608b89e08117303c00888c1001a062c34040838c1e2a1c1c340518116014446f8083119200444608183001a09dc0dd814917de1a04447414980a2237c00888c1030600e4469800d07c2100c204862d11aa236c312834908ba0dfa045c0111182020c46482cb119a022c04188c90072234c00888c102920f841f2877900fe2cac44786eb118905264668c0f00a2237c00888c1030600e4469800d014e276c07dc45308ba236c055c40909a1022e607805111be020c46480111182060c01c88d3001a029c141827d119e232c16682ff0116082c0a683f1093227f446d40518106232400888c1030600e446983f300a20614466405181f601f401c88d30106232429180111182060c053827104ea232c46781ad17560bfc16680ab08a6014446d86570c822ee40a640fb8072234c04188c90a46004446080fb0596024207dc0111182020c46482cb0072234c1f980111182060c006862b138e020c4648523016f318c0e840918072234c00888c1014e0204046807f11ae0fec1fb88db158a2352041c03911a6004446080a7002a020c0488081011a303c46b88cd04e6289c4c88a4303ca077c1fb88df11b60b1410888d511ba146456240918122004446080b704f209fc13988cb119e2334164820a816f02dc46f80111182060c00681470106024403b85350072234c053801503ca077c16282ab04d2276c4ba80bf11ae114c46d843307f6132a05bc0111182060c0068083012201dc29a803911a6029c00a828103ca0b144ba88db081218f2048c03911a60fcc1f883e511be236c46b82810dda290c3d14083828e00e44698011002a020c13f8091016e233407d81dd058a0aac05f8433085e05241f083f100fe122c46d4149802223040c1800d014e27744f58117176d03ee05b88cd028e020c13f8091002223040c1803911a6003407d88df04ce0fcc44786c3118e185408d889481f7052446b8147010609fc04880111182060c01c88d3014e14cc1fe86ed11ba01fc4628333013a18544478633022a03ea0a4c1d9028e020c13f8091002223040c1803911a60034134870311bd02de0a3808304fe024400888c1030600e4469800d002a02dc46b8149140609a410788c711be00244474149802223040c1800d028e020c13f80910072234c05b88d707ca01dc29a80a7058a2f744ee81199556231205bc147010609fc01c80110146264405b82111529024628a803911a6004446080a7002a02040468c0f037601fc46b88cd016e0fec1fb82111406236c46a82c51589020e00881470122005408c88dd0106303c0a44083823223740088147012200540418149919a084450182ab05c1020e00888c10a2a233c08c88dd0a66237c04c803911a60fcc0c1800d0c561af410588cb01060bd41808be4810700444608183014e00344ee81110106190419d8149118a05740d0420b802223040c180a7001a277408880830c822a240ae833b0342))))) (q (q (q (ReplayFast.packedGroup 6 0x234c2cb88d4821b043446b811f804a047c4624127880607a208fc33f023e2332086c025118a001c26c84db0d3e236a080c1cd026207e2047c8d31192231c04788df18ba323a047c25f050a102446d808d07c201f4047888f00422cf450c8181118903fe14288df0806235420488db0692069c04683e1000e21ac43681c5035e231c465825d048603fc31589f9046616d433489f7163e0dfc1c085671402116c22c845d0a4e230417d874481ff01f455e80fd831606344f240f981e6101c46f8c81042206c45d9409d880a03cc4d48405119a02741cb845308ea1cf44608b2d0366185430c863301f2079416280ff031202e446740f9811a09fc14088cf11be06244ff409d803202740f3871f15e902761a588d100460d4c46a8405011a00ec2d888df05020272079ca270013027c4628125118e028c46b80f317ea002422b88de81eb2ac446d40f3918e008404f88c50146235c0408079190e03cc10188dd006e084430c81df16a232144658395139a2792079c09f118a03cc23e88c081e702044638207007e1854319809f118a0b144e689d71196230c19c8b51035e233c1478322817b069c11188ca8177231c03d8079119a16945f58b0e816f00840408127007623140ff809f119902ae20681f304be303c28a8c5114622352053c8c10312289204ec6150d1e0f8c4c188d1078a0d1c2d8839f127a237a04cc3570aed0246008840d18722cac3d1406f8146105a01ac085118a00d460788cd011a235c037808100ee26445238a4311be234c46d808b041a295c3c2408b800e114c22a810b02662362041cc0f119a023446b803500ee020c52188da810729d44608c0f119a023446b803500ee291c469806b0d36189429a861f175e00046354077911e303c466808d11ae020403e827704e609c446f88c91196146c0fd89f10cbe189403b88d3163a0d241a288d511a20f442094077911e303c4668273119207ec13b88df0a3609c446589f113aa185432f86870cb61aec341867904ea233c03b803902220b1c1798555007a06fc4634039800e042c084845308ea0b1446d8b7d0df2196417a8499007101de4608c0f119a09cc46481fb04ee237c28d8271119627c44ea86150cb614d413a88cf02362854000803c80931544024821a80d7020404688d7181e23344c888df148e01fc46983f7163a0d2446a4049981e233404688d70102079c139820f144e264452388c7111e0fdc46f88d30042021446a88c506922c74312861f007a2fa409488c111fa2362021c0490086232a024c3ef00d62334108804916a101ae0d78285181e01244b282d511821b0c0c188c300a3096419140498d2a145429b8a1b11a5010e330856500862c7c463404387de159435088cd008614542cd4043842209fc3308bf50c4e231c16a824111822734148403982b6230a008c0a31321003600682771485003646288cd135a2314447800d11920f840088b8911aa0fac4698543142d00461f084d108a6045403780a90de614d430d8acc801b01bc03980750d01001e01c88d300a2230c00383f107d6236c5c488d4800f0044460800d014e022c46d8099000e010c46f840900fe012446b8b2b1486027446288cd111e04545da4049800e022c46d809101320044460800d014e0124462817d0291012602480070086237c04588db0122026403b88c90072234c00888c1001a009421e888f119a28b4035869d0c4a271c30f819501e600fa035c03911a601dc464804311be022c46d843d119a0124012888f138214540068099000e0244516897918622352024c04311be01dc464808b11b6079c02488c5004a10f444781f311990126003808b11b6024404c803911a60044460800d014e003c0be885f00922782021c08b11b6001c04880990072234c00888c1001a029c007806b119a290c46b808303ce02ac462817d10be223c04d804302222782055c08300ee2324012814a8107001c04588db0072234c03b88c90a46024404c801111820034041817d05b22312035c03911a601dc46485230116236c003809101320044460800d18be020c0be88c5004a2b1c4478c5d11ad001e04c8077119200e4469801111820034055806b016e237c2918007119e09d413d88cd1196317c2d889f111ae197c3128b450a5e23544bd88d080d701f404c80771192022c46d803911a6004446080a700d6023460788d7119a043413b82710202237c465863b0a46326a05bc09900ee232400888c1001a029c05d40ab813201dc46480111182003405380ab016e237c05dc283119e062451140b781560144461808b11b6129c46a8499013201dc464803911a60044460800d0a46001c51a88cf0aca09ec46540ab80fa026404588db00222304053806b011a303c46b88cd021a09dc138810111be232c31a86a30175026603b88c90116236c01c88d308a602640468c0f0122235c466807d021a09dc13884cb11be232c2918b750a9e02ea04cc03911a60044460845300ee232404588db001a02640be88c5004a02ac44788df03ee1ffa04cc011118201dc46482cb08a6022c46d80990156237a04cc077119200e4469800d0a4627e44ef80b680930444024888e80ef01dc13988cd04fe233c04c8c7e81770144461803911a6126425389fb11a9026603b82791196003413988cd181e0044460827f119e062431686a90502) (q (ReplayFast.packedGroup 6 0x303c0128463011a235c006865d16650236012888f00e600ec4698035007223241f188d501562b02045c03b11a6001c046808b0215023601d88d3000e0b44087808b88ea236c1f383f50086235a041ca0d118d01de099810a8093148c021403b8076235c01a80391192097c012888f03e6303c3ff80438122237a01dc37d006a00e44648025111e07cc62e808f11be00ec5fe88ca807700e44648025111e00d40f98c5d11be0df4047803b13e6233a01dc039119206b41f28025111e00d412f81f3181e001c01d86c313f228b430a89df08a600fc0e48111059a042c460403b87ca009444780350072232412f81f3181e001c0c488c10076072432f89d50c2a258c01f80050222042c2298aa2807700e416388c8807300e413f88cf066e00d201cc035004a223c01c88d713ce235402188d3041200ea021c03903e900ee01c88d70cc60fac01c88d7006a303c012888f0076237404888df04c6010c52b8a1880870094447800701fa06340c588cf1182010c0848615008f044401f403b806a01fc1fe8c92807300d4142803911d6237201cc035007214cc57a40398072234c01a828515fe00ec0ef80ff00fd00ee01a828515fe078c46f4039806a27bc57a4035804a223c466803511ba00e402388d700762324139853701f100ee012888f03ee231c02388d7119a00e401d8025111e012430a89d518422e3446588df080e28ca024c025111e00843694047919a260401cc0470072105a023c8d311ae0f94012888f011a00e401d8a27119228cc4658265192100e6469803b006a00e403e8296807301f446e8025111e079c10888c71192008401c88df171a197c4ea86250c2a2f1446286d311ae290c1fb88db11aa1bdc5a2808b118100e6012888f0042001c048840911ae236c0468ac914020b1401c403b806a2374012888f000e21ac436803b119201240f388c70042020c46985230a4a148446f80911526235c120808d07ca089402386d311b6185430b869513aa1a3c3288b3b056603cc20188d5069225e4303845908ba280430585c9058a1b5c0568a3b00ed03ce29188df04ee306a041c5150106235c532898509820f72041c025111e0124463802103ce00ec464851501060f8420283ff080e236c46a88df04da0214468834b07260234012888f0da6286430a818b0d2a2cfc4604085881a0f1c1a386d30b2a1854347839e810700944478049118e008401d88c903ce1b4c30a89d510ce2fec4674077855e126c1d140498076232428a83d911be148c46984c10092235c532898507b90126024806b84e20a5a033c96111890126046803511ba0f6446f803b1192148c4698515098223541f7826d004a223c46581ad009223441a5898307261e7c3f088db04820a4c26a866911b22dec64a40498aca10341f78023078e019c27e855e808f07b40d480210da6070c329861c8077145401a88dd042209cc5a88a9a806b009444780350a2a31ec01d88c901e6231c02388d30a32237c008811e808f09cc012888f01f207ba01dc0350a36147c46f88d304ee27ba01cc3d30042272a01ac025111e083408088df0aa200944478035007623242a5826d00d628cc03f88cb00ee09d44f888cf0cb6275434186bb0c2a00fc088803911822cb40c482cd14be061a01dc10111be00944478007144e0f8401d88d30092235c1fb83fb0b66235446d8349163a189430f8047118e0084093803d010604440844047804a223c1a48b1d0c4a187c07e80470c1a00f404281188093023409388c6807709cc0864035804a223c01d88c901e609cc4638035024e234c52380f911ad00d6012888f000e020c01a811117b2042c09485ef11b211840248131937a077a093c025111e008447f88d507ee047e17b88d68077040446f8025111e09b40358a3300fe232c03b89f113aa185401d88d307e6182201dc025111e04ec01d406b84da0094447807d07c201ac30488d3021b291c4be406b804a223c003808300d600d434e8111138e29c40844101804a223c008827711ae01fc20188d5080e234c50e86250c3e02343324047804a295c4474025939204c4466804711be00941ec404b97062302023c04b11ba040428c88d30a36232428a8025008e01e43bd81de808f012c46e80250202145428c88d30a3623240238b0b1831040608088d7004a25fc02588dd118e13fc102878d17521e3a080c04b1901009601288c502622334080808d11ae043408f8a46821b04c44668025118a04345f7811f84ea2f1a086c8d303ce04c446688c7041e232402588dd0202023446b801111be146c5c6865f0c4a001c1fb83fb11aa236c5a286f708a62304380810a820304c4466820f11920094462810117de043451b826d11ae237c20484d911b5043602588dd026223340808bef07c2083c46481e7004a231408688df132a102446988db0a3e0604550410d8096237409888cd02022fbc1f0820f1192231c0f38025118a146c5c689df13f2060446d83fb080a16b2080c131119a083c46481e70096237401288c504b609dc13a827111be233c465851b02fe2e9c1f483f511ae080446d404b804a231402582151361012e2398025118a047c46b808d021a23040be809b024e237c1f480470096231c009810111a6308c46482cb04da270c5f34101823e235c1be8101079e1c02093c11f11ae00944628995024e) (ReplayFast.packedGroup 6 0x27a42b88c9680930024162803b119200fc1f388db081a00d44698073000a23040018081004a223c46680a503e60b4c4f48463165900fe00288c10006009444788d71656028c46286eb119900ee001803905b6235a01cc03511a6009444783e707d2236c46f8543013900d600288c1000600941f283f307e2235c595800d91be003446d4009804a223c17e800511820094447811b000a230401a808f006a00ec30a8661000a23040c188c3001200fc4648039119a000c59588c70092232c0d780508093000c58f85610b622c8446f40478356088a01ac035000500fe00288c11212231c0d4803f0c2a275416581c8807f231c012888f0042242400288c10006020408d80368077000c0408025007e223a01cc0051182000c04f88c502fa00d6040802514fa223a004c0051182000c0408025111e233c01a88cd013e231408a800911920b340414009800a2304012888f000600d4466809f118a002446788c70df6009444788c70042000c00288c1013e231408a80a311ae062404081e715f6232c1ca8619147d00d6012888f184e00944478a57000a23044678189004a223c001808113d9002e012888f0046000c0408025111e001c04880371656019a004c8cf000a23040c48025111e0b1401a89eb119900160018025111e001404f88c5024a01dc00589d50006001401c808100f601e4012888f00120b142f7803b119201240f3828f1476011c46582a7010a09b446f89ab0bae2b2c23888d2810b00ec464800b13aa0024162804903ce28ec4658003000a011c01c85ef00ee027c46280810d862fdc0bd8598809300ec4648025111e07dc024407780062b9400240498076232400482c50016275433f8003000a027c4628a3b1196011c17a8049119e05fc1358328809300e40828003000a027c462830902e21c2a023c03b1192002c4ea8009058a000c4638bd70e86233a01dc0090006001404f85168013001401c8003004a223c01d88c9001217ac023403b800e04240018005013e00e4012803b00161a540018005013e231405188d70072114c0408025111e001c1f28b4312f20e1446f88d50a2a2fac46582650d32060407a4047800e042400586950006001401c845300f2009444780090a2a231c0108047170211c44698ae50709011e0018025111e001400485150146235c04f803908a6079c564803b828a11ac469400b8006001404f88c500720204012888f000e185400588c9001217ac01d88d908c226f40238a0312c2079c01f40478006001404f88c5001611f4464403b800600944478615016e231a005c615004a223c0fb8003000a027c4628081004a223c092803e800b00e400288d308ea236c23588d90016135446b400b919a000c05087a0800b233401d88c904be009444781f30072114c00286150d2a275402380490396002c1c140478072114c00286150d2a25e446a88cd0076232412f8025111e000c04081f30ffe237c33088d707ca270428a80ba800b009444788cd007623240f980030102001c002804702110016012888f119a00ec46481f30072114c0018081058a001446d846701e5001612f8025111e07cc00183f100ee06044628b2b0da606540028aa30cbd01de0018081004a28b4447403b919a00ec0038629021100ee4668039000601e4082803b11a611c423c89bd03ca2ca4025c537016a237a01dc111119a000c0408025111e00ec30a8acc80771a5401c8105119a114c01d88db07e2012c131825d11be319c465404b919a198400180790096233c03b851512ca079405e88c680ef0fc434a838480970fc40018081031a1b0a01dc03908a6000c03c8025000e11bc23b8ab1137a2cac0f283e5186d00e6003810b000601ec2688bac806b2e6c001c0070076234c04688d7014e000c20288db0302062c46288c1006a01dc5534035814e00ec4698003080a236c0c580ab1181000e012888f007223240538003118206244678b23119602b430a89d51369000e025808d11ae022c01d88d3006a00e4464825f004a223c0f98007021e0b14056861513aa28ec0e481cf1196000c28a8ac1142601fc46a88d104fa021446f40ad8096023446b803b11a600944478035007223240f9809111dd012e01d88d3004a223c01a8039119207cc607804b119e2c8c46580ad0a2a27c44ea8615017211ac079c8d9025200fa05cc025111e00d401c88c903e6023446b803b11a6012c4678b23119602b428a89f113aa185404888d1014e23040c588db08da118c03f8aeb023902b602588cf014e023446b8035015623040c580b911b502ae04688d70076234c235847518ee2362025c0a70076234c0c4818d0095029e05388cb011a235c01a80ab00fe09f457a40ab811a235c01d88d3006a101c57a40a7811a235c045803b11a600d401c88c904be009444781f3181e2e9c4fc85150c320244468834b15322bd2048c0230da5023e0be88c4811b00ec4c088d28117022c04888d68117023c46d80350072232412f8c0f004a223c0f9808b011a029c46783e914da237a048c09111be0fbc46a896d13cd024604788db006a00e4464825f181e009444781f3011602340538a6d119d023e01a80391192097c6078025111e07cc045808d014e233c1f383f507da235c46f88d50506279a046c3e1011a236c1f38a4a811b297c46f808b118201cc01d88d3006a))) (q (ReplayFast.packedGroup 6 0x48462a8af1123617443b1857d1132003411b82350f6206ec0cb8289016e028420c40b78dda02dc43b403b8baa129418740098bee20d42fc882d024206fc0e284250012205c2088169081e13b401d8b05089200c41b48a4d0bae179c2f284d114e60ecc579400980120c2457c41698bf220b40e28425037e17dc41a8121102e1044207803b16e62c1422487f9095e0304018835f0ec6051c0a98a5102d2073201dc5f7106a17e44168121091e1254268873707661fe43b1803b032621e20e2c1bf0bee20d42fc882d0242073c27681d1075a00240e2889883a317dc41a81cf09da20842fc882d0242205c208840f03a2222c24684890e6e209c21585e702c631a45c881c70ebe1c0c2ab84f683a3205c20784110bee20d40e784ed104206fc26185f9105a17fc2e08487127e1afc357843b06be2a445a0855d0be229cc0e384a30aed073e0df85f7106a17e4416812103660eb40048309095e283c3fb85cd081201da004c3ad001215ec2798a72837f17dc41a85f9105a04840df88170822103c44681cf084a2f5456e8c550612042c5b984ed12e631a4381410b891e125441389930216222422e8874839f04842fc882d0bee20d40df8411102e103c4468821036613b40e5848909ae209c43c842b166231a425a81a28397205c20781cb1115073600687b0838f1e44419812118d207843f781c71101072e2fb883509da17cc28641bf95e2246c2e881be836720bc410881708220dcc0d941c588120c2450741b3881e06ca0dfc3ad00122abc25641bb82fe282400d41b386c2221a0d8c06116c506be6008aed045a05fa0d6c3650891027e184815880d7027c03541a78dce2c620cfc41d014d067610181f7125d06560f888a8832313942a98500831b00c414d418b8bb230aa0c4c5d706162d220c3c5770afa09f45a440c784f6031a0b2c40f0ff9058e24985e71905057e473816302ca057c47041858bde12045cf85d5030713a442c41818bae05fe2198431003505f6542851082f700342018ad882e31314413414d89f213ec05e410f821e263a0a5c5cf0ba615220a4c3db177e0f5209dc22f09f6211a098c5d90a0d04a620785bc824f1ca400d84fb16d1047e2c48587108504760ef8b5104e60942061c75d0e361dbc06187dc8233174c2e88115820e02fa087c79f173d043601c827f0155040639481008213269454241018bde2714386404380861cec064872281ff12f43b740fd8bb617743c040fb8afe20e207cc0790e8620f207bc4ed0aba143207ac21117ca0942079c28d051e01fa076c46715722c4a063c5cf0baa311a062c5d30b9e17545a78be511ee152205ec0cf01ba006a05dc3a9180902e62498b58808f17ac02340b781462a4a043c0870d2502d62ae87388167269414f40af8bde168a049c09315a102b6184807902b6204c058874e815717345f640a9884a15aa053c5db15d102964c983d4814300bc1ed409d8bb2176c40d40918afa15dc13e85a8811f120405784f0811b08dc0dc408b8062111c4d280ec810b0b84171827f0261020e18e83170ea102062ed8b0680ef0eb444c841907b6174c0178a7680eb1b4c1f28b9c80e702cc62140718162055a033c02d00c9014600c8239047a09f45bc404b849e140a024c36d089d011e27a838d0a8d010e01f876d01861f6a01fc0c5018e1d6a01dc19f09a100e62e685d505c100d60518988804b0e6448e400d846215f2005cb6306ca006c27d823700130eb42be40078ba6172c16f4005805e1f7a001c5a10b52100c2be4001800a230401c8a0b001a23240058005118200944478009118a045400080030102001c46380210c6e00dc4658615035e18cc01a80a9179500e601280090002000c01c88cd014a098c0214039801a232400080051182000c01c88cb0c6e231a01cc039119e0034464800b000a2304012888f0012231408a80030102001c0d78035066a230a01cc0030146235c0058005118200944478009118a0454000807500e202041378a5711be00dc30a8a5b113d00d659b874f064500360048001000e09ac13288cf119600344618179166d003600288c10596000c0058025111e0024462811501020cd2005c025171d00260018025111e027c4668c270002000c04f88cd04c2233c12e88cb04c6237c12f88c900ea01c400288c1004a223c00488d30016185407d8c6e8017000c012888f000a230404080f68013000413088cf04ba232c13188df04be232403a8071000a2304001808100f60094447854312e20b3c16b87b50236114c5668c6f0c29000600288c100060204012888f001201cc024800100722caa000c009004a00fc00180a500162354462803511a60014460888f008e232400086150c6627544c984c108a6145462986f280170014460802507de0fb40064001918a011c4648005118200944478115007e000c05288cd0076002401a88d3010200dc005800111a226145e8851508a6218c29a86f2808f231c00288c1004a223c08a803f119a00ec001808100f2225430a86610096232c19d8047119d012e01f88cd0076002401a88d312ca25c40254049807e23340128c27111d00fe0048073000a23040018081004a223c05188d7007300e44d7403b801200d44698073000a2304001808100f601e4012888f058a00ec464803f07d20f8c46f88d506a6012404f88c5022a) (q (ReplayFast.packedGroup 6 0x13d44d0824280d3061c19781cb05860af406d85d50b9e01a40e280f1131a071c122c5a114421ec4498893b048a23b216dc5f303cb08740f2821a81e3072c2498487057a061c2ea80b50b1a0b6404180f1059e20bc326880f05f5061e0e5818705860af406d85d50b9e174c16d418783960be419781c7002613e400b801903960bd40c38411131a0af42ea82e5000613340df8920830f26342f382f90032005c00984f9085a000c172818700fa0d4c4fa42f583960be40e38013016a0b6400b81cb0926121c15e85d505ca20bc197801300d20bd405a82cd0c9a020c17dc5d90dfa1b040b8893f102d0be616182bd019a036c37042f7817628ba17ac5fb10de1d84402804f0f5108262be82090aed0b9660183b504610b6e14f818685b3037c0e5411b89721c4208bc411065e071c08b872b0e5a0a8439883611289045e08d8125022e227208dc90b0236229204dc02914aa026c12c408f8bce023a16bc5d918990b4e03c800283af005c16941cb8e6e0bac3f7414b8396156c0eb814a847302ec00d40038472000a169c3b518050b461d5857c859f218425542cd8b1616242c387b285972e5c1ae42af874a0ebc1574029808a00a416142c18582080c0fb892c8593103c3f442bf857e1212163c89103ee0582160c8ab03d622c215fc12f08f50aee0118074855f0eec00b83bc855b2e14048428782f6285a072c2870f8501260728048854b10444c983f907ba015c20b40978822005c1d48097074a056c61e42a1881e1caa14fc3ab04610a6e20b83fd16f208c20ebc1cb03ae2b0c1d8807e84fb07ac45a4003800615e2104c27d047107c610481f103ee22da104c8b3041224d2149cb6b02e22432148cb3306b90a362c5871c8517082410181f7125505c60b8882c806300c41614287888e01261b280488507174c1ae42818fda154c3f54221900e08843dc426f884a09bc1a684ae84ff0a9c05d872881e32ad4078427983361d3a049c09304b109ce4b78ab304b109c606c80bd00e30ab411680710625012602482be84df10943cd8bd484db305412b40d181c60344571426b912e1f7c36441e584e607920cbc1970e1d09a64b5822d1725099e25987668093175402441918b0e0642063c307018d099621382a084c717dc18c4167897a059a057c017015d012e2c7804a84c315fc2db425f907e11a202cc0591775096e12c825b04ad097662c837b04b70a3411f4251851a0862127c4b910a5034e259877480930a8c06980490e5d090e1d28ada846b2d1c639423390a620244b387ba84631cbc15e422f8afe1e4a0b0c16111c623a448a40f181e20afa0bbc4bb0f6d038606b817305820384039808e82e7175415284f0829f0af416180e10e5d02fe0a7882302ee0c4c0b980bf00aa2e1c591422786f6096402d884a844b075c10c4223874e1522100cb510401083e2bf87e681f7162407d420d897212f43ac40858ba602120f9c42f03e5082e2718c34840f17dc43442058aa22b5a100c1df04e6094a0ffc7650fb907ee5908c3883f3077c38f8b6083eb0cc416e41f38bde21720f7c51306ce30220f6c36b0a25068e03d81a282ff05fc25841e980f6133a0f1c02f02f1078621285d683bb04cc17140e7865601fa069c0e701a507460e8844b08920d9405e41d1884e25ac05e836d08a1028615380a1061d020e18f8082839f2d9c22540d381a6006a0e6c2ab10a106ee2c48b5481ff12e407f418d831a01840dd41cb8b3a167c03f41c790060c9c3f741c5969e08f20dfc079034506ee582844b085206ce0ad8176831b2c1422584510852109c0ad818d06ed064e3d781bd0fa906265de8216812b094c12b8095052d05a610d8219005629fa090cacf0e8d042e18b831d0f4d02de1e6882881432b3c170407794a22b6201dc2ef0fa100d63ab82ed0e91002e3098587124a16e2004c1210bf220b42fb8835001200d400584ed16de00ec03b83b5094e2bda03bc42509da2dbc03b8311149e2bcc2578237046a13742048153003616a429f836906b901de0a887f9076a2bda01dc0350bf220b400585f7106a13b45b78009024231540dd82ad046e0c32005c5f9105a00d421280090bee20d4090803b075a2bc457c87f902a60c44005816914a200b4024400b80160db45b1403b8bf220b401a85f7106a048440b8411081e00ec03b87f907662dcc24784d080ef205c2fc882d006a109400485f7106a048418887630f62013c438806916ba00b4227403b8822205c20785f9105a00d4212812118aa12a4446810b16e500d62fb88350bf220b4090803509da00ec1d6857d046e2b841b7836702fe006c0a98af8807717dc41a80350012048440b8411081e00ec03b83110ec61ec4027887116ba2b8203bc5f7106a13b42fc882d024202dc17284a30a1a173c2ae8557038d00ee2088817081e00d441085f9105a048444681cb091a122426b8737104e21e459881630dea1e441458884806b00242fc882d024206cc050803b104220bc0d980a1024217dc41a80090bf220b41d680b706221ec43b185c30bfa16fc300816909e620cc2a980350fae03240de8673057500d609085f9105a17dc41a81b3014200241d680b7062205a42e58af90f621d8c56984dd00ee065c1448a59006a21da0b4caf9075a15f444c8235031210242f285a8816f250c26440a18bee20d42fc882d075a) (ReplayFast.packedGroup 6 0x2de21280b6818b057c472889110ae0582060c21d109600ac28940bf820a05041b1802b0ef902ee5f287d905bd02de12f82ce816b2934367896b0036111c05f40a781a22c42051c57f0b121da204ec155059d026e1d68899012202ec1fe8148812b2d440ed809480cf00f40338079047d026657386b4812f15fc146408f80aa30ea044cae3030101d6248844c80af015c3b584210ed901a620f849e80af107c20e87708007000c03e82ac80432a5c01040518e0e2ec2024c1d50661011e204809080632dcc5bb402981462a7464c829480471fc414a402193360084011814e804f009c4274023803200c4010802316f200a412e805100ae1fd40238049038e2884197895d105e0cbc053882100d2154c58a883110021ebc14c830280d3154c14082eb0e65015e018802316f2008402380290092071c1978a2100ae035c24b85e112b1015e2f3834b003217cc0704047808e0d540108089006200a40118b79038e0cbc02b864b0952036a02bc1c7008e00c40118b790042006412e802900a20e241978021011200c4510825d0586091402b816f02da105c4938a0f12aa13644ad404780d20084018802900462de43e181c706860cbc0f383590752025c03a84530bce011c51088bd129e252415d895480eb00c419784cd01b5011e00b80190042037c07040298062156c0238023004213d4066808906960a941ea40238132008c1ab834b00ea143c01087c301120d5400c80310136071c0478be3101e1044197823d014e1b74510810b005218144aa84af0cfa0b240a3829d02c9026e01183570042022401885768133008c05b802080eb008401180310112156c04c807501ae0b0c0e3832f0136104400c825b02de28844aa88bd124e04941504075804200c401180890696156c04c8355003208f40108031016a071c3e182c3065e00a4122816d095d008e05a8021018a008c034c2bd0baa0a0a014c32f082228840148955129224ec410882f102a0f0c1cd87aa804700c41ad80cd016a00841a687c3004600640348075011f035c04d81e480eb0e64014406980620d6c06680b500420d343e18023065e01a415e82c301ae173c04d80750bc2125c0e38a2112b101d61ac834d055e2744079821701ea05bc08b406980620d6c06680b500420d343e18399004600a60e3832f0dba042c5108821105e244c40a8948804700c427c8577004600841a687c30052121c2fa85cf0bce2c542f04029804600c427c80cd00420d343e183b5005201a406b809a80d32b8441b880b002e009c0858069018206ca014c01903c9008e01884f9019a0d341da83590686006401085f30046035c014809b05a5008e20880210f860cbc0f381c700460b0c06b808f0bc1008e4a888b91296251c011807508a613340b8895680d3047c04e88210dfa1acc03440df8042035c014849703d231ca066c55b185100c6010814f0062008420380cd0b42169c2988277044903361ab8089080e024405bc34b0f860e344c680d7092d02261a9814e81031bbc04087650d9610e2018c0b70112008405a80cd0b42156c2f2898d01ca037c01883790042022405b80cd0b42156c2f280df131a039400b834f06a22b6c03e80d7046a125a06fc5a107aa053c1fe84f515b5033605a80cd006201241bc8019002e0d44104826b00220dea066c91d029e13e402882d0816f0224010814f07560ea42d0855b0bca03c2044c0b50112008415e80b7018b1aac1b940bb80f201ec2d440b78baa174c1ae814e8113008406b80890579029e2ec8220811300840a785cf011205cc1a687c308060cbc2f0898d0b52120c593868881132db40448021029e02dc05385a0816f173c0a784030ab62b6c053c3b513f90226010814f069a1f0c24b85cf0042053c1ac801718e5020e60f885280d3002427c80a701022b7c20d835d076a02da010c99b016a072c03482bd0b9e0b0c120832f02220ac40f3814b0112168405d85f5038e28844988021117a04dc10a808281770af40448187039502260a581cb167201a4066823106860b0c15e82a305ee037c05d85cf0ba6175419781110a2a156c4c68c8901e2031409c8b6b04a6095c10d8a2907c20e2c47d835d03f60d7c0e38835024620bc0b88131117625344a980890bd9052e0e58b3900d2033411882c3057a0a8c17b80df017601642e785d30baa0cbc14f82d105362de4115814b038202444b2835f0e12068c20482bf14f606ac0e389208357202c1978123052620bc0c587ec819b072c03482bd05460b0c59c80cd007a08fc03c807d00ce301a066c1cb167201a401e82c3057a17542e785d301be08c4066896504560dcc0d585f5038215dc1d881c5157e085412c41c5842e0a3c51941c18ba617542b98aad0b5106ae15e818785460b0c09c82da819b156c4c68c8902720dcc10d82cb132625c42bb4083924e0cfc4a0403d97e2094a010c021007a185c32881c1167606ac49c8965127501a605a882f030e072c59c82d900d202ec066898d0b4202d43e0880f01060cbc2ec86ef0c26071c51082bd0f6224c42ea85cf038a17d449d8551122102ee47c80bb0461033605a80cd105d08862ed88830442213206dc1711442256a066c0b5030e1f04041880f0bb2181433e862f0d62072c16c80690926121c16182bd0182033406d82a3047208cc0538adf102108ce11987f281e3)))) (q (q (ReplayFast.packedGroup 6 0x96249802906be008401e802d010612742c385d9103a0094377800b103d0096012840d112e03fa012c4e500ea03fc0128260807b0d7c40e84e500961eec01e87dc809710341ef87d10f5a01340de8289009501c60088001004220844198071104d01d625e876f18e206c412740718aa612e40048587083a177c3eb84e50249013e20e8c4f033d00f60de81a712d1004603880188007008400180110047164460b80310f990046001800100320084008803d0046064436686b30042013c18d86da809f180c44d8441056e1f4a011c021009d00462f481d90021000e0008019004601c40018075092600a401684b9026220c4004818a805b124c47a8137020a00b203ac019004601c42c385d9097200240c586fd0d6601d420e882480eb12e421d84891049000e25c8587004200240c580750052121c0c9800280eb161c004818b0326265a038c5e903b23224008c55b039a086410d8041074e088c60e854d00220d2c052402d805a018c2ea80ab0306084409c4063820a00b42c183630982011a016c4f9021d008e00088208033000400c882106c2205a00cc0210b0e008c016804f0aa6064436386e5067a0062027c31b0fa900f618d87dc8063124c40c88f50422084c12c8b5902de050a016c02103b226342ad87cd108204d410d4023800200842ec80230dba00b4249802900122664377862f03161b2c35885010b8a207421f82b90fa900b6004802d132e00a42438002805b00842ec86ef0c5e062c36586b1005a00a4243881d18821f52016c5d90c5e1ac437786cb031614042e2802d103a10fc15c86da805b14042e2843b1039008e2f4898d0ab607640e680230436010409a822310822762014c55111e9006609488168007176400486ef0d96020428284e5103900060018029009e006401680dd000212542f48c4b021607442a8872903a60b8c16f812d042e0a145028071161a07841af84e30b0e140436386e5193900b633d814d00c6109c05840198002000c01480dd09fa006415384950bd200c4038827112d61c1c22440198002000c014804f00ea17a401e8019005900f606e80bd01322d3c01e4075819e03740a6806300ea0a9c56a828700ed01d6213801900421d54091811f092a312c2a88449055a1f7c03d857700ca164c2c3880b0bb21bbc3098259050a16e2031c0dd017a1ca409d4029800600a424a8451089607441b681d304d20262014c003000213f4208804f00ea00a42d08495160a0d04266842708a20ddc0668041005e051412c81bf166900a627e8495160a0d042e8842708a20ab41bb81a300820512001c003000200a404880dd092a17a408581d10e52074c16f82e3186604b410b8063140a2d340468444812300040018029004223cc13280d3092a312c228844b03a215441af836d0ba210a404d8587026202444cb409b9016035c5ab409183a617540108099011a026a014c04f0cf613f4212816d01ba09fc04887c1092a17a462581d1089207842a881d306be138c4998501025a1b1405b82170daa018c01483db073213f43e08835144215a204dc7e7037a1f22048c14d0135013e24a898c800713f41668001004223cc24a85e9189626342a8809101ba00c408f8003089217442ea896b03a602ac09685d900121bbc33680210372085c3d8821f050a051c12587cf009e1d5a001c5d909fa0d7c530837702621c1c1a882a70006202c3f38581028e1f12018c42500622c345978c68812312544c68c4b0aa213f4166802111e61764582834108a217442ea842706be29841bb8041028a05040d18c33076e024411d880f18da04c44cb85810fce06f43e24075826e108c2488075022e02fa006c425059d0006000800d09fa036424a856b03a2063411684e6801b00040a780d9136613f424a868b0ad62634582818d14c212842e8842712d61044266800d077a016c2d0825904ae102c519400189fa000405482cc800300042a88c4a8047008c10d40018152000204cc1d301322e4a054c4950ad607442e885d503a62e4c35a8ae701be0172011c13505b90006010800101521254345898d06be05dc2c880db0bb216043e3400182e6121c4d980d9160a1334228844b084e10a42e8815d086e044401081e709fa0b141bb846501e20074017819b02b601740118c6d02ea0bcc5fc86770c62032c0008905048e241a0bac3210012051a0b9c0d9136613f405484cd092a1a2c2b58a61060a17444b5846501e200bc0cd815b00ba008c0b887fa82db12545824147837a05b41268146823f12f408f41478bb2051a0b6c58f0b0904de154813682cb086c10e81d5052a261c5e94115885e0452080c101066105560ea8250829f036413c414b8da20962058c36516f20eac1484039866200e200ac0150552074c0da406180c22c6c0588174808f011c2bb41478c5e171c16b40b1816220ea092c125126d04e602f8258826f074c124402d805a09b2092c2b305ad03be02080ee811b13ec0464123884a075a08fc4bb04cd045e00b81f28217109c0d640ad815a027a006c00d02f60eda07ac5cb039a2b8a04ac095040103c606a81e281cb016c571406786e2144a016c02d00cd03860a9826e81bf074c04640db8bf21efa06bc7290036023411b81db097d010e5028252807f11045d1803f00861c4a042c5d1010903462888201000d03362508c790815) (q (ReplayFast.packedGroup 6 0x2c00d800f004626942f48005054e2a7c04a802f00562fdc0ee8257166e0002002c0030016006c0078023021200e4002813d01f2243a002c003003600e4005800f0046269409a8ab900260054568802f000a16ec0bf4015957226942f4800d0016000c08e800101020222000c1090222090400082c5003a00d4163889102c2057c0d481c30c9e19444ea8617039201b401b40139572006c09a800300721d54243800d0016003c011810906be19342088b6b1016004c00a803100762b4403c81df011d00ee08e82c68063193402b80a305da07fa00ac80b06be00ea009c015069e002c277801315720034001801b001e008c08481f9055a01ec0328411011e00c200ac80b15721d5400680030016006c0078023134a04241af864d082217a400a8435005e04740478031007708bc3cc80690ec900c608882c509da0ab4537807d00f60a5c01d80310ce100ee4488087018900e60df813303be07d2011c00d0006002c011801a80631d2c262874c804717a4011803118920042018c05f003209641ef827515290046394801080470d9c03b836f0021003e0078495068211241b480bc8037000c01e401998c2034200ac72906ea3184008c01b020607343d282e0801f17445b7896a8017000c00080108007005400c8163001a005400c80030ab217bc2ae86d901ee14342fa84ef090e123c0458375018200bc147800b034a05e2005c1a10822305c00780fb041e028c064800b0e2a2402007c00f03421934208800b00461c5443c40238e2a1382007c1a10092020a005cbff081e002a001c00d002a006402c85ef0aba1b6407b800314a617d40f787f506be0dbc2438107001e1c3402280e7034a2aec03080eb0046044c04f88f916ae305c018857f0e6900c6390862f0c0a1ac401f81670e2100660068015013204142498c8911ea0064018803b033600e403183630b061304202807f01e62f7c50781d502d61ae406382548073043401c403b826e04140a1813f00820854109807304a6092435c8063018d0066644867b0926045c00c81bf004f068c59a814a803304140a180ef027d000e2f78423091e30b4095898d022e073c33d8019000603a200ac0910ab200542f4855d0db203dc62585f5090e0d7c4138821083a009c3f2820710d212e418d857f0ec9009e41085db0bbe002441a87d7063612e42bf82b4802b003404c803b0bd2157436c8027002a14342fa815509de022c24b812106e2212405a8330807700ec04c800d082215642f4855d0db203dc00a850d0bea168462b84ef092e0a3c1b88ad10036096c05080e101ce1334066403b8132009e2f4855d0db217d41b5849680470aac08a4017830a0d2c288400d801a0132008cc450fc5003600680910aba312c00884b91041004600680910aba312c04680090b2217a42fa84871612058c41988210f621f5c413841d0b16177c3b2820b009d003601e800d0bd202642ae8011004603dc02e800f0a1a2b8c28981ef016600ac0b2400f801e005c08381010e19008e0068099002217a42ae81b6802317a42ae85f500ea029c1b8836b0116009c0b2400d81222c2401e80910342157447a8011091e143407584ed001a012c04b809c801b024400685e9054e1574008850d09da1744346856d11ea123c01180eb090e23cc0d0871509da13bc2e8809b0076054c571851303de05a4015841105aa044c1508c128077055c5ab8c33001e13845ad840d098612141c889a100f601140a48070802302442ae88f5092e003415380910aba23d424388f30bd201d42e884ed0d1a00440a9806715c500465ab8010801b02442ae88f50342003424780eb0076012c04e80f7012f066404b409d9206081435b403b8e2a02442ae88f5001a123c01180eb090e23cc0d085e9007603b45b284c309be1b0404d86fd018621ca04dc87d040a020a01dc0910aba23d4006848f090e23cc0d080f7010600ec28640838b42176c041887e8077202c01186fd09c21acc0ac802301d6046428981ef06be0a8401f803a801b0244479800c8097162c1e4400d8aba23d400684968047008c02540498bba065a006c55d11ea121c03a84ed101e0034008c715099a068400885dd17f221ea006c00d1092012449940758aba23d403a850a802306ec0f68010813300041eb4091800220ba047c02d05821364014402d805a07ac10188a2805300a40ce827c811b176c2ee87d08103175404e407786ce0dbc39440758bd20dc422183690f0501c608982a0808f12243c5403d808e00f2037c31706361dfa000ca97000201363c882ed0fad012e25e811a808f0bc41768726807b19d438b4029833a22b2012c025005100b648c81f7114100a61458195114d00960fe81eb040622ba001c1cf0216000c39481d3169e0b7c62c805d0e8628140c4402385de0832006cacf001900662478423022e112409581cf024e2944057834b008e0f2a000c00100421cdc17787d680231f3c005c2ef0e55000e08586cf06da038c22840018002000c01080228007000c000835f003200842c887cd182e247444b83f7082e01bc61784d1011e2d7c0a880ad02e219c2000c00300320004010801100e2124c0148025007a00b451084b90012161c2ec86ef001620d201ec35f097200242c385d90dde1b2c01e8b190f6206f43eb403d8c2619b42c387af032625a4144840d0d59) (ReplayFast.packedGroup 4 0x17a400d800d0002000c04a82730cde1ad416e82df17ee15ac1548077082200242f9814501aa1f7c0098011005a136c16040138bd2104404a82df05521ad45fb8689143e2bcc13686f1059e13340478790801315ac04a819b026600240088025052e01ac03e825709a205ac25581710051004602387888013066c0c7856b012a002400881f1052e01ac03e825709a205ac255802905da2fe2008c06f01fa06ec3ca400f86d20dc400840078bde0aa46068557000d00060058b0900020aa4006800b000617a4003c09510b60b7c1168229066100060058b09003600340058003001e00042f781050f7a0214155817d000b1ef415382ab0baa02e4249896f017e0052000c5e9001a000c0058001000a17d4009800717ee0cac00e896f17c2096200ec00d0006002c01180010bd200142fa8013000e2fdc195801b039a003c60b808d0c9a144457084e31442009c0a28c11106a095c10f857f04c50056570826c80272d445418252800b17a40018007054e004c17180070bd2000c153800d00262fdc195800b003600040818135025e00140198053052e00943c8401396a21e941864007801a000c0058001040217a42888ae10ba6001c05d8042800b2b8c63a4001804617a400680030016006c0078109000217d413981450dea024a000c00d0006))) (q (ReplayFast.packedGroup 3 0x2c584800b0012144c004801b0016000c57e8001001e00440098275052e066c3a180f101ea31a2009c00d0016002400d85e90bea125411380008023003c00580090bd2294c16f400f801a000c04a40098012006c088800d001600040ae8003048217a42f9800f002609d450f8297152a2f8403d819b00aa26e43a185bb0cd6178c51081710022257c26d89288027006c2f48003001200340058001001e31843d281cd0a22039412c400f8a1202540e6800f04ea0a5c198814f033616ec153805101e206ba007c37b04b2094c02d827b06620a9c116800f153d0026006800b0006002400c4011917e007c47840098016) (q (ReplayFast.packedGroup 1 0x1fbc01082e90f21000654b80090bde000c00085f5092600f2000c009001617bc00680010006155c00d8493020a021400380050f7a035400b87288013) (ReplayFast.packedGroup 0 0x187d700020b9c3f740038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22253 : (runProg 6 (evenMask 217) (s22253,get4 s22253 0) p22253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h79 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u48 := (R (R (R (R (R Z5692 u36 36) u63 63) u100 100) u112 112) u127 127)
  have u56 := (R (R (R (R (R Z5706 u36 36) u63 63) u100 100) u120 120) u127 127)
  have good : Claims4 f s22253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5527 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,Z983,(R u71 Z2018 71),(R u62 Z3183 62)⟩,⟨⟨Z334,Z6431,Z334,Z334⟩,(R u71 Z1174 71),Z2239,Z3609⟩,⟨⟨(R Z519 u3 3),Z7077,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1464,Z2581,Z3876⟩,⟨(R u7 Z714 7),(R (R Z1788 u3 3) u36 36),(R u62 Z2777 62),Z5078⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1032,(R u57 Z2095 57),Z3375⟩,⟨⟨(R u71 Z369 71),(R Z6779 u82 82),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1268 121),Z2320,Z3661⟩,⟨⟨(R u28 Z558 28),Z7456,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u62 Z1518 62),Z2629,Z4789⟩,⟨(R (R (R Z807 u79 79) u96 96) u112 112),(R Z1895 u5 5),(R (R Z2872 u120 120) u127 127),Z5198⟩⟩,⟨⟨⟨Z181,Z5739,Z181,Z181⟩,Z1076,Z2162,Z3443⟩,⟨⟨Z440,Z6884,Z440,Z440⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R u62 Z2368 62),Z3762⟩,⟨⟨(R Z596 u92 92),Z7704,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R u32 Z1630 32) u64 64),Z2657,Z4878⟩,⟨Z885,Z1924,(R u57 Z2943 57),Z5299⟩⟩,⟨⟨⟨Z293,(R (R Z5831 u63 63) u127 127),Z293,Z293⟩,(R u7 Z1137 7),Z2219,Z3517⟩,⟨⟨Z483,(R Z6918 u82 82),Z483,Z483⟩,(R Z1390 u92 92),(R (R u48 Z2480 48) u64 64),Z3823⟩,⟨Z654,Z1729,Z2719,(R (R Z4978 u63 63) u127 127)⟩,⟨(R Z967 u67 67),Z1977,(R u57 Z3033 57),(R (R Z5396 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5550 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u28 Z987 28),(R u71 Z2023 71),Z3318⟩,⟨⟨(R u7 Z341 7),Z6635,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 (R u32 Z1197 32) 56),(R u48 Z2243 48),Z3615⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z7158,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,Z1487,Z2589,Z3881⟩,⟨(R u7 Z722 7),Z1802,(R u62 (R u56 Z2786 56) 62),(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5681 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1050,(R u121 Z2119 121),Z3386⟩,⟨⟨(R u1 Z389 1),(R Z6795 u82 82),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1276 121),(R (R Z2342 u110 110) u125 125),Z3670⟩,⟨⟨(R u28 Z566 28),Z7487,(R u28 Z566 28),(R u28 Z566 28)⟩,(R Z1579 u63 63),Z2640,(R (R Z4812 u63 63) u127 127)⟩,⟨(R u1 Z814 1),Z1902,(R (R Z2876 u120 120) u127 127),(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z5762,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z1098,(R (R Z2183 u110 110) u122 122),Z3449⟩,⟨⟨Z459,Z6888,Z459,Z459⟩,(R u28 Z1347 28),Z2438,Z3778⟩,⟨⟨(R Z620 u5 5),Z7775,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u1 Z1672 1),Z2661,(R (R Z4909 u36 36) u100 100)⟩,⟨(R Z938 u3 3),Z1937,(R u57 Z2948 57),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5865 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1145 7),Z2223,Z3524⟩,⟨⟨Z487,Z6933,Z487,Z487⟩,(R u32 (R u28 Z1399 28) 32),(R u57 Z2518 57),Z3829⟩,⟨Z677,Z1746,Z2740,Z5008⟩,⟨Z971,(R u7 Z1987 7),(R u124 (R u121 Z3048 121) 124),(R (R Z5443 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5653 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1003,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3328⟩,⟨⟨(R u71 Z361 71),Z6715,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1229 u96 96),Z2272,Z3633⟩,⟨⟨Z546,Z7284,Z546,Z546⟩,(R (R Z1497 u94 94) u125 125),(R (R (R Z2611 u82 82) u118 118) u122 122),Z4741⟩,⟨Z769,(R (R Z1814 u67 67) u100 100),(R u62 Z2792 62),(R (R (R (R Z5137 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5698 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R u121 Z2126 121),Z3413⟩,⟨⟨(R u65 Z418 65),Z6813,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1288,(R Z2347 u125 125),Z3710⟩,⟨⟨Z577,(R Z7538 u82 82),Z577,Z577⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),Z2645,(R (R Z4843 u36 36) u100 100)⟩,⟨(R u65 Z851 65),Z1909,(R u56 Z2888 56),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5782 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1123 u82 82) u94 94),(R (R Z2188 u110 110) u122 122),Z3489⟩,⟨⟨Z473,Z6893,Z473,Z473⟩,Z1379,(R (R (R Z2452 u79 79) u112 112) u127 127),Z3789⟩,⟨⟨Z635,Z7787,Z635,Z635⟩,(R u65 Z1695 65),Z2666,Z4923⟩,⟨(R Z943 u3 3),Z1951,(R u121 Z2961 121),(R (R Z5353 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6083,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1158 71),Z2230,Z3566⟩,⟨⟨Z492,Z7033,Z492,Z492⟩,(R u32 (R u28 Z1411 28) 32),(R u121 Z2542 121),Z3841⟩,⟨(R Z699 u94 94),Z1758,Z2758,Z5021⟩,⟨(R u28 Z975 28),(R u7 Z1995 7),(R u124 Z3105 124),(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5663 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1018 u82 82) u92 92),(R (R (R Z2082 u100 100) u112 112) u120 120),Z3353⟩,⟨⟨(R u71 Z365 71),Z6733,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1235,Z2295,Z3645⟩,⟨⟨Z553,(R Z7398 u82 82),Z553,Z553⟩,(R u62 Z1509 62),Z2619,Z4768⟩,⟨(R u48 (R u32 Z777 32) 48),Z1871,Z2838,(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z5713,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R Z1070 u69 69),Z2145,Z3427⟩,⟨⟨(R u65 Z428 65),Z6852,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u28 Z1302 28),(R u62 (R u48 Z2360 48) 62),Z3739⟩,⟨⟨Z587,Z7604,Z587,Z587⟩,(R u32 (R u28 Z1612 28) 32),Z2651,(R (R Z4858 u63 63) u127 127)⟩,⟨(R Z859 u82 82),(R Z1920 u69 69),(R (R u56 Z2900 56) u64 64),Z5271⟩⟩,⟨⟨⟨Z289,(R (R Z5806 u63 63) u127 127),Z289,Z289⟩,(R (R (R Z1128 u82 82) u94 94) u118 118),Z2200,Z3501⟩,⟨⟨Z479,Z6897,Z479,Z479⟩,Z1386,(R u48 Z2463 48),Z3803⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z7793,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R u65 Z1703 65),Z2696,Z4942⟩,⟨Z952,(R Z1973 u118 118),(R u62 (R u57 Z2970 57) 62),(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6331,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2235,Z3585⟩,⟨⟨(R Z514 u3 3),Z7059,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1455,(R u121 Z2550 121),Z3868⟩,⟨(R (R Z704 u94 94) u110 110),(R Z1762 u100 100),(R (R Z2767 u118 118) u125 125),Z5064⟩,⟨(R u28 Z979 28),(R u71 Z2010 71),(R u62 (R u57 Z3130 57) 62),(R (R Z5502 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z5531 u36 36) u63 63) u100 100) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u28 Z984 28),(R u71 Z2019 71),(R u62 Z3193 62)⟩,⟨⟨(R u7 Z335 7),Z6457,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1175 71),Z2240,Z3610⟩,⟨⟨Z522,Z7080,Z522,Z522⟩,Z1469,Z2582,Z3877⟩,⟨(R u7 Z716 7),(R (R Z1789 u3 3) u36 36),(R u62 Z2780 62),(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5672 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1044 u5 5),(R u121 Z2112 121),Z3382⟩,⟨⟨(R u71 Z370 71),Z6780,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1270 121),Z2332,Z3663⟩,⟨⟨(R u28 Z560 28),Z7457,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u62 Z1520 62),Z2632,Z4791⟩,⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z1897 u5 5),(R (R Z2873 u120 120) u127 127),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z5742 u63 63) u127 127),(R Z188 u67 67),(R Z188 u67 67)⟩,Z1077,Z2164,Z3445⟩,⟨⟨Z452,Z6885,Z452,Z452⟩,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z2401,Z3763⟩,⟨⟨(R Z597 u92 92),Z7727,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1659,Z2658,(R (R Z4882 u63 63) u127 127)⟩,⟨Z887,Z1925,(R u57 Z2944 57),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5834 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u7 Z1139 7),Z2220,Z3519⟩,⟨⟨Z484,Z6919,Z484,Z484⟩,(R Z1391 u92 92),Z2507,Z3824⟩,⟨Z657,(R Z1735 u36 36),Z2729,(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R Z968 u67 67),(R u7 Z1981 7),(R u57 Z3034 57),(R (R Z5407 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5565 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,Z989,Z2024,Z3321⟩,⟨⟨(R u7 Z342 7),Z6675,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 (R u32 Z1200 32) 56),(R u48 Z2249 48),Z3616⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z7193,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,Z1490,(R (R Z2607 u118 118) u122 122),Z4733⟩,⟨(R u7 Z723 7),Z1803,(R u62 (R u56 Z2787 56) 62),(R (R Z5129 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5682 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1053,(R u121 Z2121 121),Z3388⟩,⟨⟨(R u1 Z398 1),(R Z6801 u82 82),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1277 121),(R (R Z2344 u110 110) u125 125),Z3675⟩,⟨⟨Z573,(R Z7490 u82 82),Z573,Z573⟩,Z1590,Z2642,(R (R Z4838 u36 36) u100 100)⟩,⟨(R u1 Z817 1),Z1903,(R Z2877 u127 127),(R (R Z5247 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R (R Z5767 u63 63) u127 127),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,Z1100,(R (R Z2185 u110 110) u122 122),Z3455⟩,⟨⟨Z466,Z6889,Z466,Z466⟩,(R u28 Z1349 28),(R (R Z2449 u79 79) u112 112),Z3780⟩,⟨⟨(R Z621 u5 5),Z7778,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1689 65),Z2662,Z4912⟩,⟨(R Z940 u3 3),Z1945,(R u121 Z2955 121),Z5321⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6029,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),Z2224,Z3530⟩,⟨⟨Z489,Z6937,Z489,Z489⟩,(R u32 (R u28 Z1400 28) 32),(R u121 Z2535 121),Z3830⟩,⟨Z680,Z1755,Z2741,Z5012⟩,⟨(R u28 Z972 28),(R u7 Z1990 7),(R u121 Z3058 121),(R (R Z5448 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5655 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1006,(R (R Z2078 u100 100) u112 112),Z3335⟩,⟨⟨(R u71 Z362 71),Z6716,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1231 u120 120),(R u124 Z2278 124),Z3635⟩,⟨⟨(R u28 Z549 28),(R Z7293 u82 82),(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1498 u94 94) u125 125),(R (R (R Z2612 u82 82) u118 118) u122 122),Z4743⟩,⟨(R u48 Z771 48),(R (R Z1815 u67 67) u100 100),Z2825,Z5144⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),(R Z87 u82 82),(R Z87 u82 82)⟩,Z1060,(R u121 Z2128 121),Z3422⟩,⟨⟨(R u65 Z422 65),Z6814,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u28 Z1290 28),(R u62 (R u48 Z2351 48) 62),Z3713⟩,⟨⟨Z579,(R Z7561 u82 82),Z579,Z579⟩,(R (R (R Z1604 u79 79) u96 96) u127 127),Z2646,(R (R Z4844 u36 36) u100 100)⟩,⟨(R u65 Z853 65),Z1911,(R u56 Z2890 56),Z5262⟩⟩,⟨⟨⟨Z285,(R (R Z5785 u63 63) u127 127),Z285,Z285⟩,(R (R (R Z1124 u82 82) u94 94) u118 118),Z2189,Z3495⟩,⟨⟨Z476,Z6894,Z476,Z476⟩,Z1381,(R (R Z2453 u79 79) u127 127),Z3799⟩,⟨⟨Z644,Z7788,Z644,Z644⟩,(R u65 Z1698 65),(R u56 Z2667 56),Z4927⟩,⟨Z945,Z1954,(R u121 Z2962 121),(R (R Z5354 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6111,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1161 71),Z2232,Z3568⟩,⟨⟨Z499,Z7038,Z499,Z499⟩,(R (R u28 Z1418 28) u60 60),(R u121 Z2544 121),Z3854⟩,⟨(R (R Z701 u94 94) u110 110),(R Z1759 u100 100),Z2761,Z5031⟩,⟨Z976,(R u7 Z1996 7),(R u128 (R u124 Z3114 124) 128),(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5666 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1020 u82 82) u92 92),Z2083,Z3355⟩,⟨⟨(R u71 Z366 71),Z6749,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1239 57),Z2310,Z3647⟩,⟨⟨(R u28 Z554 28),Z7439,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u62 (R u32 Z1513 32) 62),Z2620,Z4774⟩,⟨Z795,Z1879,(R Z2851 u63 63),Z5157⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z5716 u63 63) u127 127),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R Z1072 u69 69),Z2157,Z3428⟩,⟨⟨(R u65 Z430 65),Z6853,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1313,(R u62 (R u48 Z2362 48) 62),Z3754⟩,⟨⟨Z590,Z7659,Z590,Z590⟩,(R u32 Z1614 32),Z2652,Z4860⟩,⟨Z877,(R Z1921 u69 69),(R (R u56 Z2902 56) u64 64),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5810 u63 63) u127 127),Z290,Z290⟩,Z1129,Z2206,Z3503⟩,⟨⟨Z480,Z6898,Z480,Z480⟩,Z1387,(R u48 Z2472 48),Z3806⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z7795,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u65 Z1704 65),(R u124 Z2701 124),Z4944⟩,⟨Z954,(R (R Z1974 u110 110) u118 118),(R u62 (R u57 Z2971 57) 62),Z5374⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6337,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1169 71),Z2236,Z3589⟩,⟨⟨(R Z515 u3 3),(R Z7068 u82 82),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1458,(R u121 Z2551 121),Z3873⟩,⟨(R u7 Z707 7),(R Z1764 u100 100),(R (R Z2769 u118 118) u125 125),Z5067⟩,⟨Z980,(R u71 Z2012 71),(R u62 (R u57 Z3131 57) 62),(R (R Z5505 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5541 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u28 Z985 28),(R u71 Z2021 71),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z339 7),Z6515,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,Z2241,Z3611⟩,⟨⟨Z529,(R Z7092 u82 82),Z529,Z529⟩,Z1470,Z2585,Z3878⟩,⟨(R u7 Z719 7),(R (R Z1790 u3 3) u36 36),(R u62 Z2781 62),(R (R Z5090 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5675 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),(R u121 Z2115 121),Z3384⟩,⟨⟨Z386,Z6784,Z386,Z386⟩,(R u121 Z1271 121),Z2334,Z3665⟩,⟨⟨(R u28 Z563 28),Z7458,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1553,Z2633,Z4793⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z1898,(R Z2874 u120 120),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z5749 u63 63) u127 127),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z1082,Z2171,Z3446⟩,⟨⟨Z453,Z6886,Z453,Z453⟩,Z1341,(R u48 Z2402 48),Z3775⟩,⟨⟨(R Z598 u92 92),Z7771,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u1 Z1663 1),Z2659,(R (R Z4893 u63 63) u127 127)⟩,⟨Z917,Z1928,(R u57 Z2945 57),Z5303⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5856 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1141 7),Z2221,Z3521⟩,⟨⟨Z485,Z6923,Z485,Z485⟩,(R Z1392 u92 92),(R u57 Z2509 57),Z3827⟩,⟨Z663,Z1743,Z2735,Z5002⟩,⟨(R Z969 u67 67),(R u7 Z1984 7),(R u124 (R u121 Z3046 121) 124),(R (R Z5411 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5576 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u28 Z990 28),Z2030,Z3322⟩,⟨⟨(R u7 Z343 7),Z6679,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1209,(R u48 Z2255 48),Z3619⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z7224,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R (R Z1495 u94 94) u125 125),(R (R (R Z2608 u82 82) u118 118) u122 122),Z4734⟩,⟨(R u7 Z725 7),Z1805,(R u62 Z2789 62),(R (R Z5132 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,(R u121 Z2123 121),Z3390⟩,⟨⟨Z410,(R Z6803 u82 82),Z410,Z410⟩,(R u121 Z1279 121),(R (R Z2345 u110 110) u125 125),Z3677⟩,⟨⟨Z574,(R Z7496 u82 82),Z574,Z574⟩,(R (R Z1600 u79 79) u96 96),Z2643,(R (R Z4839 u36 36) u100 100)⟩,⟨(R u1 Z823 1),Z1905,(R u56 Z2884 56),(R (R Z5248 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,Z5775,Z247,Z247⟩,Z1101,(R Z2186 u122 122),Z3458⟩,⟨⟨Z469,Z6890,Z469,Z469⟩,Z1358,(R (R (R Z2450 u79 79) u112 112) u127 127),Z3782⟩,⟨⟨(R Z625 u5 5),Z7779,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u65 Z1692 65),Z2663,Z4913⟩,⟨(R Z941 u3 3),Z1949,(R u121 Z2956 121),(R (R Z5328 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6031,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),Z2226,Z3531⟩,⟨⟨Z490,Z7008,Z490,Z490⟩,(R u32 (R u28 Z1405 28) 32),(R u121 Z2538 121),Z3833⟩,⟨Z683,Z1756,Z2744,Z5013⟩,⟨Z973,(R u7 Z1992 7),(R u121 Z3059 121),(R (R Z5449 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5659 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1015,(R (R Z2079 u100 100) u120 120),Z3351⟩,⟨⟨(R u71 Z363 71),Z6731,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1232 u96 96) u120 120),(R u124 Z2284 124),Z3642⟩,⟨⟨Z551,Z7294,Z551,Z551⟩,(R Z1499 u125 125),Z2613,(R (R Z4750 u63 63) u127 127)⟩,⟨(R u48 Z773 48),(R (R Z1816 u67 67) u100 100),(R u56 Z2826 56),(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5704 u36 36) u63 63) u100 100) u127 127),Z141,Z141⟩,Z1064,Z2131,Z3424⟩,⟨⟨(R u65 Z424 65),Z6815,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1291 28),(R u62 Z2354 62),Z3733⟩,⟨⟨Z581,Z7584,Z581,Z581⟩,(R (R Z1605 u79 79) u127 127),Z2647,(R (R Z4845 u36 36) u100 100)⟩,⟨(R u65 Z854 65),Z1914,(R u56 Z2897 56),Z5264⟩⟩,⟨⟨⟨Z287,Z5792,Z287,Z287⟩,(R (R Z1126 u94 94) u118 118),Z2194,Z3498⟩,⟨⟨Z477,Z6895,Z477,Z477⟩,Z1384,(R u48 Z2459 48),Z3800⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z7790,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u65 Z1700 65),(R (R Z2690 u36 36) u60 60),Z4938⟩,⟨Z948,(R (R Z1971 u110 110) u118 118),(R u121 Z2963 121),(R (R Z5358 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6215,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),Z2233,Z3570⟩,⟨⟨Z500,(R Z7054 u82 82),Z500,Z500⟩,Z1447,(R u121 Z2547 121),Z3861⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1760 u100 100),Z2764,(R (R Z5035 u63 63) u127 127)⟩,⟨Z977,(R u7 Z1997 7),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z5487 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5667 u36 36) u100 100),Z35,Z35⟩,(R (R Z1022 u82 82) u92 92),(R u57 Z2086 57),Z3357⟩,⟨⟨(R u71 Z367 71),Z6755,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2316,Z3649⟩,⟨⟨Z555,Z7440,Z555,Z555⟩,(R u62 (R u32 Z1515 32) 62),Z2621,Z4780⟩,⟨(R (R Z805 u79 79) u96 96),(R Z1893 u5 5),Z2863,Z5168⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R (R Z5724 u63 63) u127 127),(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,(R Z1074 u69 69),Z2159,Z3430⟩,⟨⟨(R u65 Z431 65),Z6855,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R u62 (R u48 Z2364 48) 62),Z3756⟩,⟨⟨(R Z593 u92 92),Z7701,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u32 (R u28 Z1617 28) 32),Z2655,(R (R Z4867 u63 63) u127 127)⟩,⟨Z882,(R Z1922 u69 69),(R (R u56 Z2904 56) u64 64),(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5813 u63 63) u127 127),Z291,Z291⟩,(R u7 Z1132 7),Z2207,Z3505⟩,⟨⟨Z481,Z6899,Z481,Z481⟩,(R Z1388 u92 92),(R (R u48 Z2475 48) u64 64),Z3818⟩,⟨⟨Z652,Z7796,Z652,Z652⟩,Z1706,(R u124 Z2707 124),(R (R Z4951 u63 63) u127 127)⟩,⟨(R Z964 u67 67),(R (R Z1975 u110 110) u118 118),(R u62 (R u57 Z2972 57) 62),(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6341,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),Z2237,Z3596⟩,⟨⟨(R Z517 u3 3),Z7069,(R Z517 u3 3),(R Z517 u3 3)⟩,Z1459,Z2560,Z3874⟩,⟨(R u7 Z710 7),Z1765,(R (R Z2770 u118 118) u125 125),(R (R Z5072 u63 63) u127 127)⟩,⟨(R u28 Z981 28),(R u71 Z2013 71),(R u62 Z3181 62),(R (R Z5521 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5545,(R u1 Z15 1),(R u1 Z15 1)⟩,Z986,(R u71 Z2022 71),Z3317⟩,⟨⟨(R u7 Z340 7),Z6611,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u32 Z1193 32),Z2242,Z3613⟩,⟨⟨Z535,Z7125,Z535,Z535⟩,Z1484,Z2586,Z3879⟩,⟨(R u7 Z720 7),(R Z1791 u3 3),(R u62 (R u56 Z2783 56) 62),(R (R Z5127 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1049 u5 5),(R u121 Z2117 121),Z3385⟩,⟨⟨Z387,(R Z6793 u82 82),Z387,Z387⟩,(R u121 Z1274 121),Z2336,Z3666⟩,⟨⟨Z564,Z7460,Z564,Z564⟩,(R u32 Z1554 32),Z2635,(R (R Z4798 u63 63) u127 127)⟩,⟨Z811,Z1899,(R (R Z2875 u120 120) u127 127),(R (R Z5223 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z5760 u63 63) u127 127),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z1088,Z2177,Z3447⟩,⟨⟨Z456,(R Z6887 u82 82),Z456,Z456⟩,(R u28 Z1346 28),(R Z2427 u63 63),Z3776⟩,⟨⟨Z599,Z7772,Z599,Z599⟩,(R u1 Z1666 1),Z2660,(R (R Z4900 u63 63) u127 127)⟩,⟨Z926,Z1931,(R u57 Z2946 57),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5859 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1143 7),Z2222,Z3522⟩,⟨⟨Z486,(R Z6932 u82 82),Z486,Z486⟩,(R u32 (R u28 Z1395 28) 32),(R u57 Z2512 57),Z3828⟩,⟨Z676,Z1744,Z2738,Z5004⟩,⟨Z970,(R u7 Z1986 7),(R u124 (R u121 Z3047 121) 124),(R (R Z5414 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5583 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,(R u56 (R u48 Z2044 48) 56),Z3326⟩,⟨⟨(R u7 Z344 7),Z6713,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1220,(R u124 Z2271 124),Z3620⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z7262,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R (R Z1496 u94 94) u125 125),(R (R Z2610 u82 82) u122 122),Z4735⟩,⟨Z758,(R (R Z1813 u67 67) u100 100),(R u62 Z2790 62),(R (R Z5133 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5697 u36 36) u63 63) u100 100) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,(R u121 Z2125 121),Z3410⟩,⟨⟨(R u65 Z415 65),Z6807,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1280 121),(R (R Z2346 u110 110) u125 125),Z3708⟩,⟨⟨Z576,(R Z7498 u82 82),Z576,Z576⟩,(R (R (R Z1602 u79 79) u96 96) u127 127),Z2644,(R (R Z4840 u36 36) u100 100)⟩,⟨(R u65 Z849 65),Z1908,(R u56 Z2885 56),(R (R Z5253 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z5778 u63 63) u127 127),Z267,Z267⟩,Z1102,(R (R Z2187 u110 110) u122 122),Z3488⟩,⟨⟨Z470,Z6892,Z470,Z470⟩,Z1378,(R (R (R Z2451 u79 79) u112 112) u127 127),Z3783⟩,⟨⟨Z631,Z7781,Z631,Z631⟩,(R u65 Z1694 65),Z2664,Z4921⟩,⟨(R Z942 u3 3),Z1950,(R u121 Z2957 121),(R (R Z5352 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6067,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),Z2228,Z3534⟩,⟨⟨Z491,Z7031,Z491,Z491⟩,(R u32 (R u28 Z1406 28) 32),(R u121 Z2541 121),Z3839⟩,⟨Z689,Z1757,Z2757,(R (R Z5020 u63 63) u127 127)⟩,⟨Z974,(R u7 Z1993 7),(R u121 Z3060 121),(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1017 u82 82) u92 92),(R (R (R Z2081 u100 100) u112 112) u120 120),Z3352⟩,⟨⟨(R u71 Z364 71),Z6732,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2290 u100 100) u112 112),Z3644⟩,⟨⟨(R u28 Z552 28),Z7298,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u62 (R u32 Z1504 32) 62),Z2616,(R (R Z4767 u63 63) u127 127)⟩,⟨(R u48 (R u32 Z774 32) 48),(R Z1817 u67 67),(R u56 Z2829 56),Z5149⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5709,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1067,Z2136,Z3425⟩,⟨⟨(R u65 Z427 65),Z6835,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u28 Z1300 28),(R u62 Z2356 62),Z3735⟩,⟨⟨Z583,Z7602,Z583,Z583⟩,(R u32 (R u28 Z1611 28) 32),Z2649,(R (R (R (R Z4848 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u65 Z856 65),(R Z1919 u69 69),(R (R u56 Z2899 56) u64 64),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z5795 u63 63) u127 127),Z288,Z288⟩,(R (R (R Z1127 u82 82) u94 94) u118 118),Z2198,Z3500⟩,⟨⟨Z478,Z6896,Z478,Z478⟩,Z1385,(R u48 Z2461 48),Z3801⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z7791,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R u65 Z1701 65),(R u124 Z2694 124),(R (R Z4940 u36 36) u100 100)⟩,⟨Z950,(R Z1972 u110 110),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6307,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1165 71),Z2234,Z3582⟩,⟨⟨Z503,Z7055,Z503,Z503⟩,Z1450,(R u121 Z2548 121),Z3866⟩,⟨(R (R Z703 u94 94) u110 110),(R Z1761 u100 100),(R (R Z2766 u118 118) u125 125),(R (R Z5061 u36 36) u100 100)⟩,⟨(R u28 Z978 28),(R u71 Z2007 71),(R u62 (R u57 Z3129 57) 62),(R (R Z5498 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5668 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,(R u57 Z2089 57),Z3359⟩,⟨⟨(R u71 Z368 71),Z6764,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1265 121),Z2318,Z3651⟩,⟨⟨(R u28 Z556 28),Z7441,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u62 (R u32 Z1516 32) 62),Z2623,(R (R Z4783 u63 63) u127 127)⟩,⟨(R (R Z806 u79 79) u112 112),(R Z1894 u5 5),Z2864,(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R (R Z5731 u63 63) u127 127),(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,(R Z1075 u69 69),Z2161,Z3441⟩,⟨⟨Z436,Z6880,Z436,Z436⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u62 Z2365 62),Z3759⟩,⟨⟨(R Z595 u92 92),Z7702,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u32 (R u28 Z1623 28) 32),Z2656,(R (R Z4875 u63 63) u127 127)⟩,⟨Z884,(R Z1923 u69 69),(R u57 Z2942 57),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5827 u63 63) u127 127),Z292,Z292⟩,(R u7 Z1135 7),Z2217,Z3506⟩,⟨⟨Z482,Z6900,Z482,Z482⟩,(R Z1389 u92 92),(R (R u48 Z2477 48) u64 64),Z3822⟩,⟨⟨Z653,Z7847,Z653,Z653⟩,Z1712,(R (R Z2715 u100 100) u120 120),(R (R Z4967 u36 36) u100 100)⟩,⟨(R Z966 u67 67),(R (R Z1976 u110 110) u118 118),(R u57 Z3032 57),(R (R Z5389 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z6345,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u71 Z1172 71),Z2238,Z3606⟩,⟨⟨(R Z518 u3 3),Z7073,(R Z518 u3 3),(R Z518 u3 3)⟩,Z1461,Z2576,Z3875⟩,⟨(R u7 Z713 7),(R (R Z1787 u3 3) u36 36),(R u62 (R u56 Z2774 56) 62),Z5074⟩,⟨Z982,(R u71 Z2016 71),(R u62 Z3182 62),(R (R Z5524 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22253 ok22253)
