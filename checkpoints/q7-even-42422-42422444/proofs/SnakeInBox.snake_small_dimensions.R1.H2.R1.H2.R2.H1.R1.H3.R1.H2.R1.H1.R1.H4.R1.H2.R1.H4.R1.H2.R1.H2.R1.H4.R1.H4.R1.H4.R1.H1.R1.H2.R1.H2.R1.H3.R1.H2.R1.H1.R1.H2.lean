import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s14620 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7231844327605877866504) (lf 155653) (lf 155653)) (lf 13624713411) (lf 140203907735783) (lf 15704342592)) (node (node (lf 1695883) (lf 7674737338654227218470) (lf 1695883) (lf 1695883)) (lf 114362968260804) (lf 3375405) (lf 139653681234026)) (node (lf 12013887651) (lf 972895731106496662) (lf 3187075) (lf 963886874261880884)) (node (lf 62126769446957) (lf 123709958062240) (lf 131952670539816) (lf 963886874261880896))) (node (node (node (lf 7158066364012550996100) (lf 7305793433487435923464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 125907840311491) (lf 202317723713584) (lf 117661435084876)) (node (node (lf 14027071633) (lf 7969930297422576746566) (lf 14027071633) (lf 14027071633)) (lf 1712209) (lf 3408193) (lf 954855485617012776)) (node (lf 125355601207428) (lf 136904298930389) (lf 12214919222) (lf 1117015860944044084)) (node (lf 100067571941522) (lf 8634112179769926238370) (lf 16643981356) (lf 1053965465221333056))) (node (node (node (lf 581639) (lf 7010510428015306260502) (lf 581639) (lf 581639)) (lf 1035945575865442438) (lf 8523800663) (lf 119861129461846)) (node (lf 118209782145171) (lf 5839167571) (lf 3514795) (lf 119852807749676)) (node (lf 2751766537) (lf 745557) (lf 16644137080) (lf 8486457137089800208438)) (node (lf 4362526773) (lf 16040911047) (lf 17046683700) (lf 1117018059967332424))) (node (node (node (lf 1663115) (lf 8781415881189735350308) (lf 1663115) (lf 1663115)) (lf 113813212455107) (lf 3260675) (lf 126458870415456)) (node (lf 2214846487) (lf 119311307530389) (lf 3375473) (lf 116553870164020)) (node (lf 1351106279510458404) (lf 140202833862871) (lf 131950455947336) (lf 123151745286202)) (node (lf 69823350956091) (lf 1630363545429098538) (lf 14227767354) (lf 9150621005030519259220)))) (node (node (node (node (lf 1106053) (lf 6493992579054663139336) (lf 1106053) (lf 1106053)) (lf 14161600707) (lf 131407411994831) (lf 13690830920)) (node (node (lf 927837190414745734) (lf 8781587021274110623786) (lf 927837190414745734) (lf 927837190414745734)) (lf 114362968211596) (lf 3178801) (lf 954855485616783400)) (node (lf 55528357404707) (lf 48934106603593) (lf 3383707) (lf 1035944469373550644)) (node (lf 132503030800529) (lf 1859683) (lf 12214255660) (lf 1035944469373550656))) (node (node (node (lf 9463472261) (lf 7969885227341442498568) (lf 9463472261) (lf 9463472261)) (lf 125907840311429) (lf 132507124760752) (lf 131955086458956)) (node (node (lf 10134659219) (lf 7969930299621600002122) (lf 10134659219) (lf 10134659219)) (lf 62128917192777) (lf 3424585) (lf 9150611973642008690728)) (node (lf 100616656707747) (lf 136354476007636) (lf 1138760) (lf 1144050653250650164)) (node (lf 1387137825643986964) (lf 1603336999258325028) (lf 524340) (lf 1035953265466703936))) (node (node (node (lf 1630343) (lf 7305793441184017317910) (lf 1630343) (lf 1630343)) (lf 40136939708425) (lf 7986667575) (lf 128657222615126)) (node (lf 1269787) (lf 14698586323) (lf 3457381) (lf 136347495497772)) (node (lf 11342749833) (lf 696397) (lf 1035920282332479528) (lf 9371900852629469298742)) (node (lf 8120705079) (lf 16711999717) (lf 112162400469046) (lf 1117024657037197384))) (node (node (node (lf 112709673787525) (lf 8191147092427720228900) (lf 112709673787525) (lf 112709673787525)) (lf 129206375243971) (lf 3178761) (lf 139653010145376)) (node (lf 6375858207) (lf 117112082825364) (lf 3482023) (lf 116553870213172)) (node (lf 7449468967) (lf 140202699612367) (lf 100066832859176) (lf 116553870278720)) (node (lf 140200551833775) (lf 130857656139946) (lf 15704342586) (lf 9371954913417183887446)))) (node (node (node (node (lf 1597573) (lf 7674584199774221926408) (lf 1597573) (lf 1597573)) (lf 8338874188302428700867) (lf 140203773452495) (lf 15033172040)) (node (node (lf 5435957257) (lf 7674728336952530599984) (lf 5435957257) (lf 5435957257)) (lf 14966989007) (lf 3473717) (lf 1008898681950601256)) (node (lf 55528894308389) (lf 66526426882121) (lf 3506559) (lf 1026938369496236084)) (node (lf 131953274978448) (lf 7181492323) (lf 14227767340) (lf 1144030862041055296))) (node (node (node (lf 13221601413) (lf 7231979437793722482700) (lf 13221601413) (lf 13221601413)) (lf 1026937276495052932) (lf 1859795) (lf 119860995244116)) (node (lf 12013723795) (lf 123709085556881) (lf 3391829) (lf 119852807651372)) (node (lf 8486285992611741450374) (lf 6107521051) (lf 15033491552) (lf 1008906378532094006)) (node (lf 4228309015) (lf 125909249589412) (lf 14362001460) (lf 1008922871206674504))) (node (node (node (lf 92368171745412) (lf 7231979448788838760480) (lf 92368171745412) (lf 92368171745412)) (lf 48933703852101) (lf 2089087) (lf 123159932829786)) (node (lf 1319067) (lf 14430134419) (lf 3408231) (lf 1053958868151468076)) (node (lf 58827026571307) (lf 69825498701915) (lf 100064618266676) (lf 9371909859828724056118)) (node (lf 8120705065) (lf 16711999657) (lf 123157516910646) (lf 9150593979034708475980))) (node (node (node (lf 385041) (lf 7674728330355460833316) (lf 385041) (lf 385041)) (lf 8043708269824413548682) (lf 3162383) (lf 136354743648356)) (node (lf 15033704592) (lf 103367511432038939215151174) (lf 3473779) (lf 136347495432244)) (node (lf 12819226795) (lf 1144036915530088654) (lf 112161460944936) (lf 136347495497792)) (node (lf 139650796011694) (lf 1957999) (lf 589888) (lf 9150612004428334268512)))) (node (node (node (node (lf 1597579) (lf 7231916385199915925512) (lf 1597579) (lf 1597579)) (lf 55531042054213) (lf 8855513644349823500462) (lf 16107044936)) (node (node (lf 10805715081) (lf 7305793463174249873470) (lf 10805715081) (lf 10805715081)) (lf 16040714443) (lf 3473723) (lf 954855485616947240)) (node (lf 125905424130181) (lf 66526963769417) (lf 425991) (lf 1008926169741606964)) (node (lf 3959873587) (lf 15772475619) (lf 15301640236) (lf 1008926169741606976))) (node (node (node (lf 7231862348606289805445) (lf 7305766418486741418004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56630687899719) (lf 8523817079) (lf 128657088397396)) (node (lf 14295408773) (lf 1080978823360118928) (lf 3424599) (lf 954863182198259756)) (node (lf 2751782949) (lf 122060489179290) (lf 15436144742) (lf 7896161326730020814902)) (node (lf 104465887019174) (lf 13208400242012121219110) (lf 15435874356) (lf 1117010363385823304))) (node (node (node (lf 614411) (lf 7674737335355692335136) (lf 614411) (lf 614411)) (lf 12101460473106039095364) (lf 140203773386943) (lf 131956025983066)) (node (lf 1319053) (lf 1744981) (lf 3391851) (lf 1026943867054456876)) (node (lf 128654337392778) (lf 69825364418591) (lf 1080963975187660854) (lf 8634085132875273601078)) (node (lf 1414164371814563866) (lf 16712081577) (lf 136351656640566) (lf 8265105231896812109908))) (node (node (node (lf 1187975) (lf 7231979452087373643814) (lf 1187975) (lf 1187975)) (lf 1679437) (lf 3211553) (lf 136354877866086)) (node (lf 15235063971) (lf 122610110881991) (lf 3408249) (lf 125351037042740)) (node (lf 16040583343) (lf 123710025179297) (lf 123156577386536) (lf 1026932871938015296)) (node (lf 1441187619047604256) (lf 69826438324327) (lf 14630469696) (lf 9150666049822886068324))))) (node (node (node (node (node (lf 286725) (lf 7305631303900850290696) (lf 286725) (lf 286725)) (lf 14161584323) (lf 140203907735759) (lf 16107044928)) (node (node (lf 1433735) (lf 8191246172719034187814) (lf 1433735) (lf 1433735)) (lf 936861435992506508) (lf 3391789) (lf 136355548954736)) (node (lf 15235113123) (lf 999917328870719638) (lf 3219847) (lf 981901273039798324)) (node (lf 62126769446953) (lf 123709957996704) (lf 136350717116456) (lf 981901273039798336))) (node (node (node (lf 1409359877) (lf 7674728314962298044424) (lf 1409359877) (lf 1409359877)) (lf 125908377182403) (lf 202317723467824) (lf 123158993305676)) (node (node (lf 14027202705) (lf 8191291226307494019142) (lf 14027202705) (lf 14027202705)) (lf 53331750395977) (lf 3473729) (lf 1008898681950765096)) (node (lf 1368103) (lf 123159866687700) (lf 1105984) (lf 1144037459110920244)) (node (lf 3557187621) (lf 1876069) (lf 17046683692) (lf 1080987063388209216))) (node (node (node (lf 1122439) (lf 7231979443291280621590) (lf 1122439) (lf 1122439)) (lf 8486466157489704943750) (lf 8523800631) (lf 123159664394326)) (node (lf 100065692762246) (lf 6107619411) (lf 3375461) (lf 123151745286188)) (node (lf 3288670217) (lf 745549) (lf 17046757502) (lf 8634031089679745056822)) (node (lf 3691421737) (lf 15503777959) (lf 12214288438) (lf 1144039658134208584))) (node (node (node (lf 1155085) (lf 7231916400593078714404) (lf 1155085) (lf 1155085)) (lf 120410416455883) (lf 3318163) (lf 128657893703776)) (node (lf 2080595991) (lf 119311307415701) (lf 3408241) (lf 123151745237044)) (node (lf 1351106279510409228) (lf 140202833862863) (lf 136348770959432) (lf 125351036977210)) (node (lf 69823350956087) (lf 1630361895557480490) (lf 15033172026) (lf 9150639019429028773972)))) (node (node (node (node (lf 1138821) (lf 7010501413119470108680) (lf 1138821) (lf 1138821)) (lf 15235342531) (lf 131407411994799) (lf 14227767368)) (node (node (lf 2214731789) (lf 7231979457584931782704) (lf 2214731789) (lf 2214731789)) (lf 5436465227) (lf 3211569) (lf 1008898681950535720)) (node (lf 55528894275619) (lf 66526426882133) (lf 3408255) (lf 1080980466318344244)) (node (lf 131953275027624) (lf 6913040483) (lf 475180) (lf 1053958868151468096))) (node (node (node (lf 10000343173) (lf 7969930263337716285448) (lf 10000343173) (lf 10000343173)) (lf 125908377182341) (lf 811091) (lf 136353133035596)) (node (node (lf 12013707411) (lf 8781650092559614853200) (lf 12013707411) (lf 12013707411)) (lf 123709085573325) (lf 3490121) (lf 9150666016837537234984)) (node (lf 100617059377319) (lf 1794139) (lf 14228185172) (lf 954863182198292534)) (node (lf 1499191) (lf 195719848296484) (lf 589876) (lf 1053967664244621376))) (node (node (node (lf 9740061023700435124228) (lf 7674737329858134196246) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 48933703852103) (lf 2039929) (lf 131955757547606)) (node (lf 14698111123) (lf 14295916739) (lf 3506533) (lf 981901273039798316)) (node (lf 11879653513) (lf 1567305452923551820) (lf 1053934680841994280) (lf 8412679167994082541622)) (node (lf 4362510377) (lf 15504023721) (lf 116560447045686) (lf 9150539935839179931724))) (node (node (node (lf 13758505101) (lf 7231979450987862016036) (lf 13758505101) (lf 13758505101)) (lf 129207314784459) (lf 3260681) (lf 126459138850916)) (node (lf 1318945) (lf 118761551593620) (lf 3359091) (lf 123151745286196)) (node (lf 12819243183) (lf 1008928926708973774) (lf 11274764328) (lf 123151745351744)) (node (lf 12819284142) (lf 130857655943338) (lf 16107044922) (lf 9150593986731289870426)))) (node (node (node (node (lf 1597575) (lf 6494001586253917896712) (lf 1597575) (lf 1597575)) (lf 1613893) (lf 140203773452463) (lf 15301640264)) (node (node (lf 3288604689) (lf 7674737344151785357360) (lf 3288604689) (lf 3288604689)) (lf 16040730831) (lf 3359035) (lf 7822239234749645635624)) (node (lf 55528894341157) (lf 53332287332425) (lf 3539327) (lf 1035945568885194804)) (node (lf 1466419) (lf 15772459235) (lf 14362001452) (lf 1008923970718318656))) (node (node (node (lf 11074183301) (lf 7969930265536739541004) (lf 11074183301) (lf 11074183301)) (lf 1026937276964839556) (lf 1859763) (lf 123159530176596)) (node (lf 14161207443) (lf 132505178579089) (lf 3490133) (lf 123151745187884)) (node (lf 8486322024707295297670) (lf 122610245066955) (lf 15033171979) (lf 1116992771199664182)) (node (lf 3691307031) (lf 1892455) (lf 14630469684) (lf 1117009263874179144))) (node (node (node (lf 92368641532038) (lf 7305766425083811184672) (lf 92368641532038) (lf 92368641532038)) (lf 44535120437257) (lf 1720444884563640414) (lf 125358956118106)) (node (lf 10403094669) (lf 14698569923) (lf 3424615) (lf 1117009263874179116)) (node (lf 58827831877675) (lf 69825498701911) (lf 9060220980) (lf 8265123229802647207990)) (node (lf 34638576050203) (lf 16712081637) (lf 125356540198966) (lf 9150621000632472748108))) (node (node (node (lf 385055) (lf 8191237164420267802660) (lf 385055) (lf 385055)) (lf 8634004080183119200394) (lf 3162391) (lf 139653278580836)) (node (lf 2886000675) (lf 103367511432038939215151126) (lf 3506547) (lf 112155286896692)) (node (lf 16040452267) (lf 1843297) (lf 116559507521576) (lf 954875276826345536)) (node (lf 4362592305) (lf 62129856929895) (lf 13690830912) (lf 9150621011627589025888)))) (node (node (node (node (lf 1335443) (lf 7305703361494888349704) (lf 1335443) (lf 1335443)) (lf 55530236715013) (lf 9372026984762097385646) (lf 16643981384)) (node (node (lf 11879456905) (lf 7674737355146901635140) (lf 11879456905) (lf 11879456905)) (lf 14966972615) (lf 3522875) (lf 963862685005905960)) (node (lf 92370051022980) (lf 123709622509781) (lf 1105972) (lf 1026943867054456884)) (node (lf 3959840787) (lf 15504007331) (lf 15435874348) (lf 1117012562409111616))) (node (node (node (lf 73735) (lf 7305793440084505690132) (lf 73735) (lf 73735)) (lf 963883583311200390) (lf 8121147495) (lf 131955623329876)) (node (lf 116558232961156) (lf 1080987069898670224) (lf 3490135) (lf 1008906378532012076)) (node (lf 3288670247) (lf 120410617757850) (lf 15704612970) (lf 8043735279319965663286)) (node (lf 104465887019158) (lf 13208400238163494748198) (lf 15704342580) (lf 1026943867054456904))) (node (node (node (lf 1155211) (lf 8781587015776552484896) (lf 1155211) (lf 1155211)) (lf 12101460469257547055112) (lf 17114710238) (lf 136354072559706)) (node (lf 1220749) (lf 5704933397) (lf 3441003) (lf 954863182198259764)) (node (lf 1053937981793255562) (lf 123710025195735) (lf 125353386082376) (lf 8855446061760190873654)) (node (lf 1414162721943142426) (lf 136355549855972) (lf 139650191573046) (lf 9150548947436481200212))) (node (node (node (lf 1433745) (lf 7305766428382346068006) (lf 1433745) (lf 1433745)) (lf 44535388921925) (lf 3227943) (lf 139653412798566)) (node (lf 11476983971) (lf 122609976631495) (lf 3424633) (lf 954875276826345524)) (node (lf 1450033) (lf 123710025113761) (lf 125355600674856) (lf 1080976068271767616)) (node (lf 1597507) (lf 140203907735787) (lf 15033172032) (lf 9372063008604333998182))))) (node (node (node (node (node (lf 286739) (lf 7674566185375712411656) (lf 286739) (lf 286739)) (lf 15235326147) (lf 140203907735727) (lf 16643981376)) (node (node (lf 1695879) (lf 8191291208715307974694) (lf 1695879) (lf 1695879)) (lf 114362968260748) (lf 3457325) (lf 139654083887216)) (node (lf 8338730055520019054755) (lf 1777753) (lf 3416479) (lf 1008922871206674484)) (node (lf 91880723694654925561987088) (lf 1013431976446263456) (lf 139649252048936) (lf 1008922871206674496))) (node (node (node (lf 1409392645) (lf 7969876220142187741192) (lf 1409392645) (lf 1409392645)) (lf 125908377247941) (lf 16175194321) (lf 125358016593996)) (node (node (lf 1543675923) (lf 8781587036667273412678) (lf 1543675923) (lf 1543675923)) (lf 62127843418185) (lf 3522881) (lf 8412670153098246389800)) (node (lf 88858040197222780681601030) (lf 136354006221012) (lf 1138752) (lf 1035953265466703924)) (node (lf 3557187605) (lf 195719848542276) (lf 12214255668) (lf 1117015860944044096))) (node (node (node (lf 1237127) (lf 7305766419586253045782) (lf 1237127) (lf 1237127)) (lf 44535120453701) (lf 7986798679) (lf 125358687682646)) (node (lf 117657878806662) (lf 5839151123) (lf 3391845) (lf 136347495432236)) (node (lf 11342766245) (lf 794709) (lf 92368037019688) (lf 8855392018564662329398)) (node (lf 8120623157) (lf 131407143526599) (lf 12214337590) (lf 1053968763756265544))) (node (node (node (lf 9887652990688889487364) (lf 7305703376888051138596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 129206509478091) (lf 3326211) (lf 131956428636256)) (node (lf 4228112407) (lf 118761551708356) (lf 3441009) (lf 125351036928052)) (node (lf 3288719399) (lf 122610245099727) (lf 11274649640) (lf 136347495432250)) (node (lf 69823216705591) (lf 131407411962059) (lf 15301640250) (lf 9150666041026793046100)))) (node (node (node (node (lf 1204357) (lf 7231862342004387381256) (lf 1204357) (lf 1204357)) (lf 14161633475) (lf 140203773485263) (lf 14362001480)) (node (node (lf 3288473613) (lf 7305766433879904206896) (lf 3288473613) (lf 3288473613)) (lf 14027448523) (lf 3391797) (lf 92363272126504)) (node (lf 29140078370853) (lf 53332287348809) (lf 3441023) (lf 1117009263874179124)) (node (lf 131953275027600) (lf 7181475939) (lf 524332) (lf 1080980466318344256))) (node (node (node (lf 11074084997) (lf 8191291192222633558024) (lf 11074084997) (lf 11074084997)) (lf 1026937276964839618) (lf 811059) (lf 139651667968076)) (node (lf 14161191059) (lf 132505178595533) (lf 3162443) (lf 4832264236)) (node (lf 127005875314855) (lf 6376087627) (lf 14362402902) (lf 1008906378532044854)) (node (lf 4228309043) (lf 15369789637) (lf 13690830900) (lf 1117021358502264896))) (node (node (node (lf 756683911430455428) (lf 8781587012478017601562) (lf 756683911430455428) (lf 756683911430455428)) (lf 44535120453641) (lf 206716307161176) (lf 136353804124246)) (node (lf 10805797013) (lf 14295916691) (lf 3539301) (lf 1008922871206674476)) (node (lf 792726454291169416) (lf 1826911) (lf 1080956278606266408) (lf 8486466144289054965814)) (node (lf 8120705077) (lf 16712081639) (lf 117659958689846) (lf 9150548943038434689100))) (node (node (node (lf 13758472325) (lf 7305766427282834440228) (lf 13758472325) (lf 13758472325)) (lf 129207314800843) (lf 3293449) (lf 128658162139236)) (node (lf 1297089471455674384) (lf 1761367) (lf 3391859) (lf 125351036977204)) (node (lf 16040468655) (lf 1144037465621479630) (lf 11274813480) (lf 125351037042752)) (node (lf 17047216310) (lf 129207784521898) (lf 16643981370) (lf 9150612001129799385178)))) (node (node (node (node (lf 1204363) (lf 7010510420318724866056) (lf 1204363) (lf 1204363)) (lf 55530236715075) (lf 9372026984762366017742) (lf 15435874376)) (node (node (lf 9731940489) (lf 7969885249331675054128) (lf 9731940489) (lf 9731940489)) (lf 13893198023) (lf 3391803) (lf 8264961092519480180776)) (node (lf 55528894275589) (lf 66526963769429) (lf 11275395112) (lf 1080981565829988404)) (node (lf 3691421747) (lf 15369789635) (lf 14630469676) (lf 1035945568885194816))) (node (node (node (lf 13221666949) (lf 8781587004781436207116) (lf 13221666949) (lf 13221666949)) (lf 1630279) (lf 1728691) (lf 125358553464916)) (node (lf 1220629) (lf 132506252353681) (lf 3359063) (lf 125351036878892)) (node (lf 1384489) (lf 122060489244874) (lf 15301927012) (lf 7822338321638029361206)) (node (lf 105015642841255) (lf 61029808136231) (lf 15033172020) (lf 1008923970718318664))) (node (node (node (lf 1138699) (lf 7305793446681575456800) (lf 1138699) (lf 1138699)) (lf 48933166948361) (lf 1720444884563640382) (lf 126458467762266)) (node (lf 1269909) (lf 14698569875) (lf 3457383) (lf 1008926169741606956)) (node (lf 95668988559498) (lf 69825364451415) (lf 126452897726516) (lf 8412724203990356328502)) (node (lf 1414164371814629418) (lf 16175112361) (lf 126456051843126) (lf 9150639015030982262860))) (node (node (node (lf 81605370723245044590002182) (lf 7674737337554715590692) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 8634058124478226456714) (lf 3277079) (lf 128658296356966)) (node (lf 11208532131) (lf 103367511405016791359471638) (lf 3252619) (lf 116553870278708)) (node (lf 12819226791) (lf 6510338129) (lf 117659019165736) (lf 963882476215304256)) (node (lf 4362592289) (lf 69826572574827) (lf 14227767360) (lf 9150639026026098540640)))) (node (node (node (node (lf 1597587) (lf 7674638242969750470664) (lf 1597587) (lf 1597587)) (lf 55531042086981) (lf 1974385) (lf 17046683720)) (node (node (lf 14026940553) (lf 7969885260326791331908) (lf 14026940553) (lf 14026940553)) (lf 16040714439) (lf 3244351) (lf 1008898681950699560)) (node (lf 125355601207458) (lf 136903762043093) (lf 425995) (lf 1035951066443415604)) (node (lf 12282388643) (lf 15772442819) (lf 15704342572) (lf 1026943867054456896))) (node (node (node (lf 188423) (lf 8191237155624174780436) (lf 188423) (lf 188423)) (lf 1035941177349128326) (lf 8121147479) (lf 136353669906516)) (node (lf 1237015) (lf 1080987069898653840) (lf 3178845) (lf 4832362540)) (node (lf 2751782921) (lf 999919527894007962) (lf 16107233392) (lf 8265096208204882935862)) (node (lf 100617260679318) (lf 13208400242012120989734) (lf 16107044916) (lf 1035951066443415624))) (node (node (node (lf 1269899) (lf 6494001601647080685604) (lf 1269899) (lf 1269899)) (lf 1663051) (lf 17114710206) (lf 139652607492186)) (node (lf 87971266199692) (lf 5704818709) (lf 3457387) (lf 1008906378532012084)) (node (lf 26941055131661) (lf 123710025195727) (lf 126452897726536) (lf 9150593966940080570422)) (node (lf 1564735) (lf 131956832239784) (lf 524346) (lf 8486484175180238897236))) (node (node (node (lf 1695889) (lf 8781505954281794551846) (lf 1695889) (lf 1695889)) (lf 5167996941) (lf 3260711) (lf 131957099724906)) (node (lf 12013854883) (lf 999917878962176198) (lf 3449251) (lf 1008918473160097844)) (node (lf 35737416605737) (lf 123709622460577) (lf 126455112319016) (lf 1117004865827602496)) (node (lf 5033730115) (lf 132507192090831) (lf 15301640256) (lf 7010429355525432049672))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6125057697579801018376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 13624729795) (lf 140203773485287) (lf 17046683712)) (node (node (lf 1695919) (lf 8781587019075087368230) (lf 1695919) (lf 1695919)) (lf 112713499443340) (lf 3522861) (lf 139654620758136)) (node (lf 1351717) (lf 53332287348821) (lf 3359103) (lf 1026937269984591924)) (node (lf 132503030849705) (lf 123709555343520) (lf 426028) (lf 1026937269984591936))) (node (node (node (lf 2483134469) (lf 7674737322161552801800) (lf 2483134469) (lf 2483134469)) (lf 117111747289221) (lf 16174948529) (lf 126457528238156)) (node (node (lf 1812127763) (lf 8781623065464292442182) (lf 1812127763) (lf 1812127763)) (lf 62128917192781) (lf 3547567) (lf 8412724196293774934056)) (node (lf 88859811120685952419553286) (lf 136354476007638) (lf 1105992) (lf 1117019159478976564)) (node (lf 3557072917) (lf 195719848542244) (lf 475188) (lf 1144037459110920256))) (node (node (node (lf 1368199) (lf 8781505945485701529622) (lf 1368199) (lf 1368199)) (lf 48933166964805) (lf 7986798647) (lf 126458199326806)) (node (lf 117659959222406) (lf 14430150867) (lf 3424613) (lf 123151745351724)) (node (lf 11342766217) (lf 794701) (lf 963862688294420520) (lf 9150539923744552026166)) (node (lf 4362526761) (lf 1071983720075411622) (lf 12214403126) (lf 1117021358502264904))) (node (node (node (lf 9887797105876965343236) (lf 7674638258362913259556) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 120410282221763) (lf 3482023) (lf 136354475212896)) (node (lf 6375596055) (lf 118761551708308) (lf 3457393) (lf 4832362548)) (node (lf 3154468903) (lf 140202699612375) (lf 11274715176) (lf 112155286896704)) (node (lf 96111964126363120197550110) (lf 130857656139978) (lf 15435874362) (lf 9150593984532266614870)))) (node (node (node (node (lf 1335429) (lf 7305649318299359805448) (lf 1335429) (lf 1335429)) (lf 15235375299) (lf 140203773485231) (lf 14630469704)) (node (node (lf 2214731785) (lf 7305793455477668479024) (lf 2214731785) (lf 2214731785)) (lf 14027448519) (lf 3424565) (lf 954855485616848936)) (node (lf 55528357437477) (lf 66526963769431) (lf 3473791) (lf 1144030862041055284)) (node (lf 1080961229026295952) (lf 6778806339) (lf 589868) (lf 1117009263874179136))) (node (node (node (lf 13221568645) (lf 8781587002582412951560) (lf 13221568645) (lf 13221568645)) (lf 1026932878448541828) (lf 1666396739890462770) (lf 117661971955796)) (node (lf 10403111059) (lf 132506252353741) (lf 3342667) (lf 116553870114860)) (node (lf 127005875298467) (lf 6376087579) (lf 15033171975) (lf 954863182198341686)) (node (lf 4228309031) (lf 15369543845) (lf 14227767348) (lf 1117004865827602504))) (node (node (node (lf 79174032212100) (lf 7305703374689027883040) (lf 79174032212100) (lf 79174032212100)) (lf 48933166964745) (lf 2040024) (lf 139652339056726)) (node (lf 10805797005) (lf 14698602707) (lf 3359079) (lf 1026937269984591916)) (node (lf 1400875) (lf 53332690034775) (lf 1144006673389568040) (lf 8855401025763917086774)) (node (lf 8120606761) (lf 16175128745) (lf 119858981978166) (lf 9150566957436944203852))) (node (node (node (lf 253969) (lf 7305793448880598712356) (lf 253969) (lf 253969)) (lf 129207314768067) (lf 3195149) (lf 131956697071716)) (node (lf 15100813457) (lf 52232641372183) (lf 3424627) (lf 126450682822708)) (node (lf 11745452199) (lf 1144037465621446862) (lf 11274879016) (lf 126450682888256)) (node (lf 17047216302) (lf 1071985919098699946) (lf 17046683706) (lf 9150666044325327929434)))) (node (node (node (node (lf 1335435) (lf 8191102041038283653128) (lf 1335435) (lf 1335435)) (lf 55530505183301) (lf 9372026984762366017710) (lf 15704342600)) (node (node (lf 14026940557) (lf 8781587024572645507120) (lf 14026940557) (lf 14026940557)) (lf 14966972619) (lf 3440955) (lf 92363272175656)) (node (lf 125905424130211) (lf 66526426865737) (lf 1138732) (lf 1144031961552699444)) (node (lf 3959857203) (lf 15369789603) (lf 15033172012) (lf 1144031961552699456))) (node (node (node (lf 13221798021) (lf 7231799298206673846292) (lf 13221798021) (lf 13221798021)) (lf 56630151028807) (lf 15168323762) (lf 126458065109076)) (node (lf 14295408787) (lf 1080987069898670284) (lf 3408215) (lf 136347495333932)) (node (lf 26940786663461) (lf 122060489244826) (lf 15301959780) (lf 8265060179407863906358)) (node (lf 105015642841239) (lf 13208400242012121219142) (lf 15301640244) (lf 1035945568885194824))) (node (node (node (lf 106507) (lf 7674728328156437577760) (lf 106507) (lf 106507)) (lf 48933703852041) (lf 1720444884563509310) (lf 128657491050586)) (node (lf 1269901) (lf 8043744303020015894674) (lf 3359083) (lf 1117012562409111596)) (node (lf 128654538793098) (lf 69825364418639) (lf 100064618348598) (lf 8486511180285328752694)) (node (lf 1414164371814629402) (lf 16711983273) (lf 131953610063926) (lf 9150666036628746534988))) (node (node (node (lf 1187979) (lf 8191147093527231856678) (lf 1187979) (lf 1187979)) (lf 8634058124478159274122) (lf 3293463) (lf 131956831289446)) (node (lf 12013838499) (lf 103367511432038939215052822) (lf 3375481) (lf 123151745351732)) (node (lf 16040452263) (lf 123710025179345) (lf 119858042454056) (lf 1008918473160097856)) (node (lf 4362477601) (lf 69826572574823) (lf 14362001472) (lf 9150666047623862812768)))) (node (node (node (node (lf 1597603) (lf 7231979435594699227144) (lf 1597603) (lf 1597603)) (lf 117111747289283) (lf 202317723713616) (lf 116561923440716)) (node (node (lf 11879587985) (lf 7969930296323065118788) (lf 11879587985) (lf 11879587985)) (lf 16040845519) (lf 3350935) (lf 1053934678895493160)) (node (lf 125355399856260) (lf 136904298930391) (lf 1138740) (lf 1080987063388209204)) (node (lf 12282388627) (lf 15772442787) (lf 16107044908) (lf 1035951066443415616))) (node (node (node (lf 319495) (lf 7231862349700968775702) (lf 319495) (lf 319495)) (lf 1035945575395639430) (lf 8523800679) (lf 139652204838996)) (node (lf 10256632915856606773254) (lf 1728595) (lf 3318163) (lf 116553870213164)) (node (lf 3288670245) (lf 794715) (lf 16644104312) (lf 8412670160794827784246)) (node (lf 104465886920854) (lf 16040911075) (lf 16643981364) (lf 1117015860944044104))) (node (node (node (lf 1400971) (lf 7305676355290286866468) (lf 1400971) (lf 1400971)) (lf 99739700883462732043010058) (lf 17114579134) (lf 125359358771296)) (node (lf 2214846491) (lf 12544182333624451366932) (lf 3285391) (lf 4295442484)) (node (lf 26941055082509) (lf 140202833862875) (lf 128651921014856) (lf 116553870213178)) (node (lf 35738356244535) (lf 1630363545429098570) (lf 589882) (lf 9150593983432754987092))) (node (node (node (lf 1433739) (lf 7305793449980110340134) (lf 1433739) (lf 1433739)) (lf 114912724082885) (lf 3309863) (lf 136355146301546)) (node (lf 15235080355) (lf 999917878962176150) (lf 3473785) (lf 1026932871938015284)) (node (lf 62125695672361) (lf 123709958062288) (lf 128654135607336) (lf 1144026463994478656)) (node (lf 13356277955) (lf 132507192090799) (lf 15435874368) (lf 7010438362724686807048))))))
set_option maxRecDepth 524288 in
private def p14620 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20c03c8049008e0aec20d888511460ed445540e1811e021403c8047008614e41e883cd0a2a0aec49d80ff06de20b409e8884811f24ec49e80ff010a01e40248047008a010c09a83d107b20aec4a188a31102212c41381b30a4206fc22c80f1114a21640b480e1011e00024a1c5391283149c11c852c927f145429181c70a4124f628d85150396148a49dc531068a14aa2a3c5470472151249cc049008604ec09e881a811b111404688d68297052c029491785ca02ea461c02f00a103e607c823c845f00d4117436584c60d92107c22b00660ec2105c29907ca083c13940c386c2012c237831b1226245c1bf80c3036e0b1c17e82e50416230a49bc005050924d60238131002e0222499c2c7086d24c610c892f871a0e92496c217074924ae1ef847108a524a61358286924f0fd4476c38d11da0f7a492c3f307220f7a491c10f02fa058a490c4ad09c9247e423887d836621f248ec10f0755246e152841e92330c7c2274917858e0d8417f491591761152264c06100be097c02d8019001608c4143449189921242489c31b118124461c683a6921f018402e835f06712436030805d05920cea0edc15303b60f84485c4d709310cf6030805d059e0d9c19e490980c2017c1fe490780c2016c14241018202040c21b4905887e115204fc09f01110a7614e824089bf137c27b4903871a0ea223fc46709fd001e23f80069203017c0b8808885f30be447fc29b048123be14a88ee832305c40f5418b832201ec0c548fd87160e9a47dc3b911f312f4261447d871611f247bc2cf066d23d61fa845491e70b2417248f1864223a2477c207047923b61d28233895a136a116c22d002208ca475c219074923a616482e691cf10e422648e584d6127a468c2c905d1232e0f081d8918f089417448c1858e0b9a36bc26b06751b0611283b08d630e4c1f3450984d60cd2282c17103dd140605c82e8872b0e5c1ca802089fb0b2419a44fb89ea0e0a201c4050806022427a82b5070513d6077808889e703ac1c144f182f21062277c213050113b627d84da88cb0a6420c412589aa1192002c125000a080414444eb87320f9a274c29308310d961b284dd859e0cd224fc2cf06b60cd21e2c39f093d082e1e284368413082c104843689a70b1c17244798806116a239c29d047911be1b0845e88db103422d43fd87f60faa076c3fd0111019e076806708de11e20b2c29f02c910be0db843684bf0e4c1f6416588b20592102c19703a9080e00f822e82cb05e420d415f81ee047a093c1eb02f2116a053c1b301c611cc05340bf82f20222046c4bb085d01961028203086d012e1b0845a804f059409b808d004e057c025405788c611b401d404b80ae0192015c02b009d00ee01d804a807f00fc093403d807a02fa02cc05904bd019e02b8066898f13f427744c189fa134a25cc4fd097112a627e84a8895b13f426344838a0a120a253c5010959129625384a48937129c24d4487894e121a25dc4c1097512ce26084b28957130425544d789d2137226ac4e909a9132627484c888c3142423044cf8a12135a25ec509099d10be279842e88cb13c4217446189d610ba1a5c4bd0695001e232800681e7118400340e3807e03ca053c0a7007a038a26cc05f11a10dee050837a84e30184138427380c209ca099c047026504c6023813082b7017c0ad415580be05520abc05f02ad03ee02f80fa82b3017c0ac423d809208f2063c045018d014e0218052818b0114062423f809208fa120c049048108ee024823a897f081c46544af82f21362061c0450185127e1ce8020890b13a4242402d805a231a121c04904851276167833a88f711ec27a849c88ff127c257446985260a1213bc6b10dae07343604275805e2302079c16701e504960308274800b018413b40038a0a13b421740018076000425f847f024a00140018468800300ec23684770001238e04382ba9193142c24ac505092913ee27e84fa8a0f12ec2608510896314142584503825606e204ac44106a6115a014c029012a013a273c19903ca075a26fc5090a0e236226cc29301110526016814889271424249446f8a0611ba245c8bb098511f61d38475885e136426141858056231a000c04b000202fa032c065030a11bc281848a81270184146808880eb024c0fb807481c7038c05f404d80860132061c0a9018511ce23a84df08f911a605f804b08e6140423444d98a1213aa244c0611191118e231847e88e3142c090c50509b1047608e800f024103ce079812480eb061403a84890a0211c2028c04300a1119e23384e6917b10e422a88bd0899046e008801f02352386150828091bf0a6c1b840ff863a113a07ec0fd01fe10da46ec06b0511236e21d844c91b310e422b448d8a0a123246bc44504720bc246ac1ef010e0dba469c44308ad13be277842e896b142425a448f89fa123a468c17102a9233e1358280857b114c20f85070a12138215bc2b700fa0af20a4c04302920142466c4df08e903e60408085004103de07b80f9086d232e02482950475232614b8276918f0264027c043009d0dee1bd88c585220aea461c28f009207fc11e48c18086027402740fb81f6055245fc4f9098b141426248bd89ee22ee284850691730b2c1668020916f060421148b58332077c0ea48b3861a0a8c45648b183020582457c2a505521f42456c23904b1) (q (ReplayFast.packedGroup 6 0x65c23041378716142c286850f098a13042338136829710fc0a5420d841a105a4e6c3610705001603580049397116c0bc845e9393104c22e49c7830207e24e2c35f0705137e26f88e6860300c401a80dc80e30fa403883c685ff016c030828681830304180829b05fd23de1ea81ce9127073428f458383c2170a0e8c0350175073e2c18893039e0742465c1531195035606a833a82c3054c0b047df86b61f4406883808fa30d6c47b47cb8fa21f7c1a387ca8fa30d141a487d0938301844e046c3936a270a1b7c6bf068a1b0a148c29106dd2676065899c93870b3c21b49c1840200824dfc20d04e103d61748913086a0b3445c80f5137b03140de4893839e16a23ecc7d906750a6e14d823c9123099c140481d903a224412488928f4b26d421b478f8f4a1e3a4b1c4cf07c11e961a287a4861f0c3c4b149bb837a02ce0598436937301ec0f749b787da0ffc0aa49b5833a067c01049b385920cec06988e8932f265c30249b185860d5446b49af9172008405b82e685fb0bf421a81b88d0f181c34381cd0b8103ee0f080fb03b126b62d983550b6126ae0ef85ee86a30d4432883550c8526a632e834f0c9d160e2df85830c0907460e88566815b15a42b340ab815602b421b49a7833e06e24d2c1cb0c0d268e07880dc934301140f781be933b0b5419b4997933a0c2c2fb46ad87ea0af2244c1cd0d5909864cb863c800b0a1400282610911267e2e581c10b5d1ce618b862e8e031ce4380499d8ed20c443c0499b857e000a4ccc3090b61265e30d83090c992656473844d039a1e5a4c9c44b0115264632d83430c55263e1bf838706c613d20ffc1ff047d26161c683de88c70fcc23147498f221c3c0e0874888ef131423b4163930a058a4a3c47511f9100e201845a85570ac415580888ea70d043a949038226251c48140bd817a06fa4c3c987116124e649c8988917f113445f8910922b2454270498d85420a124c5c4ab0995253e1a286ca86a30d441a98640860f0c1c4c44569929e07040e5856893130e341f049879222261624384cc8e070d143814983821e159a4c0c921084525fe0e085cc8b9f07042e7497d853e117a4bdc36904c60ce24bcc11311f91ce60e0873892ef01f41b744a388ce128a470c25d11c125d60bf842089df09742774973869a0c0a4b8c1810841236e25e84e08df70d1c1a286fa8fcf256c23f88da872f0e5c08b83b083fb01b40fe47999106186a2ecc34506821e620e7c1cd039e15b22c1c1cb0b05022e2ec808a8fb30a5c1b747b1855216aa0b5c7b102d60c3c31e47b18f6225c43f347b18fb21f7c18887b092e30c2c18b87b48fcf1efc18487e692df03140df496d863216aa4b5c29712d30a6422d496787220fcc1f04965864e0b92187c30f063218324b1c6110622190a4a7c5c5038615b22ecc963129e07042ec4963929e18124b0c2a9116d025e1438097057517462e881c10bf5257e108802084e70804139495d858e0c74172495b87ee107a4acc515124222da41fc86f05de20fa4abc23901491fae16387ea92ab044c088868a8fd70c7417e47cf8f9e0d0c19f87d08f9f1fac1a387ce885b10b40d447f182260ea21cdc39b086d1fb63f6833f0fe1254e03682270511254604381f0929f07340e285c4891f22fc22643a9891e12b40d4873b075108be16482e511d20804117473b842602d41744033859200dc01982e888e30fe44a4847112091b3639d833f0e791b2e365833f0d991a9608686a48e070cfc381445387f210fc229471986820d1438c494d86a6114a0c4c39107f2118a0c3c189030e02224a5c2a107e210a24a4c39107f20f7a4a3c49103511e5e21e8796928b0a341bf494180c222e417282e7040202dc010493b82de2492280c2270a0124e626d84ad125d245e00e8011017523ee0e685f491bf110c0f1845491b30a8420f48c787ee22f243bc1cd0f1113b6090847789c6107a235c43f07ee114a09bc8fd084204dc1dc4233871a24c411983e288c708e41db431591ce113421e8716847708ec1e3431387ea22f2183c4d70a1e1152145c3f7120907f6114828882df13b446d416b86260c5418387b881f7232422a408b8b7e16a40e485a4804b022c01240a5887e21da015c09d0055027e0b5809e80e70a2c0fe407182de03ea037c29f02e6022202bc321089d00fe21e844c8077043c47e4023836604f40528023007600f4039806f00ae00fa01dc023027a11dc466846308d600fc038803a915710d40de48a386ce23da442c1cd0b4d1fee222843d08821fea441c5f1039a16aa17dc2fb11bd20161d58921084109ee164833683fb07f413d805890070e7413483e6882f00441008916882b1054043841682970e2c47e83f711f5026e017804e80cf026c0a54025804a019a194c329064e0b1c174480190022014122880290ff054c45a487787ee0eda42bc3f703c6241242ac855049a215a424c38b074920b616388c6902f09ac1f3454783c2236228ac113075512de26284b681c321240d9887e80f301e4070893c88b3071c28a4427827a203a1d9c2c111ad03861ec8527011f14c4154853c80f3113c03c831d127501e6070808f010a0124023804306de01e41ec83b3110a205c441842710ee050c2a343b3811e0384042836f00f20f641d98427128224e428a43b38092010c41688a3027a151a03cc3b3010a) (ReplayFast.packedGroup 6 0x2162021c41908b5002628d85230012073429f40098012011402388ab037a064c293844f011e2464190893d07ae0f4429c85350a5a14ac16084450716086423a40098a46148400483d908b1002607085210a46010c1da8443001215842ad804911be143c233842102f6060c2a283d1091a1572024c049008e0fc41fb83f50aba27bc2af4009810600240f885210a460ed40f181b1088601e40e387ff07a209342a6808507e21ce20d8c049008e01140d840858092011c02283c70732152c1fa891e80f3020c00481f10a420ed4042841b0a7a148c0f181c10aaa011c03c43b58012150a070c521010600240f88523010a0f5c1e983c90ab2106c2a781e3008e071c2a4807987ee21f41da4013871608e41d288f901490026290893f07ae14d4227893f07ae0f442938049008e0114009800900f224641908943046214ac10c80e080f301e41a681268ab315640e3854c8a9f071c2a741b1836221123ffc047008a010c40a81b30ffd023e0248045011e25cc03c413b827620223f7c81708621422224c4490f711a9e1f383ed02e624ea217c42f0605043608686a68fbb121c0b04381868a0cfc3ee43338fee0cfc3f7429786660a5c4df42d591720ba2169c2d505a600821bfc45d06e1028622f838101420dfa50ac603039a16f222bc1e108ad01be02f806e94270e7413783ee941f0d7419c461b861e186a496c38b125927661af845e89d709ac27549bb93be10c4360434f861a0b0c1a7808c929708e422284c3099612f425588a1129622b2082c39f0209253e19f85b2929b26d4010839f1265221644285ec913b0d0432d41d783be075a44dc5af068a16d214ac02911860a54144457b8af617f2413c6030b02072c2de457b8af6072c2db4821904216da412c3fb12a9208e0f08846904307342fe42f185860d5417844af93160962050c0a1095d150621f8a0e88e3070c4af439b88822532130c2c713b1095e0cf89ba84ab224c2a0425184120982127c373129d092e0ce839a848f0944412824f0496091c411425188e2095c12a8251104d095e44d8257104111c6238889c91670c841bf42fd931622ca11ac23502460bf2474c33b01ae0a12117c3f70e7104de1fb813708d5035647482c9045e0352475c38b11d522861c583b688e311c4450494586be116a248c94505720dfa018c23100620a120bac3a7092205d2508c26704420a1a507c39107f20ee2506c40709d5282e1c5846b1413155c052447787ea11dc4974a0787da0f9c0b9841a8e73245420f430b87ee06ba104c20906221ce2104c60b0616183201ac2e3006906860d0820883530c844794175832e06a2098c1bb037a05d40984a05829a280e0ba8132891b0e2c2464a0186ce1b661678508891b142c28684c509821b62216c113098a123421683a693ff20ac21886d693fb078404a495f838e16a248bc0b905c6257a208c3630822116a01ac035122e08c2245c48b125d27ee1fa8988824f049c22f49f982a6259a485c3e1121607524fbc01f02aa05640b9880293eb09ac1fe416382c60e9a1ffc3fb08b903b61ff80ec894706044e384a3084127ce0308297011120a621a81ba877b08e41de4471904a094c41441af871606ba051c0a31189074e06481d30676097423849ab858e277a44fc3f3083d20ae13583ec837310cc0dc448187e60e4424045838b0626ac0f181e50bb90a6620a841b05320fb21d8c26509d509fe09181be826303f409840b387260ec2008c011009d02c605880b284e709fc139482590562094126889e90570914124882a9357160c4d586068b07160c2ed49f18c5616b40e685f288f30d8c23c45838b0617124f7c399078d27b611882010509003e007801f04610bfe11282fe9127224c2924963921a005400580ba890305840a98963090127ae040890d064227a618e836a8343007c00e81a0891f123c49749e784c60d7419a425f80be018412f495586ce116a38dc3c7097e0f9a36cc8fd0772041c091814c8d4f1a4438d810f0d6504364aa86d9021a1a9a23ac475074926a637a81cd0ed10d461a889a90cd127962da81cb0bf506d60da8436930f054c4c349e3837a26ec49980c493c327842da4203801e080a4f0c1cd0bf5277e11282e493bb101c22d498193020eaa4edc931062e123a4ecc9130636275e01a82e493ab07940cc81d493a70e642dc49d187ee10fc15e49cf855e0a024bec41512fa10624d0c17302b50a3e1478240928b0dfc0508380927704040aa428d82021362139c28d04e5248612e833483af06640eb4065803e00740d08064836306cc0d84295813a014a121c5b50b620d4c2e040af815e0312103c295040e090a039c41f00e62612470c35d128a0cd201bc037023d21ee14b827090830fd423b891089db0a9410b81af883e24841d2414b829606bc2764125824a0eda2abc4d50a1d154e470893a8aa30a944ad453184de0cd2276c28b091623f226ec4ed07bd055e1b384dc813302641c3410382ae055408183e683930fec1f4408f839224f4296851b0a46073429f807907b20f441eb834d0a7a250c29c85350a4e116c222838b011e0fc420f88db076d072629885570106011c2a981c9134215422abc083008e07340e289a10aad14c6298853f108201e2423c19703ad06c60d8887a9083150c1a9852c876b01240238045108e21041da8844882f))) (q (ReplayFast.packedGroup 6 0x11cc477808702050a664db83e682ab055414c422f887e08ba30dc26907d90cde3ec8336897f18fc420863887df19bc10c863a87d3094c126888e861f01ac15d42a78f921ebc15387be861b186430482a70c210a8e1518665054a188a14ec4bf053a1ac215cc2b90c350a8e15182a90c510ae6187830c81270ae4149809301020fba14cc29907d105ce0b981548e6b0a7410841438286050409e885c848b203c408824510191cce40c824510351c761fa8738861b199c186864c8dfb23fc14e845a876b011c1da89f88df708e4092456186c20b72253c39507ca24ca244c22b0172234217fc2ff044a12221a5c5ad068616ca139c9130816127c3e8835b04e61582146c4c502420a3449740598696129c02c46f9887610f43ca46f782ae228c13380cb00411bd60f984208d77119c45b417782ee117235cc6b9068a1aea371c1e505151ace3598773068e1e12359c34506921dda357c6af068a1aca370c6e1068a1b8a379c07700fe063236ac38d08e91b3611088908d9702e405b83948d931afc3c6878913f21d7a363c2a9113d1b0e12e81568d7b061c2144413921e104a178c44105e104de21f813688ff03843e142e185c211fa106c01d0419011e2228046871f08541c783a48d470a9445b46a18432085c30f4691862217da32cc75b068a1d122e3c659067e19922c7c73f068a1d52189c1e10625158e36683450ea5158606683848abf1c741a2870888270d7c208845b0826118a2aec0cb0fa113c623784f10095156e3ce83450f0d122621884890729156637d870506921bf22a7c54f0e6e0d2439e45558eb20d143a1454f868e0d1439a454d8f4e0d143c8454b868a1a42232c35f128a0b4c2328334849f093c36583410da904c621981308417055c105895485a30b44060440583d2101422e4549859a045a2a1c54308a5151633283450c75045e08c81170041150e4a4834d124114fe47d85ae891302dc17442b389121af2156c2b3055a022229ec1cd0b7114e60e68712873f0e7c1f4410382060faa29ac2c9086d14c60f4808880d30a1419a806905a514b64eb82e68a57097427e4033859200ca293c3550a8d148e1b080a0806700cc0af44d384ae26f2205c31b09a51026204840b01110566080815881c303841fe4521839616aa070c0e107b21e621fec5f107fa16aa212c45b084a22ca1ffc21311d907260a98988810b0ffc22d81c9010901c6203839900e2283227dc97d08b9131e26184cf13110fbe05883ee83230aac0c840e18be2186407087990c26131c2ef85ab032e072c07f856f0c221834294858f07a20d1c0c081130492185430482970c2e0afc161850109f6183a28dc1130b1d13ee36b826b09eb032c05886a689df16ac0e085c6898f1e6402b80e085ab07a44e440a18142116a004c00905a901be004806e85a7002416940a180120282246c0091299061e004818688ff002448b446d801227ca231c00909f503b600480ec8127002404940bf801202fa22cc0090f490e560048394889300244e040f5801203d2217c0090d85100e00489ae8557002415543e5801226d21e3c00912810f160048900813f002404f43c1801213d2044c009011100860048020877f002445c42ef907620f41778836876b0484268420f80120d8418f820e843b087430441b186be14220c8c009131d03860c880e10362118c3b441b1878e064407081df068a1dac1ec845881c30f141e3819103be03840d8417187f609ac4fa810302e20ffa16ec0090805077e004890f06be100a0c9c2a1116d064630581df07ca0f1c0c981df03220b741a287b485bb0b3c1b38a0106ca255409389cb08be10641e083bf085d06462ef819103be11b416083450d8e1bdc0cb8113052e1ef41e88448852f0e2c222894683bf18641e38613128a0fc40ef85f084c7044c0ba41df8b56163c089818112e2201427181d585ba10b20c9c60b069218220c8c5df078e064c1da82630f6606440d8c3450f7d0646004835f0f66158c23f87710e6606640ef86c903221f1c1c6815303aa242c16083f100961ee20c8c35f036220ac0c8845e83ab0e340a981d484c7186413189a901c30d14070876a850709ac5064263878e098c182808e84c70f1c1da819304c60024487835f087610f44a2845f02f20aac141841109f50a0e00487b706ca13ea131c44d09fe119c487835f052e0024487894506be117c0bc82ab138a113427c84c504c6084c24788490f8a103427d4263919e1064131897b019e0a0a1dac3b5078b1da41e287b2876b12341a483b50ecd12361a487ae83271f040c9876c88ff023c22f81e9055613ec1b2832488db0d143dd44638dea0f640e586a088b31bdc224c1cb0d450ff60e5856e87cb0d143b5415b82b626840b8845c878f182c1a0860e80e312fc0384249849224420eac19903aa242c24b83f1098e012c22443c5839a1bd2146c4ef130909263ee84cc839305c40818249051902161fe808503910ed60e686f2852f002422d841108be0fc40bc88d909f509264df829708d9083e050804a83e308ac10782e882cb09ac41583eb073205920f1c00905a614c401041b186be10c419a83e51289064e0e686f881c3073437b40b180120f12047c00906be243c0508944810b0e7443d40318062233a041c21f05c901e6226847f1235012605880c4808f0e4423140458492) (q (ReplayFast.packedGroup 6 0x6f61648336807b224c01e419b8226260a0bcc2c900e105de31983410ca105be32e833f0cd1042609681bc807f09ac0b9403b8b1a15b401d85fe800b0ad4002403d821214fc01f803d02de112c1a4834113e217e4472853d02f205dc343417986ca23942b0852309e21d6c2094177889610e44ed8798821300fc01e816f08960c6c1308913081602d405b821301ca17e4084834313e104262c68083091a14f42d485dd032e240a072c91304c20c6c139849f041a123201fc03d02de112c01f853f068217e43a1853f068217e4225834913e2265c2c68687074a05e427c80e50242112c4cb858d0dbe042429e848f071a054c10983e313f609744e78a14821312c4262844b132e073c13582b301e70e6400d817281cb0754169403f88961b9c01e85a90b1a03942fb84f9007d0396262844b039e044c03888fd086a0b3429c812d137901c6262842d0e76145201ec16f039a161c01e853f00e207342258349068227c42d988e5093e14f4442825d02a608cc3cc40718a7e07342c3844b041216c421e8349068211344f885b309fe119c0388687128a077c1f88971142901c60e685a70896073c0f088bd0c4614f418983f9142a0f3c29c403d839a161c0b7844b007a244c061840b016e1a1c10980710a7a09cc49785b3098622ec249888511960cbc2a3407184c20c6c246801f0106078c1a5403d88961b9c0e685b1087a161c28c851d02de112c0d5844d09f213dc2628495024222ec25a8177047616cc16183290d0e2214038853d091e0e3445f81531106086c10a846102120f8c0cd832d066203cc17981d9119a039401e407180e214c429c82b10dee2372194c1cd0b6616c429385a68477112c16489e704761a1c4ec808f06be07a43ad846284770b24090844b039e08ec29e8543110a14e418983288477112c31181e1110905de22589f10f3207342d8843d089a13fc23384f9098a161c22581cf125a14e41e786a3142905be4f0823b02ee0b1c0b7858d13c2112c0e783a3068e0cfc4f885f906ca140444183190196137c19e819d0496140c1ed853901120ab421d806b0512084c24744df889627841a389f1067e17e4065853d11060c64163858d039e1a1c47384f909ee048445d827b0dbe150c0a9853913f60ca61e78a1481970b1c28086d707da032c246427b898a10b428a80b504260ca4460416f93c207344a789e1047605dc4f0844b02de0d1c4f8416f859e07342c3844b0a021d8413d815714020cf4442825d0a7a092c1c681530a7205bc1f1427b839a161c225868711ce221427c81e1092a137c311834d0a7a09ec06488ca82ef278411d89e10dde1ba40bb46ef93c207344a786e9889627841a389f1039e006c1648501064e1cf22ecc5d90e091afe39183450e1d0b4e22684f9098a12c416942b385661afc37486ee8d7f1afc10c82d385a60eaa375c3ed00611ba647586e88d7f13f44bc86be891f113427c84c5091e14542dd442b8f160d143d043a588721e5a18ac6eb068a1ba2169c3a50856073408981a705be1afa05ec3bb03ba0bdc09180bc84770d1429f402185a600820bcc9950629021e04381790475087e10f880304d21cd200dc01b033a1d4a076c0ef01b20a14030826501d90f9e20483b0853f0a7c1f347058f060cfc3c244f5859209ac28084f50dad1c0e38c87030e091cf6041840284c702d4131471b87ea23d438e873d0a151be6043826502060994149828088db11b44b4409b829a026c01482868c4722f431184de806309ac0184203840600da373c3110f3114c63ac845b08ba0d8c29842b38ede1b9c4bc82b28d97101c096871a88b30e6422c46918716255a168c5670b7200ec2c3421d8d420872165c8bb08d509ce18d8272803b007416840838596020a170c0b705c101a603b8068836f270c16781b68a7b16ec0e6860089fb21dc38444e9869227c21aec94513b227140f484e884db0d7413684fc8a7314f42ff431186221a440e685b08607032441142e98582105a0dbc1b7060508ae21e843b0a721be2111c4310d960ba2098c431026103061638223018208ac11184a68ec325b42da475f8556104a345c05b00ee268a344c68b068a1a221d0c01700320e823adc377055607a422f44c7898e24423acc40f081a02223aac3470fad01161f481f700891cce2fa83450bf50fa640e83e90e651af607589c685a70b4c133833b066a034c148828487f70604302413387f6242415686bc81fb03f409943a784720e9a095c12902560552108c211004105de19f85f8826704cc5018176861b07ac27d42a385460c323a9c129137908461698210853302c414c8020885310a4015814c86d705144de404386d6010a281c1e90a051bde1098848867b0cf437b4465921e11922a9c553113d0ee61c583b88e870c94047429f853e281a38dc3990e351b26364878a8e7b0a8414641d783ae094c45a408587f6021239bc761068a1d7a129c14f019227fa022c80110aa094c0224623869a0fc43f740ed81da1af20c6c01f031900be01789ec843b182c10e86128c370cfc32d4473925e212433a4185830a0e0a1dbc85303ee2232153c2a7115e1a0a1adc3490c79078e1ad81e2874f0e2c1db88f9074d0fb61ce829993ee186a137c07b00fa106a0c6c39d053105b60b6818c842309bc108417387da05cc1f3444981661124353423d847a) (ReplayFast.packedGroup 6 0x3b2099c23b109104b61bb850881db03b40968133031a061c2d482b50b5506362fb860d065e23aa0c3c3f7087e0e2c16081870be2086419483a6830f0ad4197816f8a3623f2099c38b0c3a170432782190582111442484c3082e17ba096c38b05b20e8c30c83ef0d0a16f4325843f058203ce23a81970bd503b616c83a30c2a17fc2dc86470cee0864160834106120d2432a84e30c4e0fb42cd8193006102a605480ed068a184410c824481db0b642a240e5868a19a2054c3450cc1012e00283d90096113c1e883210c1618dc317863b0bea0ad431f404b800a0f441ec80850096022604480a90197183c19f86108153171c1a8816f1416274411c82a90c850226330833f0ca9021630586370c6618bc31d82090c7d012e00283d107b2003401ec01d007a18241a38610807b00f41a3892d098a138c02587a70aa21e8a025c669065e199201ec03d0eee1dec3bf82090ee900f63148621056a18b200ec661068e189a006c2c903aa142436b8433015e23540dd4005807a0034002863d003a0224042867f113a012c1f880ca810b021431e4089803a00f4002863d001a1a1c044867f015219e41fc80e4815300f400680050c7a00741e780a8811300f4002863d113a00f400680050c7a007404480a98d0e00f434180a90cfe0fd401e867f01cb2274065c38d093e09741ef84db095a24c43cc40a9807a021644e88e509d1007601e80050c7a0034043803d010a19e432680050c7a1a1c00e867f0f320296222893111f2062200ec03d000a18f444e803d001a001431e801d01130e8c1a482f313e102161e7801d807a001431e800d003a0214043c7431139021601e86830d0e19e431e864d05821e6412882190d220c4c18484d0803b00f43418005001a04b400e867f007a18f43268799064a24c426183411176196c0478687088223d40ee81be803b00f4002863d06920d044f8865b04d603ca002c00d007a001400e867f010a0f3c0e980c30d0e00f433c83f90816084c49c81530b41021601e8005001a0074139865b0cfe030c343840b04260c6c34180850cf2212449384c3065a0b2a042c03d0d060fd41c682c70f3213b44f8824b044d0076006800504c2244c18d8085079e0074246820d0319021600680050816084c0618687063600f434180850cf20e2c21f83f71092130c45d84bd051611ac05283b903ba0d3411a4085807a0014006826112260b1c18d80a908b20394041899080d70fd42458454800b00f4326800d010e006c0358679010a023420284790112077c32d834313e2001416e408d8cfe19e40e986830f320ed42d04085888a00f4298807b00fa0234341818702660212046c53100fa01ec1c5803d011a196c1a182c313e2089c155830511ba118c3cc8213069a212425b88d6811b0b244a281b107e209ea035c03d0d9619fc1c6806b128a0234200868280d7104416a80890cb60d0c4f882ab00d624da046c2d5128a0fc4065875f13e1021e01e864d001a1a1c0438679011a19fc1fc824901da196c1aa834308a627c428582af051903b633f83f9071611040e982c90b42054c1f0830709b6078437881970fe102361c58687088200f40e982570d06061c32d835506860b0c4f882af01da1e641c38239060a0bc404684bb032e144422b86f0830f0b241368187055e080e13588e8830f0b241c583a313e2061c3cc8239042e24b4261894b097a0c1445083bb05ce0b941f88123040610a212bc687007a095c32d8355141608e43cc42578d0e0fdc1c5825704f7032c4f8425785921a1c2848799069a08e45054087879e00f4043867f071a1a1c34183f5019627c4343803d0cfe1a0c096864d088206fc0ee871a837f269c4b740cb89da1e62043c01b025a0e644f18257086a021c32d834313e2140414c4087873204b402481bf137207bc28284091426021a006c03d02120a9c01e800d019619e20e9c8850ec9002606d80088373085c17e892c819700f43338347067e27c432d82b906ca032c202882502ae255415680890cfe09741f883ff11b9032e01e8667068e27c415c833f0cb60b242808687087e032c33f83f903a61bc413d84d10a16150422a8453024607741a681b9066a099c217427b84f61b120e9c3f9087e22140f08905060e142c0a981d3092a208c35b42b9807a199c1a389f1064e006c11342a7801a09261d183da844f020c201822701720baa006c03d02120f3c006803d0d0616fc01e86670bda18141a3833f0c56196c2d080cb02260604124867e801b0f3c01e800d021109f639083450e19042633383450c79003601e83270572006c096800d04f902a60cf80a9021109f639e83c713e21f3c15b82a7115226cc13e8832801b0034296843513790cbe26184c51176138c10a4329834611d2189c6f10e520ad4393430f832e1b5211dc23b09950c2626284b10756069c16f42f3855e1baa169c11308f90b3648a8970856b1a4426a84c10a1e139410a421b84361b1a159c9290df20c3c46742b186a6282a137c1a508c1091642484c509c6130c45d82450f2608543f442459092132c25984c3097a0e2c1608309088a1a4423082df034a1c8a11dc4b305bd08561fb8214846712bc424421b91b6011a10ac6f505150826154835313a108064378871049a09120b6c26f02d9078e10086a683b30aa442041d58a12205c415897700dd)))) (q (q (ReplayFast.packedGroup 6 0x16ea025c827055216a42c6833f02fe17e40258422807b0034002882701120e8c070803d0552159c2b2833f116e15dc025c17909c500f6002856c801b01c407f8005104e062c04483a3023a012c00681830396090c2d58869055225dc4628866801b00144138089007a0cfc1a385f9001a17ca025c00501120d1c19f804b0ae200342bb408993ca15e2039c5210be101c6002801e80c3044c347404f8af215d42be856f037215c2025c5810af216142b781d90afd010e02181430276201a022c83f10e5010e09f81390282204a00fc19b0aca04442c34005800a09541d18005003e0f441ec80170032005400580f9089e0c8402183a100ee013c48c807f0de6047c0a68045121e13ec16b81b4808b0014005801f07b2005c1e88019002a03e422783210086246405240438746002c00c8231002a01dc03f804f00be005c26480930a52145c28f821d023e044c100401f87a2007c00283d9010201fc00c80150016005c02e83a30d16113c4b18035017603e44ae8043000a0204486808906da1faa00fc3d1000a0f64379807701e2020403f806100b60064005805d07461a2c2278963006a0a1c11e804f0576007c07080450a4900e61f984c6803f106c0818271003e0e740aa40338fea0d1c3ea4031825a00c2010c19d025203dc0808104803b1fcc1a387d2800f1d543fb4005800a001c48c801d07b20e8c1e8803301fe03842a28021071a00e4330863307e60d0410c86510d8623b201cc345067e0aa431b863107e6055c12e84dc8067001400e800707a224641ec804b0a8a00e444d8071043200ca025c91907b20b1c4ae821308e6130c45d84cf009601c406586170c3a150c30a407188e6131427184c3117601c4039832f08d60c2c1ba85fa80e719a4363868080e319ec3308675055211da025c6850b8e19f42a18676807306c430540338c660aa402584be804318e41a28662800f00840028007003a015c1d180e107a2113c18283d900e602a401980390bea18042fb85a90bba08640384033871603b42d7862f0c721784019863080730f641e883a301c2015c039801b128a0d7c4ec835d07e2272c4ce81dd01d603bc05f8465018a128c4b58a0f066a033406782bf086a22ac1b581470072164c2ce85870b16084c222830e815301cc31b85b90c8e17fc1a082190582195418489d906ba12842cd81dd0d7901ce1d185bd0c9618ec33e86770bd60fbc038c44505820c3a019c2c3032e0fcc22286fa800f0014010844f06460f6400e83d10dfa0e8c07083050036056c0198071015202bc039821b000e16d2057c643067e1902003c21b030e001a054c663067e195a038c32b059202a40388073815e17fa038c0710b6a086c2d84071800e190c36384e300e2164a003c3f3071a111410d8047074e14cc29784d10982068c0858115098a048400184e508e60e3c162800700e502be2dc85e70b36044c4c340a98c9216ec33a86630bd208e41c582a90466084c2ce826311a100ce1d185bd0c96171c33e86770bd608e4019859f0226054c42f4021803a00141ec8021089e0f4419080a5815217d430085f10c0e17dc05285fe815302a405780b101ca191c0c6862e81cb110407280f3856a0cbc0b785aa81cb0e3430a86370b7224c416084c3082e179a058c6490cea0ad430b40af8c32192c31d867d014a19da054c6810c3a1a1431f867b01ca24c2010c005004202261ec83d101110216218843509a501a605781bc8097044c2c84021800a0f6401083d101520212010c00507b200740258021007b18042f885fb0c0e01a42fb40218592008430b86110c1a18742d5838d07ea11041a9839b1256142c12e84950bbe0c0c19d402187b2006c1e8803d01620394424821311a20b2428080b700410396261832f097a1a04023864e816319ec33a86610c8e01a61a982a908821ab2025c2c90d0a16f4301864b0cca19f41c685eb032e27f428683a90226167a00ec0050096007407f8919074603841e883d91136151403485d9049e044c05888fd098a138c45b82a902ed02c61c0866080d30d9c500815708be082c47781b6803b001400d83a3009603841e8844f060a0f6400e82d9064614c4058806901ca03b610c88490682130c1c586410b660b04222826f0265039610c853100fa01ec4a2835f07e206bc150846280d308642dc864705820d04184865509c625141af83f11236107c31382a100d102c610c86770b7a192c1c582c1088a03ca00ec00500360e8c02580e107a2113c072801d00ae14c431b85af071602c402b862f0c620b0c22285e102ca1642058c94506be0fc4276861f0eb601a61358068803b0014025844f06460f4437e801b060a0f6400e80ed0b6a02c432881878c860b0c22285e30b2e05960cb82d281630e8c07086430472113c191830502ca084c0584165859208cc1508203054503b61d180e105520d1c19f80ed0b66165408988fd095a17e427288b681db0e8c07080b1042606bc11983f10472116c22e862109b20592058c8d1017202dc0588210803b198419f865509ea0072072c00507b218ec02b86650b8e0d1c27a8628809700141ec804b12320f4407f80ed030e15140728193043206c61a28610832721241a2832f0bf5061e319860b0c7618fc154830b13a20cfc350834d0db218c2076c661068a18da025c00507b2012c22783d1060a) (q (ReplayFast.packedGroup 6 0x168402c863d0682196c47287d1093e157416781d302b2105433f80c904ce0e440a980fb022e076c37881a310c1016618d89aa803700fc1ea803f0796006a021c50708d5006e003803f07ae006c02180870c79010e01f83d700361a1c32685a10d0618f433c83f70f320c94128823909d20084453816d07f62252010c207051e010a00dc03f07aa0082004c01b0011008601f83cb00b2001c02b803f0c9a006c004808d00422642004c085044a1d6c14489530011016600380570c9a1a1c34185a10cf21fec1fb8059059a07840e94059800e015c33c803f0f321a0c34383f70c9a1fec02c877d06860a942a8865b006208bc272834d03ba13044ce83bd018a09fa02cc05705b20dcc13c822504460e5c360811901ea0efc05b811703f6087c3d68189016613441ab835502420164492403f800e00fc48c80a6807f02c40538001000e0f6422783d10cde191400d8635058202e423f867306920d04329835f128a27641f881dd007e1bb435a80bf0dfd00fe4ec81dd128a0fc41af8001007e166431280bf89461d6c279403f8f521de42228239007d02e616080010cde11041a483410ca602e437686b50e4a0fdc16681e10dc902e622080010172166433583f7059a07842f240b988821db43d4877904720fdc01fc763032e04941c48391007e1eaa058c001000e015c338401d8a82259c00e847b01c5009622684ff08ce154a00ec9f912ce05440f34007800e00943cc40078172001c1ea801c800f00044108006803b007450a8006808707fc1404007808602c400340b38882114c2ab8188800f00740128001000e1aac47b86a8800f0004012801d017e0d140038025000223dc33840078ff2001c3f28489044a02cc17f88d1085e099c50880d3093902fe19988f70fd902e601281ce80430b241c986cb004214d40f8829d033e0f940f182108163009409a81ce803b02c400e89e081630074021c0250ccd00ce10988ac803b00940e782a9004a0cfc1a28347003a0c640218033016214fc01289f1105a089405c8397067a02f62fc81cd0b6502c634387e701530f2c29c4043868e00944f880a9003a009405983cb06320d14154841d045613f422684f909fe0484233841f0846227c1f8804300d21b444b086c881530074019c001104100760128001003a19c41a389f10c36042441680b70172036c50884a6803b02a41e58345068e009405480b1017a02cc00e803304361f3205ec7db0fc6086c3f040b3864e0212058c02501520e4c05887cb0f9e0b2429a848912ca00840cf83af089102c619f834701620e4c1a282a9017a22dc27184e5090612a430d882b029e22c408380b30d82084c0b587db115a1f8205ec27709ea1b4a058c78f0f3613d43be40a9804a029e00086708123048c1de4085810626ec2a489de80d30e4c40b40438bb20604127403187ee0af2012c025011200c407f808480630094000857b0112113c191833f068e0294164848900d210dc1f2811b0d820252012c00107ae009407f8042804b0f5c000801f0cde197c1e88031089e0c8c00083d70cbe0d1c01284f50c4902161a28073814e15ca034c3ad0445010e32f83450c6900c630986450cd6086c33640258cbe0cfc329401f80020f641e9857a801b01a42b24005844208a41f24001800a073c000800d089e0c8405380730432007c1e680a9060a24641b9800500d2247426184cb099a12cc2528487004a077c0494025896a086401885b10b7216a42d382c1076605f40f0892305be0d640fc8349004900c60e585ff0bee17741c5843f05d1007e000800d089e0c8400283a307ba029c0398219000a0e8c413811d00d2062c087817f123a218c26288c309c6010c40483c310ca09342114001800a003448c844f0642007c1e68305035615cc2b7857d04320e2c42484c3099612d425e84ab0aea0b0411c8445115a0ecc12d82f50776228404880e70001007e006844f074600141ee80a90642209c2b983490ae200c42b2857f0ada007c4c3856a8063113c1908919073209ac1f6803102e604bc04240a9800a02a4057c341014902a6006844f01520c8405340a9800a00342278321014a0d042b940a78b5e072c2fa40a58aee16cc0e585f8812b15c42d681cb0be500060b48000812716144d285c080e31c7c1a2870a80c31e241a2879e807700ec3d1404f8d320d1434e404b874604341a2804b021e0182025c68902221aba01dc3450f1900360388005001a00f41e6844f000a02241d1811d01fe012c034804f01c21bf401d81cb02fa16c42dc82d1088a0e2c11c84c310ca12f40338427077500ee1d1811d074603842fb803b0bfe1114261838b037208e425e85f3077604f414a880e80d316340e58586809f0014044804f039616c416885c1098622ec4fe85a6809f0c1400285f10bee181c01d85ff08820d4c261838b047222ec25a84bd017a0252025c0ff0746012c07083cd089e0c1400285750ace15f4222838b11fa0e9c11c84c307e2124c25a84bd08ba116c1dd81dd069a15ac17b8847014e0812025c005011203fc1e680050aea15bc2c2804f0afa110419f83a70aee0fe403482c90afe04c40ea400d800a003401ec03d0e66072c44d403d81120d142b9400d800a209c04483a303160474038800d01c20aa401e804b0306072c4c0842310ce084c27182b7067e13142d989110566) (ReplayFast.packedGroup 6 0x16a42dd80010b4a00642da85ab0b0e169c4b0887f0926138200cc5bb003216e41f98038803316a400580190b7d015602a85b90b52006602b8017802e006202ac5ab0b5216b449684c509c601542de85ad068e0d2c1a485b50b5e0d7c212805080ab0a9445b858680a713d42d94051801616fa027c5b5009b0d1c2d6404b87b20032024c321001901061458557008d00560008014807f175401dc1c10bfd008601085d6807316a42c385a70392048427189710b7a00ce00085a5001a11c41ec8566802f16bc00b83f1080e16ec2d58931098a138c4b88586803b0d242d640198b7a100400bc5af00120d044a285b2802b15a400c4009802a00240d58993002e0c543c781c307b2013a00bc0150012070400e83d9001207040e3805c802b010400a80090066070400e86e100e216ec0c0887f0932121426b816113f2157c1e483d1002d00ce0208015001206ac4c9873700760c54215878f0386054c02783d707a2156c03081130071007600481ab132609f200ac0150012007418a81c503861e3c1eb804e803b007400a804b0092010403483f1001207044b886e100aa138a00ec04b007e01240b88544802b012c01f804902e2002400a8071038200ea00ac04b0082012413583ed001200740e086e103ae005424c82a10d750076025803f008201240b88a0105061144004873700c2156c0cc844707160c540898175038a23f423e82db0f1e132c3c28781089e12ac00e830505660aa4019403f80920024025804d00a209ac0f2803f07e21fbc1f5834d029e234c46489d4809b013400440518a9a070435f40098002016c0008053039a072c004805100b20f5c2c740598002014c0e58051039a0024020811300b20f4402f40598082014c000806d0cb20604025856300b223f41c58481098a058c2aa84e300c609ac4c6842280db0004029806d00a2072c02d40538002014a036c00100b607341ec800880bf00043a083450ead00961358393053e281c19c80d7004901762a5868e8097156435980010382153a00bc04b021a0d1400b405b8dba0d1436d40598e560d143964055892a075a026c04d0dc1014e39783450e61014634983450d2901360e087368093176438180010382158a020c04100021ae2020c36f03821aba01fc44303ca1154285849513aa094c273403d878a01bc1bf402584ca11a4358402387ae0032010c5bd0382180a00fc2e303a10076070861c803717c400084ee803316944af8566802f1b3c3528706802b0a14140806d0461004643c881f0046210a006c0010115002e000899280131d1c1a2875c800f014c04e8098800b090411f807d00210006002800104aa0f240028255003e000412f808100fe01dc02d805500320054005805f002e017420c8007126a0134043818f104e002448c808901e20aec1fe80f9055200341f9853a801b22944438889105e213444b883510b6010411b8167027a037c0ae80748013001412a801f000e01dc005808100fe24d4000825f0832016c00a805d037e07bc227845b13d602ec01e837901b9001e002800107ae0952000c005000214da002c0050896001c0068009018611bc29f81e9014d002600380050002208401f800d0896073c1ea8a150f3200244f8801b079608aa00dc07907e20d0c4a280bc8013001422580070002208400681cf001214fc192808f00910036002844b0002208447b8005142a001422581cf0002208401083cb0a7200344f8868707ee10e4003879900f20c5c046853e801b001422586870036239c27b88bb09fe119c26a84f90242001c00088210042016429f800d039e04d40d58215118e11ac074801d0a7a23940244021800a112c000882111ee0014225802113e21a1c01f88e709fe119c50a88830002208422581cf0aa202a2010c0050002208422588f7000a28542258001104200fc0e780210a7e0c941e5802500930d0405e4025800a003450a80011042112c34388e709ee22ec27f846709aa13e40908007039e04d40d5853907ee0854463846b12b610841a680e9054205ec4ce801d03fa1b341c283950a7a045c077826b0256026a010c00500022084003803f08961a1c21c81cf010a089411183970d8204641e580f50a72008405b802505c2045c134853c807f0c44441401b800a0004410844b039e0c14042853f062e1e62006c58d039a161a002c0070036073c02b8073000a0d2404a4005800a001c00d81cf089e1d6c006835f138a272c068897b0781003600d8007039e015c0578072800b006c00380b1007e006c00381cf012600341e983c90316209c1fe80870092014415082a5000a0252028c3f7087e1ce420f81dd09ca06fc2608090809315d42d881cb0bed00160e7844f060a015c03983d3104e0ff41e4808700920d34002838280930fdc235850d0a1e12e423383b312ea25c434d4005839e07f402883c900420f4c413808707ee0ff402b8073014a10841f484e1000a0eb445d843700920a2c0ee8828814b0fdc21f817f03021a6c346869706820b0411c8197014a049406c8391050a09ac34f40b19232073a043c57d0bfe072c2dc403f803600042bd401b807e0f2c00d8007007e0f5c04380c308de07a431e80a789d20d8415589cd08c603bc06c846d0509021e01f83d5000e00fc1eb801b010e27c41ad808d8636030420540878d0619e434383f7087e))) (q (ReplayFast.packedGroup 6 0x9418285fb0c0617f402c80070036084c19f80128037006c4c588488027000c00c8031000a0c3400c82b700720172008c033000d003e15b82a3000d00360018008800b00d400a4003804a01240398043002a00d4002801103fe008c00f800f045a00dc006837d000e241c00985830005004e4a8809f1409000e02180030026013440581a70ff9004e41c81a710d9003600a8035004a012400880230096084c0218003001a160c00e806504620c040648847092e126c25685130a2a19bc2e986730dc619aa008c015006a01cc012801100260a3c17c83828027010c0018015004600bc0128043000a000c00a80350046012c01482a10092008400985890b96171402389588027010c0018015006a00ec0218003002a00d4011804b002607040d3814b0c0d004e012804900e6010c18280128053009402480730086001c0f6803d0b06000c031802f008e2264026881e8023005401a8025009201cc02183050046012c00880b5002700f40018063005e0b040238133007d004600a803500e600440d0823e802300540258023002600941bc8005006a01240398043007a000c031802f0582011c1778045034a069c0a281ed052e0042009c0430b05001600a80430046004c2c1800480270094014804904ea00b2002c025002a008c0218003005e00d4024804b00e600f40318047028e019c0a480050052004c022802b0309004e012804306f207b4009402d805a08b201ec03d00ae011c038403d8bee00f4028805710920cbc02a406380ea01b202bc5f70e96070438840518bee01443a740558ea2070438b405183821c52019c0210016016400b4027867e00ca009c05110d6222c43c802710610036009800c809f0c7c006403587a20032003c00d002a0f64006844f001a005400083d1001600d40e085d50042001c017804f00c2173402f8321002e0ac42ed86fd068e0cfc2e480570a02057c0358874809f00042e580470616013c2ed4035801a00541e880210016001c01785ff006a17d4023830b009e181a01ac00d089e003400a83d10bfe01842fb805f00021714223800b000e00bc1c581950642018c30386fd018e212c0d983bb110213444cd80fc800f001c006402f80020152016c02f0511007e00f802d006901d62fa807503821c2c384870700be215c1c58a0880eb17d43a2874101e61cfa039c919001901c600685f500022464380406d80021d2202ec05d00d901be21f84410079011617781a7008901b604b82b680d7162408985d280d3018400440638bee17ec30182b10bf9014e01c8052809f013c004401b80be006a030c0ff0019014e02b805280bb103402e845a8037096400d405f8472006a01cc26b007101761b4803880430004010405b8382002a02cc2a90035006600c800c8087010c0064057859200e2029c3350071013e029804e8087113c0298043007101562e981c10bf9010e1a0804280a3222c0fb885080870c8402185f48027004c2cc404f868200e601c800a809b093400d40478432006a021c001133d01061db81f303ea213a01ec7950e2600040e0874c807317e400085ce8067005c005403180f6238a00ec00b0bba00040e085c28027007400989190b25004e00d80190b3e015c2c882190682165402985a300260f442cd401d803a00040e18588805b0eb40554025889e003200ec0010159005e00085d08017003400580070b6d002e001800b0b7e005c2de801987b20052003c3d70029000e01281cf000603fc01985bd0032001c3d885b4800f00cc2de8025003a16dc00c82a10b82000c19088b3070e16ac00382a50b5a00b4109803106e223c416480cd06761b5c12e89270b7500c62e085b7006616f40128567069a04dc2dc851f00fa0f9c2dd83f5007100b612382e511e60bea00ec0190542000c01985bd079216ac15482a50b6a16b419088b3070e08944dd8083053600b412340198b8216c42208003006616f400e85b700320f2412180310b7100760128567000600cc2de85c1007a16ec00e85b9026e0c2c4d68243042606a201ec0330b7a17042d8844100060fd41c686ad09ba0d3429589ac803b00f401985bd0b8216c4220801d0b6a090c15e83f109d6253a01ec3a3007a013a012c051004a0f442dc402580a2000c07f85c1087e16ac01985bd004a16d4154824300610096028801d80ae000e2d7801d00a2170402a85b10b5e00cc2de85ab000616dc10c83410b66169c0268586800701542d785ab133216c416083c90b72000c2d880330b7a17042d989ad008626c2001c5ab0b6200cc01285b90b8200cc2de84410b760104023839109a2000c00081ad0b49015602885af00120d0418f87df0b6500f600e85af064203541a540198642006401e83c90b7100f62d88441007a277c16489ad006100f62d88441083a00c41a689ad09220b2447040198a3e0f242dc85a7045e079404685a4802f002c2df851f002e015400c820f00b2023c05085b306c60d040c885af00f6103c113803d073d016600585bf06420c7c2d585af0b620d241a082190b5a16cc2d38587009a1704029c35f0002049a026c4410b520784166806b07e20fdc2dd89d3102d005e2da8009009a169c00c80170b72002c2df85b5000216940cc844f0716002c2df851f063a16ac2d8834f00a5005e00585bf0b52005c22789dd080e0a0c1d889e88033) (q (ReplayFast.packedGroup 2 0x1c7419f80530ce900360068013002201844bf800a802300640018011003a00640028003056e00c400d845b05261064004802700a5006e001801d003200c400282ed0dfa006c02f801306f6028c0f58040803b004c02d85da8037004c002800b03821752009c003002601a42fb40138c0e00142ff80190006) (ReplayFast.packedGroup 1 0x20094001804f00d1000e06380150046000c00480150096002c001801700c200342288005001e00cc01080070522160c030806f045e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14620 : (runProg 6 (evenMask 217) (s14620,get4 s14620 0) p14620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h78 h79 h94 h96 h100 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s14620 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6785,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z1692 65),Z2856,(R (R (R Z4834 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z326 71),Z7613,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1971 u110 110) u118 118),Z3527,(R (R Z4900 u12 12) u76 76)⟩,⟨(R u65 Z854 65),(R Z2239 u123 123),Z3866,(R Z5373 u90 90)⟩,⟨Z1197,(R (R Z2503 u110 110) u128 128),(R (R Z4765 u12 12) u76 76),(R Z5608 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6856,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1744,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R u71 Z369 71),Z7823,(R u71 Z369 71),(R u71 Z369 71)⟩,Z2030,Z3615,(R Z5128 u100 100)⟩,⟨(R (R Z916 u86 86) u90 90),Z2280,(R (R Z3990 u12 12) u76 76),(R Z5401 u90 90)⟩,⟨(R (R Z1282 u90 90) u93 93),Z2556,(R (R (R Z4782 u12 12) u76 76) u86 86),(R Z5634 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7218,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1816 u100 100),(R u57 Z3030 57),(R (R Z4868 u12 12) u76 76)⟩,⟨Z535,(R u57 Z2086 57),Z3763,(R (R Z5239 u86 86) u96 96)⟩,⟨(R u28 Z984 28),(R u62 (R u46 Z2354 46) 62),(R (R Z4044 u12 12) u76 76),Z5468⟩,⟨(R u28 Z1395 28),(R u116 Z2645 116),(R (R (R Z4798 u12 12) u76 76) u90 90),(R Z5696 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7511,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1898,Z3323,(R (R Z4884 u12 12) u76 76)⟩,⟨(R u7 Z710 7),Z2166,Z3826,(R (R Z5330 u90 90) u93 93)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2433,(R Z4502 u100 100),(R (R Z5514 u93 93) u96 96)⟩,⟨Z1557,(R (R Z2741 u54 54) u61 61),(R (R (R Z4816 u12 12) u76 76) u93 93),Z5781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6795,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z1700 65),Z2863,(R (R (R Z4838 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z7681,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R (R Z1976 u110 110) u118 118),Z3545,(R Z5063 u86 86)⟩,⟨Z871,Z2244,Z3881,(R Z5377 u90 90)⟩,⟨Z1227,Z2507,(R (R (R Z4769 u12 12) u76 76) u86 86),(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6865,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1757,(R (R Z2928 u118 118) u128 128),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),Z7833,(R u65 Z415 65),(R u65 Z415 65)⟩,Z2047,Z3654,Z5181⟩,⟨Z945,(R (R Z2294 u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z5417 u90 90)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z2585 u54 54) u58 58),(R (R (R (R Z4786 u12 12) u76 76) u90 90) u96 96),(R Z5638 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7265,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1822,(R u57 Z3034 57),(R (R Z4872 u12 12) u76 76)⟩,⟨Z599,(R u121 Z2115 121),Z3780,(R (R Z5256 u86 86) u100 100)⟩,⟨(R u116 Z1012 116),(R u62 (R u46 Z2365 46) 62),Z4170,Z5472⟩,⟨(R u28 Z1401 28),(R u116 Z2694 116),(R (R Z4802 u12 12) u76 76),(R Z5705 u100 100)⟩⟩,⟨⟨⟨Z286,Z7519,Z286,Z286⟩,Z1903,Z3351,(R (R Z4888 u12 12) u76 76)⟩,⟨(R u7 Z725 7),(R (R Z2187 u110 110) u122 122),Z3830,(R (R Z5342 u90 90) u96 96)⟩,⟨(R u7 Z1148 7),Z2441,(R (R Z4753 u12 12) u76 76),(R (R Z5588 u96 96) u100 100)⟩,⟨Z1597,(R (R Z2767 u118 118) u125 125),(R (R (R Z4822 u12 12) u76 76) u93 93),Z5801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6801,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1706,Z2868,(R (R (R Z4842 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z341 7),Z7707,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z2012 71),Z3568,(R Z5081 u90 90)⟩,⟨Z879,Z2250,Z3885,(R Z5384 u90 90)⟩,⟨(R (R Z1234 u86 86) u96 96),(R u57 Z2518 57),(R (R (R Z4774 u12 12) u76 76) u86 86),(R Z5616 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7001,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1762 u100 100),(R u121 Z2961 121),(R (R Z4860 u12 12) u76 76)⟩,⟨(R u65 Z427 65),Z2071,Z3708,(R (R Z5200 u86 86) u90 90)⟩,⟨Z966,(R u46 Z2304 46),(R (R Z4022 u12 12) u76 76),(R Z5436 u96 96)⟩,⟨(R u28 Z1347 28),(R (R Z2611 u118 118) u122 122),(R (R (R Z4790 u12 12) u76 76) u90 90),(R Z5665 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z7453,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1829,Z3211,(R (R Z4876 u12 12) u76 76)⟩,⟨(R u94 (R u78 Z681 78) 94),(R u121 Z2125 121),Z3786,(R Z5273 u86 86)⟩,⟨Z1027,Z2404,(R Z4254 u90 90),Z5480⟩,⟨(R u28 Z1412 28),(R u116 Z2701 116),(R (R Z4806 u12 12) u76 76),Z5736⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7541,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1919,Z3382,(R (R Z4892 u12 12) u76 76)⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z2210,Z3839,(R (R Z5350 u90 90) u96 96)⟩,⟨(R u71 Z1169 71),(R Z2453 u79 79),(R (R Z4757 u12 12) u76 76),(R (R Z5596 u96 96) u100 100)⟩,⟨(R (R Z1604 u79 79) u96 96),Z2825,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),Z5841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6831,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1726,Z2874,(R (R (R Z4846 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z365 71),Z7769,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z2019 71),Z3594,(R Z5117 u96 96)⟩,⟨Z906,Z2259,(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z5390 u90 90)⟩,⟨(R u57 Z1248 57),(R u121 Z2544 121),(R (R (R Z4778 u12 12) u76 76) u86 86),(R Z5625 u96 96)⟩⟩,⟨⟨⟨Z87,Z7138,Z87,Z87⟩,Z1773,(R u57 Z3019 57),(R (R Z4864 u12 12) u76 76)⟩,⟨(R u78 Z484 78),(R Z2079 u100 100),Z3719,(R Z5212 u86 86)⟩,⟨(R u28 Z972 28),(R (R Z2345 u110 110) u125 125),(R (R Z4030 u12 12) u76 76),Z5464⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z2635 u52 52),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z5678 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7469,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1839 u52 52),Z3257,(R (R Z4880 u12 12) u76 76)⟩,⟨(R u94 (R u78 Z692 78) 94),Z2136,Z3803,(R Z5292 u86 86)⟩,⟨(R (R Z1074 u86 86) u93 93),Z2420,Z4358,Z5490⟩,⟨(R (R Z1471 u30 30) u61 61),(R u116 Z2710 116),(R (R Z4811 u12 12) u76 76),Z5754⟩⟩,⟨⟨⟨(R u71 Z319 71),Z7597,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1924,Z3470,(R (R Z4896 u12 12) u76 76)⟩,⟨(R u65 Z847 65),Z2220,Z3859,(R (R Z5357 u90 90) u100 100)⟩,⟨(R u71 Z1175 71),Z2487,(R (R Z4761 u12 12) u76 76),(R Z5602 u96 96)⟩,⟨(R (R Z1630 u30 30) u64 64),Z2836,(R (R (R Z4830 u12 12) u76 76) u96 96),Z5860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6786,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z1694 65),Z2859,(R (R (R Z4835 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z328 71),Z7615,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1973 u118 118),Z3528,(R (R Z4901 u12 12) u76 76)⟩,⟨(R u65 Z856 65),(R Z2241 u123 123),Z3868,(R Z5374 u90 90)⟩,⟨Z1200,(R (R Z2504 u110 110) u128 128),(R (R Z4766 u12 12) u76 76),(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6858,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1746,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u71 Z370 71),Z7824,(R u71 Z370 71),(R u71 Z370 71)⟩,Z2041,Z3617,(R Z5131 u100 100)⟩,⟨Z917,(R (R Z2290 u76 76) u100 100),(R (R (R Z3998 u12 12) u76 76) u96 96),(R Z5402 u90 90)⟩,⟨(R u28 Z1290 28),Z2560,(R (R (R Z4783 u12 12) u76 76) u86 86),(R Z5635 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7257,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1817,(R u57 Z3031 57),(R (R Z4869 u12 12) u76 76)⟩,⟨(R (R Z540 u76 76) u79 79),(R u57 Z2095 57),Z3775,(R (R Z5240 u86 86) u96 96)⟩,⟨(R u28 Z987 28),(R u62 (R u46 Z2356 46) 62),(R (R Z4046 u12 12) u76 76),Z5469⟩,⟨(R u28 Z1396 28),(R u116 Z2649 116),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z5697 u100 100)⟩⟩,⟨⟨⟨Z247,Z7514,Z247,Z247⟩,Z1899,Z3326,(R (R Z4885 u12 12) u76 76)⟩,⟨(R u7 Z716 7),Z2177,Z3827,(R (R Z5333 u90 90) u93 93)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2435,(R Z4508 u100 100),(R (R Z5515 u93 93) u96 96)⟩,⟨Z1560,(R (R Z2744 u54 54) u61 61),(R (R (R Z4819 u12 12) u76 76) u93 93),Z5784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6797,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u65 Z1701 65),Z2864,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z336 7),Z7697,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1981 7),Z3546,(R Z5066 u86 86)⟩,⟨Z873,Z2245,Z3882,(R Z5379 u90 90)⟩,⟨(R (R Z1230 u86 86) u96 96),(R u57 Z2509 57),(R (R (R (R Z4770 u12 12) u76 76) u86 86) u93 93),(R Z5613 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6874,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1758,(R u57 Z2945 57),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z7847,(R u65 Z421 65),(R u65 Z421 65)⟩,Z2058,Z3658,Z5190⟩,⟨Z948,Z2295,(R (R Z4010 u12 12) u76 76),(R Z5421 u93 93)⟩,⟨Z1341,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R Z5639 u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z7273,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1823,Z3071,(R (R Z4873 u12 12) u76 76)⟩,⟨(R u78 Z632 78),(R u121 Z2117 121),Z3782,(R Z5269 u86 86)⟩,⟨(R u116 Z1015 116),(R u46 (R Z2370 u14 14) 46),Z4174,Z5475⟩,⟨(R u28 Z1405 28),(R u116 Z2696 116),(R (R Z4803 u12 12) u76 76),Z5715⟩⟩,⟨⟨⟨(R u78 Z288 78),Z7531,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1905,Z3355,(R (R Z4889 u12 12) u76 76)⟩,⟨Z758,(R (R Z2188 u110 110) u122 122),Z3833,(R (R Z5345 u90 90) u96 96)⟩,⟨(R u71 Z1163 71),(R Z2449 u79 79),(R (R (R Z4754 u12 12) u76 76) u93 93),(R (R Z5591 u96 96) u100 100)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R Z2769 u118 118) u125 125),(R (R (R Z4823 u12 12) u76 76) u93 93),Z5821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6807,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1712,Z2869,(R (R (R Z4843 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z342 7),Z7713,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z2013 71),Z3589,Z5092⟩,⟨Z882,Z2253,Z3886,(R Z5385 u90 90)⟩,⟨Z1235,(R u121 Z2538 121),(R (R (R Z4775 u12 12) u76 76) u86 86),(R Z5618 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7027,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1764 u100 100),(R u121 Z2962 121),(R (R Z4861 u12 12) u76 76)⟩,⟨(R u65 Z428 65),Z2072,Z3713,(R (R Z5201 u86 86) u90 90)⟩,⟨Z969,Z2332,(R (R Z4023 u12 12) u76 76),(R Z5452 u100 100)⟩,⟨(R u28 Z1349 28),Z2613,(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z5670 u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z7454,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1831,(R (R Z3232 u61 61) u64 64),(R (R Z4877 u12 12) u76 76)⟩,⟨(R u78 Z683 78),(R u121 Z2126 121),Z3787,(R Z5275 u86 86)⟩,⟨Z1032,Z2407,(R (R Z4262 u90 90) u96 96),Z5481⟩,⟨Z1461,(R u116 Z2703 116),(R (R Z4807 u12 12) u76 76),Z5745⟩⟩,⟨⟨⟨(R u7 Z314 7),Z7543,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1920,Z3422,(R (R Z4893 u12 12) u76 76)⟩,⟨(R u1 Z823 1),Z2212,Z3840,(R (R Z5352 u90 90) u100 100)⟩,⟨(R u71 Z1171 71),Z2454,(R (R Z4758 u12 12) u76 76),(R Z5598 u96 96)⟩,⟨(R u28 Z1611 28),Z2826,(R (R (R Z4827 u12 12) u76 76) u96 96),Z5845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6832,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1728,Z2876,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z366 71),Z7798,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z2021 71),Z3596,(R Z5118 u96 96)⟩,⟨(R (R Z911 u86 86) u90 90),Z2269,(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z5397 u90 90)⟩,⟨(R u57 Z1254 57),(R u121 Z2548 121),(R (R (R Z4779 u12 12) u76 76) u86 86),(R Z5630 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7145,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1813 u100 100),(R u57 Z3020 57),(R (R Z4865 u12 12) u76 76)⟩,⟨(R (R Z490 u76 76) u90 90),(R Z2081 u100 100),Z3722,(R Z5215 u86 86)⟩,⟨(R u28 Z975 28),(R (R Z2346 u110 110) u125 125),(R (R Z4036 u12 12) u76 76),Z5465⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z2637 u52 52),(R (R (R Z4795 u12 12) u76 76) u90 90),(R Z5687 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7482,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1842 u52 52),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z4881 u12 12) u76 76)⟩,⟨(R u94 (R u78 Z695 78) 94),(R u46 Z2143 46),Z3805,(R Z5317 u90 90)⟩,⟨(R Z1075 u93 93),Z2428,(R Z4490 u100 100),Z5491⟩,⟨(R (R Z1472 u30 30) u61 61),(R u116 (R Z2713 u100 100) 116),(R (R Z4812 u12 12) u76 76),Z5759⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7598,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1925,Z3501,(R (R Z4897 u12 12) u76 76)⟩,⟨(R u65 Z849 65),Z2226,Z3860,(R Z5363 u90 90)⟩,⟨Z1182,Z2489,(R (R Z4762 u12 12) u76 76),(R Z5605 u96 96)⟩,⟨Z1659,Z2853,(R (R (R Z4831 u12 12) u76 76) u96 96),Z5868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6788,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z1695 65),Z2860,(R (R (R Z4836 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z329 71),Z7624,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1974 u110 110) u118 118),Z3531,(R (R Z4902 u12 12) u76 76)⟩,⟨Z859,Z2242,Z3875,(R Z5375 u90 90)⟩,⟨Z1203,(R Z2505 u128 128),(R (R Z4767 u12 12) u76 76),(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6859,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1755,(R u116 Z2910 116),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),Z7826,(R u1 Z389 1),(R u1 Z389 1)⟩,Z2042,Z3619,Z5151⟩,⟨Z938,(R (R Z2292 u76 76) u100 100),(R (R (R Z4000 u12 12) u76 76) u96 96),(R Z5403 u90 90)⟩,⟨(R u28 Z1291 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z5636 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7258,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1819,(R u57 Z3032 57),(R (R Z4870 u12 12) u76 76)⟩,⟨(R (R Z541 u76 76) u79 79),(R u57 Z2099 57),Z3776,(R (R Z5245 u86 86) u96 96)⟩,⟨(R u116 Z1000 116),(R u62 (R u46 Z2360 46) 62),(R Z4142 u100 100),Z5470⟩,⟨(R u28 Z1398 28),Z2651,(R (R (R Z4800 u12 12) u76 76) u96 96),(R Z5698 u100 100)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z7515,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1900,Z3327,(R (R Z4886 u12 12) u76 76)⟩,⟨(R u7 Z722 7),(R (R Z2183 u110 110) u122 122),Z3828,(R (R Z5334 u90 90) u93 93)⟩,⟨(R u7 Z1135 7),Z2438,(R (R (R Z4751 u12 12) u76 76) u86 86),(R (R Z5519 u93 93) u96 96)⟩,⟨Z1566,Z2757,(R (R (R Z4820 u12 12) u76 76) u93 93),Z5786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6798,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z1703 65),Z2865,(R (R (R Z4840 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z337 7),Z7698,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z2007 71),Z3564,(R (R Z5075 u90 90) u96 96)⟩,⟨Z875,Z2247,Z3883,(R Z5380 u90 90)⟩,⟨(R (R Z1232 u86 86) u96 96),(R u57 Z2512 57),(R (R (R (R Z4771 u12 12) u76 76) u86 86) u96 96),(R Z5614 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6875,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1759 u100 100),(R u57 Z2946 57),(R (R Z4858 u12 12) u76 76)⟩,⟨(R u65 Z422 65),Z2059,Z3661,(R (R (R Z5196 u86 86) u90 90) u100 100)⟩,⟨Z952,(R u46 Z2297 46),(R (R Z4014 u12 12) u76 76),(R Z5424 u93 93)⟩,⟨(R u28 Z1342 28),(R u116 Z2589 116),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z5648 u96 96)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z7391,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1825,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4874 u12 12) u76 76)⟩,⟨(R u78 Z679 78),(R u121 Z2119 121),Z3783,(R Z5270 u86 86)⟩,⟨(R Z1017 u92 92),Z2401,Z4178,Z5476⟩,⟨(R u28 Z1407 28),(R u116 Z2697 116),(R (R Z4804 u12 12) u76 76),Z5723⟩⟩,⟨⟨⟨(R u78 Z291 78),Z7532,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1911,Z3357,(R (R Z4890 u12 12) u76 76)⟩,⟨(R (R Z780 u12 12) u14 14),Z2189,Z3835,(R (R Z5346 u90 90) u96 96)⟩,⟨(R u71 Z1165 71),(R Z2451 u79 79),(R (R (R Z4755 u12 12) u76 76) u96 96),(R (R Z5592 u96 96) u100 100)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R Z2770 u118 118) u125 125),(R (R (R Z4824 u12 12) u76 76) u93 93),Z5826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6809,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1715,Z2872,(R (R (R Z4844 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z361 71),Z7714,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z2016 71),Z3591,Z5095⟩,⟨Z884,Z2254,(R (R Z3978 u12 12) u76 76),(R Z5387 u90 90)⟩,⟨(R u57 Z1239 57),(R u121 Z2541 121),(R (R (R Z4776 u12 12) u76 76) u86 86),(R Z5620 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7030,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1765,(R u121 Z2963 121),(R (R Z4862 u12 12) u76 76)⟩,⟨Z440,Z2076,Z3716,(R (R Z5202 u86 86) u90 90)⟩,⟨Z970,(R (R Z2342 u110 110) u125 125),(R (R Z4026 u12 12) u76 76),Z5454⟩,⟨Z1378,Z2632,(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z5673 u100 100)⟩⟩,⟨⟨⟨Z194,Z7461,Z194,Z194⟩,Z1833,(R (R Z3233 u61 61) u64 64),(R (R Z4878 u12 12) u76 76)⟩,⟨(R u94 (R u78 Z684 78) 94),(R u121 Z2128 121),Z3789,(R Z5285 u86 86)⟩,⟨(R (R Z1070 u86 86) u93 93),Z2413,(R Z4294 u90 90),Z5488⟩,⟨(R (R Z1469 u30 30) u61 61),(R u116 Z2705 116),(R (R Z4808 u12 12) u76 76),Z5748⟩⟩,⟨⟨⟨(R u7 Z317 7),Z7547,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1921,Z3427,(R (R Z4894 u12 12) u76 76)⟩,⟨(R u65 Z840 65),Z2213,Z3854,(R (R Z5353 u90 90) u100 100)⟩,⟨(R u71 Z1172 71),(R u46 Z2456 46),(R (R Z4759 u12 12) u76 76),(R Z5599 u96 96)⟩,⟨(R u28 Z1612 28),Z2827,(R (R (R Z4828 u12 12) u76 76) u96 96),Z5848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6834,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1729,Z2878,(R (R (R Z4848 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z367 71),Z7799,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z2022 71),Z3609,(R Z5120 u96 96)⟩,⟨(R (R Z912 u86 86) u90 90),Z2271,(R (R (R Z3987 u12 12) u76 76) u90 90),(R Z5398 u90 90)⟩,⟨(R u121 Z1276 121),(R u121 Z2550 121),(R (R (R Z4780 u12 12) u76 76) u86 86),(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7149,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1814 u100 100),(R u57 Z3021 57),(R (R Z4866 u12 12) u76 76)⟩,⟨Z493,(R Z2082 u100 100),Z3742,(R (R (R Z5235 u86 86) u96 96) u100 100)⟩,⟨(R u28 Z978 28),(R Z2347 u125 125),(R (R Z4038 u12 12) u76 76),Z5466⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z2638 u52 52),(R (R (R Z4796 u12 12) u76 76) u90 90),(R Z5688 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7490,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1871,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4882 u12 12) u76 76)⟩,⟨(R (R u78 Z700 78) u110 110),(R u46 Z2154 46),Z3806,(R Z5320 u90 90)⟩,⟨Z1079,Z2429,(R Z4494 u100 100),Z5492⟩,⟨Z1553,(R u116 (R Z2715 u100 100) 116),(R (R (R (R Z4813 u12 12) u76 76) u93 93) u96 96),Z5763⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7604,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u46 Z1933 46),Z3503,(R (R Z4898 u12 12) u76 76)⟩,⟨(R u65 Z851 65),(R Z2236 u123 123),Z3861,(R Z5366 u90 90)⟩,⟨Z1193,Z2498,(R (R Z4763 u12 12) u76 76),(R Z5606 u96 96)⟩,⟨(R u1 Z1666 1),Z2854,(R (R (R Z4832 u12 12) u76 76) u96 96),Z6739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6793,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u65 Z1698 65),Z2862,(R (R (R Z4837 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z332 71),Z7626,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1975 u110 110) u118 118),Z3534,(R (R Z4903 u12 12) u76 76)⟩,⟨Z864,Z2243,Z3880,(R Z5376 u90 90)⟩,⟨Z1215,(R (R Z2506 u110 110) u128 128),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6864,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1756,(R u116 Z2923 116),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z7829,(R u1 Z398 1),(R u1 Z398 1)⟩,Z2044,Z3620,Z5172⟩,⟨Z942,(R (R Z2293 u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z5410 u90 90)⟩,⟨(R u28 Z1302 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R Z5637 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7264,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1820,(R u57 Z3033 57),(R (R Z4871 u12 12) u76 76)⟩,⟨(R (R Z544 u76 76) u79 79),(R u121 Z2112 121),Z3778,(R (R Z5251 u86 86) u100 100)⟩,⟨(R u116 Z1006 116),(R u62 (R u46 Z2362 46) 62),Z4154,Z5471⟩,⟨(R u28 Z1399 28),(R Z2665 u123 123),(R (R (R Z4801 u12 12) u76 76) u100 100),(R Z5703 u100 100)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z7517,(R Z269 u14 14),(R Z269 u14 14)⟩,Z1902,Z3335,(R (R Z4887 u12 12) u76 76)⟩,⟨(R u7 Z723 7),(R (R Z2185 u110 110) u122 122),Z3829,(R (R (R Z5340 u90 90) u96 96) u100 100)⟩,⟨(R u7 Z1141 7),Z2439,(R (R (R Z4752 u12 12) u76 76) u90 90),(R (R Z5587 u96 96) u100 100)⟩,⟨Z1574,(R (R Z2766 u118 118) u125 125),(R (R (R Z4821 u12 12) u76 76) u93 93),Z5800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6799,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z1704 65),Z2866,(R (R (R Z4841 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z339 7),Z7705,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z2010 71),Z3566,(R Z5078 u90 90)⟩,⟨Z877,Z2248,Z3884,(R Z5381 u90 90)⟩,⟨(R Z1233 u96 96),(R u57 Z2515 57),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100),(R Z5615 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6877,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1761 u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4859 u12 12) u76 76)⟩,⟨(R u65 Z424 65),Z2070,Z3670,(R (R Z5198 u86 86) u90 90)⟩,⟨Z958,(R u46 Z2299 46),(R (R Z4021 u12 12) u76 76),(R Z5433 u96 96)⟩,⟨(R u28 Z1346 28),(R u116 Z2602 116),(R (R (R Z4789 u12 12) u76 76) u90 90),(R Z5661 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z7437,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1827,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R Z4875 u12 12) u76 76)⟩,⟨(R u78 Z680 78),(R u121 Z2121 121),Z3784,(R Z5271 u86 86)⟩,⟨Z1023,Z2402,Z4186,Z5478⟩,⟨(R u28 Z1409 28),(R u116 Z2699 116),(R (R Z4805 u12 12) u76 76),Z5730⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7539,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1914,Z3373,(R (R Z4891 u12 12) u76 76)⟩,⟨(R u78 Z799 78),Z2207,Z3837,(R (R Z5347 u90 90) u96 96)⟩,⟨(R u71 Z1167 71),(R Z2452 u79 79),(R (R (R Z4756 u12 12) u76 76) u100 100),(R (R Z5593 u96 96) u100 100)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z2771 u125 125),(R (R (R Z4825 u12 12) u76 76) u93 93),Z5835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6815,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1724,Z2873,(R (R (R Z4845 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z364 71),Z7726,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z2018 71),Z3593,(R (R Z5102 u93 93) u96 96)⟩,⟨Z894,Z2256,(R (R (R Z3984 u12 12) u76 76) u86 86),(R Z5389 u90 90)⟩,⟨(R u57 Z1242 57),(R u121 Z2542 121),(R (R (R Z4777 u12 12) u76 76) u86 86),(R Z5624 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1771,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4863 u12 12) u76 76)⟩,⟨(R u78 Z473 78),(R Z2077 u100 100),Z3718,(R (R Z5206 u86 86) u90 90)⟩,⟨Z971,(R (R Z2344 u110 110) u125 125),(R (R Z4028 u12 12) u76 76),Z5457⟩,⟨Z1379,(R Z2634 u52 52),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z5675 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7463,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1836,(R (R Z3234 u61 61) u64 64),(R (R Z4879 u12 12) u76 76)⟩,⟨(R u94 (R u78 Z686 78) 94),Z2131,Z3801,(R Z5290 u86 86)⟩,⟨(R (R Z1073 u86 86) u93 93),Z2418,(R Z4318 u96 96),Z5489⟩,⟨(R (R Z1470 u30 30) u61 61),(R u116 Z2707 116),(R (R Z4810 u12 12) u76 76),Z5750⟩⟩,⟨⟨⟨(R u71 Z318 71),Z7585,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1923,Z3428,(R (R Z4895 u12 12) u76 76)⟩,⟨(R u65 Z845 65),Z2214,Z3858,(R (R Z5356 u90 90) u100 100)⟩,⟨(R u71 Z1174 71),Z2485,(R (R Z4760 u12 12) u76 76),(R Z5601 u96 96)⟩,⟨(R u28 Z1623 28),Z2830,(R (R (R Z4829 u12 12) u76 76) u96 96),Z5850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6848,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1743,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u71 Z368 71),Z7808,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z2023 71),Z3613,(R Z5123 u96 96)⟩,⟨(R (R Z915 u86 86) u90 90),Z2274,(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z5400 u90 90)⟩,⟨(R u121 Z1277 121),(R u121 Z2551 121),(R (R (R Z4781 u12 12) u76 76) u86 86),(R Z5633 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7207,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1815 u100 100),(R u57 Z3029 57),(R (R Z4867 u12 12) u76 76)⟩,⟨(R Z514 u12 12),Z2083,Z3756,(R (R Z5237 u86 86) u96 96)⟩,⟨(R u28 Z981 28),(R u62 (R u46 Z2351 46) 62),(R (R Z4042 u12 12) u76 76),Z5467⟩,⟨(R (R Z1392 u92 92) u123 123),(R u116 Z2640 116),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z5691 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7505,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1893,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4883 u12 12) u76 76)⟩,⟨(R u7 Z707 7),(R Z2160 u58 58),Z3823,(R (R (R Z5327 u90 90) u93 93) u96 96)⟩,⟨Z1088,Z2430,(R Z4498 u100 100),(R (R Z5511 u93 93) u96 96)⟩,⟨Z1554,(R (R Z2740 u54 54) u61 61),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),Z5772⟩⟩,⟨⟨⟨(R u71 Z325 71),Z7605,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1951,Z3505,(R (R Z4899 u12 12) u76 76)⟩,⟨(R u65 Z853 65),(R Z2238 u123 123),Z3862,(R Z5367 u90 90)⟩,⟨Z1195,(R (R Z2501 u110 110) u128 128),(R (R Z4764 u12 12) u76 76),(R Z5607 u96 96)⟩,⟨(R u65 Z1689 65),Z2855,(R (R (R Z4833 u12 12) u76 76) u96 96),Z6755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14620 ok14620)
