import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s25454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064618414134) (lf 155653) (lf 155653)) (node (lf 99517145063557) (lf 9371810775139363586092) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217785703672605851654) (lf 1035940072535146572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203907735783)) (node (node (lf 112711552868493) (lf 1144037459715145824) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 9371864822732938641460) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 6494001586253917896712) (lf 16040714443) (lf 16040714443)) (lf 140204310388927)) (node (node (lf 12147925139) (lf 7527136358968959959068) (lf 12147925139) (lf 12147925139)) (node (lf 7084346957107568115856) (lf 8855401025763917086774) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14899822746) (lf 7674611229068567592982) (lf 14899822746) (lf 14899822746)) (lf 3522881)) (node (node (lf 2214846487) (lf 8633895973994342301736) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 8634040102376557953088) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608643239) (lf 8781505956480817807402) (lf 128108608643239) (lf 128108608643239)) (lf 819740903416971292))) (node (node (node (lf 1597587) (lf 1144014370239397942) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 8634112148975479734316) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 1053959968602800214) (lf 44535120453641) (lf 44535120453641)) (lf 9372026984762097385646)) (node (node (lf 1302673) (lf 6641584557038233780252) (lf 1302673) (lf 1302673)) (node (lf 11611234445) (lf 1080962874132430900) (lf 11611234445) (lf 11611234445)) (node (lf 132506252353681) (lf 8560172030501967134728) (lf 132506252353681) (lf 132506252353681)) (lf 3260681)) (node (node (lf 10256632915856606773254) (lf 8265060165114212745244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1053942376416755766) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862871) (lf 8781650060673777647638) (lf 140202833862871) (lf 140202833862871)) (lf 3514795)) (node (node (lf 14966841503) (lf 1035920280117641256) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 9371999937318829768768) (lf 106115691405487) (lf 106115691405487)) (node (lf 62129454243913) (lf 7674737351848366751806) (lf 62129454243913) (lf 62129454243913)) (lf 810740301231980584))) (node (node (node (lf 13221666949) (lf 1035933476472012864) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 9371765743541136310324) (lf 3288670245) (lf 3288670245)) (node (lf 12175202411205714526218) (lf 126451891093604) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 679987)) (node (node (lf 2214731785) (lf 8855211860285916020764) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 837769594302578742) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 7010456379322219577356) (lf 52232775720983) (lf 52232775720983)) (lf 3277083)) (node (node (lf 14563942549) (lf 9371954881531346681884) (lf 14563942549) (lf 14563942549)) (node (lf 30239992635415) (lf 963872582892437562) (lf 30239992635415) (lf 30239992635415)) (node (lf 12986944728738332016672) (lf 8781695102167609573408) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375473)) (node (node (lf 106113677893777) (lf 92367030616104) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371810785588751548574) (lf 1080987063388209224) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 131957033582760) (lf 8560199086184591867974) (lf 131957033582760) (lf 131957033582760)) (lf 864785695515344940))) (node (node (node (lf 11342520453) (lf 1008918473160097799) (lf 11342520453) (lf 11342520453)) (node (lf 128104984289445) (lf 9371810779537410097204) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 8559955857719852957704) (lf 112713566560397) (lf 112713566560397)) (lf 17114783975)) (node (node (lf 1543675923) (lf 7084369465202851627036) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 1053942375476953142) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999917878962077846) (lf 8560226080294565445652) (lf 999917878962077846) (lf 999917878962077846)) (lf 3211569)) (node (node (lf 6862900449933387776138) (lf 810740296735686696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705079) (lf 963875879145504832) (lf 8120705079) (lf 8120705079)) (node (lf 15504007331) (lf 8560081975002093977638) (lf 15504007331) (lf 15504007331)) (lf 3187075)) (node (node (lf 12013854883) (lf 819749695013699628) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 1144046255204073544) (lf 5033746499) (lf 5033746499)) (lf 1925293) (lf 1008905281637974068)))) (node (node (node (node (lf 548883) (lf 963870384875814966) (lf 548883) (lf 548883)) (node (lf 774711505958748292) (lf 918828888695078956) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 1008923970986836054) (lf 127008023109831) (lf 127008023109831)) (lf 140203907735727)) (node (node (lf 112711552966797) (lf 1080990363466727526) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 8634040095779488186420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 7674611221371986198536) (lf 1712209) (lf 1712209)) (lf 140204243271870)) (node (node (lf 12147925139) (lf 8633941003393546321948) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497287824) (lf 8486511180285328752694) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 794653) (lf 7305766419586253045782) (lf 794653) (lf 794653)) (lf 3457353)) (node (node (lf 4228112411) (lf 837761897721184296) (lf 4228112411) (lf 4228112411)) (node (lf 104466155454618) (lf 1008911876358930496) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076870068535266394310) (lf 8191246174918057443370) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 918820090991050763))) (node (node (node (lf 1409359877) (lf 102263642062906) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 1144008871808794668) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 1035951066443448416) (lf 48933703852101) (lf 48933703852101)) (lf 1657386792259289136)) (node (node (lf 1433739) (lf 8264898035527627112476) (lf 1433739) (lf 1433739)) (node (lf 11611185293) (lf 8855473082258443518004) (lf 11611185293) (lf 11611185293)) (node (lf 8855446076609906966672) (lf 8560181037701221892104) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3244303)) (node (node (lf 12282159251) (lf 8855355975473992138780) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 8265006138411358617658) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967038159) (lf 8560027928508030550048) (lf 14967038159) (lf 14967038159)) (lf 3457381)) (node (node (lf 53330676293649) (lf 918826689671823400) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691372703) (lf 112156897542216) (lf 106115691372703) (lf 106115691372703)) (node (lf 66528037642341) (lf 7969930293024530235454) (lf 66528037642341) (lf 66528037642341)) (lf 864783491727163403))) (node (node (node (lf 73735) (lf 105562176946240) (lf 73735) (lf 73735)) (node (lf 7046766629) (lf 8633913994989921583156) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 1144042956669141092) (lf 13893198019) (lf 13893198019)) (lf 1859763)) (node (node (lf 5436219409) (lf 6862999529118679597084) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 8265006136212335362102) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 8560036924712169029644) (lf 47834326425623) (lf 47834326425623)) (lf 3277089)) (node (node (lf 118757994446996) (lf 1035913684256079900) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015642742935) (lf 9371954898024021098554) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709958062288) (lf 8560081973902582349860) (lf 123709958062288) (lf 123709958062288)) (lf 3482023)) (node (node (lf 15101075617) (lf 1080956277599633448) (lf 15101075617) (lf 15101075617)) (node (lf 1581121) (lf 128649974808648) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 8560262136579375169606) (lf 61030076604459) (lf 61030076604459)) (lf 94566053412875))) (node (node (node (lf 106507) (lf 112158239719435) (lf 106507) (lf 106507)) (node (lf 1044931881915957412) (lf 98962757976116) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 7305586267904576503816) (lf 1695823) (lf 1695823)) (lf 16577781943)) (node (node (lf 10134659219) (lf 8264961085922410414108) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 7896125297933001785398) (lf 106114751783081) (lf 106114751783081)) (node (lf 1777753) (lf 6125057705276382412822) (lf 1777753) (lf 1777753)) (lf 3424565)) (node (node (lf 15944730714125) (lf 810740298614734888) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606761) (lf 1080969471201968192) (lf 8120606761) (lf 8120606761)) (node (lf 1603338648727339076) (lf 7969849215037097885734) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 8633895976193365557292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1008918473428697164) (lf 13624729795) (lf 13624729795)) (lf 131957100478636) (lf 1035926879402246196)))) (node (node (node (node (lf 1335429) (lf 100062269456395) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 8486511174787770613804) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442438) (lf 9371954913417183887446) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140203773485263)) (node (node (lf 7527046286980775231620) (lf 128651921129578) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 1008905279289163828) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 7305766411889671651336) (lf 62128917192781) (lf 62128917192781)) (lf 3187075)) (node (node (lf 12147925125) (lf 918820090991411228) (lf 12147925125) (lf 12147925125)) (node (lf 3959857203) (lf 9371954895824997842998) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701911) (lf 8781505945485701529622) (lf 69825498701911) (lf 69825498701911)) (lf 3359063)) (node (node (lf 10805829787) (lf 8265006128515753967656) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 1035933474257403968) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 8781587021274110623786) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1035913685262712860))) (node (node (node (lf 9463472261) (lf 105562444988480) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 7527091336166825705524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1144037459110953056) (lf 48933166948361) (lf 48933166948361)) (lf 132507191877809)) (node (node (lf 1695879) (lf 756690507358601244) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1053941276905127988) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 8560226073697495678984) (lf 5839151123) (lf 5839151123)) (lf 3293461)) (node (node (lf 7896026205551422750854) (lf 963856088875843612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148162724) (lf 102261292859450) (lf 12148162724) (lf 12148162724)) (node (lf 17114587295) (lf 7969849211738563002400) (lf 17114587295) (lf 17114587295)) (lf 3424615)) (node (node (lf 10805829789) (lf 8265105207707556298792) (lf 10805829789) (lf 10805829789)) (node (lf 105015911309487) (lf 1035945568885194824) (lf 105015911309487) (lf 105015911309487)) (node (lf 66527500738601) (lf 7674737355146901635140) (lf 66527500738601) (lf 66527500738601)) (lf 1008898684568207400))) (node (node (node (lf 1122439) (lf 117656804573256) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 7527136372163099492404) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1053968764695822438) (lf 1679437) (lf 1679437)) (lf 8121147495)) (node (node (lf 14026940557) (lf 7896017197248293535772) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 8855301946572114755638) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 6272586620770541846548) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260711)) (node (node (lf 1269787) (lf 1144000075715772444) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161174) (lf 102262635266106) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1013431976446263456) (lf 8560181053094384680996) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3252619)) (node (node (lf 2617548835) (lf 7896017206044386557996) (lf 2617548835) (lf 2617548835)) (node (lf 4362477601) (lf 1053968763756265544) (lf 4362477601) (lf 4362477601)) (node (lf 1630361895557480490) (lf 8781695125257353756746) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 864790093561856052))) (node (node (node (lf 1155211) (lf 117656804851798) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 98964100153396) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8559982879317617229832) (lf 7449731147) (lf 7449731147)) (lf 1693419988264484952)) (node (node (lf 12013723795) (lf 819740902141902876) (lf 12013723795) (lf 12013723795)) (node (lf 97318390276241) (lf 8633995060882726027318) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526963769417) (lf 6272640665065582018582) (lf 66526963769417) (lf 66526963769417)) (lf 3211577)) (node (node (lf 88521223397517) (lf 810740299956912168) (lf 88521223397517) (lf 88521223397517)) (node (lf 1405189058732671016) (lf 8265060184905422045248) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1603338648727093284) (lf 8191246172719034187814) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506559)) (node (node (lf 55528894308389) (lf 7084387488397454164012) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1008918474770874444) (lf 1613893) (lf 1613893)) (lf 62129856929871) (lf 1080962875676033076)))) (node (node (node (node (lf 1335431) (lf 100064618807350) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 9371954890327439704108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1144031961552814166) (lf 57729259987013) (lf 57729259987013)) (lf 9372026984762366017742)) (node (node (lf 647215) (lf 131949449314315) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 1008905280631341108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178595533) (lf 8781505937789120135176) (lf 132505178595533) (lf 132505178595533)) (lf 3318163)) (node (node (lf 10537312389) (lf 1035913683047874588) (lf 10537312389) (lf 10537312389)) (node (lf 12550840499) (lf 100063612010550) (lf 12550840499) (lf 12550840499)) (node (lf 15101321431) (lf 8191246163922941165590) (lf 15101321431) (lf 15101321431)) (lf 3178845)) (node (node (lf 12819095707) (lf 8855301938875533361192) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 1144019866924908608) (lf 34638576148511) (lf 34638576148511)) (node (lf 66527500755045) (lf 8781505959779352690736) (lf 66527500755045) (lf 66527500755045)) (lf 85769960259595))) (node (node (node (lf 10000375941) (lf 1008911878976176192) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 8486322028001467220020) (lf 3288670247) (lf 3288670247)) (node (lf 57729796874249) (lf 1080987063925211232) (lf 57729796874249) (lf 57729796874249)) (lf 1085498367650955440)) (node (node (lf 7600842271574581133446) (lf 7527046286976412385308) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 837769591081353270) (lf 7449468971) (lf 7449468971)) (node (lf 1605780) (lf 6272559594774731063308) (lf 1605780) (lf 1605780)) (lf 3277079)) (node (node (lf 10805764233) (lf 8486511165991677591580) (lf 10805764233) (lf 10805764233)) (node (lf 1499191) (lf 8265060181606887161914) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 8560181050895361425440) (lf 1843297) (lf 1843297)) (lf 3441003)) (node (node (lf 123708011454623) (lf 8855446054063609479208) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551833775) (lf 1144031961552699464) (lf 140200551833775) (lf 140200551833775)) (node (lf 62129453998121) (lf 7969930296323065118788) (lf 62129453998121) (lf 62129453998121)) (lf 92367030124555))) (node (node (node (lf 1122313) (lf 131950455947336) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 8486367063997741006900) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 9372026982006338224234) (lf 42336231399437) (lf 42336231399437)) (lf 8523800663)) (node (node (lf 11879587985) (lf 8633886960198017777692) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 963870381587365942) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 8560027921910960783380) (lf 135804250415303) (lf 135804250415303)) (lf 3440941)) (node (node (lf 10537361555) (lf 8264916056523206393896) (lf 10537361555) (lf 10537361555)) (node (lf 4362526773) (lf 1053944575440011322) (lf 4362526773) (lf 4362526773)) (node (lf 7181475939) (lf 8560289139485441769508) (lf 7181475939) (lf 7181475939)) (lf 3449251)) (node (node (lf 11476967587) (lf 8633886968994110799916) (lf 11476967587) (lf 11476967587)) (node (lf 12953567408) (lf 1080992560946430024) (lf 12953567408) (lf 12953567408)) (lf 131407411765419) (lf 98965375221812))) (node (node (node (lf 1155085) (lf 1053965467167572064) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 918833286741590068) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 6125057697579801018376) (lf 14966989007) (lf 14966989007)) (lf 1720444884563509310)) (node (node (lf 10182836931262867980292) (lf 837755299309240348) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751733905) (lf 8265105215404137693238) (lf 106114751733905) (lf 106114751733905)) (node (lf 1843417) (lf 8191102048734865047574) (lf 1843417) (lf 1843417)) (lf 3391803)) (node (node (lf 87971467575436) (lf 7527091329569755938856) (lf 87971467575436) (lf 87971467575436)) (node (lf 1414164371814563866) (lf 918839885153534016) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029808136231) (lf 8191327237512327004198) (lf 61029808136231) (lf 61029808136231)) (lf 756690508365234204)) (node (node (lf 99517145063587) (lf 8265006130714777223212) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758931077) (lf 1080976068271964236) (lf 13758931077) (lf 13758931077)) (lf 69826438291535) (lf 1144013270459334708))))) (node (node (node (node (node (lf 286725) (lf 100064886849590) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 1053936877918814252) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1053954471044661324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192058063)) (node (node (lf 95118293049477) (lf 9060679780) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 8265105214304626065460) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 7010510420318724866056) (lf 14966972615) (lf 14966972615)) (lf 140204310257855)) (node (node (lf 1220755) (lf 7896071240443822080028) (lf 1220755) (lf 1220755)) (node (lf 8855301943827497320616) (lf 963870383869182006) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1654938) (lf 7305703369191469744150) (lf 1654938) (lf 1654938)) (lf 3547567)) (node (node (lf 4228128799) (lf 8855256902879259574312) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 8855401031261475225664) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526599) (lf 7674728333653995716650) (lf 131407143526599) (lf 131407143526599)) (lf 864776899422322716))) (node (node (node (lf 1597603) (lf 864793392096739386) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 1035922480349102124) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745223) (lf 1080981566367072342) (lf 57730333745223) (lf 57730333745223)) (lf 1974385)) (node (node (lf 1433745) (lf 6715371533333206204444) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 98964100382772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670284) (lf 7674737322161552801800) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3293449)) (node (node (lf 10256777031044682629126) (lf 918820092602056732) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 1080963974181027894) (lf 12282388627) (lf 12282388627)) (node (lf 123710025162911) (lf 8781695096670051434518) (lf 123710025162911) (lf 123710025162911)) (lf 3375461)) (node (node (lf 1318945) (lf 1080956277062434856) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 1080969471739166784) (lf 106115691405471) (lf 106115691405471)) (node (lf 66527500755017) (lf 7969885257028256448574) (lf 66527500755017) (lf 66527500755017)) (lf 819747500218302504))) (node (node (node (lf 13221798021) (lf 1053947874981527616) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 837768491569725492) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 1144040757645852772) (lf 13893214411) (lf 13893214411)) (lf 1666396739890462770)) (node (node (lf 3288473609) (lf 774704905868115996) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 864791188845625398) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 6272613637970259607564) (lf 48934106488855) (lf 48934106488855)) (lf 3178785)) (node (node (lf 14563844233) (lf 1053928081826021404) (lf 14563844233) (lf 14563844233)) (node (lf 34638307581975) (lf 9371909862027747311674) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179297) (lf 6494001601647080685604) (lf 123710025179297) (lf 123710025179297)) (lf 3408241)) (node (node (lf 123708011454621) (lf 8855473075661373751336) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751483038) (lf 123153356161096) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638249640) (lf 7969930297422576746566) (lf 15638249640) (lf 15638249640)) (lf 1008900883859898412))) (node (node (node (lf 11342585993) (lf 1008918473160097803) (lf 11342585993) (lf 11342585993)) (node (lf 128104447385737) (lf 918833285130944564) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 6124994647185017716744) (lf 114912724033677) (lf 114912724033677)) (lf 17114783959)) (node (node (lf 1812111379) (lf 819740898920677404) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491159056) (lf 1080963973643829302) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108007568621101206) (lf 8781695095570539806740) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3260721)) (node (node (lf 1286173) (lf 7527082322370501181480) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 1008911876090298432) (lf 8120623145) (lf 8120623145)) (node (lf 15772442819) (lf 7231979452087373643814) (lf 15772442819) (lf 15772442819)) (lf 3219847)) (node (node (lf 15235080355) (lf 7527091331768779194412) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 139646433427528) (lf 13356277955) (lf 13356277955)) (lf 1974477) (lf 98965107015732)))) (node (node (node (node (lf 1106053) (lf 1008906381149601846) (lf 1106053) (lf 1106053)) (node (lf 810740302977712260) (lf 918828890037256236) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963883583311200390) (lf 8486511197877514797142) (lf 963883583311200390) (lf 963883583311200390)) (lf 140203773485287)) (node (node (lf 6346382602072256233604) (lf 126452897874022) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 8855401024664405458996) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843434569) (lf 8560054936911655288840) (lf 62127843434569) (lf 62127843434569)) (lf 140204243140798)) (node (node (lf 10537312389) (lf 8855301932278463594524) (lf 10537312389) (lf 10537312389)) (node (lf 8855301943827363070096) (lf 8634085132875273601078) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 630813) (lf 7674701301061115166742) (lf 630813) (lf 630813)) (lf 3162443)) (node (node (lf 4228112407) (lf 864783492264230952) (lf 4228112407) (lf 4228112407)) (node (lf 104466155389082) (lf 8634085138372831739968) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076870068535266394278) (lf 8560181056392919564330) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1008892087498440732))) (node (node (node (lf 2483101701) (lf 102262634921995) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 6863008549512073887796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 1053965465221365856) (lf 57729796874309) (lf 57729796874309)) (lf 16175194345)) (node (node (lf 1695883) (lf 756690506016423964) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 1035926878395613236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670224) (lf 8560199052099731406856) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3260687)) (node (node (lf 12282224791) (lf 918820093944234012) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 864793389747929146) (lf 1482805) (lf 1482805)) (node (lf 17114587351) (lf 8560036935707285307424) (lf 17114587351) (lf 17114587351)) (lf 3539301)) (node (node (lf 10625612834976808796176) (lf 8486421100596199784488) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117047) (lf 112158239719496) (lf 140200686117047) (lf 140200686117047)) (node (lf 62129454227529) (lf 8560226103384309628990) (lf 62129454227529) (lf 62129454227529)) (lf 864783496760524840))) (node (node (node (lf 188423) (lf 105561169854475) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 8855274923874838855732) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 131949449314404) (lf 15772278987) (lf 15772278987)) (lf 16510632114)) (node (node (lf 9731940489) (lf 7084360458003596869660) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 864791190724673590) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 8560181039900245147660) (lf 52232641372183) (lf 52232641372183)) (lf 3162407)) (node (node (lf 118757323341960) (lf 8855491083462813499420) (lf 118757323341960) (lf 118757323341960)) (node (lf 135801968320663) (lf 1035930175722520634) (lf 135801968320663) (lf 135801968320663)) (node (lf 1013431976446263456) (lf 8781442902787499622436) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359091)) (node (node (lf 123708011454609) (lf 1144006672785539112) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592305) (lf 131948912345160) (lf 4362592305) (lf 4362592305)) (node (lf 1630363545429098570) (lf 8781650087062056714310) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819754097288069172))) (node (node (node (lf 221195) (lf 1008923973335646294) (lf 221195) (lf 221195)) (node (lf 1044928033423917192) (lf 1035926877187407924) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465227) (lf 7674521149379438624776) (lf 5436465227) (lf 5436465227)) (lf 16577650871)) (node (node (lf 10403094675) (lf 819740900799725596) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 8265060179407863906358) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348809) (lf 7010501420816051503126) (lf 53332287348809) (lf 53332287348809)) (lf 3473717)) (node (node (lf 18143888187405) (lf 8486313014205142695976) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705065) (lf 105561169920064) (lf 8120705065) (lf 8120705065)) (node (lf 1603338648727339044) (lf 8191210143922015158310) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408255)) (node (node (lf 1351717) (lf 8855256905078282829868) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 8486511192379956658252) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 1053941277911760948)))) (node (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 8634085127377715462188) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 1035945568885309526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773485231)) (node (node (lf 253969) (lf 128650914381835) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 8486511179185817124916) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 7674701293364533772296) (lf 62128917192777) (lf 62128917192777)) (lf 3219847)) (node (node (lf 1220741) (lf 963856087936204828) (lf 1220741) (lf 1220741)) (node (lf 3959873587) (lf 1035927976699265078) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701903) (lf 7674728322658879438870) (lf 69825498701903) (lf 69825498701903)) (lf 3408215)) (node (node (lf 12819112095) (lf 864783494143279144) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 1053947873035321408) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 8781695107665167712298) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080949681804935196))) (node (node (node (lf 10000343173) (lf 918839886160166976) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 7896026217641687826484) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1035951067651424352) (lf 57729259970569) (lf 57729259970569)) (lf 16175145169)) (node (node (lf 1433759) (lf 6641602571436743295004) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 9371999930721760002100) (lf 7449485359) (lf 7449485359)) (node (lf 14564237461) (lf 8560262102494514708488) (lf 14564237461) (lf 14564237461)) (lf 3162391)) (node (node (lf 10805764245) (lf 963856090218020892) (lf 10805764245) (lf 10805764245)) (node (lf 12148162708) (lf 1080966172667084858) (lf 12148162708) (lf 12148162708)) (node (lf 140202699579599) (lf 7674737335355692335136) (lf 140202699579599) (lf 140202699579599)) (lf 3457383)) (node (node (lf 106113677910173) (lf 8855401018067335692328) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911309471) (lf 1053959967663112264) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139051561) (lf 7969885260326791331908) (lf 57731139051561) (lf 57731139051561)) (lf 92365687947275))) (node (node (node (lf 1237127) (lf 123154362794056) (lf 1237127) (lf 1237127)) (node (lf 7046766601) (lf 7896071253637961613364) (lf 7046766601) (lf 7046766601)) (node (lf 44535388921925) (lf 1080990362460094566) (lf 44535388921925) (lf 44535388921925)) (lf 8121147479)) (node (node (lf 10805715081) (lf 8264952078723155656732) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 864791192066850870) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 7010456383720266088468) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3309863)) (node (node (lf 10404098780955983101962) (lf 6641602578033813061672) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1107986125593821334) (lf 1144016568390025274) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709555343520) (lf 8560199067492894195748) (lf 123709555343520) (lf 123709555343520)) (lf 3375481)) (node (node (lf 2885984291) (lf 8264952087519248678956) (lf 2885984291) (lf 2885984291)) (node (lf 1441187619047604256) (lf 1080990361923141704) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040943787) (lf 8560262142076933308496) (lf 16040943787) (lf 16040943787)) (lf 864790088797028363))) (node (node (node (lf 1269899) (lf 1144031962157006934) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 1144013269854912564) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 7305631303900850290696) (lf 6375989319) (lf 6375989319)) (lf 2089087)) (node (node (lf 12013756563) (lf 9371765730346996776988) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833321) (lf 8855355989767643299894) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272279) (lf 7010510428015306260502) (lf 15101272279) (lf 15101272279)) (lf 3277113)) (node (node (lf 86322065875085) (lf 9371756729744811786280) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 918839883811356736) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 8560181054193896308774) (lf 1892455) (lf 1892455)) (lf 3539327)) (node (node (lf 55528894341157) (lf 837764096744439852) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 9371954907919625748556) (lf 55530236715075) (lf 55530236715075)) (lf 69826572574823) (lf 98965107179572)))) (node (node (node (node (lf 1597575) (lf 100063611633675) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1035922479141126188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 40136939708425) (lf 1035945570093285462) (lf 40136939708425) (lf 40136939708425)) (lf 9372026984762366017710)) (node (node (lf 81605370723245044590002182) (lf 139647037456504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 9371954894725486215220) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132506252353743) (lf 7305793433487435923464) (lf 132506252353743) (lf 132506252353743)) (lf 3482023)) (node (node (lf 12147990677) (lf 1080949679992668188) (lf 12147990677) (lf 12147990677)) (node (lf 12148170915) (lf 1144014369366769718) (lf 12148170915) (lf 12148170915)) (node (lf 15101321423) (lf 8191291199919214952470) (lf 15101321423) (lf 15101321423)) (lf 3195229)) (node (node (lf 14966579355) (lf 864783495485456424) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 8634112159970596012096) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498697) (lf 8560181059691454447664) (lf 57731273498697) (lf 57731273498697)) (lf 85771236081692))) (node (node (node (lf 11074117765) (lf 105559827677191) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 8633895980591412068404) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 1144037459111116896) (lf 57730333745161) (lf 57730333745161)) (lf 974947)) (node (node (lf 1187857) (lf 8264916049926136627228) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 8264979114614571089974) (lf 4228243495) (lf 4228243495)) (node (lf 14497120404) (lf 7010429357724455305228) (lf 14497120404) (lf 14497120404)) (lf 3293463)) (node (node (lf 14563942551) (lf 8634085118581622439964) (lf 14563942551) (lf 14563942551)) (node (lf 4228309031) (lf 918836585276473402) (lf 4228309031) (lf 4228309031)) (node (lf 53332690018385) (lf 7969930276531855818784) (lf 53332690018385) (lf 53332690018385)) (lf 3457387)) (node (node (lf 10805813393) (lf 1008898683561574440) (lf 10805813393) (lf 10805813393)) (node (lf 140200551833759) (lf 123152013983816) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500509225) (lf 8560226106682844512324) (lf 66527500509225) (lf 66527500509225)) (lf 819749693805658119))) (node (node (node (lf 9740061023700435124228) (lf 9060679752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824393) (lf 8633941016587685855284) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 1144042956669255786) (lf 114912724082885) (lf 114912724082885)) (lf 8523800631)) (node (node (lf 14027071633) (lf 8855247889082935050268) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 1008906378532159542) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 8560036929110215540756) (lf 119311441649815) (lf 119311441649815)) (lf 3457325)) (node (node (lf 12550643867) (lf 774711502937882664) (lf 12550643867) (lf 12550643867)) (node (lf 3691421737) (lf 1080966173204283450) (lf 3691421737) (lf 3691421737)) (node (lf 7181492323) (lf 8781695104366632828964) (lf 7181492323) (lf 7181492323)) (lf 3473785)) (node (node (lf 12013838499) (lf 810742498980167724) (lf 12013838499) (lf 12013838499)) (node (lf 12953567392) (lf 128650914381896) (lf 12953567392) (lf 12953567392)) (lf 1071985919098699946) (lf 918833289090400308))) (node (node (node (lf 42334217805837) (lf 1080987064931844192) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 8486421107193269551156) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 6493992579054663139336) (lf 16040730831) (lf 16040730831)) (lf 1720444884026638398)) (node (node (lf 1243008891726479364) (lf 8855274910680699322396) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 132504104607913) (lf 963870382527004726) (lf 132504104607913) (lf 132504104607913)) (node (lf 14966939803) (lf 8560036930209727168534) (lf 14966939803) (lf 14966939803)) (lf 3440955)) (node (node (lf 86321998758028) (lf 7896026211044618059816) (lf 86321998758028) (lf 86321998758028)) (node (lf 1414162721943142426) (lf 8265105220901695832128) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214782563847118798918) (lf 8560262118987189125158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 810733703893778460)) (node (node (lf 99517413499043) (lf 864785693166534700) (lf 99517413499043) (lf 99517413499043)) (node (lf 112163408068740) (lf 112158239916108) (lf 112163408068740) (lf 112163408068740)) (lf 69826438291503) (lf 1144013270727770164))))) (node (node (node (node (node (lf 548871) (lf 918834388602028086) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 94566053642284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 1080976068808933452) (lf 127007486173379) (lf 127007486173379)) (lf 132507192058031)) (node (node (lf 112710479093893) (lf 8053882891) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 963869283015376948) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 8191102041038283653128) (lf 16040714439) (lf 16040714439)) (lf 140203773386943)) (node (node (lf 99516339626131) (lf 8265006121918684200988) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855234388183685070992) (lf 9371909859828724056118) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14899822746) (lf 8560081966206000955414) (lf 14899822746) (lf 14899822746)) (lf 3162439)) (node (node (lf 6375612447) (lf 819747499211669544) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 963875881427320896) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143526567) (lf 8560172049193664806954) (lf 131407143526567) (lf 131407143526567)) (lf 85771235688476))) (node (node (node (lf 7158066364012550996100) (lf 1008908580172857402) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1053936878858616876) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 9372026971011221946454) (lf 48933166964745) (lf 48933166964745)) (lf 1657386792662138960)) (node (node (lf 1695889) (lf 7084306414808068325404) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 1144013269855141940) (lf 11879686309) (lf 11879686309)) (node (lf 1008921229322190992) (lf 7969885227341442498568) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162383)) (node (node (lf 10256777044238822162438) (lf 8486421093999130017820) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 1144014369366933558) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862863) (lf 6272613645666841002010) (lf 140202833862863) (lf 140202833862863)) (lf 3391845)) (node (node (lf 53330676293663) (lf 92367030386728) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117051) (lf 1144019866925072448) (lf 140200686117051) (lf 140200686117051)) (node (lf 66527500754985) (lf 8560181067388035842110) (lf 66527500754985) (lf 66527500754985)) (lf 819747494782369803))) (node (node (node (lf 7231862348606289805445) (lf 1053947875249963072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 8264979113515059462196) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980291) (lf 1080992560946430052) (lf 13758980291) (lf 13758980291)) (lf 2023651)) (node (node (lf 3288604689) (lf 9371720694350722990108) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 7527136373262611120182) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 7010483400919983849484) (lf 52232641470535) (lf 52232641470535)) (lf 3211553)) (node (node (lf 14563942537) (lf 1080949679992897564) (lf 14563942537) (lf 14563942537)) (node (lf 105015642841255) (lf 1008908577824047162) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025113761) (lf 7010510435711887654948) (lf 123710025113761) (lf 123710025113761)) (lf 3441009)) (node (node (lf 12953329809) (lf 1035920281325846568) (lf 12953329809) (lf 12953329809)) (node (lf 9371810785588483047582) (lf 1144037459110920264) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131957033582760) (lf 8560226107782356140102) (lf 131957033582760) (lf 131957033582760)) (lf 1080958477897957420))) (node (node (node (lf 756683911430455428) (lf 1008918476045942860) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104984289417) (lf 963869282075738164) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758931085) (lf 7010438362724686807048) (lf 13758931085) (lf 13758931085)) (lf 17114783927)) (node (node (lf 1812127763) (lf 7527091322972686172188) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 100063611781174) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108004270018969750) (lf 7305604289999667413014) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3375413)) (node (node (lf 18143888236565) (lf 7896017203845363302440) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362510377) (lf 105559827742784) (lf 4362510377) (lf 4362510377)) (node (lf 15772442787) (lf 7305766428382346068006) (lf 15772442787) (lf 15772442787)) (lf 3416479)) (node (node (lf 12013887651) (lf 8264961094718503436332) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 8265105227498765598796) (lf 13624713411) (lf 13624713411)) (lf 1974445) (lf 98962757812235)))) (node (node (node (node (lf 1138821) (lf 1008906381418037302) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 8634040091381441675308) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035941177349128326) (lf 8634085150467459645526) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411994831)) (node (node (lf 7526974222789667537028) (lf 1144040758250029158) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 963869284357554228) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 8560081958509419560968) (lf 53331750395977) (lf 53331750395977)) (lf 140203706269886)) (node (node (lf 12147990677) (lf 864776898415689756) (lf 12147990677) (lf 12147990677)) (node (lf 1466419) (lf 8855446061760190873654) (lf 1466419) (lf 1466419)) (node (lf 191321466306588) (lf 8191210135125922136086) (lf 191321466306588) (lf 191321466306588)) (lf 3195211)) (node (node (lf 6375596055) (lf 7527136365566029725736) (lf 6375596055) (lf 6375596055)) (node (lf 102816283967642) (lf 8855446067257749012544) (lf 102816283967642) (lf 102816283967642)) (node (lf 8781695141208057757862) (lf 7969930282029413957674) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1008892087766876188))) (node (node (node (lf 4630585349) (lf 1144016568994218042) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 7084369478396991160372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 1080987063388242016) (lf 44535120437257) (lf 44535120437257)) (lf 16175194289)) (node (node (lf 1302663) (lf 8486258964412544385052) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 9371981916323250487348) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 7969930263337716285448) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195157)) (node (node (lf 14429905047) (lf 9371864809538799108124) (lf 14429905047) (lf 14429905047)) (node (lf 3557072917) (lf 8633941019886220738618) (lf 3557072917) (lf 3557072917)) (node (lf 14967038111) (lf 7674611234566125731872) (lf 14967038111) (lf 14967038111)) (lf 3359079)) (node (node (lf 87046201075363972919820304) (lf 8855355982071061905448) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117039) (lf 1008923970718318664) (lf 140200686117039) (lf 140200686117039)) (node (lf 62129454227497) (lf 8781587032269226901566) (lf 62129454227497) (lf 62129454227497)) (lf 92368037019688))) (node (node (node (lf 319495) (lf 105562445381696) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 837768494790950964) (lf 3288670217) (lf 3288670217)) (node (lf 15772246211) (lf 1144046255204073572) (lf 15772246211) (lf 15772246211)) (lf 2023543)) (node (node (lf 10805715085) (lf 810733699665920028) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 8486367065097252634678) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 8781695091172493295628) (lf 65426780905495) (lf 65426780905495)) (lf 3211559)) (node (node (lf 118757994446984) (lf 1053928082765594652) (lf 118757994446984) (lf 118757994446984)) (node (lf 855784546461073558) (lf 1053944574500438074) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709958062240) (lf 8560145024297365651492) (lf 123709958062240) (lf 123709958062240)) (lf 3391859)) (node (node (lf 8265006124671624773776) (lf 7084360466799689891884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592289) (lf 8053882952) (lf 4362592289) (lf 4362592289)) (node (lf 1630363545429098538) (lf 8781695123058330501190) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819754091852234763))) (node (node (node (lf 352267) (lf 1035945571099918422) (lf 352267) (lf 352267)) (node (lf 1044931881915957384) (lf 1053941275965325364) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6376005711) (lf 8191029983444245594120) (lf 6376005711) (lf 6376005711)) (lf 1144050110474928310)) (node (node (lf 12013707411) (lf 8633895967397272535068) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 918834386253217846) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 7305649325995941199894) (lf 66526963769431) (lf 66526963769431)) (lf 3522869)) (node (node (lf 2214830093) (lf 8633886966795087544360) (lf 2214830093) (lf 2214830093)) (node (lf 1405158271735988264) (lf 1144019866924679232) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 13134550210374361710628) (lf 8560145025396877279270) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3441023)) (node (node (lf 29140078370853) (lf 819749698234925100) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 8634085144969901506636) (lf 15235375299) (lf 15235375299)) (lf 62129856929895) (lf 1053941275965161483)))) (node (node (node (node (lf 1138823) (lf 1053942377691824182) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 8855446056262632734764) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 1080981565830103126) (lf 44535120453701) (lf 44535120453701)) (lf 140203773452495)) (node (node (lf 385041) (lf 128652189565034) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 8634085131775761973300) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843385361) (lf 7969849198544423469064) (lf 62127843385361) (lf 62127843385361)) (lf 3252619)) (node (node (lf 1482901) (lf 1008892084880998428) (lf 1482901) (lf 1482901)) (node (lf 3959840787) (lf 1053942375477182518) (lf 3959840787) (lf 3959840787)) (node (lf 69825364418639) (lf 7674737329858134196246) (lf 69825364418639) (lf 69825364418639)) (lf 3424599)) (node (node (lf 14966595743) (lf 8486367057400671240232) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956091) (lf 1080969471202197568) (lf 69823350956091) (lf 69823350956091)) (node (lf 1908841) (lf 7969849220534656024624) (lf 1908841) (lf 1908841)) (lf 85769960259591))) (node (node (node (lf 11074084997) (lf 963875882433953856) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 8264961099116549947444) (lf 2751782949) (lf 2751782949)) (node (lf 57730333810761) (lf 8855491120846208843872) (lf 57730333810761) (lf 57730333810761)) (lf 16175145137)) (node (node (lf 1695903) (lf 6715389547731715719196) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1080962874669400116) (lf 3154468903) (lf 3154468903)) (node (lf 1769668) (lf 8560289124092278980616) (lf 1769668) (lf 1769668)) (lf 3211543)) (node (node (lf 10134659209) (lf 9371909845535072895004) (lf 10134659209) (lf 10134659209)) (node (lf 99517749035156) (lf 102262635036730) (lf 99517749035156) (lf 99517749035156)) (node (lf 140202699579551) (lf 7969885240535582031904) (lf 140202699579551) (lf 140202699579551)) (lf 3359083)) (node (node (lf 12953329823) (lf 963862687287787560) (lf 12953329823) (lf 12953329823)) (node (lf 140200551866551) (lf 1080981565829988424) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642313) (lf 8560181070686570725444) (lf 66528037642313) (lf 66528037642313)) (lf 1035920282332479528))) (node (node (node (lf 1368199) (lf 123154631229512) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 8265006135112823734324) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448843) (lf 1144040757646000230) (lf 5436448843) (lf 5436448843)) (lf 8121147447)) (node (node (lf 11879456905) (lf 810733701544968220) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688749) (lf 9371810780636921724982) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 6272613642368306118676) (lf 122610110881991) (lf 122610110881991)) (lf 3195179)) (node (node (lf 102815008792731) (lf 6715389554328785485864) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974220062870) (lf 1035930176930496570) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1859683) (lf 8560226089090658467876) (lf 1859683) (lf 1859683)) (lf 3408249)) (node (node (lf 2886000675) (lf 810742497637990444) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 126451891093576) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411962059) (lf 8781695128555888640080) (lf 131407411962059) (lf 131407411962059)) (lf 864790093830291508))) (node (node (node (lf 1400971) (lf 123154362826848) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 7896125296833490157620) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 7674566185375712411656) (lf 14027448523) (lf 14027448523)) (lf 1720444884563640414)) (node (node (lf 801725406134829203) (lf 7527109337371195686940) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 106114751766673) (lf 918834387595395126) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777879) (lf 7305658333195195957270) (lf 1777879) (lf 1777879)) (lf 3309881)) (node (node (lf 720662262378037388) (lf 7084369471799921393704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629418) (lf 8486421113790339317824) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273252903) (lf 8191291208715307974694) (lf 57731273252903) (lf 57731273252903)) (lf 98965106622475)) (node (node (lf 55528357404677) (lf 9371783753541599313964) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530505183301) (lf 1035940071327170636) (lf 55530505183301) (lf 55530505183301)) (lf 69826572574799) (lf 98964099989515)))) (node (node (node (node (lf 1597579) (lf 100064887242806) (lf 1597579) (lf 1597579)) (node (lf 100616656707747) (lf 94566053871660) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933703852103) (lf 9371981935014948159574) (lf 48933703852103) (lf 48933703852103)) (lf 8855513644349823500462)) (node (node (lf 1187979) (lf 139646433427467) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 1035926877187637300) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 7674728314962298044424) (lf 132506252353741) (lf 132506252353741)) (lf 3178761)) (node (node (lf 12147925125) (lf 85769960620060) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 8855473083357955145782) (lf 12148170899) (lf 12148170899)) (node (lf 17114603743) (lf 8191327228716233981974) (lf 17114603743) (lf 17114603743)) (lf 3318163)) (node (node (lf 12819095703) (lf 9371810772940340330536) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705567) (lf 1035933475465379904) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273498665) (lf 8560262124484747264048) (lf 57731273498665) (lf 57731273498665)) (lf 1144000076319801372))) (node (node (node (lf 13221601413) (lf 105562176782400) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 8855256909476329340980) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527527676485877828) (lf 1053968763756265572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 974899)) (node (node (lf 1140957193) (lf 774704904525938716) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 837769592960401462) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 7305586270103599759372) (lf 1761367) (lf 1761367)) (lf 3195163)) (node (node (lf 14563860617) (lf 8855446047466539712540) (lf 14563860617) (lf 14563860617)) (node (lf 4228309015) (lf 918836586618650682) (lf 4228309015) (lf 4228309015)) (node (lf 53332689952801) (lf 8560226086891635212320) (lf 53332689952801) (lf 53332689952801)) (lf 3539307)) (node (node (lf 12953329821) (lf 1035920280117870632) (lf 12953329821) (lf 12953329821)) (node (lf 7084410014100092207262) (lf 1035951066443415624) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 132506789404841) (lf 8560262135479863541828) (lf 132506789404841) (lf 132506789404841)) (lf 819749699241558060))) (node (node (node (lf 9740205152082650513412) (lf 9329115208) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128104984289447) (lf 8855301945472603127860) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027432139) (lf 1144046255204139120) (lf 14027432139) (lf 14027432139)) (lf 7986798679)) (node (node (lf 14027202705) (lf 810733702887145500) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 100062269603894) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 7674611227969055965204) (lf 135804653068487) (lf 135804653068487)) (lf 3522861)) (node (node (lf 12550660251) (lf 6715425583125804515368) (lf 12550660251) (lf 12550660251)) (node (lf 8120623157) (lf 1144016568390189114) (lf 8120623157) (lf 8120623157)) (node (lf 15772475619) (lf 7305676356389798494246) (lf 15772475619) (lf 15772475619)) (lf 3506553)) (node (node (lf 15235063971) (lf 6863008545114027376684) (lf 15235063971) (lf 15235063971)) (node (lf 106115624206496) (lf 1144042956669141064) (lf 106115624206496) (lf 106115624206496)) (lf 1974507) (lf 918833289358835764))) (node (node (node (lf 95118293082253) (lf 123154362990688) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 8633995059783214399540) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 8560027915313891016712) (lf 13893198023) (lf 13893198023)) (lf 14093884494345342271550)) (node (node (lf 1243022086335799300) (lf 837755300651417628) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 132503030800529) (lf 8486466144289054965814) (lf 132503030800529) (lf 132503030800529)) (node (lf 1818826) (lf 8781397859094644441110) (lf 1818826) (lf 1818826)) (lf 3473723)) (node (node (lf 87971467526284) (lf 8264961092519480180776) (lf 87971467526284) (lf 87971467526284)) (node (lf 11584834533905444192282) (lf 963875880085143616) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 108203214782563847118798886) (lf 8560289140584953397286) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 810733704162213916)) (node (node (lf 99517413531813) (lf 8486367059599694495788) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1144026463994675276) (lf 1630279) (lf 1630279)) (lf 132507192090855) (lf 864791193073483830))))) (node (node (node (node (node (lf 286739) (lf 918834388870463542) (lf 286739) (lf 286739)) (node (lf 810742502202319010) (lf 8265060173910305767468) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127008023044291) (lf 1144026463994839116) (lf 127008023044291) (lf 127008023044291)) (lf 140203907735759)) (node (node (lf 112711552835717) (lf 9329115236) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 8486466143189543338036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 8560036922513145774088) (lf 16040845519) (lf 16040845519)) (lf 140204243271902)) (node (node (lf 10537312403) (lf 864776897073512476) (lf 10537312403) (lf 10537312403)) (node (lf 8855301943827497320592) (lf 1008906378800791606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 794701) (lf 7231979443291280621590) (lf 794701) (lf 794701)) (lf 3293511)) (node (node (lf 2080595991) (lf 9371765736944066543656) (lf 2080595991) (lf 2080595991)) (node (lf 104466155454634) (lf 9371909865326282195008) (lf 104466155454634) (lf 104466155454634)) (node (lf 135805726941351) (lf 7674737340853250474026) (lf 135805726941351) (lf 135805726941351)) (lf 918820090991050759))) (node (node (node (lf 872488965) (lf 1080966174479351866) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 1080958476622889004) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1144031961552978006) (lf 57729259986953) (lf 57729259986953)) (lf 1657386792662138928)) (node (node (lf 1302667) (lf 7527028272577902870556) (lf 1302667) (lf 1302667)) (node (lf 11879686285) (lf 8634112153373526245428) (lf 11879686285) (lf 11879686285)) (node (lf 1080978823360118928) (lf 8191246156226359771144) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211535)) (node (node (lf 10256777044239291965446) (lf 8633995046589074866204) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 864793387868880954) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862815) (lf 7010483408616565243930) (lf 140202833862815) (lf 140202833862815)) (lf 3424613)) (node (node (lf 53330676293661) (lf 8265060171711282511912) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372719) (lf 1008918473160097864) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273269289) (lf 8781541996272953114686) (lf 57731273269289) (lf 57731273269289)) (lf 864783496492089384))) (node (node (node (lf 1105927) (lf 1080969472745799744) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 837768493448773684) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 128650914381924) (lf 15772262603) (lf 15772262603)) (lf 2023603)) (node (node (lf 5436088337) (lf 6715425576528734748700) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 7896071254737473241142) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470487) (lf 8560027917512914272268) (lf 52232641470487) (lf 52232641470487)) (lf 3244321)) (node (node (lf 87970997764232) (lf 85769960849436) (lf 87970997764232) (lf 87970997764232)) (node (lf 100617327796375) (lf 1008908579166224442) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622460577) (lf 8560036937906308562980) (lf 123709622460577) (lf 123709622460577)) (lf 3457393)) (node (node (lf 15100813457) (lf 1053934679835361320) (lf 15100813457) (lf 15100813457)) (node (lf 9371806279240076607646) (lf 126450683117640) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16108036264) (lf 8191327255104513048646) (lf 16108036264) (lf 16108036264)) (lf 94567060668460))) (node (node (node (lf 1138699) (lf 112159246712908) (lf 1138699) (lf 1138699)) (node (lf 792726454291169416) (lf 1008905279020531764) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 936861435992506508) (lf 7231799291609604079624) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577781975)) (node (node (lf 3422740499) (lf 7896026204447548293148) (lf 3422740499) (lf 3422740499)) (node (lf 106114751783085) (lf 1144014369366540342) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553853078) (lf 7305631311597431685142) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391797)) (node (node (lf 18143888236557) (lf 8264952085320225423400) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705077) (lf 1035933474257174592) (lf 8120705077) (lf 8120705077)) (node (lf 1053968771877191842) (lf 7674701309857208188966) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3359103)) (node (node (lf 15235113123) (lf 819749696892747820) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 963882478497087564) (lf 15235326147) (lf 15235326147)) (lf 1679533) (lf 98965375451188)))) (node (node (node (node (lf 1204357) (lf 100064618643510) (lf 1204357) (lf 1204357)) (node (lf 810742502202318980) (lf 963864886311043116) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035945575395639430) (lf 1008923972329013334) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407411994799)) (node (node (lf 7527046280383705464964) (lf 1080992562758418538) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 9371909858729212428340) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418185) (lf 8781442887394336833544) (lf 62127843418185) (lf 62127843418185)) (lf 1148553160883421374)) (node (node (lf 1286293) (lf 9371810766343270563868) (lf 1286293) (lf 1286293)) (node (lf 3691421747) (lf 1008906380142968886) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 8560145016600784257046) (lf 1826911) (lf 1826911)) (lf 3260747)) (node (node (lf 6375858207) (lf 7896071247040891846696) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 1008911877701107776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076843046387410583718) (lf 8191291210914331230250) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85770967482396))) (node (node (node (lf 1409392645) (lf 105562176553024) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447494) (lf 819754093060210740) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 57730333745221) (lf 123153356193888) (lf 57730333745221) (lf 57730333745221)) (lf 132507192074449)) (node (node (lf 1433735) (lf 8855193845887406506012) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8855491096656953032756) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 8191291192222633558024) (lf 5839151171) (lf 5839151171)) (lf 3227925)) (node (node (lf 118209782210711) (lf 8265105201110486532124) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 864793391090106426) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17114587343) (lf 7969786161343779700768) (lf 17114587343) (lf 17114587343)) (lf 3408231)) (node (node (lf 10625756967207516225552) (lf 918826691014000680) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117023) (lf 117654455763016) (lf 140200686117023) (lf 140200686117023)) (node (lf 66527500738633) (lf 8781695118660283990078) (lf 66527500738633) (lf 66527500738633)) (lf 963862688294420520))) (node (node (node (lf 581639) (lf 1144019867529101376) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 864790089333997620) (lf 7046832169) (lf 7046832169)) (node (lf 8634004080183119200394) (lf 139646433427556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523817079)) (node (node (lf 11879456909) (lf 7527082315773431414812) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8633941017687197483062) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 7305586274501646270484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 118757994430600) (lf 1080949680529866780) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974220161190) (lf 1080966172667314234) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709957996704) (lf 8560172045895129923620) (lf 123709957996704) (lf 123709957996704)) (lf 3424627)) (node (node (lf 1335331) (lf 810742495758942252) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 139646433263688) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545428901930) (lf 8560226109981379395658) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 837768495797583924))) (node (node (node (lf 614411) (lf 1080981567373705302) (lf 614411) (lf 614411)) (node (lf 1044931881915941000) (lf 1080962874132201524) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302214727) (lf 8559964864919107715080) (lf 5302214727) (lf 5302214727)) (lf 8121147481)) (node (node (lf 10403111059) (lf 8855256896282189807644) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 8486421108292781178934) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882121) (lf 8560027923010472411158) (lf 66526426882121) (lf 66526426882121)) (lf 3178809)) (node (node (lf 88521223397525) (lf 8855247895680004816936) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405189058061565992) (lf 7896125303430559924288) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1603336999258325028) (lf 7969885243834116915238) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473791)) (node (node (lf 55528357437477) (lf 9371765739143089799212) (lf 55528357437477) (lf 55528357437477)) (node (lf 1017924579749298371) (lf 8855446073854818779212) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 69826572574827) (lf 1053941278180196404)))) (node (node (node (node (lf 1204359) (lf 1080963975187660854) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1008900882584829996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 117655798054998) (lf 48933166964805) (lf 48933166964805)) (lf 140203773452463)) (node (node (lf 385055) (lf 131950456012912) (lf 385055) (lf 385055)) (node (lf 11068262641749675245580) (lf 8855446060660679245876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085573325) (lf 8560145008904202862600) (lf 123709085573325) (lf 123709085573325)) (lf 3285391)) (node (node (lf 99516339626117) (lf 85768618442780) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 1080963973644058678) (lf 12282405043) (lf 12282405043)) (node (lf 69825364418591) (lf 7969885235038023893014) (lf 69825364418591) (lf 69825364418591)) (lf 3490135)) (node (node (lf 10671579287) (lf 8633941009990616088616) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 105561170149440) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129454243941) (lf 8560145030894435418160) (lf 62129454243941) (lf 62129454243941)) (lf 85770967646236))) (node (node (node (lf 13221568645) (lf 1008911878707740736) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 819754094939258932) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1053965466160939104) (lf 48933703852041) (lf 48933703852041)) (lf 16174948529)) (node (node (lf 1695919) (lf 7084324429206577840156) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1144013269855305780) (lf 4228243499) (lf 4228243499)) (node (lf 1769620) (lf 8781695088973470040072) (lf 1769620) (lf 1769620)) (lf 3227927)) (node (node (lf 14563860629) (lf 1008892085149630492) (lf 14563860629) (lf 14563860629)) (node (lf 12148048020) (lf 1144016568389795898) (lf 12148048020) (lf 12148048020)) (node (lf 9371954918370892693662) (lf 8191246169420499304480) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3391851)) (node (node (lf 15100813471) (lf 1008898682219397160) (lf 15100813471) (lf 15100813471)) (node (lf 140200551866543) (lf 117655797940296) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642281) (lf 8560199085085080240196) (lf 66528037642281) (lf 66528037642281)) (lf 92368037412904))) (node (node (node (lf 1630343) (lf 126452897726536) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 864790091213045812) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 1080992561483350122) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679)) (node (node (lf 14026940553) (lf 8486313007608072929308) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605737) (lf 918834384642572342) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 7010483405318030360596) (lf 122610110881943) (lf 122610110881943)) (lf 3375405)) (node (node (lf 10671595675) (lf 7084324435803647606824) (lf 10671595675) (lf 10671595675)) (node (lf 9076653868811560468630) (lf 9371981919621785370682) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 8560262117887677497380) (lf 6913040483) (lf 6913040483)) (lf 3424633)) (node (node (lf 11208532131) (lf 8486313016404165951532) (lf 11208532131) (lf 11208532131)) (node (lf 106115624206496) (lf 1144040757645852744) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407411962027) (lf 8781695132953935151192) (lf 131407411962027) (lf 131407411962027)) (lf 98965106786356))) (node (node (node (lf 1663115) (lf 1035951068658057312) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 8265060178308352278580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 8560009900915381501960) (lf 14027448519) (lf 14027448519)) (lf 1720444884563640382)) (node (node (lf 1220629) (lf 8264979100320919928860) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 9371864823832450269238) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272279) (lf 7674593214670058078230) (lf 15101272279) (lf 15101272279)) (lf 3359035)) (node (node (lf 87971467575444) (lf 819747495990444072) (lf 87971467575444) (lf 87971467575444)) (node (lf 1414164371814629402) (lf 8633995066380284166208) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 56631493189671) (lf 8560226090190170095654) (lf 56631493189671) (lf 56631493189671)) (lf 123154362793995)) (node (node (lf 95119098552483) (lf 864785691287486508) (lf 95119098552483) (lf 95119098552483)) (node (lf 13758931139) (lf 1053954470105088076) (lf 13758931139) (lf 13758931139)) (lf 69826438324327) (lf 98965375615028)))) (node (node (node (node (lf 1335443) (lf 1144014369970962486) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 1144008871808630828) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 8855491115348650704982) (lf 57729796874311) (lf 57729796874311)) (lf 9372026984762365821102)) (node (node (lf 1187975) (lf 6346436651858344083484) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1053941275965554740) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 7969876220142187741192) (lf 123709085556881) (lf 123709085556881)) (lf 3227913)) (node (node (lf 1237015) (lf 7896125283639350624284) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 1035927977907241014) (lf 12550856883) (lf 12550856883)) (node (lf 15101321375) (lf 8560262110191096102934) (lf 15101321375) (lf 15101321375)) (lf 3490145)) (node (node (lf 14966579351) (lf 92365688209448) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 1053947873974894656) (lf 106115691405495) (lf 106115691405495)) (node (lf 66528037642343) (lf 8781695110963702595632) (lf 66528037642343) (lf 66528037642343)) (lf 810740300963545128))) (node (node (node (lf 11074183301) (lf 105559827677195) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 819754096281436212) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1080990361923141732) (lf 1663051) (lf 1663051)) (lf 811059)) (node (node (lf 2214731789) (lf 8633850931400998748188) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8633913996089433210934) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 6272586616372495335436) (lf 52232775721031) (lf 52232775721031)) (lf 3244315)) (node (node (lf 10805747849) (lf 1008892086491807772) (lf 10805747849) (lf 10805747849)) (node (lf 3691307031) (lf 9371864826031473524794) (lf 3691307031) (lf 3691307031)) (node (lf 6510223393) (lf 8560262115688654241824) (lf 6510223393) (lf 6510223393)) (lf 3285391)) (node (node (lf 15100813469) (lf 1080956277062664232) (lf 15100813469) (lf 15100813469)) (node (lf 9371810785588751548590) (lf 1053965465221333064) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16108036326) (lf 8781695121958818873412) (lf 16108036326) (lf 16108036326)) (lf 819749693805658123))) (node (node (node (lf 9740205152083120300038) (lf 139647037456456) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318121808009) (lf 864790092555223092) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980293) (lf 8559919828922833928200) (lf 13758980293) (lf 13758980293)) (lf 7986667575)) (node (node (lf 7674638256168252833928) (lf 9371756723147742019612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446953) (lf 1035927976699035702) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568621101254) (lf 7674701299961603538964) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3178801)) (node (node (lf 12550627475) (lf 7084360464600666636328) (lf 12550627475) (lf 12550627475)) (node (lf 4362526761) (lf 918839882200711232) (lf 4362526761) (lf 4362526761)) (node (lf 15504007363) (lf 7674611237864660615206) (lf 15504007363) (lf 15504007363)) (lf 3539321)) (node (node (lf 11476983971) (lf 7084369473998944649260) (lf 11476983971) (lf 11476983971)) (node (lf 12953452704) (lf 131949449314376) (lf 12953452704) (lf 12953452704)) (lf 1925325) (lf 963869285364187188))) (node (node (node (lf 112710479126669) (lf 123153356161035) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 918833288083767348) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 8781388844198808289288) (lf 14966972619) (lf 14966972619)) (lf 140204310388959)) (node (node (lf 10537312403) (lf 864776895194464284) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607889) (lf 8634040096878999814198) (lf 132504104607889) (lf 132504104607889)) (node (lf 1818778) (lf 7305676347593705472022) (lf 1818778) (lf 1818778)) (lf 3522875)) (node (node (lf 2214846491) (lf 819747497869492264) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 8486466149786613104704) (lf 105015911276715) (lf 105015911276715)) (node (lf 108203214755541699262988326) (lf 8781695105466144456742) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 819740903148535836)) (node (node (lf 95119098552453) (lf 864785694508711980) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687899719) (lf 8855473095452583051340) (lf 56630687899719) (lf 56630687899719)) (lf 140203907735787) (lf 864791188308672523))))))
set_option maxRecDepth 524288 in
private def p25454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0c0d08e869c0b06847024e9781d204c274ac03500c9054e071816902a538161688e049d2715742c74e918906102a368c6d1030d39e618883749c2711dc2524e1187c613542054e0980460fea3b4c1dd04111d8e16886208eb31d641de476183ba083235ec6bd030d1d6616886868ea3198c34346d18da21bcc1b6474f8d0a0b441e2474b830e1ae4072474981960192231c0d108c6023a39fc3e70c951cee01d82a908ca023a39ac3bd077e0b44399c6630a421a1a351c6990d4601221aac0db09490d361a6864706a91cc62108d74800b01bc00244039c12138a171c2b105c510062ca8e1280b710dc70840498092016a02ec04900b9085e026821682a701ac0a9404f809e100210dc04f0805086602682188247013410d404b8096048a092c04b0249049e0258126888301bc22047278eb21d3a390c7590e611c563ac87148e171d6439346af8ea21aba04dc76101351c0e3b0870a8e031c0c38046ff8e061bfa376c7030dd91b7638186dc8e3f1c8438f472d8e921cea394c7490e651c263a487088e3b1d2439446438ed2190a38dc7690e691c663b4872c8deb1c7437a46f38e7e1bca364c73f0d9107563b181d48c871d2c321450d8e3214320eac71b0a19061e02681d481cb039402581869c3b015473c4e1980ea387270bc0751c2d381e03a8e18812301c4048408f80e2023a114c0550451113e03b844e84630154118422d80aa08b2115c055045508be02a822e851f01d4147428780ea0a1a144c07505110a2e03a828a9be701d46f9428d80ea0a32206c057081904c60298130811b01c4046408b80e2022a0b0c07302c1103e02b840e8823015c208440b80ae102a6f2c3e91c0d1b8602a8de48db7158c01246d58e921b6a353c0c30d4d062637086d48243062402683430241104e2a384aa8477015c2094237847608da747c07303363a1a032c05100c93a3607580249c0300d47004e8b825203d2744c5a11c293a1e06e8e8588f202e202fc04900bd075615a81d48e1b1d8c3864e8380ea0afc05c4e8180aa0b0405c4e5f83920f723b2c5ed17b91a96095835081371a9404d474d8eca1d3432142378186000a015c049046e00ac02d42e3879e0b8a369c10d02f9000e02480010e3a1b4c10b80070006397a000c0490d461aec0004e638136398c0d7412181ca04823a3c0550e8d39fe16183c284ef01b413b4e7d8ed61be63b286f88e0f01c406782a30e0d39ee0e485529cf30b04114474785821d1a3abc7590ead1dc623c85528e2f1c5c39087709cef0c441bb4e75843e0d3a739c223069d39c632c85110cf139be0cc83c69cdb04d41a94e6b837a05f2734c31307360dda3b3c7690ece38fa733c13904d91aae06586aa8d9f1d44367469f8ea21a7a353c04d04761a9a37bc7690ded396e05a83c69ca737ac391470f8c86396c39147078076022a382c1c307bd1ade09c83de8d5701c4018808a8d531b4c38e87068d2b012c35546918096030c126809b0d4a1aa434886950d3a1adc000c05b00020482370c7630dc11b2e03b847501711aae04d86ab1c1e0482359c7610d651b1604d8e530d391b060de83de8d7b1b143654187830e0482353c02900b51a5e3b086ca8d271d84382400582a61af436086930d2e1a9c387809b000a1102732c6cb0ec21b0a0d5c1ab0136398e72986c29cc304d40bb46b98d721cfc3684e5f8242016c72ec6b30d8b1d8434e40f9835603e436286ad8ec61ab272dc7690e95083e03a820e9cb3012c09046998d321b4a72bc1c30a9d39563b587378eca1cda063c0c70355083e164828a840f081c008820e83ab075410b46df85c2026c36f8e538ec21a92728c055059a1d1e0eb8228895b12b433b469b8d361d1a727c64f0cee37b66f686709c9b00dc6fa4e4b872219da1e0c0d506090efe1e080b3077d39260e483de9c8f18043444e279c4e1bda0f1c1e103c6192a722c0630299390e09683529c8319442d186709c7f193c33c4e3d837605f2710ce210ded1b9e3b286e69c77043471cc317066538de0d083c3016e14da71ac36713a938ce0ee80249c63196c33c4e2f837638b608781769c5713d4714c10f096d389e3b486e49c4b0c64711c11506651d3e3a786429c431da43a947118ed21c4270fc38907160c9414446e98eb21ba2176c2ff05da02e270ec1e705960a2270dc1c100fe05e270cc2c9050d385e16382889c2b19d4256c6250ece1da43a044a3894602942564d3b874a0e225ffcd3b17fe165c2d48c0097ff30142cc8bfe9a772fec5fc859f17e934d670a8d35083e34ea70ac435084634ca709ce13195a107c6524e139c2232c42118ca29c2310d420e8ca89c1f1cfc35c4e0d86320cc2705c0ab016200920eec1db03ba192a704c66709c2015c23e840c9c0f015c23e840a9c0b121c05c4e03813e02b40e64e0180a2035412f80649bff03641834dfd858a18826fdc4e309c2199c6fcc4771bef015c1f1840c9beb014406b80649be7077c1434df18eaa1c963b287249bdf18542c44ded8ea637ae3b487669bd30b6c3144de786260e4c1ba4de583be0b1c118443d89d6123421e4de39bc613b42778b629bc72d842788b7a9bc3377c56c84f115f1377e27684ef15b537766ee836106d625f4276897a9bbb37741b18ac709da2b226eec98f09da26426edc36106d6260a6ecc48f09262fc221ec3ff0879) (q (ReplayFast.packedGroup 6 0x1c9a025c0571b0e01546af80531a02014464480ad19ba051c070802900ba1a7435986971cb204940258097097a363c09184710af21a146c84fbb80aa357c028823d19111d1e02b8d8700a634046c684c310a219ac272425584aa1d1a7dcce97029d3ede24082cb0bb218720e8c1d1046a085a7dac52b09fd3ece487836711bd3ec632e86530cb231527d4c5ab1f513ebe3358669081d3eb62d585a10b6a31025ebc42118d51d967c6876517ad3e362f985ef17a110067c684009f230354184405b9f1a32c402d8cb29f1b3e447c64fab9f522f342db899e9f5316e42da89c09f4f165c2d585a917a93c7e5e68f1f178d3e962b88f3f0c4d3e8e0e882bb042d3ace0658eb29f43066c77f4f9f8c961cfc7cec561004937b63278ded0ce9385e0ef8e169e0b0304024430186021794184461b83ae08c230cc619016e186a689c5571e0e17cc7824c6780a6319c20d84211a253e6e00d800b08be0fea0c6c7df07fe1fa2025c18d0996012a7ccc34d101531ae635842d08663712635cdb1087236d235fc02f02d203ea357c6af0d7d319e029805118ce10546354f8b883e3e2a7cbc4e10c493e5613a8de69f2717cc2bd4f91884a10842138dd283cf19ac0f3409982b602621abc66506ad3e3e2108d1a9f1b3e3421b84391b913e366e1843b1b893e2e20c8c9c834f1e5c0d388488c6b18d42e34f898e1a1b327c3c5570ad116463338f748b1b1644322858c9f0b193c33a4f838036002c2f183fa9f0302c400d8f7a9eff0f842204f7d83e615c27bdc5e30bba113a7bcc80b0926205a7bbc0b1015a015c02984e50a6d3dd602b805309c93dce058809f0956178c2524f7180ae01540298d19067e35c27b7c15b02ed3db614e830086af015402983b5063e0d5a72ec05500a60c5c1a9424d80aa397412682471a85397602a80511902090463c421980aa014c1d5834c824f017c72e812681330c7c1c4404f809e026410c41ab83060f340d54f6b8cca1a227b4c1e304513d9e1f6864a9ec301041fd4529888614a279dc1cb1ec1175624085d507da113a693c4f3197e3cec0998d268c7b18f431d84ff09fa054421f8377198a172a7b2c36715153d8e0a883769ec3127c2a74f5f8c023d7633086869eb719443384f598cd6192a7abc5590ad13d4e096866b1ea53d5633283ab0d153d4e27e8efb09cd3d462e58e550ce93d3e32786709e9b05e40bb8039011d3d2e2f78f498ab23bdc2e54f478bde3c747a2c5590e461c6c2e54f438bda156c2e54f4189f212da048c03d01213cfe38587449a8b0cf46a24cfd9a220cec67e4e478cc2391a79ec1ef0ae13cde24786248a0301dc03985009ad7343419f8d6a9a4f148433184e29a4b0bec7244cd580e201cc79b46eb8e3a1baa661c07100e6349265fc4f3096d32e62ac856a82cf01dc039851d0a01059603a8cbf02ca059c0b48cd482cb32fc0388075197205946614d25838605e266bc5ad0ad533460138048998b1cb437e4cbf80e201d40398cbf1a4a05ac6684cc180ee01cc2958504997701c40398cc11976335c0b48cc4998333046934f3b8a42153279cc07700e6140a79bc1bd02f13cd60de83da9e6701c403981bf02f1334e038807302f11c9e393876c9983334c0b58cc0997705940b38cba9e6300f404741e7825a12d427184e5090637da0f2c1e503ce192a238c5430a6d086e23883e10af2086a797c111066d0a7e01c80cf053e023a796c6570ced3cae0c980b89e530364793c19501713c9615f829d1e4707641434c8d9e46323411e8d609e47093c11c824d190d3c862d785a917a53c7e2cf85a30b322f2a3b3c7670ea5137626e834289ab014c26a4f1d8ab215ba2c1c62709c31a6c3ad44d580ae13821f5c4850d0d0b8626a83eb0d0e160c20642ad8086009213bc55f0cd2192a0c4c2ad05c2062413b4f1b832e03bc0984f198906104277dc47d1df53c5e1c88271070d3c561e183811d353c4e153830b819e023a181c30b01460c0a6c0c2750bde3602788c39f063e0e1a787c08902f93c362d68aa29e170b0c1e34f099e120f7a77cc1c91df13c2674385529e0f155c2b54f058afa3c0e38c87229e0304341994eff81d6058277ec5ef0ced0b2616483c49df70fa42064ef98aa615341ef8e8707b53bde2b4870b0e713bd60f5833081a303440474ef3888e3ab2778c1eb066d3bbe18c838c9ddb0c641994eeb8112056c0bd4ee9825a19ac2734ee78a1e19d2772c31706693b8e27c84b48a9704cc2a54ee18cd604b41a84edf8a1e13fa2e7c5ef0b9d3b760e183da9db719ac09684f509c53b660ad84fe9daf0bec1ef4ed583fa3a92769c3f10ad13b4608c84b89d9f182405c4ecd888e13f2765c6dd05310bde17b83de9d931bdc1bd4ec786320e1a762c31106f53b0e0ec82889d8301bc0368e6e9d7f046c19b4ebd8eae1ce275dc2ef07b13ae616981a307b939be2ac85d087070b241c18e6e840b003c1024eb79c3602e403881789d6b065406d8e849d6700c404645298a5213f2758c19701de0582757c0f306320582756c51909f9135e09884d7029d3aae075819102de0582754c20704120c6c19946db8aca1b6a35cc2c3060d0d0e1f5864a82430d0c09086b9042d3a9e30386869d4b0c5c1984ea38cc614843454ea18c221a1a74fc0b709493a760d083bc9d370f0c1e2831f07193a661d180b89d0f) (ReplayFast.packedGroup 6 0x6042f18f810bca40ec76c8bf3215301dc853c4f91df1429607b8f4097e7142428590a517e506061d28180a14b248c284850b140e07cc21f908717d61334851c35d15d5421e2cc908720b942862848796a13f2e3c284890c9d1b141c49c490189fe3b6448085e31d1a24aa84ec1130049423e1ac89ec92033b6484e85e309fe3a34847836712022412847c50b0a12423a84eced909fe178c74688ce9ec312d425b83e51ec13a3684e844f0046006c00984f91d19427623a909b89f2152284cc3f101ee12e284bca9917e3142446e492b97e224ac283893e97e3142c2848bf09247425c283850912452dc64808b710a162412480c5070a12240284bcbe90a1624da5fec6691f3d24b64968bf30a162502496c5070a1224b253bcc310a0e2ff2467c8cf14ee142c46948cf8a0e1424467509594f2142c46a4f2d808600fc25c4e558bee417472a8f2c871f0c7c1c74d3ba0ba166469d495783e607c44ab509381ee0cba848c5f70cae19d2847c36716e142361cf905984464162845c96906c628da4b9c36b12e542261b38992a10f1ce43858f068303178c7c085e500ee1a3409284810c12060405c5085874a0492266c66900ee3c4426681e5205e0092841c36711e142063ad87290af541fe10a8d46a0fb2a8c2cd8aaaa0f7156c2fb8fbea0f30e7c83bc2fb07b141d618f90738cd20d4a838c35d11d141be788839f20c941b624e854ea0d70bb41ef5069893a1522833c2fd05d602e2827d04f14c1419670b8094a0c70d8452b50618392153282fc367120d41762ad85f70b95416e18f839f071141663348094a0af1bac197502986ce40a282ac359161d414e2cc8f5aa0a30da44c8502b86ce40aa827c5f714b141362b48df11e9d412e3298b86a0930fb42b3504786b22bd2680cd01119541161b1895e932f0d9c4cb504386ca26ba820c36716e940fe1b4898ca07b0dac4b1503b82be13fa81cc35d11c940ce8198676a06f11d422750358bee3cb4819c39107b140c61b38b72a05f0c7c13b4fe59fca2aca816c3e908fa113a815c365137540a61ac88f0a04f25c41af8a3e824b0494345502586ca22c26c7cd8f106d408e06e83dca043116c25a501f827a099a80ec5bb0b4626f280dc4750a913af67a18ebd1fd540661b488a2a02f0d741b48982a02b0da44c050138b5216bc53750118e163c7248dc5a90b5e246a807c1031d153c866898f209f973f2c5cf4e8d80ee12d425b83e51d1940362d485ab17b53b461fc8ed0a0170d7458b50098e721c2c7ab50079d561532606c4f109de30327e2cb6506c22b723a7c74f1f8a4016424835d0ff9400e0cc83c2a0032e8c1b289c89fff0d9c1b4899c9a270d9c6894ffd972a0d8458b4ffb86c229627fcc65b072e19da708ce1114ad3f867f08a549fef06c405c4ff58cce137a7f9c2350af93fc6332834e9fdf19842c94fed89ee137a7f5c59f1eb53fa62da86709fcf17cc2cf8e4e9fcb0e5c51d4fe381b612aa7f0c3611469335e1d28cd69fbf16a43134fdd86ce2e527edc4930e6e3f663a186249faf195c2f98674812715640494fd5892629b27e9c26d053a09aa5e9c5ef0bee2f4a7e8c1b507b510062f785f71551016e200805a9f9f37ac7384fcd86c628d27e5c36506ce271a7e4ca3b06c62ac27dccfb902993f1e00c80af051d3f161b38fc386b220623a4c7490fa13f062778e4e9f7f0ffc2bd4fbd8bde16a46f64fbb9e9e19c43298a8e9f1b3e345ec4f938816164a7c5c5ef1c9d3c865cb8359163129061b38a409d970d9c5be4e0f9c1e2e6272cc3671701173e2e785ef1c331cb43b786769c230d8451b4e0f86ce313a6f9c1c90a9d36462f98f2c9b1f0d9c43e4d8d986e0d9c5c54d8786ce2e226c1c5751bd9357e37c8de69a773af47ad4d2d923a16a448d499786d2265a689c35d159534061b088c699bb077c163828e99af1a3434586611f6d32263ab867094bb297451e836115692f5e73e867694830d74567474f8fa21fcc3a4c3610f951d1e1b08a4089b328bc1b08a7085c3136417044d7833e135a393c5971a250aee32b8f9283cf13d40f341218576048211bc2af046d1afe2448bd68d77038c35f46b5884e3e2a356c5991e4111c60ca847085c7031417146a38b2e3c1a34ec1a10e9d1a6601887488baf175c70c4693858e37ca33ec44f07ca12e2266c01100260a2405b844e812f3b040f98096899701ac0368ec48303028c05282890046113a093c4831c210496323838681f70b4c1ee40e783e60a62070c6471a75025e765873c812b0c7c1a7409383e2335a02fc2d307bd01763298670809f0eac7b5404b87223daa024c2c1045d00a60eb822c801319a41a980038c92163a000c0b10002015c6c380511912109420d8d8d00120ffc001400980a6340402a8d5f00a232246c1800709663372003c33f047a038401480071cb2025c04986a30245001e014823d0d76383c34c86a102460254024400380a2322402b8d87084a363427c80571b0e01546af80531a02014464484250836360c6c6833f096613d466e886b01c200a409286b50d5a142407d400180aa357c0298d0100020cfc40040018e8e0ce402b8d8700aa357c0298d0100a232247dd834d0722012c0a08d2d0182060402f8001024e000c34e86990996133426482bd0d261acc6c78d911cb21a14004800701ce217c027867d0aee))) (q (q (ReplayFast.packedGroup 6 0x46e6283903e8593064c1645197a3720dac8cb51b9949e0da44c55043a08629fa81fd03f14a146de18b8276852b09d414a51b592c213c44b351b3821e3d028d8c3ff184d469603b91a49c7b043471e51af83420e224eec397072a27728d6c39506ed45ae0ac84fe85170afc14550f1a2d643c28d5c2bf050d46a613a8374a34f06f41ee4205803e08128d2c3e50049468e8c589daa2c3046c25c4f779f62458226acf7709a946868708502881b120c2065189a31228a28cfcb5d07262c924c3c36b06c2261a8ced0ff0a05466e0ab84fea2f719a48c0864aa2e745ec8b95199872a2ae28cbc36712c146561f19186a327135c0a35191936a0d945c2496592ca294c8c7c369131d463605180a10785462e52682751561462662d827516b904160828024a30f0c6c18e8024a3030c848c0518580aa02bc86b4463807a118a8c1c19f029946061918024a2ff11e4252517d872a2e724b2c36712c945ce597839b15a50de61ca86791cfa0de2827d04f14b540ae5ac85f716a93ffe8159172939705c407781468363055c0d8817692e725cc7ff89cb06ca2e928bcc12d06993fe67fc91790ced34be1e583cd1a5d45ee1cb9179872a2b02646c1570a0532066468253049e08fc64040ed81da192a8a6c64f229945de191834e9fef06ec7fb517583260f0a828c5b916d525ce4b98ab6a05740ac8288b8ea2e72a644b3836b14a9435e02980ad07860d32813c07d02f130763288c1c92eb257486b902692bb25d44ae4e9987423a628b8c5ef1c29273e1b389cea2df2a2c2778a6e9e2f3c5c77e4b8796da13bc5c35133a2662db28b6c76b0e4a3d5a8b5c6670b1545a67a7867106ce412a612c64f0ca630928b2c36722c9459e78d8176a2cb16bc2d48b68a2c7043c0a451618cae306a8afc0a301420f128aeca2303e62aaa7e5cfcb156107c60f981f112b5456e1f1840ea28f451c55a51598ab2172a8abc59b18a5268e2d785b10b52268a07dc39101f52906520836106ce28ea520ca4114b53c5e78b9124a2ab19a42c55153a26a0cc22c1c5ef0b063d3a7dfc5ed1f7d454628c8ed8a29f289c0f98ab4a29309c48044fd98e4a3f62891d1490fe50a6e891829aa29b196432d8b02a297017c31343b7876e182434451499f862122708c49f092e02e2689cd131c21450e0ad8ed90a0611fc8a1505783e6415c78e51478b5629c28a2c5071415450e08784b902f6118433e51418a0e29fa89fcc390b562f0a89ec6670c963e762af8f9ca27742c40125139950613bc533513787ee12e238bc04307f6008c10446df8e2e133a158c2b101921b7a847d08f13fd44d60fc8201004944ce1b38a728e8f1d1c1ae836715a944c655b8ba506b22c92823d04716f144be3358e429b0f361c5485055a0aa2a62823d04714fd40268049124a25b19c46f88cb8a257182417690cb017144a67298cb8a24f07ac19a4e199c3244962ac85cc853307cc14c8cb922471b7439551218ab6286a88fc1f3223b166c783511b82b6140a88cc3430475445e1678f68a22b029429b511386c22c32888c36b12f1443e05a84a889c30b647a784e10c51443616c8626a21714447eb5109807a05ea164c38d05920e22883c2db0c4d441630e82c507b1440e38c8740a20317bc32d8674a1ab0e9486a50ff88fe113a87ed0c309c23faa87dc359170941160de8ed6819b05dc0bd80cd011d28b62958ed892bb25741b0904492bb25741b58a2ca1f30d744be4dfb826637ea87bc97521af435c1ac835b133525d61b3836906ba25d2870c47f0a6d0056039801521c143d61938386a1e705dc78d8148a1e3102c2c650ef80a601440a550ed86ba202a875c10f1c5f38bc798817aa1d313b453250e78a0e29f2872c3191e01409e8138a5e9d733ae431450e3832605da530caaf0b6a29b24b9c97314c143861c4838b00ea0c9a86fc07300ea0e2a193c325064e009286ec07300e205ea86ac38b071201d432390d481c3038486950db874a0f6a86cc4931bd1435e4c2836515a543561d28e1f07160b2c34445d7870e175c32550d3874a1a2a868c35d103d433e2838c02a19b0f942274f858bde3e127cbcf971e9d432e0e083dca193193c2f9859f1c29431e0878e6a9ce719a473950c587223cd204ac39f0129430e2f9859f0c492b2682a835d06ce2b22860c58f0b16121420550bf86ba2c42832c31f20c942f63308f9ea17700941928f9ea10b0ffc15d4cd78aae1a8c391871d1bd61c643ad8fd7057612fc7f54bed924e2fb25ecc39f07b52f265ec85a90b6a2f225eccc450b5e2f62266ccd72109060626681810bc63b645f68ed9124f1424283892697db2fb4285893a976713b42788bb2a1730bac13350b78a12237a85ac3971ce142ce31f832ea0cb41941c350b18cd242be2b0864aa0ab41545c74ef78ab241742cc8ef692cb0dac4b250ad82e612e2855c3611bc11d1e3a38a60a1530d84517508786ba0da44bf503b821e12e26d8c5af09e215ac480cdf10ce1108e21a842f084636c2266c5e3099906060c08900a0731ba4385832f213215ba5f9c3f1097124062f18ed9099a24aa0c0c9011db2178c0c084cd119d06067c090a90301133627c8f6083032fcc27f815d0302178c7c085e520763b6421f8923125a421c26690390a0e41c2843d0ab0a0e22ec8438938a157249445c908783e6421a5f9c4ff02ba) (ReplayFast.packedGroup 6 0x1447b88d19194e35c440c823d069a0dc41c8839f0dde39c441486b30d2e1dac07281870df23b12362c02b0cc21994438885b111620641ff86c51ee21a0c79a90a08d8b02b400b850f09fa13fc7c08f9b099a12e408781608d872024288881e8d4f1be41ba459180aa014c19e833b19f1030601580c11c564282060c66b018200ac1ae8e2b098314243bf40c1805638ac045c5090ef5011e1ae8812805721f4015886b008e1f84045866b21d9022e43e80c110f6022c43b802b10d6015c02984e509ce13a428784c11fd5011e060887b10fa022c43b8651005621ac02b80530d86139427384e90a1e011c260c7531bd63f5c44080c38cc6015c02980c2818300ac43580c1101619ac72e80c110161304274802b10d621f48fe87b100ae015402980510d4e0d3417d8219072209b444085951dd2143c3b344c1805621ac3358f74818714ac27340c1811621dc43e91fd0f620154029805106ba0d843f0883705f6099c13681eb0b2a21d42ab856b0e3a1d6c060811502950306045887710fa13a4829408b805621ac27a8590805703043f0808b10ee47e48fe87b100aa014401584c1018621d413682d3011621dc02b858d0bd621f4329833f06c220dc17d887b0b523f7c6b9874509863222260c05500a60e4419e8f98818703043f08595011621dc8fe87b110ea16f443d887d10a613bc3298fe90eaa1c94260875b0d36015c02a80c30b261b0e3238e22898315543248ef50ad5030e43e91fd0f62015402885eb0c4e393c169888104ce182c0f58cb910f10306045887710fa015c02a80530982202c3348367069a15cc41b8391238a164c10c85950bd622047e0885281171b0c061880b018247f43d8805500a2022c13546c390fa166443a44c186ba21f2061c0c110fa47f43d880af013e0154028826d04d6030c41b84c1060e07f41b387e089830154029834d072247f43d88051018209ac0f5826d005621f4005801905e621d410685570b3239742b586650e461c744408deb0eb638fc26090528d4f363c3f0457380aa014c324864506a5030e02a8053069a0e4402880c123fa1ec4136802b097a21f405880ad04320bec4408537018621ea060c87d00aa014c060880b069a1a9c3f083670ae620dc1cf88248d4f0304405859510fa3a940f588750aae15ac38e875b10a613bc82945738182202c02a8053069a0e442ca802b10fa194c1b38311106e0864440885310ea13bc2ab90530ece1d54263874c818715cc05880af00ae188c2f98fe70c4213042618dca8183030443e835d23da1f82060c595011707ac015887d0ca60cfc43a85570ad61c8c38e87190eb615fc26190528013015c02a8053001100ae43e91fd0f620154029805100160064015808b0fc20d741b3880b106e0d341d5839f07222204412831101821654136826b05de0832060c6e509d2318c43e865300ae015433887671c9e1d4c26285eb0af2190c43b85551f45022e01586e509d2318c43e865323fa1ec4058809f0116050471c880b06c20cec41b8337066621d40f586470c9203042ca80c310ee16f442984ab10f63fa4633869f8eaa06be1f891f081870ffc42940c190fa47f43d8805700aa014c028826d0b1e0f5443b85991a1d022e02980510115011e43e86710b5221d2015c6e510fa014c028802b06ba0d843f08837008e022e08a8146808f47f43d880ad013e015c0298017001605040de8ccf1dda0cdc3c5816103fa33940458169197900ae02b805300a231a463184bd10fa1ddc05880ad00aa011c405834d0056051c6678e390fc20d9c41b83ab07aa220429b8d031a32030c15786a70a2a145c362402b80aa014c405834d0dca21f402b814119ce00ac1b381150fc100ae02b805300a231a4060880b18c612f48fe8777016202b4023883707560e7c44085371a32061428a81af0d8e1b0c34f86cf013600ac0c382af19da33fc7928d028dcb21f402b80530dca345c27788528dcb014c028814b01ee053443e8115021e1f8470190ed10fa194c8fe87b100aa014c028834d07560e7c1c883d5110220941368267062216540f5832f0dca1bb46f5875f0cf212fc7a74c6380a6015c02a8cf500a2318c8fe87b10162027c429842708420ffc67d8cf710ee16f425551fd90fa0da41b187e1101647ee18b8e22a3f3202c3348e5c88a7114c8ac51f785a60f627d1c6690b251c9e71c820a8d53195c3934237867e08da175c5bd05d5086e19d8fa2824715e410d86a9024547d601a8e32a3e70bd417380b8a3e31c942b84ea38cc2185c34447339d461ccc1d783ad08f602e406e83dea3df07f48f6c115066d47ae08a8f40a3d307ac2b851e7839647628f2c45f1d5612e2767c6071d9d478e22184fca3c31a1c8efc48109f947768ec86890d160f6c1ec91db858a3ca28ecc3af075a02e2830c4f920c1475e28e854e8ecf1d9c7a751d5807a01040ba51d38146029430f4e9b82520d4a175c2eb0c0a18e200ac07300ea029c0548e9b0029474633482232181473e065808ea39b46143a74d95828a05f2698d1a50a0534be6978d9507a234c2854c36721513f865648fe0a39708740f44f778c9e3dda2c3c5870c9547260a1826ca38f06841e151c58cd2163a8e1c1c107bd470608790dca33f467c5d251bf832605d28dec4a50c7146ee18f912e983b3ec460e51b9a3720dac1b3850712c5)) (q (ReplayFast.packedGroup 6 0x1c7c1bb81511dbe039628485410ef6068c32140c18c4a114c7ab409581ca08dc04a84e9016202b429b8047005602bc02a80530182131c1b3835d03160da4015805500a60144264834d0aea051c0de84c48aeb0e4401584e90a221d9c2ca805500a601440a381bd07aa09b4268c5090ef113261ae805300a2051c0de84c0898f015402980510ff2144426887670b2a131c26485730f960d8c6b5879f0d8a051a263c05500a6131a060c0e5046e025405880ad0a6e011c015805500a603043fc851109a215d4263c7d1098e0d841a987ca8aeb1fe427485110ece13242b987cb06c61e7c0a08ed70fae16d43f844d180aa014c2c844c98a22015c02a8e710ece1db42ca87570b1e1fa472087d6898f02bc02a87d106c21f2c18f90d6818302bc02a805306ce0d74060818b8ffa062c86b40c18056030408784c58a121e72060c35d06d2030408784c081831444274805700aa014c1a68573072239c43b3876d0b2a1d5c2c784c5098e390406044c780aa22243da82fb239113162ca84e90b6a0302072c2370fbe02c4056853701c908de0158237021e428211bc0470056014c0288147046e06f4850423780aa014c89191cd03170c7c1a9409580a601440a5818b10e600ac04a84ed113502560c587f9016202b429b804700aa014c11b8d791a3a226c19f8367103e213c04a8574846f02c4056853709fe00ac04f805500a6014400b810f029a05840e6809511360d74361418b816202b429b818b046e13fc01584c50aee00ac0b184c709d6216a263c05500a635e468e80ad013e014c028833f029a206426881cc898b196402b805500a613b46e38d791a3a132436f850900aa35e402b8dc70f1613fc0568053002e38a40b0879120ea1dfa11bc8710fbe039607284fe834f0d9c41a418b816202b429b84ff005614443ef887101cb0d9c0c58834808f011c07284e900a601440d38e030299069e07284e91c51039607287f3008e212411b8683008e039426284c7016212f405685370056015c02980510d6634dc32181a68d6702c426384bd015a14dc023809f039a3b648e64683808e0394263912310b619a41ff888a8aef38a43cb44c781ca131a262c0e5098a131e02388490fe621c43358fc2898b011c0728849005612f43f986b3046f19947e140e5808e08dc3e880e50056131441a8511109e199480244c58cd6401211bc36701ca00ac02382370e910d061898f62846f19ac33287770fbd0396023805500a603941b383610f9619a4332834d0fd21fe41c887670b461f5a072c05500a61f441ae87fd0cd219941a68841109e0e443b385a3105d030602a805110ae1eb47f3826d05f62162023c341005603940608577008e13b40c5c4d1098d011e2bb8047068203940c584d121a1062e05880c1015a011c29b84c506820394326805500a21a0c336836906ba1e8c400818b0ece16542da826d05f6205a0c5c05700aa0144400818b0b1a09b42f582fb1bda16d440b418b900202c404f805500a601442ca85bd0ce2205c2558f790eb6346c6ba8caf0d36062c11b86288d0715dc268c0ad00a6014400b84d1073e058433fc1bd0c87043c0a345778162030405680470a6e13fa268c05500a60d32023c02b01ca0d0406084d10cc2199402387550e4a0d7440985770f7a141c40285e3102e203c0f986a28aef179c283880489a3199401584ed098d131628784d1098a02b400b84fd09fe05840878f9b0971131627e8f810999011e262804689a3030426880c106820394015805500a613b4288835d103e19a41a6888d07220e7c41683110a1e13fc36781511c8238841bb457580a601442ba44d18a1e0d04072805500a60144439835d10120da41a687af073e13442bac14b029a3aac27f44d180aa014c1a68391018219a443680e500a2002c00c84e91fce21bc17d82670bca0832263c35d10111316720835d10010d0601580e5018202c404f805700a61f7c27686d10cc21fa41a0850f09a2131c26284fd087e3e043f88ebd0fd6111c3ed84a909223452268c0c10fbe00ac36886650f9619843f480e509da19343eb85a31c820ffc3ad87530e521c44268833f0afe155c3f143418da219943e580e50056030402b805500a60d042ba8d710e9a33d22bac0c10da219840c687d6868319943e586610fd21f7c276864d00a61ec42bc85750ce21d4c1a0833f1a421a0419d8d0c868319843f485770cca1f2c326867f09920d04321467f8d0619fc33087e90af219943e5805500a633f23d8c6650f96015c0298f710d060cfc19d8d088da3039401580c10fbe13b405880ad0a6e1fe428887b100aa015c6b88051194e014c68c83c900320cfc11e87cb0f3e1b441a68d8907220e7c70387670b2a3f4a3d8c02b01821f7c3fc8511016202b429b80e509da015402980510f6232143f087670b230e442c8834d0f951ec6326805300a21e2c3f486690f961b7c2648c6d0f621f8621387d68f631f2c2c887668f1715e46c146df8b2238fc19f86de81cb03943f947778a221fe23a6c6830e630cf46b246e5883636ea367c8510a22217a363c05700aa014c6888cf30af23422362c3d504d90396060802b0d8a3dcc07286b39136144443840e5816202b429b802b00aa014444d887110b603941ff888b0cd22064359833f0e623212359c05300a23e3c63640e58a220f2402b805500a6) (ReplayFast.packedGroup 6 0x16ac0c94c638b2616fa545ca8b09262992528c35915c9270e534859914d526f62d785a3153925068c88367231d24ee1b48fcc8adb18fc2b649398386153213fc27f1e211c3e3878568818303044a049218942248249bc0cf02f924860e385528baf0c440cac27506f506468948efc81c306540c880e0870b0e142eb45058a0a3ac4273490584520784198489183de32e2446c3ab1d7522261d283d891030ed482c487d896e21ee2818fa109f921e6305858890ef0044704487586360cc2439c3ab1eaa013c1ed83d910df121c8ed486d833646ba435d18117f9219e2d08fbe82bf0c7c0af900e90bf1a0c1d58f6b07ae071476748598cd604b427240318062473a42bc03b01a1214e65f84f310a3010425a482d87360c4c1ba46c9890e1b22412c5970be6195c70a481f888a0fba40bc2cd0451093e40b824f049208fc6a14817902e08d41208d60902f352411c8d469027088c134480ba3b21a2a402c3f50ad11fc62a480db0a99187e30f8e930c4116de4e0897103e6256a0f6c1ed03de2a8a2cfc5b70fe226fc2cf89bc8fe316642d489c28b6f16942d885b7187d1b8e2d98c4a8d930b4430f41ad835a1b2437147e383ca381a3f0c6550ca62b623edc0a1016a129a3e7c4f9029d11d623a90cc8f9710fc27e47c782c21ebe00787ae8f7b008400787b58bbe0fea3d8c31306ed0a4e0cd816083a70d241eb418983a60a4c0c447af80420fea3d1c02300421e8a3d6c0d507bd1e8e194873e8e630cec67442c7867e1cc20efc1df058e08a223ec47d07d208ea3cfc317007e0cca3cec3e521fd17d628e84fe8a2717d428986748f2f0b3c117478d8a36406c27e47778eee2b141b38a308eef0d841ae8a508e9b0b4c31447338392148439985508e931b148c0912e8e83010c10646df8c06162a368d187004a040419946c58abe101c2c743ed89fe140c1f690fe8b23198c29586868aef046c25b41db8bde3f6465c4193891e0fd43128f3f0ad1030649f8193127222a448281db126e15dc3ce80c10bc222ec0f991ed11a515de2f285dd117624dc49d85990bee1b443b58796832722a40ed89050ce624fc2c882fb0b7a3b5c83b82690326088411183c711d238342bb4591915224140ed89150182177c49085e1117624fc49e89370b52193c1fa848f0b2218a416983d907221b14338904d0eaa18fc39286f91efa15c446982931c1a0dd447b46c5927e1dec469835d03e61b1447445918b521d0c3a287250eae3df4338877b11a5030649f893d126e16a4327893b0bde03042f388bb0da21d0c3b58fdf0b223bf2368c7250e6e32e489281f304ea234c70688f6818324f449d85ef127e24dc2d4864f124217a417783d907223bf43b5876f0e4a1cdc34d80c083b724143cf88d30f4624fc36889370f3e234c49f835d11d2076c49e82230c9e07ac2d486c505a609843a686270e8224546f58e4b0dbd1b1649f85a90c9e1e3401583d907be1a0c1d381c5017224543a486c50bde19c449d87550bbe1c943bb892083b719a411185e505f63b5c2de826d006a04e410681db06a51e8e49c890503d624fc3ce89368f3f24fc49b879f0b5e24523cfc77b0c9e24dc0f58f4f225a1d5449d87250bbe15c449083f512291e762cc8f070e4637ac3cb893d098e16443c8479785f6177481a893a8f2317cc351878b9e7e3f7a3bfc22306991dee2748779822a12da3bbc3f50ae11b7e2d4864f0dbe19d4287834d1d6213fa3a6c5eb0be617bc49c893b044619a43a5c55d0b151d2632790330dbf1dac3b6876f0e4a1d5c34d85710ce210a431246d1920a07ac1ae88e9073e0c7c83b893d20b224e4770892f126e1b3e2cf8cd68d8b19a427484ef125e04b420484e48d870d3409c83d68d6717ac72742b188da063c1584683836a0ea41eb46438e521dba2c8c39123ed15de1ae88d28aeb113427e44c9869a399c1eb44c79b22394c35144c58bde193c1ed83911dfa1dbc34d914a89831bdc1bb44538086469211bc52b09f9086658f8b9d06b22aaa0d3c38b00ea177c2f38e1e831706440b0409583c608b2045c1d70451005e06b805103423a12004c02b002e002407290a08013005c04a8009005602c404f884906b220641ab882910b6062c4488fc7011612ac44b84930002141c13a88670bce1f1a045c5e30115062e01585df0117141c4334017812a0024045802b09da194c1b3835d06d2062c3fe87a70ae620bc00b88470b6a3fa4249875b0d36069c10c85e11085086602b80550c4a17ac2f68fef1081069e057809f00aa01440058019060e08341334017802e043c7c184b8802f00ac04a800901160d741b4818b06ce015402987fd105e0d341c8835710461e9c27680ad002e058410c8edf034d086602a805100160064135826d05e608320d3c7a70ca616542de8671107a21043aa875b0ea60ffc2ab86f90e521c44269857f1cee1d2c73c418b84320394260408b90e2022c1ae82191011022e0d38870801300ac004874f0116039602980510cfd00263ef802b012a1fcc32984ed06ae1f3c023805500a60d4c186834d07221f5c0c587f100121d543ae86f90e3e0ddc0a887d70056039424685e30fb5039676f80e4801319c4720859500121fa2072c05300a203920c5c7d70fbe1fcc329802b09da02541ab87cf008e01540298353061a0d341c880511fd2124c3aa875d0df2)))) (q (q (ReplayFast.packedGroup 6 0x3e6c558899706c228ec7e587531bd639c48858d4707223e8a698c543018a2a542758ab11a5e2abc0628543152a2acc7e5875b0ea61d7434d8deb0e3e39c41c88a6114da124c75c854089d713ac5364d2f818a2a542838fb699f308940f445439512031454a85090a8503160628ab097fb3a5c25b43cd9e123b72062c77115120f3427c80c5026612da3b8c5191f9903161e681c914b60d8451d89971fb22acc7e6850f018a2abc5368a6109de1d9c6f683910be60d341118aa6879b13e47e68f41021e040c08983cd029a067c3b88a5b06c228ec7ec8ab31f9a143c0628aaf0fd61fbc2a98489096a34c45fe8fc68ee313e43f587ef1df10f367a0811309f21fac3f78771079a28ec1b08ef914b51dc66fa8552879b1dc47a0813509f23f647e6850f018a1fac3f7806314c20f3467c85531fa6129a1e6ca6d15661fac3f78a5b079a13bc544866b09ca363c6fb84b4879b1d9c1c883cd1a5e0d3412e8d3e8ee313e43b88fcca01f043c0a74fe1843e088c30e4fd98a3a3f3254fc5e713b22a7c2d48de89fa70ea41d38e108e9b1d341ef4fcda13613e41e74fcb9fd229b27e3d0c9154d0f3e25a83cf09f93f0e0df854e9f8311ec68a4dfb9bf612d2062c0c51f5b3eb453e4fbf881e3722062c0c520da06fc46c850b1f6f178c53e4fad8a16141c46c91b315293e8e82c8aa685e70bcc4cb4f9b9f362ac26cec4f90aa506b62ab859b0af505be2d382151ae50316287851d02de3e8c5588a89156613e432c8a9f0bca27642f18a7d0a72188c2a986370c6629b41fa84ef0b5e142c48087671b3a34fc0f780c503593e8e2f18a7d0a16150e71588d882df150c28d85e314fa142c46c84b5096e05bc2818f7b87ca3dea7cdc4ef14d91da679687689a630c7c19081611a613e660f98f068dd715ac3758f72932f3f2c4cb896d06d6296a52eca5d1f322b441b38b229f330d641ae8ba29f1f3e3c62985f718ad3e3e2f785f318a11d1e3a391309f07315462e85ed18b51e7e3cf86d09f0314c427e4ea18a5e3a82296c52d2335190e2ab8fd70c860aea7bcc5ef1fb23d5a2a3c54706a9152e65f84f30a323ab41f283cf0a96100a6fdc5491bf6153267ec21119f93dce188832e9ee30b341184f6d8062051a437c86f0d153d8e1d2886f21a53d4e2958f529e7f14ac766453b8a763f5a795c1f30e4a1b9c859856a9e4f0fc407b90569e4b13b489644d589aa162a78fc0e30009351e5448a5b149231f61ca8e7085c7351c63e41ad835a0b8a787c5ab0b522f8a77ac6610a4a1854343486f87b60f6443786889ddf015c8ca4ee18686102a74ec2cd1d393b168b691009d7b17bc8924e938cc21a2a3acc7590d153a161c9839b16d900e60bc803902ed399e04e80a7039933e667c834c9c8b07147224e4b843e0e9c8bc4e4389de0ffc8408e40998b072417b45cd8b9a33141ba4e3f862e46dc89d4d8f8cce088c7219179025a46ec32484e309ca463424181a1080e02e48bd82c300c2363c1334e218b26163c2f585951bd92a2e7f0905495072a2c5414d47847e091a356c6ad1f5a351c2d785a3187d351e7d68d471895387e5b58ae506b229c263ec247047a08d463e4e0f82b63dbc14f81789a8f3eb48ab49019a8e16bc4804e098cc2170a14dc29b0ad5381e0d08e468a7b31dc29e8cb49c0717fc3444dcb87f212e23cfc79f1d49348618b8d209b8f12dc42c84b50226040c20391812179370e2af84070b11363e01f80350295362618b912e99d301dc23f8f26924333a449080b89b07193c25b84b909d235e61f88c6c82d30c440f985d704ea039c0b4832e9aeb13d425b486d863e21b2416c27510590cd619a8d7187e247a26b5c2ef07bd35968b381469ac3191c780486d9db2446c43690e09a8f16bc2b84d43834214da69bc2031a43047419a4d1da14200aa68dd137004934662ef914289ab1924322834e831f002402384d4813711b40c7809a9a2b0b447954d11833246fa356cf1f0d5a3e9c5ef4d0d86ba29a215fc2bf1ed9161e2c285869a070c848584cff84ca096c2c64cfd85a609a211dc485047506760ce813099f3096c1eb45d980a2035405c42ad8e7e0ab223ac1d704ae08aa144c2cb090217647db844f0046179414443cf88b611d20d6c3cf030606b267bc07d02f92d4e0878efe940312dc7148efe93eb383c55249f196362e641c98b5293bf277c565839b1655277e1cb8395157927764ee89df13e20e6c50049dd93ba27bc1c989f48c37186c1174cf5a2e6467a679c3611635186e30d826e811b02341554ced825e19ac2714ce98a4a3a9a673d08912d131e601b80648e9717f43a54247848e351c1298c78848f091c1248c8699cb0e340cc8386836f06dc2a64cd7946a27940f98b06999f3ce405c40f381e6058265ec3972331257e4af895713251f16210841519411e862158dc28f270d9c3d04175821a43720b2c3670fb101c6038807302ea1e4c3e28164819303240c44015803a003400a4caf8c8e19242c44c6b844609b21c7c595084e31aa001c647000501d603a8073076a0e3a447c2230b1e19241a7482780ea01cc77747c58f8a223c13a882690f319842ae8878994f008c0108328991307f475f4c858b5e194c636483780420a4e281829309f91e0e41b85090f0531b64808f5698d306f40878f0e98cf110c28d84fc91ef141c28588f68327) (q (ReplayFast.packedGroup 6 0x1b964d289c10b36271235fc6bf19621b946e24fad822a0cdc1528e23022a0cdc18e8f7f1c4a0f7c0de84b908a60a4a7d5c1c507bd3ea632486470b1e445c6574c6384b2318a3e2c3f512011afe35f87c519513e8e2838b3c9f3724ac7c1c1151c7238ac06681bd02fa3db678d8f6c9eff0c6c71140d381a6051463c84ba9c6719947194f758462028c05b82cf058246f2719d143076a380a5e4c1a11eba0efa4d1c96106d6293a180ce6b0601263e537835d15c51e86534835d15b91b8e5e48c47201a315a2c0c3a907b511d636e829484af095c4d18fab179616ec4df425784ae2f7c37189c884af3ea47d585ad134908a601a81d704ae019411480a308ea1604334809d00a23dfc18b83430f3d16060eb803504ae08a403280a308ea19a42c085851c66263a20cc4190f413c966de8dc9082a374a4c7c1d704ae3dfa2c0c257006a0194051847500a202740eb82291eea16043348e330415029e053882707850b7e16b82df144d20de329883692f725ec7928b8506c6263a792c36106be26d24bdc97b16060dac5634acb8ca63c924c9c993163225fc1b58aca9327264c4e0835f172d264e1b183611325228e4518f8311c20d8c4864f8386be0dac47848a3914622c41b088a49eff00d41054f77a0862de27bac66903ae1624105855f0f3d2b461b18ad09e1327244ad82db13353be606c83d5060d3ae6345854d0fd61522060c5070a16030206fc063038e037a758cb6917be3abe1b38a6e927b07f419b4929927a24a42848bee870306641c080f29a2b0f641ef81c51a2936de1d283869a8b0cfc6a24d859b7e36142e48db68453019405182289d4f0cfc6874e9d9dda38e41df4e8b8ac611342ed4e3d866e0ccc0fe86991d2a028471e8eae9c670c5c32544ab81ba12aa6fbcf8f1f05370e1ec91e707bd36667d084b69acf191c324858a900b409448645658b36155c402427d84fa15948e54d4787723a8a698c21d04d534be1918e8a99db35d427a86c50fde0f8c25a4cdf997a2cda291c52319d932ee65d879a99a316c42dd8b64983b264c2d7898a933b2b541b1899c960b420c4634ab383ee07fc0124ab181520f0a05ec0bd19a12abe73e91ac91eb2ce428488f491fb2d1c28488fc927b141c285893c954f404c8a34a9fa06229e254ac9c1172e0d945514a89a07e0d9c81e4a7d986630dc8488c3a88073ab428c840294db14ac7da86631d62138a530c7af0525296e3bb90469493011c7ba440389fe3ac420149f18baa13f24efc9df13e128ee5b28a6906ce2f324ecc3951ced272e8058aa092db246c4a24533946a13c451743eb8a660faa2a8cfa10316154246cc39b1ce121ae27a8de50816216624184fc906f19543278b048cbf453432f8b248fdf040c84e47ed825221aa3f5c0db1f81190e2cb86428f8b107c3e247cf888a20da3abc1c90f9d11be2378f7e8e2b199c6e146c98d0a1b22362c4f510b11aee33386c4843708d410d46af8ce63dda34ac05123e9048e15e81228c8303ac4e545438c9e3072294c5af2039001e66f80071a1513ae1f184b8800f001c6b3415382a61abc35d44cf807e38ca230c2c11e510de601e83e508c20fea1a0c119020e3e72179c2cd045d09ce7af8e9d1c8d069608a8d74823f047c02fc623156229842a180c5152a439c0628a951faa031454a8ab109da194c338875b0d36017c54f8a5a83370fc481d411f9a5e2aba02fc05f1566031454a811f1512144432c8d3080bf2ac408f8a890ca6031454a84ed1a5e2abc2838a7d14c23f2c3aa875b0eba1be434d871f0bce27647ea80c5152a34bc55786250bd6066c28785410346017a0cdc04f14761a3427f8391074a0d04524411f833634bc5588a6105e6199c08f8ab104e623646978aaf145a14ac27f8a490d163d540a883911476069418ac7550df21ec208fc2f3156209cc46c8fad0fd61fbc559811f1e9e1d5437c8315149213f48b584ff088a05447348a3b1da2460489e43159562047c1398ed911b10bce13988d91f5a34645588d2f155e2a9c52482f312da0c5451d83791566198c7d6827311b21fac3f7886f075a0ebc2348529017111a617c91c286f30e6c7f34315954e2ac47d6827311b234bc55787eb0fde0ae45598fe707220f6c1ec85290366070417480b885e72ac46978aaf154e09cc46c8fc905722acc8628fe6857314ac7aa4273818a142454a41a58caa3f2a0cdc19b14d9067e2978ea68337031454a84f11561047e2878ab30c9e047a02fcde90c52017c52d411f818a2a542a184eb1a62296c08f8a3b06c22ac208fc0c50a8612f454a8ab31a62296c77c86790ee61c043b687150eae1dac37c8df7149238dc0cd83d30a0e29f40d2834d023e067c26785370c8211fc8d681a982a2140a0d2c5e713b20b5c4b682231d71066e2a180c5152a2acc25e8d311df219e452d8df71492142446c876b0df2068c0cd830d235a0544716419b818a34c42a18ab3097a3be433c876d1bee38dc3ab8f09018a2a546988a5b034a06a41e88543097a2acc6a38ef90cf237dc5248e3706721db438a876b0df21fb40a8819b06f20ddc29b8641062a11a424384cf0d2a0ae41398d9905e62762784c0c50a0611fc29b819f06a219a475cceb915613be652d8ab3072a3f946fb8a489d732a9c7208a6c9bef031454a850910da23626a3ca5b097a2acc0628a95155e) (ReplayFast.packedGroup 6 0x48a9414b80020e9486f878f1112436c3238f29050636da082c3a51d261a3409284fd099a178c14440e586ba290a058c3ab1e6902b63058f5c80ab0fdc25a40538002045c0824051844a4552015c02b16d62b0c1ae810d149d00ae015810d09b100ae19583671c3d006606e8e808017156c43340099a8a1cc467540079d560f5a000c053000e002c00080e5005613443ab8000800f001c08a8008801708cc02a805100163204056814b0b8d002e119805500a2002c00c863501620b8a003c4f5000e12da046c5e70119052e00580190bca0822061cf0b07b502c61528208815f17748a140ad882608f4126409f84ea4022029c4f90002014c02881c90299015e6f88f86808f03dc375401b8bda441a003c1151491000600083f1000d00060008007808e006c056809f00a6014427c8115028e40ec0e640018002001c1b080570036011c2748801101e02b404f805300a212cc0a384f909ea07344048ebf03d62402003c00100ae011c00d80af015a206442d835f0f6e38941de882907260b1c1478427083610842fe80c3000e0ffc27a8870800f01540298051111616f425981470162001a061c05500a60c246834057803639743328e252309011e7e4801b8002015c02985730e9e18bc00d80c30012011c27240c380a2014c3f9814d0346052c000877500aa0d341c8833900ae1a143ef84ef018646143fc90750fd206342d18e41194a345c72787670ebe17ec2fc85170e021a441e940c386ae063a00dc62f00a61d3c028814b029a006c1ab80c3031f3aac2fa401b80a218bc029800106ce05340d1814b01ee0d943db80550e9e0d341c8801b001646140c7889b20ea46ec357888b096a15b433c8d910a1e225c83483fa8adb0fc402a80510ed61dcc39286e70e020f4c169826d04ce16540f5832f0ada220a317c05300aa1d3c3179185063e0d4c27c80468c5f13e406145ff8a3a1a1a061c0c3001115ce42d83670fad0b1e02b805500a60b1a184c33f1ac50b1e1638d08851f0154029805119060cfc6324001851e17fc02a883d03d600043e88057109240143178573238a2102147c0010fa220bc02a80530b2a2124802834d07220c2434288350ca613bc33887550df20a3c1ab878310450a3e424882f00021f4480283090d0a20d4277805300aa0d341c8828f108e213c8c28fe720ea2102342c05500ae46ec774852123090c2600087d1200a015c362800880030004184441380a2093411a823918f50c26184828f0b8d0006147884723da07f43e0882f015e014c02881151dda051c87788231e4602c427c802b0926141c000883304ea177c42140b18162027c209462f851e211c3e8805500a6014435187230e561c741ae8deb0dda1d6c3fe8feb069a13a41c8814b1b2203dc4278f731f590c2614780af013e015402887a7061232022ffc05500a209ac17187a6867b0cf419d8cfa8bfb0154029858f9d4e35b2147c849015e02b402b805300a220bc2c788410b4617fc3fe90050fa2389441183bd051e213c1cd85fd1a1e319468486c70c5e108468545fd905e163c42085ff200a1f443fe8e2510460a3c427839b015a02bc1de805700aa0144163833f07fe320c41a842509ea35a2147c5ff0ffa163c42090050fa238944118313015a02bc1de85fd00aa014c00c86891c0617ac421828f0ab617943e082750b9a0cf419d8cf08bff17f405780ad00aa014c1a9834d1cba0c7c1e185ff0d0e030c28e80088bff015402985fd06a60c7c41180af069a02b41e18e5d0fa20e44424858f1082194441785a300ae17ac2ff86851086139c2ad883500120ffc2bd872f0df21e0e73b81510be9163e2fe80af015a015c02a80530b1e1ff41a690750ae60f0c30085928b1f17f4417884900ae0154028865506c61e9c2de858f04d609b42c6855d03d618c441e884300b616bc274912c8bfb20bc42480b100aa014400d86450c9a1e0c42086690cce1ff441a836309de1e9c2de90f104d620f42fe81eb0b5e44b442147839ade011c3238f010f0535be6b788350cd640143e884f71f9304548774d6f905e21242d1805500a613bc6b78665069a213c1c88e4f0bee17744214d6f905e0ffc42484ef00ae01543fe8fc909f235ba7e4c849105e0ffc277805700a60cfc27c8d169f8f17b43124fad86ae208a2cbc5570b2e15a27cdc1c1204d3e0e142838c9eeb01048844def91c634761ae88cc82d31c8c39586f70dba1bb40b4478f874a437c7b147578d3e0144877875709ea002234fce23066e1de479c8e390c8e192418e81eb09d213e427a8def226a1a5443580e50056347402a8f75101219c434f878e9013194c32a88089eff2fcc2b8478f8a121e3a7bac59504da163c17d86ac9bdf1de427c8337127a38e41008f7f226e3e0c7d685951eea37bc7cd89290b52248a7cdc77909f244dc19b8201127a3e6a6f7ce2300361de432486471c723ce471282fb1dae41dc7db81b5028a09b411084eb017237bc1e34fad927a0cdc10091371f061de427c8fad12553f0629784fe9f5b0cdc100893d226e3e0c3bc84f51c723eb4329865515d2142c4734fad866e080449e91371f061de427c84e903d63eb27dbc2f91f553eb649186710d3f1a7c25c4f758b2a1ab47ba82fb1dae051413646e59f5a045419b84b90b4f010c754459d8dca167462085b317a916762d3859d1799))) (q (q (ReplayFast.packedGroup 6 0xbe417480b88dcb1474830445d8dca11742848a4310aa0c2222ec45d0a3a3d5222ec6e50a162b5c08285f50a3a13f48f2845c8dcb1e1437241dd8cc20772372c30911c51a7e08a869f0dc920a61b1896084531c8c38d9124835f0d8c4cf81150d3d01d602e807511fe14240d18b6280eb2f547588bd51666244c6528ccf0a120b1c03a86651052059c5e182c7045206ba667cbd51475329602e8bb116652f567128b3397aa017447f891317a22cca5eac05d12262f5402e891306c20d9c6328bd10ef231ee2848a6698cb238c8fd88cc97ab24745e88ab2905320a40f34847908e1a1a5e8c4b70bea147480341af8b520d9c0d74bb1923a0d9c71288cc9227017427c891316d32ccc47f491389ea13e402e84e916d2244c559805d16d2244c1b08367148619940d78f3904ae1ab45538bad8446045418b91b706a63b940948700835f14245d68a670ca604543388ee509721d540f581ae922724744898d2d06c20d9c329867111c623343aa8665022a3b9418b872503d615ac2aa864a96d317f48fd8a3a966714245b14ab38a122f0a521c8e30a122b6a48ac2751cdd24466e5802490f321e42858509174d21e648a8507122120c617282f101711f866e58756840747b410181fb226e1b42163cb331c3d0176163805d21b606f402e41cd839a176a163c05d058e0ca608783288f7b3ce43e8445d8a3a475c22e84fc8dc7187434645178a4e1a2a194c4b908ca39aa163c05d058e17a408781bd02fa0ca432284b910ee00f41bc8f311e26028c1ee82870d02176a194c1bd02fa437425c88770f7a00f479881cd1e263edc32583dd0dca0eac19442c7821e01740de817d054e0f7a0eecef5058d017602e8d1903ba0f3c5218e2500b90f3e08781bf09f205f42a984630975077602e810f1dd6017408781dc84530d9c43941dd82b6446c7e085e10cf905962838b5e80bb0174418885d02ea059202ed1b30452017451d8475154e0d9c89f889b03ba08a402e8517147611d4553836717be043c35685951c5212e409385e707e221e43478a050dc60b6c1e78f1c80bb08a48d987e11c56043c71484e900ba2cd45b58bdf1786141c5d585e70d1e281416d85490bbe2f6a02ec4b907e2290c7689137166619943ab864b0aaa15a438e875b15660172599d0a915860d745274b319da21ff23f0ca3b0453077408d87e10b2a095c3568e39096e12e40938f011d7e0c740018caf044208a430a87b723252ae680886fa8fc3046c8d991611c720ccc19b83f106360c740f58043096e1ff427481a50bfa15c438e875b0fc2292244dc50717551f863f0867083bb46cc44d81dd0cca043c51d8eb1157216a412b86ad227e088c25c850717563b4489b87ed0eae0d4a55cc89b1476077433291b3021e12e41f88e2909d238ac5218ed1226e1d5c32585550ad21c743ad805d15662f7c27e916b1d9a10fc40c8bdb1e9217b45ea4ab386ce19c43298b6080bb29c402e8a6494871e8c5218a499756141c5e14a4386ce26865af850716c52486275800290e743a4533485f9ec213f23d1ca670a0e298a0eec1dd021e12e4330892106f213f20eec10f09720fc471484e9113646cc3568a3b03ba19345458a5d1c3e31b433887550a0e1c9452d85971d9a2f42347c85f14e1077644d810f097216fc3d1868f03ba25d4135826900c601844908873134107763d181dd008608342f383fa8d1f078c1188f71059e1a3a4d0c30705860b1434749218eb23444345489b82364584199833706360c7422984fc91170c744454897977a13b45d8488b9d7e0804437488384c63592439c08907f5145e28b8b3490e3010c8f6486f8f4e13f2433c2690bb209aa42fc1f31409216e0cc90e2909f038486d48498b6216644d044cd899a13f2082c51d0209000600091dc8f1f00043c7484780023ae2421c0011a291b9600086e49083000467644cf8002133a230c00108c120f60008ab28fdf00043f747ed80021fb21a0c00106811fae00087ea8f3f00043cf43cd80020f3241ac00110dd20ce0008f62905f000483348298002371a411c00119d120660008f9c901f000489e480b8002363a3a4c0010e9120260008e3e9003000449046cb80021b2a156c0010559114e00084528ffb000468d47f9800245ea3f9c001199d1fc6000885e8fd3000440547df800243d23ebc00123e51f4600091d88e67000439946d180021b423e0c0011d9d1ede0008ff68f4f00048d2478380023a623bac001230d1d7e0008e108eaf00048c0474f800244aa398c00120d51c060009134864f000419346db800242ea363c0011f3d1abe0008e828d230004853468580023ada31ac0011d6918be0008e048c17000474343b580023a3a176c00105d902e600080b8804b00040124099876a02622fecfc5179917ee28e8ecc8bf33abc5b442839c760a0a2bac0010cc23bd44054573862e3b82272c4e5164d03960728ab88adb0a0c5b24549879e32e228bcb310b522cca272c3611571134657185a915c911d65b485a916d5104e1b38a6a87a702240bd43cf88ea1caa1abc00110de0ebc8ee91f323850c260008872858f00048ee82f91b850a3e0ad838a851300042ba802485070d9c534424d839a192a104c367023d073600086da8347147427c87f10f1a12d427e8549079e116c2ee84a682cf000428e81671d7217fa0c7c101031b) (ReplayFast.packedGroup 6 0xe9c1748e5e81cb039412b4227874e089c2e883d681cb262c0ac8127211a03924c5c2570b6a3ce451d89178cd22eb22e8c66905860b1426a432386463a6a0acc257024e3ce40ac81c307b60f7c1d383a90ba105660ac8e3b11ff3f74550415984ae056409388739dba0ea438282c31e72174617c80b90a3613f46338e570892112c81b41599c7623fa093c5d1024e38ec43940f582b203d2093c9171542049c1b489be824f1ab448b8aa110e6262c11181bd021e05dc0be84b7097200f41bc8f390b2a056427e8819024e47124c5c9171fb9251630b86150171245e4398e3b122d041e0838024922f23fc43986ad037a16d479c85071752043c6818dcb02ee05643fe47619e5a1d8247fc5b50ad9238e7658a849137417c46a488ba38a0d0c8e848738ba221cc2da885490e71744284894490af0d9c55048039e721654334822318d6162c17482f90c1a200c1d480b890073ce42ca826d069a0be409580b88fbf080469047d9875204ac3bf45d1977616d4616454f9722152e1b38a9c88eb11d45618363131511d61b0836b12ed116647f850b16bd03162a788e280bf017c22c85d1018a1a7c48b405f88ea263c23a854b007203143ec805f0fbe450c5218def06ba31ea3efc1c909891f6623a80c500721e846f787d90a122ccc52147d98d22072427c809d0156154c2ef84a68f4306f40878f6e8397072c17c83de80bf2b841ae805e8d1f33b456f45fd8f061f7a2e8cadd018a0d7434f8a688a970174573868f08eb389401c40c5807238941634039808600ac01c891d01ca2aca01cc0c50086226c01580c500ba00e2015c0430a962f0c48982c70086152c5e18b6b15ca21741af802b1d7e3c044d282010eea141c89b8baa8087010c2e8835d0bfa11d45338509119911d634f84748dab0bec31c85e306a917f602180e508e9174602180c511c6142c2f18ad68a9f142c56b44758086152c23a854b0086290a24ec4f309690a3665f84f31bf5066628c84e281a312742a94043818a010c068835d06c6411434f896081a3010c06290450d3e25dc1b48a2e8073070c3828edd05ee3c2c0d081991cae41b40bc803901a1010e06282c700563afc780831d06360a348e0916100861ff42fe836113410a360df817d0bca178c42b80312326153a044c08902f10316062828d123a14245e180e50a122f0c2a5d1eb058d0a360628b3515ca01745f1839b10ba0a340878e2b037a1a445db8177178639c40a8876b0df239a21dbc39b1bd61bdc718850f035e1ec2146c2c70d3e046c0628ae510ba2dac1af9161066e0ccc4d2804303f20c743fe91b3149106be0a884fe818b06bc0628459122e031422c81af1a19039683081c909f236642a9850320423d82062c0e5035e017414687a1076e1a3c1ae8a6f119a31ec27c9061096a143c6cc83f11d8a140c06284471ec10ede52188030d2103960d780e508b2245c68640e5835e017414680e50f42152c2e8839b06ba1f64715869114ca299c43983b68ba31a3c2a5cae715c6152c1c88edd1c562b6c6f08ad90a223ef428385d08bfb2b5c2838ada8a97200c5738e2b0d222b6456d8de1076f14443b3428d858e06be34f81af076e0a32272cef30a950a3634f877b051911d61b08b68851b017414681af0caa222c27241af835e017456e869f08e9134613a8ebc88eb1344146877b15c62b9c471850b0da906be0d785fd164e0d8434f8474964f1a7c2fe84e5023601741468b2709d212da593c655111719c43aa86f90f6205441b08b6d1dbe1d9a2fec1af09a20174445869f0bf9222e27485768bfb2b0c1468ae702361d9c287836b23da4584199897703f2222a0d7cadd035e17f2272c69f09c924e61778e48922f0d7455346d59f161742347c35d14e518262f791588ba32b842ef8ad6879b070c66183cd12710ede1db85fc88b3134456e439380ba2f3c7878be0851b0a341c98ac2876f0d8423a4393851a3a14593428d99be0e4c65e8ae683cb0794146437b833213fa02ec05d076e18241bd83a5194a177486a891714e20e14572907706b626921c2c3a50cca0e14027437b8c120dec48e8bd115650dee3048ca5140a2cd45e683b700ba178c2ee8bab17b61a7c538868f06f633c4572437b84ea1164189837b02a23f042818f7b207511662ac86fb0dfa1c2c36a872d0ade039c22c85d09053142c5d54385870a3c42304c3b719e218220d4c43f035118265d88c6500ba0edc5d889170c1234741ae9045105133c602e804f075618b41ec4ced86ba29aa674c0db0e612ec637283b6922f1a7c1db48558a12245a1dbcbb110aa2dac02e8ce914e20edc057891317850ede42e84f9076e19945284ce99c4a2ec65e8885500ba226e44d8bc29227142448e489b8bc6226a42ac8551226068c5b1805d015e33aa1dbc1b7076d215648981a310aa0b1c1b38a67013214245d843b7876e20020dbc527036d244e02e8ce917a2244a675c50911fd33a642a805d17a20d9c2f187a2999f13d45364ca58bca01725e8c4f917a1215642a91eb18cb01740b18bd58bc621e242ad1eb00ba2154489cb630bc6059242ad1eb065601741b08c651c76182656d85e30a0e2b5a2d2c5a5178d1176331852b0d1501d63048f6a80bb017422e8855122601d42848bc316670d7453340758dca01d2489cd1d1239215634f807488bb01d402e845c8f0b)) (q (ReplayFast.packedGroup 6 0x1a9c42c8361131f27ec5c98b8916fa2cac7388e7d10591a9e8a1803513be279c58a8b0716362bec55e8f011ce209d418686a70ed525a601a85af1a2524661b08b888f3f1e7c8f585bb006a16bc48c886b91d61424583479f806a16bc68985bb8d3e1e7c2d785bb10d641144b4486b86ba21aa439cb450a0e2cea435c79f0b5e4114435479f8b5e16ec4c7879f1a4a16bc4c7835d11aa1424439498f8b5e00d443588eb0a123494583498ba2262e324bfc4f7079925b658288e092c32b1c1b38a32923733cc5cc491986c21f7a456c035058d223e1ae906290d700d44bf85bb15b916c62d785b08dab0d845ca4605877e3b5c69281b5078e02dc30286d490b30d845cc480187461e0c398c1c50e6116c640085b110a30da4534480192c20d7440048498c0610242c64801806a25dc2d7897e8fd7101c3ba47c792fe1e7e1ae89688e2b0f641ed81b505d91a9603a866501ca13e440045ff8a3a27c42ff4631806205f22d2c0a5060d1626162826c85e30bc4031826e8b030eec352454d807600fc0be454b8f6e05f203ac3b900e914a63f784b88a2f0bbc38244d58a1e1f2a252ce4907b615343058552894302cc050830489371fbc7a04499843e02e223bc8ad0a1626aa1d9c12b07660d32209c3a9076110161b388ce823b273c4fb40e58cca0eec28b4035880a0474072803523d60d542a585a31475101601a80e5023a16bc2cc91eb074f104c5b343559722168c5b2420984122e6a141c5af00b9047608e8405074e0d542d1811d05060d542d1811d10a910161aa85a317750e9e1aa85a3023a03945b24355823a00d407291fb0a9d05961b38a86823b00d42cc85af177a16bc2cc803501ca2d9c1b38a6b1c76142448c40e581ca0594692811c82cb039408e82fb07be06f42f18164868b13fc23f887a844f2a441b489b6836706cc0ab8f4c823b00d401ec529109214a42d2899e806b039479c8595023a00f401a84a1093607241138581017105260a4814d006637d201ac0e5023a00f479c8345006a18c43f583de806b04741a283a9074e00f40728f39006a33a405c403581ca04742ca80351e7200f41a28669014a126423b858d0b12340c1a4855f0fde05940de8050868b00f408e80e5068a178c252835520450d1608e80e51e6a00f424c8164807b04741a2839f00790d1633480e50bca1774832803c868713e473d403d823a00f41d48fd080a3051c63c84b8807b1654072811d006a19a479c8405074e135430186390bc600f408981031032162c0288589068a0d0c3f7403d89aa029438a83011e2600f425c4715897217443d7847f0525135679c82ed1f5602e2202c11d01ca19a479c859507b20bb430184d507b6089438a81330fde0d442028cae8e2b3ce408e80e50b2a0f64176860307b61c5425b474b97662efa38ac66902760d4465786df89d621aa2e8c4b90f8e13fa2c3c0a1222915ce01e817c89ab19a426a43b182560d320ccc3b1076602e20b2c9230b5e21e208ec19902ca0c5c08e80e50cd2180c2b985871e7216548e285610ba104760b283170cd2165408e82250dbe157c1a185888dbf3ce43cf411d862e19a479c85950b1a162c1a185610f3d042608e81088ba3157c3cf4585896e12d41fb87ee890b15842424341868212da242c55f0fde12da0ccc165062e066489785851eb106662ca871502ca3ce40cc82250f3d06666c48165806a05941b58367134616bc4b4418190a212da0b2ccd1183900d60728165044619a479c8595025a44bc3a49179006a41d46b380610c0218141359175007e051a0b2c0e5111e00d40b28199044616540c0858d0dbe379442c41818c0a180c24285950cd2088c3a58f390302147c2e8862e830313f427f818120051b7e11186691ace3b842c640358b2a0bec6358813006a088c3348f3906461214341806310320e9c36f80b8911f088c3348595111718047af87a38b1616342af8e9082cb059411181990f4621ce53385af15211e8e33483230a121e8c46685af11a91e8e79c88730b5e215c3d148738a0e29e442bcd031005059633482231e720c8c1b388570b5e2d8c6818ceb16c6200c0b24857844619a41918f391712340c2838b730fbe200e0878b308fbf2e242848906890b088c3348f390b2a0d3c447834d1ace1214095860501721746417806318d50666111866906463ce42ca85d081cb1ab412b87df033203942d7805d044619ac79c85951c9644bc3a491790c92359c00180610752200c20491d301711f7e12b819901ca16a42d782231b123ac20ccc1990d59187e0df900e8333095c0cc80e5044619a41918f390b2a2a9c2e8c3170fbe2064445419990ae42340cc887302c6088c33480e50b5e165419185d100ba187a439c91b01ca16bc69688730331246e072891b1c76215c553491b9236039242bd16501c906660cc86ac87273d54243804e833303942d485af1782095c1c981990a1225b20ccc59517822ed41118669064613b42888f391c76043c81d8eb1037a05f401e881923a213ac71041279eca2e0a072c0e5024e056633584f7025a0662072c0e50d590426084802481cb049c79c859501ca072411381591dea0eac7aa83d70a4e095c17c80b882b3039409381c917b21654113866902b2095c11183230c3f0a4c6f2858d0902187a072c0e504ae2e5479c891710ad039607286ac8ba3) (ReplayFast.packedGroup 6 0x1dd64978507123d1c3e277805e8d4f1984139864a8c6b0d7435340cb8c6a47ac0654635911e0d7452980cb077b13e416383bd07e212d22c5c5590e1d032e2c58e25019600e408a87df0c6a1cee5f983bc8b17032c1ae8a8b0823142446540cb8b1606fc445810d06663afc799817d02ee153432487751e36051c06586991c7a023c038844518ce104439d83ee91170d742c58655018a294c527888f09de043c27c8d79097520e61f284fc8e9306fc08784f921e5162e6f1810f018a0d8c3a48839151626448b083331c4a24f42c58e2f07e22e241868b2913f205447ab82751d921c8a3a4c0c50caa19c43aa875b0e121c9408780c50e9244dc79c84b907e23d5c447880193960cca3a4c10f018a1d245f980c51eae2df4447899316e601c421e8b908e9301743a4477ba33a13fa3a4cb651b062db22d3cebf0236169c8b0473592ae257c0f789cc8e6723842858ac4856317bc2c18f8b1f0a0ac431246b389263f1a347c49317d1197e160823081e303c41994635920614245bd461f8bda3cda302c4f90799167627c861e807b00f42ce45d18ca6197a139c64704e5168e1618ef887d7198c1f5458d80ba2f3a29ac66b0e9111262d18e42877b13bc642438189ee1cca10cc8e50431002e32e800a868b2ba42838af880e347bc038433590f6113c05a8eff06890c5e172826884e70e042fa4189816a1742038c0710b7a06241398e3905f63b5c09f8c6a84e7062418b8669044601c42de912f1116029a0c4c0710b7a062479c89b305f63b5c83b818d04e620041d086030c72112431a84fc84e716f479c82fb1dae41dc1de8604831338948f58071031204540d2827313e23ce406288370ce21d54392858b0a6a21ac25c91370669162e89b80528a6b031441b86710eaa1c943a985350b160d841db8d831659162e06288370ce21d4c6f5893113be246485a898e8a6b031448d87cf09720cd64e5833484e7031403885bd031206944f8868f02ea069441b86710eaa1c9408a8f011d7e40ec02981eb07e213ac2b88caf14ee277c35941898b7a18043308e471ebe09cc5e487a30e6a06221dec6011ebe0eb431a8638810b021402242eb8ac2162a0c4c6010a6a391c2de8273077a163405182eb0bc6384a038c69f0ef606248f580a7110238ec08a89171cce01c23bdc69f031206948f58e2512d203143bd8ffd0ce21d5439286f911b223ec477cebf1ae2458246cc5091315155628488ee831315540c4869f014f19a41118317069e245c05480a68313155402f81a50d3e38944f78233018a27740c491eb018a20dc33887531bd6236455f8b0b159e31f457f49ef8d3e20dc4ee891b23d60314338875b0d3627bc08a8a4293df2c444f790d915a9290e06284b907e231b452149dda3d627c246cc36117162e0446c8b2c83133d3c3aa87370c9e3e2c2f7858313be277489282dd225a0b6c13a818894870d845d04555a3f619842aa8f391f6e000430a852f0d0d15563308555031f209c18c818f0abe192a2aad1eb034a155402e89f1022a3ce425c83f11486014c89b85e8948721ac4768c8515f214244734a39a26e272a2aac05d13e2198406286550ce21d5439281151e7212e41f883610aaa3afc02981eb226e24045b985071711155679c8b710f9e272c32585550ad21f7a45fca130a1222fa4a1c943185527de0ba805307ee45824f8d0ab1bc5279e0848701066d22d645a850913c9273e5768507160d272e18d81091b961dd2476cb0b0a1223b20c6c775031920363c085091019252e1b1894a8f7b1984343883507be185417c87bc926330242848930928714244a148f991f214245a249c3837a35920d9c0a10365252e80b8a3c831b1b4400f818c9217045465f430b83423c2a151c2a3061523ee477894b1182242c7ca88fa831f063c77649bd9bb62b444cc49b384023cba4d5c35d068120ce3308832934700d458b859916392686455850b135123ae576850b11d526764dc84ed1365261e329865515f525a632986551601241e0a780e9029914d629a8750832f19543288b1282e7065c0b981468eb30574281461b8c3609b2296c52d0a561d621aac65106a91a3e3478b7091cb23941ae8ffa91cb2b341b38a38822f06841ed4053822e08040fc8052822f0cc419b81170ee9014e3ba8053066523361b38ac68d1f0d841a0c68f0a120d02456c5090a0e229a42cc987133921262858d008d1f239428388e885c32dcc2858906818b1a3c01a80c505c11b562858e8c86ab194c32a8afc818b168c2d7868f018a00d4589869f06a90a3628c828c8d1f1b5406289c3006a031436a868f0b320d7401a8adc8dab031436a89bc8bff19142ff46d586ba1b521aac36106a91b562d185af018a00d458942e19c4a010a062c2e1006a031402f45b194c6142c46640c585c200d40218e25018a0b8445640c58daa46cc34f82e10daa178c0628d0d1a4a16c2062c03501891b5617080350086450c5ea43818a3a0e0434546b59c56043c0de817d1eda05da170c5af05c216d401a8b170daa0b842da85af006a1a7c4e542e18bca0b821c7c38f0d6a326c2158ca28f3f13d402a87ef1ae91a9e3bb850b119516ee1b388e08b17042419943418a162baa170c79f23661e7c2dd80351e7216548a186a70cc218047af82730b161e8c2c6884905c20d02353d14312d216bc01a89df1c56))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc78e855718a10a1e2e984dc846f14c48cd40218d3e008476a85e100e100868fd80208463400c8e384fe8043008434f83ee821324c40844021a3f600820c6c665077239d2029c5570af900de780818d021a3afc0df823113660a1a010c69f00e2177c79c869f00e2389400e80370236014c2bb9161066621c40118021089a38bc323860d051208dc78d852f028e1edc3098e8b09bb1f8c34440379e721a7c0388e250fb6130408a84b90b7e21dc3d783fb006e1c0432f44c1803a19842ae864b06360c744b6442d9ec221f2206cefb09fa103426e8f188853142c60143c58192189a1c3c38719ca0f12211c437084a37546fc8dcc83130624530442188b63d821f4d1831f7106263ce81890cf900ae0158b3c831b191c0c6401da3d60072143c17d04c70a8c0478031050d08c60868ebf037e220a0c6cf391d5a146402983e91fd905162268502803b108c8728423003a10a2015cb7915ea282c7ca8c02803b05142f2869f08460514015823104c617740c68cf5003a0efc8b083e30ac6046c25b8801066638bc18681510c1a108430184c10b36176a210cdaf1b4e109c64c4263828a178c211814519121a7c11885dd031a10b401585bd0b2a0efc8b083e302363afc31983331c5e098c186815108421304301cc4f188217dc62344c18c0623bc26087228c0740ac5ae45db9802141c61944219b4e36b42108c98885b1a7c67a83ef8bba01c20a2c423028a10b41f7457b8aae15ec781856a8ac732bc78043efa2c2108a0a2c42307de0512143c0a30c3505162118c890bd2004c1188563089a17842ed869300460a1c21180a3011e46ac2d285bf04da15dc0a286d28b4b35842c94231884608c4214c17500a508c6211823107df0f8c8b042318852108c118842d08463c04086864921ba0fbc0294429884601dc02984450463108c2bb842308523c04644831b021a18ac8b08f391c5643ac3168f1b0c1a09b40a382cf0462180c3db4429884615dc2d2869f084604346448f0122c23ce471590eb1e3617a4214860d80623652214c429028e000c110860d0f6d16962118ebf04c6043464485bf22c23ce471590eb1e3617a40a3860d0c1e1eda2c4c2c5060d10a621482cf0b1110a631085a50c35108e71287788833018c0e3814c835b3c0c0d644178832108c20b8dbb083a36d21e8cd4107a2367a20ccf25083236e420f8db2882f10a420b8dc48ef31de427c88368cbf09bc32f826a8923376424848378d3e0efc08a91ed066607e418e883719ea25ec4f39137125525ee7338cba906f04548f681eb0d3e12dc27484f5005620dc03884b90bbe0fc4480892292db3ce43ed89e692d331546198511183525866d48c950842368a4afcf6110f52566038892a8fb700843ed49578fa20f62498c44d10f5247e61b8511184120363e78f3900491f6e226829283730f641ed82e9037202e22edc5630bb5157e39286a28a83468427f44e79802137e2858948891b124c2a04473943a16ac51340c381860f7a21dc0a5095510d6273813709bd10c633388190b2503e64388eee814b02dc052830481c7038c07c442f9a7a108469c442b886210ac21d842f086a3272236c47308da328a218c42b091a10c42148cb0891b328421b8dba886710cc2468493135910ce4dc848f134d10b60ba811b0abd10ae48f8433085610b46594433995a10cc6e9449197be2eac2488bc28d9721c403b83e50da107363ed81cc8d7f0274054830488f71afc40641cd894e11ec36580ab039924be65a823d1af9247e6de8db90872327a48cc89f0a12256205fc0bf1cc524264a68509186d1726207838e883717246c2841b12311d967a28cb88d7f1d94484438f871e1afa2e4ccab1916172465b491b936a0ffc4e249199b9a37042e48d8a895b17bc25648018966157e1fb880085d719242af82ea92132f4c5f048e5891a301246cc0b71cb520560d08d43016e0f1a406cf8d17b9059e33281668f47156c2fb9091097e15ea3bdc77b07ca140a381c9a70a1622a2220c50d0e0611023a4c31f0f9e1d5a13bc27710321fe239dc6510ca62dfa163d05d09aa4242065c66504463d7c30085bd0f4501c616380cb00e2063447642c7a3d61cea0c6c2c71c560632296ca2d0a591cee0388a40831b032c0388b0b102a031457f865309da19c43aa87250a0e043c578913709723b441f88b150ae2179c4f481f31e7a047c0c6898089cb0f2c31343bd8a32239475643458d323592163ce2b0e9101c603891eb1a2601c406582c71c5612744b6850b09ca1dda163c07101960ef44b0407181960b1c39d82c7068a032c06281a5022a01c489b88d910d6203489689cb224d1cee0d28de0858f032c5458d130a1225b4715810f058e1cec4b040718ca625ec0388354868b032c06283411c56043c1a28653096e12e427483f118da273a14ac3cb052918d62488de881970d8431a91eb0195211627789008197032c5c588450a122422422c0cb0c6a246408a8845111524660658b770c6a47ac2838b8a8407045410146359482032e06581a50c69242e272849c911f06ec67b452d8cc614b231ac0c5019618d427a84b507e219542728a8b111e0b1c2788c6c8c6b0d8431a48fb86c62632472d02d1fe918d647280cb1c56242c31a48e586c22dc471580cb86c2032a46cc175022a222e89b89cb1e011f7e27884ef1815) (q (ReplayFast.packedGroup 6 0x13bc36581e717c90cc621a83308b5f1cc42d780350e06017a398c435125a1c24119843507923d3c3aa875b0ea61a6c6f58731018224a43a582910e9e14243c4878705621784493474f852210d44948f4f0ea637ac3ad869b04660f244308863056217845f6474b8e4a1d2c284873b11711d2e3928a070e773cac84c8f7c8e631c241198435079203042f28f4f0eaa1c9421a887906ba0d0436587310a1222e488f89248e63281c88f8bea8e13007421a88ce8e07177406247019522141c53c4435839210d45ec86e389f2257c7a044bf9fae12fc15d46d38aae4212368cf4f0d4e1d5425a85570e4a3b4a365c2fb0b7a204a353ca7b0a16235a349c0d707d11746843908a8a3314644b144358ba2072427c834320c211e406b8434894f0e441698e5e81af035c253462b85f20ba43f945d1998a3494315459f8ac2167a25ec4bd0ba11a3e63185c68a9743742a541738c0e1d3a0b8c17102e5197e1d58ff0870b0e1482d42898a020a222a8ca891eed034e09f80d281d703ac2a844498ca6112204cc09910d9194630e8481090e13f231bc275148918d62e382e28c6717cc79b462d8a122352315c3430d22392431b86be8c43141c7ff461f9e721fe230dd1b91ffd003600687b723a915ce08585728c2f174c5c18b7f16de187c5b04613932a0da452c460f86ce16c630784ef0b61183e53a850b11a110162028b708c1b378c1b382808bff17fc1b587928bff1f541b487aa8bfb30343a545d39cb2047a0b2c6530ca2059439d43e599c60cb46ad433590fa12dc25a83e50669151e2a384ed09e22ee22a3c547178903ce079864a8b4f070c7a645a592522fb47c5892c8b3f0c8467c41e58cd20792084c8cf06d204222c8c4f910f916060a1860c8ac71b0c13341d384ce074c0a3454789de3042299ca010a8110f63aa875b0df21c242998e7716862cdc5ab8b3f087a2d22299ca73155a2a3c540843d153514b62848a928867252c219452b927643e44b345058a560da41ae85048a5746d41b185328a330d8c518450592fa13c44bb44c189820d0c27c81c90292393409a84ba8983418427c81c9086b0a341f4443393060d744b743eb961a13c457143ad952e13c4537433184660cc21bbca6b09e22a4a198c3c901810c361ae8af285d73ce434842df87e23b8a151d0bf153503ce0798540852737841ae8281a27213c4874422987961162110c2810bf9063e1b1836b0e6505be47b88f48143028488740a7814e3c2205ac1151c7200ee712803a814f0b7c5d182df031d02561148cb88077025408690dd1116025401d852d012a00ec11085e5021a437400e91b30972171c3d7887710e2009427585e100e2029c3308fa90d8d029e12b85c70072128c1168293016a029c0b784910a0e35dc57a821518010a4e219891b1b8909ce3098611017106561898194807704340de833707be05f401d82a284c70d7c58f4221812a080600e85a683f70eb475141a59e7e198c29585910d160b4430e83eb0902141204ac1a50129063e16c89fe82030d844bc409583f6063c080809503f6179c2ff86a6831f07ec2f0818e83fb0d041b1810883f70254330801d0ed247b207cc9b70a1222aa04ac0f9012a47ac080c92b1e721f3c4e5810081f303e40c7c69f00e104264568702820334dc19881fb0da103e62f080958d3e0252000c835075e067c3988000812b388c04a87cf1e72272a04ac10112b2040400e8e230c8e025418e85dd052601dc07c801d0b820c0c3238769049e062207cc355003a1704181831b0c8e1da408484b7049e13a407c410184e6388a010ceff1f42008207cc01d01f226ec28389ae81f300742cf86710eb61a6c08080f908ea0d8421989551bd226f20c4c9bb0a1222c20b7c35f161d04c62858b788203229c45788a9113e18d445240f98a12264205acad3173a2e141ff816e814f0d7c5914021816602d41d786e2803b008405388270632007411190731c723a9407482011011007600e80210cc2063c053c1310042029c333801d198214ac07c8111020210d43f5880e81f335d4053c0210d3e03e4053801c81f303e4098c0211e72245a07cc0211e72045449e84b7097206244fb8f011d7e08dc175860d10ee1ebc07c8453026213f40a3852f0f6e088430b85a48313045425c84b71e7207f4400818883fb1304010402b9186142450b4021805627dc01041f9a3622f8a010c1150042158a01bc6650b01008601085e30055008601085e70055008608a91ed03d60084015869f23d612e402e86ad213e0fc40dd85710e4a1d0c01b8509129e43644614037806e30e20ddc9470a1230ba01bcc33142e006c2ef8c3680571464872802b003a38ec28c402b8a32322428c8e3b04c6174c28c80371e02191c186810d03fa07e434f802122c205d425b8e2f0d9618340a88f1b1f0213f40a3852f0376151c2f4882f0f821a2431c83910b2a180c47787230dee00ac1bb8507168d180e5fd8507185d174e75f8518806f146471d8036850f0e3c02e4037806e1462131c519023635d20fec5191c763afc08d9161003a07e40fe820106661b2c1fd85dd0c8e13f429782871d16184c131457d891e1a3a131c5191d7e08040fe811b02ea38ec2df82630a9515ee1ff857a8aef2fec28589468adf31f461045639c7200720c4c189097114668f58021125513762cd8c3287df) (ReplayFast.packedGroup 6 0x142415882a2864f142415142f185e2015c2f1832711121e3c86d80d90c8e03846db86af070314bc26642f185e20c9c02b85e706ee0e0447688b5066214240f98acb199e239a1c0cb0b146a2aec4748cd702d22792198c8c70a1228d2193c2f101f62c4428488f285e303ec17881c921b620843484149864e2ff40a443278a4e1f443158e5e85e3015c158c4f9070103ee02b82f10d3e015c07d8f390bbe0ac434885e307920dcc219850506610ac602b80fb0bbe3ce42f1801d03720ac41ae811f064e13a425a83ad07e23d2c26a8ec4864f007402b80fb0bbe0ac41ae811f0bc63ce40dc83c906e6032446d8509152d0ac602b80fb1e7206e42ef85e307920dcc15884e9096a12dc02a818100be0fac6f083f1064e13c458585591eae3de40818723083a203c38c82bb16110ac600e864f11da0ac489680c90aaa335a0dcc1cb18ce1e0c0dc443584721aa2198c0c90662047a064cf4f0eb61a6c3aa87370c9e44b42f785831d7a189412080c886630d7480a811e81f7015c07d82f18bbe01c207dc69f06620d741b1843501f60bc429543318d3e10d407d8330886b03ec26043fd888e164207dc0570bce03ea158c5e700ad03ee00e834100ae0ac41fe835d06ee047c6c1887b087e03ec274845f09690ff600e834106ee0ff4274887d096a017c1f5843f07e213c47a58b0a87fb0d047a78755086a22d2158c01d0682015c158835d06ee047c4858d8310f610fc07d84e922de12d41f88f4a81f73d3c3aa87530e6e182407d42b1803a08cc1e4834100ae0ddc1fe8f4f0eaa1d6c3a9869b1bd610d44f489eb0f7e1eec15844358e6e1c9439d8a3d023e134451543fd89d20e0643e902106850dde2ef80568683178c02b43318a56142480c88c6861b0c342748377096a0fc477b430d9a7614b446b42f18a122282170d1370972372c3da41dd835239ba0b7c63713a5059e46482751165008628e84b90bea3cec2ba802082bb285428488c081f70edc525405782ba015c00e80fb02ce0d8447d4167a2222b120aec05701f6007419840fb8d3e015e0ae835d068203ec2d4815d00ae1c0c18640fb80ae1ddc0b3815d00ae03ec0b7835d100e2bcc17081dd15ed0b861ae816f1272278c32782e10e861dac1a190610912143c31484a70cf10b868528f2a81f7059c0ae8057008e07ac1ae81c9100e2bbc5798f070e461c746f5875b1eb603ec57b83810e1e2ba207dcd9101f61e420b4c1691971059e02b8d2502dd057602b8777119e015c3ee869080af015c1b3805706c2142c46340578a16015a06bc8770e81015e06b805706ba238447986e50681035e463865500ae237c465804703d6035c08f855902ba234c6d8805c82bb1df434840d79196015c46f877d119e0e040e49061068613e429283e90bba035a02bc05706ba0da433980c10f021a444704057918e0d8c3be88cb0ce61a440604047808e015c0ae801d06d626820aec057008e0d9c84a4101843a44ba023c04705c2015e178804702ba101427c84b507e20604080816702b200d421683fb205e015c1b384351501015e5b78b5f16ea13bc02b8f5a82bb011c0ae84050a0e142c5b8801d06d622a20aec101008e05742858ea509f2059c7d9415d82ba0bc6752810082bb193c0808035008e116479c87711e8213e40818113066a12d418f83f104ee05744cb896518da3d5c3918deb0e321e8c353847706ca184a0aec4590a1613e419a84b50ef605743b880471e723d04081810102260c7c13b84f9006a0ff442f85e50a3616fc41882f1093209a222cc101006a011c371831f0bc2142c79c8f4109f2057c0ac811304ee0ff625a83f107fa0d9c21ac5b10da10ff632788cb116e240c22c81f310890aae5b38a4f1f3204720c7c06301710406023818f020100ee465803b121d040602382ab07fa04044c643fd808e0aac198c50b11450aae02382ab008e00744248a5a85730ae41ae88cc8573294c1b08a3285570d741b3873285071dac3a1853b218507f62ab870b0e423fcc783416f8a320da41ae8978808f011c21a816f086a011c0fe416f9d4a0422023c43512460a0c27480470dc242342164047808e17941554047803a011c06285a90b3217744d1835d1551011e141833105720a0c2748331086a0ff42af86650f1e05bc5038beb167207cc023416f886a0cc41fe855f02de1f0c184416f866219943c7828309d210d40f986d502de011e2ab8047096d1c2633182808dc31c24141833100ba13c42afc43520e2142c85142b989e20172141c2830662223421a89ab0e110a0e1988283066210d42af87090a0e14243a5875506ba19c41a0865305721dd2321c44b09f9157e19884350e12157c0fd89ab04460eac1c984130ac60be43f9455f8e1210d4321855f17de2fac7f5874b0ea9157e3218709086a1b54494850b1eb622ec3aa81f30abd190e3848331086a0bec32188650fe2428a321c4351e721fc42859070866310d419889228b5f2fac284892486630cc43b442ab8b7e0bbc2f0826f04d20f6475982ab0dc20e7c66e43fd803a233a198c4350b5e0cc4278887886631c2439885af09d20d7421a833117de2bac1fe8be509de2e9a1fec8651c963b6c362812d0a1e0ff42418e450c8602e43ec8bea8ed310d4496474f953613c453947318b5e1cc4278843510f11cc619887090b5e10d41ae8ba715d6))) (q (q (ReplayFast.packedGroup 6 0x8244fe81f314b108261b38a9313ae436455441e5821e19a481d822307f20c8c3fe859f0bbe450c0f2410980a2042427c8209003a3a9408a87170975082608480510412011c27c80d7096908260df810f0c621672084d1fb00a2042401a860d04b20594202810f0411096602886690ec201440238259060f043c2de822304d6160425b42098ce22fcc3aa87251f0e15c41d88507142207cc549410980a2042420282090c3619a41118323060e099c81d8e2907da15cc09d85a306990fb643b810f0cd220641fd84eb0b2621bc2c482c5090e033c2a5420980a219a43b0410980a200d40b285bf0c1a101408481eb0c36043c10483078b0238a2104c26b04de087c1838dff126d042633887550e4a0fb422c4051a3f6042402885e708ed01461048109054a3922001c1bd19a631a4863810f0662020c25c80510f5e0fec13b84eb068e000a21ec05508790d461eb814102761f841a8443d8cd21212084c2090212431c15386c0825b0a041b4899c821304b42f38108825b0824177812d087a31ac11186c30722204c0ff81eb0cd20c8c84682290bca223434180350776178402b8489184a129c338912d0ea6307c61a8fcf18b1129e27485328913122440685a4891319bc2a381910bf910f609682090bce223417781e70a8608a401a8489037a431c8d3810f02ee020c1c8839f0972054425b83f10f5e1e9c27484fd0ce2143c3b3843c8913079c2f28929008e07ac446854305de00d424486710eaa1c9435188790f8a16ba244c54705e21aa4263821107221322178c7df112d08a610e81f704d108260968209045217fc24482f10937214c29a82251081122611489650bfe082409682f10912126633484f900aa121624290c1044a1612244d19709de194c2a887c503d611de8d9804685e3100c114c5e50412088c096822922f244bc6b385e10d923b6a114c2f1236608a2178c5e70452082409682ad8cd2088c19191c1021e40ec43b82ad076609aa156c83d12420ab2114c5e705e2082610481590bca08248d9822885cb087c172826c84530594104812d006a08a44b2919709de11dc23dc47b07fe13e402a8fbe88f7184c1b3836b12d511de02381eb07d908a62f3822880a717e489983a70be6014c67e8fde88b317e435183a6888f0fc4480404583fe0112204c5f9074e11ec3c58596810313e402a866501ca211c2928081031a0c5c0ff87568453011c0fb8f39008e07ac0b28209006a13e424d84b507e20f9c2b887230e3a1c946f5875b0e861024338822909de178430786168453011c0f585f922660e9c6c882290f211026332864b063e178419a4317843e0c5a104c1e70411100e2f3825887d7141c2a8420987d6043c2f0803502ca183433887550e4a12e41f88c6d1f0e08221f6c6710eaa1c9478387c507610fae2f3840487c703643a4818d006e02e2022c06100890ec68208a7a825b179409642598c421542096c5c70bca0ec449c85bf07620964111866b09ee04b48bc91bb09c6148c2908ab110150ec62f283b104b216fc17786830777392c09684f50d8a391420487f28763179c1d88e2b04b10ec600e840484b3179c12c40df81be16fa12cc25900ae09648d981b7003a18341118259006a043c8e08331076217841d9826702560ddc3aa872509720fc47ab811f06ce36342838b768257088c095803b10610ece11191c10cd20c8c03083b307760f0e18f82768777470408784b7027a41cc1a687571c6e20e481d412b821e04ac42d834c876719a4111832300c22064198810f054612dc4a286df1fdd0ec63348223064616f400e803503d607fc41e881909720f8c1f8868f0ae21c743ad837707030a8c4a24331821e223a12cc5e70662011c12c85e50b7e19a41918380875b20640794381a11a0bbc34181610cd224e4446838107da03ca1c0d08d0cd224e444682ef0d0615740794377a2d23eea06fc22305463bd46a380818ebe02e4418808101bd0d061d9812b069a45d40a64331836e179c17842d189f201541118669090a0cc41688341063e192a1a0c3c322ea04ac1a042d1816e0b447c94341844641cc0a680610ead0cc6739832109350c9e3e78d030fde2442178c01d080a13e479c8047044619a4191883d010f40bc2164045810e044c1fc804485470eec1d841b78bca16fa0b7c72f0ed612fa0b3c645096a07a41f891488293076410640fb81f600840de810f1c56431c7168cf71e36020c0a3805700c903ee07d86b5004103ee194802081c3119485640d98a5e478a02bc2ef0d8100ee29786151eb9008601083770189008601080fb008602d402b8a8b01b20d741b085090075036601080fb008602d402b8a8b066214242dd405780ae008403880fb0bf6010e42c801d0e8d008634f80fb00ae0bc41ae802109d2010c070878f074a1c2486f80d881c31fec348874e80870084178835d01f6010c07084e914da0a02070c0571e7213a406ccd2720c20d0c0e481b70a4a127c0a440438e9e015c2748055008613bc2018a8e80430bc41ae80fb00ae008406c88df0ff61a4419340d991121e3c86d80d90c8e03846db86af0bc60e02010c2f106ba195402b85e7004219c43aa87370bbe047c63683f1097221ec21f8e6f02ce14240b7402180ae0a8c79c834105e20d741d6811f0caa31b41f88020875b015c2fd82a385e20d7407d805711be) (ReplayFast.packedGroup 6 0x285c5078a290ae2394c63e419f803638ac5078a17145214440879137010a1d5c5028d1901ea04a413b8a27033e288a042c10f00c20fe4042419f8926209207ec10f019644dc715801d0466006c25b84b91a3213a41f883f90eae03f4202840d01ea1ff40e7821d025207642ef81eb0ec2067c2b8864d02661c8c389876b0dee1c6c0968a7d03a204840eac675058e19e48be902a82432d746138c55231207e42eb8e791aba048426941d198b62e7c2b78b58825b143c4b484ff02a204b416385d716b904b648f8c5a8253043c25c83f9226e1d5c07a87fd043a38ac20284b7025a19142ef81d11c6e07a41a6828b203d03d609480f483a3043c89b84b907f21d5c25b916b09fa466c3fe8443043a20bc0f48267041e04f609e834c833f2adc08f8aab23160a8a096c10f096e44dc2ef864b0ace08741a78353046204f485c40fd821e006c0658d1909720fc42288e2b003a08cc19c80fd03d61d840a487410ae2193433485df043a1c8c2df86191bee35fc6f5871b1b26061c8c486cd0cea25a40b181d50a220b1c61040fd821e058c119801b067207942df85df0c3237dc6ad8ce303e607d407e836f0dea1ac2065c01b04220744332810f1c56007400d8761097221dc0968075846e199403a80cb033e02e43db882f00c6051c133834706921cfc3258e030acd074600d81d10423451450b41e3821e035c25c41d1803600740878e2b09720fc404c80c902ba04cc7be876b0e461bdc0b78b47171e303c4ec83950cb2054476f867882df141c5f38b3d18fa2de2096c12d0e8604cc0aed141153104b60968c39171e12446f4412d8a0e2eac60290d916f1032661d8507180d006e79c801a80a3088c839401b80361a7c00d81d100a203061a184f903922f6425a842110f901460e880510182081c02380c909d2161400f8109003600d425a825905020fc417883690aae3e1c392815d0a8e05bc2f1812c82df05bc14189b082bb0c8433281e30cbd032601a82111e9e1d540e880510182081c023801b01920da40998918819300d47a787550e6e0324788815f0bbe178c138825902b9084602881d10182084448c8369116614244e9421180a204240e8803504220c2400d421184221d54099836c807f00fc10640c180a2042400d81d10182089433984e9006a12d41f88285211a3c441388149008e177c17885fd054717dc8044285896e040c0c084b50a6621f4209821d0f4d089608482a30a8d030601a82251e9e1d5439b80510212074400d80c10192423483c8f1104e2052402385df02bb047c200912482933cb40a440c9806a233c2ef811f1b06040c43d8259087e0c32060c0351e9e1d4c6f587550792014409980c106e6423483c8f1102ba03241d385df050a011c796820c874f2884509910b1419030601a8f4f0eaa04cc3398233079203043a585df074e1a0c2a08eff1b0622fa1d3cf4f0eb61a6c16982fb02ba160c3148a130926280a112c05103a2006c08482a3044a0db685b8a9a854719943c783ab07263d543b08531008e1e143e783510ac608742c24225844a23142848a18844b00d40998755042319c432989350a1230420e8c05100361a4471580b1037a043c0bb90c709720de427e858701c23cc2099c7250e75006e02881090035049e3358f531f6a088c440832305460582080c3210201042608481e70f3e0c84112912e821338ac8fd866b0ec2011a00dd1fb0035014e327904a8037006c2f181088037006c4b2865303a204240288035232e171c2778053093211ea029c6710eb61a6c3aa86e70e4a3ffc1f68735120215ac1f885090c7e12e484988ca80370744084805309f216140b2801a81cb13e42c2821d06421994072818d06a61d7c099411d841212da00dc5bf043a13e402880351e82068c25a83f1041207ac2b885df0e461c7439287190eb61d0c1bb801b170e04745bf8b61024e174c7e3841d0aae0aea08ec4ef0bf21b3c5b3401b86ce047c8b7811d09de2a1c00d89d0823b047416d8408841309a4135813500c61ae41a6416589f2161400f8258826713e4099855280a7183401a836d02ca19c43aa86e70e4a014c104856b1efe3c1c31f80f7065e2962104c05103a208240f9841114a9082645b850913f1014e306803502ca19c43ad869b0e521d543928051074e08240f5805284130ec422c40538b7e082402e8052841308242ab8f8707fe0fc42bf84b5097208440a1826a86db074408482bd8cd2088c1918259864e09648178d030fdd09661938dcb07850746084803503a20962155c5dd132d09668d9860d12ca194c0878bf318da177c4cb41d1821209648d9860d021e014401a8339046610140b286710eaa1c9423b8f7f0c1a0594338875b0e521d5439282ab090a2964529836d0aae0ffc22486ef0afe0af434b81d0890b07cc4fe8bf31f0d11de1b391b30c1a05940cd8c6d0bbe047a202c10f226e19a411185bd23a20c8c2b0880284b3043c028803504b210140df859d0d3205f2202c965232e13bc32986710eb61a6c3aa8725021e3ffc1f687351efd0fb61b3836b12de43644a94259a36618348d98258876344741044259821e00d41d88f7f021e2fcc12c43a7874e049a1d8c10900a200d438e875b06ee19c433281650ec207921d3c367150637a44e842598212014401a81eb03ca059433887550eb61c9434d8f87074e)) (q (ReplayFast.packedGroup 6 0x440c005402589ca3642006c00d09f200941e680c0804b00942f180250bca0034012802d043a46cc27c8f410226040c3f784b50f4e023a016cf41008a1a9427c802d096901168d984f900c500b600e80d704ce42e417e83410f1a02e2012c00d003600b4012804501be0202022c04509f201543ab858500a2040410e81f705a218646fb86ad0b7e103c6e68dd704d63d04094813502ce348c2618c20804b0034016802509f246cc2df8f410226040c03087ef00ba12d43d38087011f087c27c84b5085a217c3ac831f0a361cfc05c834b0831021e27c826d00c7018c09a834d085a217c28d819880c321dc25a405d896a1e9c216885f0eb2146c418402d801a006c7a0802d01ca46cc0b284f90b0a08747a086ad0b7e017413686ab027e04d41a68c670bbe1d8c6fb8d4107a233340b6890c80bb13e42c291b3043a05942df811d03d6097c16985bf0d5a13e463385df096a37f46fb83f11bae3e9465b842317bd00b600680251e8246cc00e84f90b7e10b425a8f6110be00b406b87590a360824137821f031d00b608984f9003a10b425a885f063e0fec06b851b0e7e08241a5825b08c20532012cf410226040c40c91b309f2021c30f400d801a0094095802d0bca018417d86830fe2079c83c8eff0a8100b60958025003608cc19c83c906e21bcc350800d011e0bbc446805d027a177c30c8df70d5a16fc1148585028612cc0a08cb71b7e35040168f048197124c0ed405d911a017409382ef0d06223408181130cd2423406583ac80bb017413f87da811f04ac089801b04660ce401283c906e21bbc34b86f10e1a003404780f3026e199402783ab07263f843a4834e826f04f430c8df708a2044c11983390d5a16fc3a4840d1b9a11bc6e8844508861fbc0e7821d082635fc3c28217055e367a01bc77f026e00dc25a40f3811e04ac012800d01e6013c1d58393070a3f841a68137085903ce006812b011e009400d81270206044c3348223211a032c40c80f2827b040c12c412b80360034096812a80c30bec341801d0cd2088c36585bd07760c8c1368061041a206401191d08257006c012808f04660ce41e483710de21c34006813d08a244dc0958d75057a1ab42df86191bee103c6e684b908de0fc47a48908827b023c012800d0612006c09386690446423419184131aea05842a0412d8bc624aa095cf5507260eac3329137096e14c43c28350811f177c04740f3882603ca094c1130fde1d5c10e8e6d04d5049e30c84a30d5a16fc6fb8dd50243124461c88e517bd017608181130fde20f43ab827c80a307dc13e4025804a179c0474025811e178c012808f001a0064090403782260fdc3ab80508033040c089805d0cca007409380d90ec21d241f18259223200dc0c680630b7e219c137821d00321fbc1fb838e82430094047800d01fb44dc332801d0ec212e46e5874907c6192c03185df00a216fc698856680a31fb40284025804a178c0474025811e006c00682bd0b7e1ab401281130e92103422880fd0c8a177c30c8df712123734090821d0fde0fdc40f412184660ce46bf820903d61d9404a846f1f12061a07ec02b057a16fc356802502261d242068103003a1d84325824d041218646fb8909043a385c6ad87ef0b0a41240f983f70286106c538409f83f23152012c5bf0d5a12e41f881e7226e103c6e5845104660ce404f815f05c2009430c8df71212073c10e8dcd20123d246bf82b508de3e2410b409f805623f42ef8df7013e2422065c1010d8a101c3f7408f801a006c4954075956e2a6452f8a8d18fa2932006c00d00ae00342f3800d0662043c03a81f703fe12e43d783fb1c520f9c275808f0bca02642df80cb036221bc29780b881970ee410f813d05c9026633282230702164a047c00d00ea07dc08784b90f5e114c00d808f0bca128c2df86ad0bc237dc30c82a91baa3744666849108ae3012047c10f03fe07dc25c83fb09d60f9c71487af1c5619a41118593055205f4437848708e101d600680750cca179404285bf062e0cc408781b1017214bc8f040859c56088c1d9812b04cd01d6006810f003a006c03a81b7062e17940ae86ad0bc219446fb83e480eb38ac04c810f036212dc11183b304ce39fc1a6813b054e05f2006c0750652003203ac01d03c6003408781bd218e00c40e982f9011e3cc400880130a51003600e80cb001a199403a876103ca178c3564075803a078c2ca810f1c5612dc25c887700ea1ab4111826904d607d403186b8801b032c715801b001a02140908a0508e6166c07e4121821e38ac0f59137003a08cc25b84b91a321d840a484e907e21d0432686691f5e177c0e7821d02520fbc3918deb0dee1c4438d81d1025a07540908ab6825b25a409682c7156d02160068085019504a626e8bc2810b043c89b80850eae346407a827702521ab2006c01d03c6032c0878e2b003612e43d78877041e05bc006877a841f2f0c89f859b060e30ca0b7ce2b0132007400d816f22820c447d1400d8a06150422587a7016600320b7ce2b013205440b741f5827a09aa0b7c0c90a0e05bc59e8aaf16f107a63b0819e81fb101451140cb81fa032c332819f003a1d820cfc10f226e02143ab818d006e199425c80d90bbe192c07a86c70172159c031821d04ce09ac17e85be81fb032c00d80fd033e07ac0878e2b097234641f889f313fe) (ReplayFast.packedGroup 6 0x29a025c019001a012c01686650a12141c44d81e9153d012e184802d805a042400c402d801a012c00c802d014f339c1b5836914ad00b600c804b001a00b409380f906d218b2025c019005a003401b804b0a0e2a7a025c5e3005900de00685e3208a248a016c00d0016006401689bf06d22a82016c019001600b41118669006a13c461286710ea637ac0068c4d182a39c4283839117f241648bb834f006e0c9c1908b30805b002c00c803509e23094338875b0e5200346268c3f182a41ec2838c450bbe2fe200cc02d001a002c6258507001a178c5fd400b801a002c00c83691522002c00c836906d60034025830914ad012e278849306d216e40068aa509c2275200cc00d185e002c2dc800d092608cc31185c7040e28740f682d91aaa10ec081400b801a00644db804b0212003400c804b1b0e0c240258019001a302432984ef1fd21d6c34d80350016003402989230afa078c714810f037a18a42c082d303a5014e111866906460ca412c400b801a30c432984ef1fd21d4c6f5875b0d361ca4614800b21863f5c615857d0a1e3b32025c019005b00346174019801a00644e08ce7001a00644e081090612003431180190a0e03e44d480b1005a431c2a08d030d32190440140198196012c084804b0a0e1424311800d00a62a7c3328761033e006407e4053801a13c401a849306ee1d6c3a9875d0d3637ac38f86250c520acc053866904460c8c06f84f121b20b745cc883b107e2df402985130a2239c40d5848c814f13c4249854f014e43f486c8b9880970034284804b1c56251a025c5070a12012c332800d128e07a45fd404b8a0e1424249800d189e251c5fd8c170a22196481d8ed10096043c1fb8757188203d413b40cb8612032a079c5070bbe29e2065c0f30226088c06583ba8227079c079c00d005a19a411183230446104c84686690ec214cc2a08d0316a6058440184b9037a431c2c08f31019e074a06fc8bd10ae2822016c493005a304c60c8c1709e243f2016c6230d5a141c2498fb101be310c53b802d0bbe312206fc5111c2a45c42f98c3d0bbe2fd2053ca1f143643f450e404b8be63a22012c5071351006e2e1806505c500368fd8f390096068c02591b3014e179400d800d0096009455b88dd12e2171c55a80df1556142c0958a7e814f012c8d9801b001a00944b889db03de081c46e80f314be0b5c2858a7f0bc60c0c0814025809646cc0898025001a012c00d803d0b2a04644024025814e179400d800d022620144b990010b8e012c006801b004a0d9406f8b9d023304ac08c40258096003408c800d003626944cd812b03ce27140128940825713e424d843c814f029c00d800d022620142f181198a161542053c01b001a044c0f882070606029c081c2570205044e02591b301e7030402540b189421a0a025c00d0036012c05880f312e102c602580b1001a095c7ff85e307d502c618480b10226012c00691430bba095a089c0b11c56006c08c804b022604640068941001a04644b98fff003602c4025899b131204b41ca876b0df2141c73b8551021e054469788570079046602580b1001a049c12b411386ca16cc5b540b18096006c00680b1031216cc48940b1937616cc5e140758ee639c2025c04b022601d204ac19b1ead01d600684028097003408980b10036012c03a90971c66297c4b889db05ae07bc52685490bba047a03ac97113b63ffc84b80750a0e346453f40759c56043c03a876b0e4a2fcc79e404b8162046404a8e3301620254089800d003604ac0f882ab001a006c65c87230dee012c1b289890622152413a83cb06e9012e4cd804b165d025608c812f012a450a097c113001a25cc7ff8119003604ac0f88095132e04bc7158940825f32e439186f71bd61564738812d06ca2cbc13a86eb0bae0e740a98298825b266c63e8988812b1774058404b912209d439180950dee17ac0258e788233006c0068113023104ae4ad836513fd04a63609096822702c408981278d820bfc0de82f7218e178c798903a822702c400d812c816302c4089801b1532141c2f38a7e8007171c0014113801a044c7ff80b10a0e179c2a841138162044c8638c690106043c006801b0972171c43b812109461c9c670832d1aa904667ff85091009044e00d80b10bce24aa058c01b001a081c0588ab512e2276c16c81ef02260c0c081411380360034058897113b607bc55a8a9905b2081c1848ab7212e38ac08790c7037a2a340bb85110b8e1a646ac8d4902e2029429b40b18036003410381f101620c0c05381038b8e3522058c01b001a07c410380b10612040c83786690b8218646fb8d5a8207040c2e085df0242128c6aa4103863e19a42ae864a8163006c00681f1040e040c0b18e2b021e431c0de80b102ee171c34c8d2902e212e423183791aaa354c27e853f08d61154220853709060f846a841038206006c00681f1031200ac47e890900a2152416c894e8207006c00681f1040e040c08790c70b8e12e42318d550bbe0482081c01b0bbe24aa079c5b314e103962f78f5081bf16b432b85f303fa1d1431382410869032e1d4812f0699023e2d580ca810f04647ba84b8810330e42838c0480c707cc030c59b0af501762f786770b5645b2006cf39001901460f98168808b16f463540258da61ca4390876f0e8a0092016c02d0d6500962f98024805b)))) (q (q (ReplayFast.packedGroup 6 0x44e128824518fd04166cf8c8f0496352a012ca99004a26ea081c54522fd038613a80e081eb000c07d85d081c317bc1ba85cd0dfe18ec3b98efc818f000c07d40938126000c10c80c7003a2712063c09301c22e72049c10301ea024c34f8aab0006041458f4093988203d42f08c53018e2d541d28c5500062c7c32d83910d3e2aac1e48c511f1e3bf43b5872501261ab477e876f0d3638640c883c50959041675d8116818f03d42f080f51882040c06385e70dca176a063cc5100062c7c62a8df70cb60e6c33b876b0df21cdc8ac843f0a06054473b80c68207179407ac103129203d42848c3281eb0464628869f188245745118003163e2aac1878113023603d45aa85e3020a1ab42df8df70c3219b43b08d5a823732fc793849c823304642ef8c008233040c26f411786b62712089c10309cd042617480310ebe3f0a081c6050bb6177c34f8003163e31448a18b5501ea310207cc65b01f103d6511827515560c3c2ac915d20721bec39c81dd032903860018262818f1a7c555402f8006264a00fc9610236007a00dc3190035009e013802f18c102ae0018d1280e7000c15c8a8d21f62c0a018c2fb05f206f40018cd501ea00c4132825d07b6045c09383e9120e053c08584310b7d00c605582fb05d20be40de810900e600c466a80f51a6a03840638427083e31d2063cd33087231ca055c2fb05d20be40de810900e600c466a80f51a7234f4217841d18ee038469f4031820633540188487191a1e12018c11305de02ac01890c68157044c17d811d19fe1ab4084811304ca0bec17482f9037a01cc08e8127079a040c12d8cff023238040b18233079204b409180ab018e36ac0018d1901b22362063c10904ca047408c812f083a031a097cda50006346429788d8818f042417d82e905f206f4039826504b604740918e01025a105c1e682ef003a000c0638465067e05f409a8d1e824735cc6bb841d1af502ae0558dc51b9e37546e98003067615e40918ddf163d02ae0c180aa825b355c6aa841d1aa1049e08980e1837a0bbc0938581028603840be412b867a163a093c1bd1cc2049c0a18176824f06f48b141199e6a068408c411d99aa03d2089cf350342000c33f8e2b0225046e21b84251b4101ce23c80731dba12aa039c1a10c16330c039411999aa1e1208bccd30c5d03d60de848301e9044e74b89c282130bec02f4103837a01dc23f80f5822e1e12063ccd7018e124c07a8adc818f2c8c07d8b168157086c73280c680e701cc0558685095104062db810103da07c44ed4101938207b450e405f8006017c080803910ba1a445e185090f422472080c1010206000c084836714a104260018ac306ba2daa081c00309b2293a080c0030202007423a8ae48203000c00e847502020d7c4d241018006007423a8b6a81fb16b488640f9905a0e6c5eb40f5945e07cc4f040df80062b944d2835b14e1032e53f835b15e902c6001895c814f000c4ba4099847e094c6414085800602d44ba40838006015e07d807080a7000c038404b8d3e046c25c83f11de2014c4f68f1d0e4637ac05a8b250a0e2c3c2f2804b1645014e1488200809717bc569804b158245cc7fc867b0a1e18f2025d151229a19d42878ed8806f07cc18882751e3a1c8c39586f70dba0a541ba402da0721bea012c35b161d007e648841d1925006e1c382c31d8d003e1648388801b028c74f400b803e003c10640039e7247ec001802d001a0092001c691000638ac06f4003805a0034012801b01be00b400581270005006e016800d003600960538a9480370034016800b01be00942e185e518d2431c00d84a30d32008c43b85c8804b012c5e6401b801a00b406f800b218e020c1988c6904161b04173822b003600944db40359c4e3dca016c03502b200d4715802d006a04043cf4035806a1794005403580a6002c01a89392366003401b800d0aed014e01a800d00a630b42838bf880a700d400580df0946043c198800d00ae28ec05880530afa032c33482ad0446165419185e101ea27d404281ff107a2064275809881eb003432c851122e2141c5fb40df801a00d449140cb816228ec2df86ad01960ffc0608dc48197153c62040b191c6305a029cd87185d00d62f3800a805b0034491400b801605640068053005a029c0058035236600340168053006f2a7c285889a806b178c01a83cf001500d6006802d00a6238c2b684ef113600d42858a9e806b00b401a800d00a6238c32988ff0ce21d6c34d8037001613e40b2858500aa153c2df840f043a37246bd857907fe441c5b2402d801602c4016800d1529030678c847d09f902f628588dc8163002c0ac800b079e02c400689470bc602f2058c00d0016251c0588165017902c6005800d00a613e46258a1d172e0b6c5e68947182e310435685bf07fe02c405ec50b17f502c6119833900aa1614207821d1b3635cc08e825f0e0e07646548ccb1b161af405e4053801600b68d980c080331684319400b801a002c0168019009721444cf402d805a002c0068bba806f38d44fd402d8032002c0068a6906ce2d94016904510a900b6006800b003229a41b38b650b1a00d45e58109175e13b42888ded0a0e17cc5d48053178d0066005800d1799002e00c802d00160034113400b80160064006802d1b0d002e01b802d00160034616402d809600b400c800d0612) (q (ReplayFast.packedGroup 6 0xa40048059048e3204119800106060a74025836306be049c001803d0132297c00d8cf4801308cc00480a7016a00240248c8700960d8c0018033026a3bb41df8cf51ad900ce05a80090092321c0258233000604ac1df915f02b1002634f8049190e00240e287ac801301241198c870d323324025812706c63a540328009006634ac0be8cdb02d62372024c00100960d8c09380490d3e012c1b1800106be41445d140499e1a048a014c01114bd0006000869f000204547a0804b06c60d7c5c7884d0a0e2de41018201213d004605a83bf22be0462000c04b06c60d7c0938a5f00523ce400082330b860042014c5dd0bca012c1b18127156e049c08f804b06c62a8c0088595046604044ed8cb90e461bdc4168a4d0bc6450c05e80748023012c09383630466004405387f715461794103810113b6177406f811f0b6632e439186f700022adc4168a4d0bc601d405780690121000633080008023012c093835f0466000c03882f30f2e08bc1168029009200f405480a3016e00442ee871500ca413c082400985c6093c02583d5027204ac124800880e3012c09383630466179410380df0202024c83e907e8097012c11980030275012e097823300060cac34f804b00e2044c0868ebf1e0206fc18e831b02fa153434c81470511044e34f8112827b1a7c058412786d2049a097c233000604bc34f813b8162049c51f412f8466063401780430095019e0338e78824f08cc0c6835b0466000c09388f11c5606f4863810f0689049e34f823300061304284802480c7197403140e79c0e3d7a069c3a50079032e17382f50c3a02e4298868c816714bc8ef868c812f14bc29882ec80f70d6c4e040758006032a02dc12302be049a01dc1fb007602e201ec0b51e72029c41a8075016a029c0da81c51e72198401e815304e61f04882403d816a029c22e866100ea01ec0da81c501a63ce40d1868d0a5e1c547f1805f00b604ec04b87d71d02000c01e80b1040e04ac1718984812f02d41ec80a680f706d40e28f391c121a240a689450b8901d605a83db014d01be05983a302aa04bc0bb8179034e0a7c1c5406d989e068c617406b929e25342f7895080d329fc46e807b13b5015e001806b00d2015c1b3836b0f9a00743d2406b80ae0d84034c0690006015c07d881100ae01ac1ae87e480d7015c00e83630f6501a602b800300d21ffc3e98363003a1ea2034c05700060d743ff4057831e015c42580690fea007409e87b880d3015c1ac884a80cf1bfc03a405780d2224c02b87990d3e1fd428588690bce019c3e4406980ae1e642ef850b10d1015e02b80690bc2224a034c69f0fea015c0cd839100de01b44428ec10e7a1bfc265882b074a0e7c44e881b0cb6173c0db405780ae224c3e4816500cf2214034806d012d015e3e4819b00ae070c033806900da221403587b9003a000c3fa881b01ce07cc18786d90dae1ba437b832f099603dc41584a51c92072c27b803113861e0c72b84970b0101ae02b8705110a177403680690f9207bc16982970dae1bdc36c870b03360b0c119839100ae070c0358899060a16b4067856b02f218fc1be815b1055066e76e80578d3e1fd40cd889300ae20ac26586fd0e5a3b0444240578336015c8a18798836f179444c419b90fe141c2ef8868831f000c40d41658d3e1fd202bc50910fd010e02180b500ad010e00180fb0086193c0108e2b00ae007475f90e522c2066c0f584470071015e00180fb00ae059428385df031d06c6001881d0a16142457a81b9161d010602087b481eb02ac07a8aa2833f453425e8c2680b7016c8ad842a80a7067c1758052830f18141a1818720420cd20d5c1c7093e36720cfc19f00060a4a0cfc01d0d3e066a0a3c333028e0c7426b419b8006377209ec3650279044e00181128333000c3a3418f80061dda081c003159103d60018f2081b7036c08140b181ea02c2021c0030085063600190f68247048c55a41878c0a164205fc069017d060e0548220824f272409389990006376a093c69f024e272204cc099192e08f46b64171830605c4534418380062b7400e869f133e0d7c5b2417180062b741ae8bcc82df05a454c800301f62a420b6c5570be61dac3b6876f0e4a1c8434d859705761054312416980062a2a048c3f50b66331c0488d4e82cf0e6c0704165800603ec545415f80060d6c591415d97460474195801d027a27220acce951c19054e29791de829b181c3e085310fd1052600189c70292047a065c0cb135d05261ad8b208287000c59041418006296a09ec35f009504be1d183dc8097000c58c8003147e04bc4f68003009623c440e850b04062bd2025c0030bce178457a804b164104be14891eb025d04de0868ebf037e1534754412f80062c3c284820111e104b613c83a10715049e001843282472a84063c0c7023b000c52e411b8bde3e5a011c93307fe2472009c0230026083208cc2bf0035045e12a88751c39044e010899280ff0efc7288e0c806b179c2ef8d190226386c0a881c100fe05f407b8f390146046408d8117023a02d401a411d9c3601fc05183ab1eaa432c27d83b508cd00d608e895b138e26240808971130a00d40ca411d80ae1f1a08dc0b5040d0466184822f0cc23da208bc11301463ce411b80d9022e17642f18634822f470c089c0d91e721f4479a4105820a044c65b82431ab5) (ReplayFast.packedGroup 6 0x177c6258c4702ce2d4402f807a8043180c0e18003034600d40d98021018500d60de8d6b006900868728aa300062c6403d800300b2017c010806480bf070c037888700be0424724405f80b234942f440598002145c4e04043803a00d2020c3c9005f00bc00e80f4804f056c707838a8043177c5fd86730a0e01b2003c007008646cc0104007800e02ac00e802e800f009c79c80070392367427c90611e82146c28f81ab00aa12d42c2818100821d7c0c18186800f03ec02f8027000e04f4018d0c7021e181471581bd1a3212e41bc84fd006220541eb4027804e1ad402c4065a08a0f343828edd12fe072c0098581058637cc2d389c30706042c07f81cd0bd1016602c835d01f623aa02fc05906ba21aa013c02700b203ec1ae85e7139d009e34f802680b303ec34f800900b22a8402f85b5000e2a94032816f0926046c079811e80cb1a7c02c80fb146e19540048aa100be3fa43ad869b0b6a001c55280650386131408f85df14f2123c3a640658d3e016407d8a370caa0024550813d00be3fa43a98007154a1f9c46a850b14f20edc0dc8a4680bf1f9c278869102dd016609e869f00120bec02c869f01f6179409e8a371a4a27540038aa502de1774062811f1e9e1d5437c8509105a23548a18a4680b313c4724816e80af05b47eb40538bde047a026c5ab0011012e03c90c68093031c8a74009801201240418170808f17bc02340498bba017a004c00900bd011e39c876d1e2d002600480af123a178c414403d864a3e0a01cc5570ab6311a01ac001138100ce00381c9037a24aa014c02901a5009e49c80b0800f02d405880070a6214bc79c87851f6e255a009c0310d81001e0038013004e190c28087d10d1a08dc1394027816a11a40584013800e02d4009868b0d0e3a841d78ecd008e009c79c82070f0a210a013c5e1000d004e01380131d7600f2009c007004e1a340198ecd008e17740d18663016a02b4009823b09fe02d4005820702c2062c05083d704c2097c06b8286804f001c7668047006602d41d784ff0bc2012a003c1af007200cc01a8f5501f60314024864d0cc6198402986710eaa1cdc37c85e70a0213fc27e85e5087e009c73b83910166032c003867c809300d42f38f5501f6068c343892302a614041ab4039806a179c7aa80fb034602d43804035806a17a401c8f5501f600cc05a803509fa3ce427f81571ebe065c02485d5090205cc2278681194e192a024c0351eaa00cc27f8151016a03ec06281a30ea21a3402983910ce221cc3aa86f91cee1ec451b4035807213f406c8f3909fe055c22f80350f0a1b0201ccf5501f6068c49185e300663d5407d80c5034613fc0a884fd087e01242f5803903f606941aa80530ce21d54435894311f21be439b81952242172a024cf5501f6068c01980c50ea21a344c38053072219c4435831511f100e679c8039075e13f422180490171012e0058160809302d47db80b080733a4c059861c80670e94019803922860124092868d05963b0c02385e3099901261d290df01a614bc0144039874a00e4346852f029500e61d290df01a61844014c84f005100ce1d28ebb01a500a63c28888804f2d3c5a58f431699006e02b809a8023072483084f9068611e43494009800600e2000c01b0d3e012c1b1801106be2e9432d8233000600240ef801b00fe000401380290bbe17840248b79121a141c09b8b8e805307ac7638cf5174a2e8c5cf8b970b5a0642013c04b06c600441af80330002002416780a30006006c11981df00fe3b1c01383371d7e04444868049011a00a2024c5df026100ce00d80090466000c045890480532e8c5d28cf5165e27fc6c08b9e804f006c00482330006045a00dc0270466012c1b18127014e006c0b7802907b606f45f8402980520024160801100060f1c185837a8053002411980031c3a07840258363024e006c0ef838d02b6425a013c04b06c6049c11980a70252006e11980030982029a008c233007a002400182f3102e19840f090ae8013002400082330b8d0026000804b001208fc11c82350676004400d8027013238046cb40278002002411f823500960cec008801b067e08e411980271902341409a802901e20812014c009047e012c0138001046a0cec008801b190208cc74a8027001208fc640809d0472012c19f8d05000208d419d8011003608541b18003033a024c33386bb0d29009e0008009047e08d4025833b0022006c19f8215047a0d8c11980030586128405286bf0b460c142ec80bb019e03746378c5f004e03a474b80930cce1aec2674027801208f411f8c7700960d7c0938c61004e05ac0148c7102fe038a014c009047e08f46588c7700960cfc6378213009a0d7c0018f1b01de135c0a7892f0a7a136c0c2846d017d006e119824f05c6353416183c08023012c004833f067608d411f8363024e08cc008824f05c6353467782c3027204d406a8d29066e1a6466c8cc702d60c0446e40118466006c053801b0096002419f8239047e08cc00180b50052004474e8c81026a3412014c0b50036012c004833b047208fc0008363046604ac04c8d97026a3e4419982c51b5e17846b38df68037012c004833f047a08e411f801b1a0a3804637401b854a1adc6404009801201641238c81054a002402c8233048e081c34f800900b23204123804b06c60d7c09382330006))) (q (q (ReplayFast.packedGroup 6 0x14c001803106b2349403640178076004c00d8009006e005c01484f900aa00842ac8f390346319c8f58f41096a21f401c8d030816116c21f8119068603ac00f84ff027e143c068819901ca047201dc01b07fa00a200dc5df0bc600a48f580211e7200a400d805b0372047200dc0130052068c00480370b56006c03c80dd006a196416f85590ad23d2c391843f1bd63b9c27e401b8bce00a400d81a3006e000c08c80090b56004c2ac803b064a13e47a084b501ee0fc42b487250e161d0c000803f20ae0c3c025811b01560104883403f808e028201dcf39005200e627c85848037005c0788053003620cc0588881014d006e05f8009004216ac0098559006e00e40798451005214e4034806b00360fcc01d87230ad607cc2f380bc807719646f5871b0cea456428a8440803719642d585590ad23de4804805d0e46125415b8deb0cea006c28640378052242c00b86670052127442984f3197e0ef479c8ead089a157407686db0859005e014828d002d00ae00e80238002031200cc01d0159005e01b8093004200fc01580190bee005a00cc009012600fc01586570032008c06980cb00c2018c0f780cf003a0192011c009012600fc01586570a16159401181ac806f024c0108557007e00ac01480370be600240c9803a807f00a448580290346002404980210b36006401485df0026178c8f580c101fe186401f83ff013e03bc02f80dd00ae07cc28787cb0ec900fe2df86ad1b9900662f385e5012600ac01b803f001200643a187250aca008201fc0290bca00dc015803b97fe0084049800900ae143c27c885e806f02fc28580c6805700a40d180690a16024200fc3bf01f6007a014c0f50bc601c401485df002617bc010855900a2002401584b91aea0fc47bc85691e96124c391843f01be37ac27e86591dcd00ae07a80f7007603d401585e300e200a401b85df002617bc088802100a200240f98133011e32e43a180c30e5603f488386ed02260354197830f023500de01080f50056178c028807100521a7c0018e0d020a00dc0f583970bbe196c0c88012805700ac000811280570434010801d02220c4407a8003006e177c0098559007e021403885e5005500fe07a80290bbe004c1cd80e10077179c0154029805202242848068806f00dc04d40299e7203d405a800b01b20444001803b0bce00a4015810d004201442ef80130ab2021401f40758bbe004a038c0bf0a120272028c009020216ac28480be80770444082800306b205a401bc5090061002e0018037015e002a01bc1a30bc603d2005c00b002f1774009400b816a01d42f2800b0346028c2f1850701a5002e0108017006e002c04981a3208a00242cd810d0042014404b8030800f001c02c40378bca068c01d802100f602a403880ab006e0fc404d8509207600c2054c03b00f617940058093000e025e010855b010b07cc18890390df61ce40ca81a9122901ee05a80758346178c017403b816a00ec05b404586220c3c03d403f80a200c201dc07b06b2035a00bc5e3016a01d400081a3001b141c054400b812e002c79c80e707be071401d400b8bca3ce40428601012e16f431c85e31c8e3d7c0d180b501b60034022826f04da002c0eb803f232500360068016812f039c7af8f39012e14bc4178084816340a403640ad80020192021c35900f500be0b78507019d004e00180ad002602c400083590086007408f4007800e00ba010c007004101d6003807480d7001c035405b800e016a08dc00703610466003819e8103001c0404117800e0572012c0070049008e00380228127001c049409f800e027a08ac0072345032600380c88227001c0c44111800e425a086c00711f900ae003802a8213001c0904105800e427a080c007227d03fe0038df681f7001c67a40f5800e24aa079c0070f2903c6003879a81df001c61140e9800e2c0a071c0071681037e0038c0e81bb001c54640d7800e2cba06ac007171d034e0038a0a819f001c53f40cb800e2f9a063c0071809031600388b08187001c49f40bf800e253a05ec007118502ee0038a5e816f001c52640b3800e28fa058c007173d02b60038b208157001c56940a9800e26ea052c007144d028e0038a168143001c514409d800e30e204dc007161d02660038c5c8123001c603408d800e2d72045c007184d02260038c3a8107001c592407f800e2d6a03dc007158101e60038ab680e3001c4f6406f800e2c8a036c007121901a6003895080cb001c4d7405f800e283a02cc00713b5014e00388dc8097001c4c24043800e271a01cc007126500c600388f08027001c018894d0852179c00940318062446c00380130062056c0968ed91f362254013c47f10461e0c044802707ad00c600380310c0a30dc8678c69002500c600380308027001c0218013006300c44a6850b0562300a018c0071211004e00380390292001c0a18013067200c435a4043800e010c61b88950d21010e00385392286242201cc007003a00044e340138346001c4848007016a047c44a800302922c841ac8b9f037a0f7c8228d6b00260b4c62b8a250f7a024c010803903e63e9c025829a8083001c5908b230bde2c9201ac007156e014c09140078006001a017c003211d008601081bb00822e5c4438690804300bc01083290c05008601a8a1d0a72000c0368b1900862a8c010830f0bc6) (ReplayFast.packedGroup 5 0xcc0088163016a00140048025001600842ef8015002600dc00b8007000a02d401284510016007c65c87230e561c9437b871b0dda1d0c001811702060114014832f1bd218a431280d701560b5416e85f1003646a448a83991e3d005e0028022802b02d400a80b6801300e40124005807a0bac008800300861ad481d83f1007e1a7c0218003008200842ef80130062001404c807f014a01bc024802c800b011400c903b0042156422883f102c6046400b85690b161c8c37b8035095e00140138029001207cc04484411e8d001600c8119008a162c2ac85690e461bdc01a84b10e4a1d0c38d8f790c5218940508083011a0b7416a85f12352006c48a83990009010e020801118d20324040810920760fc4010804d1ef2178400940418bc6000c00885e50d6900f60128329002100ce2f38025804a0044863810f097206f42b98f130d81009601285070079009601b8024802b002c05a8014804b02d40018169004a00cc6b586b5002100fe0078010807b02d40a0403b816e035c00180428047013408e401f801607cc01140199c56004200ac01f002a01641b98018802b01641b981a30045003e68c800f22863ce400a4027814600a4052401582b6021c0ad8145007a041c066400f8bce46cc0078015074a02d401581410a0e040a00ac28f04f2437c007815b09fe14bc29880b900fa1edc0bc400fa36634640ad8503002a056c0078f9b00ee1e0c23f84fe802b003c0ad90df004d003e0ad8015001e0e2c13c82a102f2140c27f847f0f6d003e2f0815b007e0e4401d827b05420dfc0bc817b001e140c009843f1caa024c3348f6721fe113c8b5810b1c1500ee1c8801302b60e343238649063e140c27f843f205a00ec34e8e55059a164c0494027825a3e6c281802709fd00fe01f8507011100fe68c809080770e341c581a11e2900662ef8018807334640084037a366004201ac0e900be022c41680e28063006402c402d957220b2006c00d00c9006601a80188013122c00440258006009200fc01f019d00ae00885e7019e141c8d9816e8053124c00440238bbe048c05b8013004617ac2f6803501261984014804f0d1202cc1c8831323521bec3858011002e025401040298176048c1488115016e05bc00b8009000600a486c4023852204540098023024500a63a18d5f0165008e0b78017004200247ed9124803f141c0d1816e8033004c05b807901f2006200dc55903e6175c188802c8033000c0594017801216ac01040118006005c00d850b003200dc014800100ca050469280108033005c00d850b0031006e01580530036005c01b8029000600c41ac801100d9006e0148023003a)) (q (ReplayFast.packedGroup 2 0x3ec00a8001033201cc005802b017602cc00383cf02d200bc738876b0df2004c6f34001821e000400e8f0102ea46cc51c800c800f00140158006802b0044002810f001e002400180fb00320cac8d9819900e6002c0b48e7100ce1dac37c85071cee05040a8801307a6001a009c27500e9002e002803a8013) (ReplayFast.packedGroup 0 0x11001e002400280190006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25454 : (runProg 6 (evenMask 217) (s25454,get4 s25454 0) p25454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h94 h100 h106 h109 h114 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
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
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s25454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4322 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,Z5246,Z904,Z904⟩,⟨Z1788,(R Z5745 u124 124),Z1788,Z1788⟩,Z2856⟩,⟨⟨Z289,Z4670,Z289,Z289⟩,⟨Z1060,Z5372,Z1060,Z1060⟩,⟨(R u71 Z2019 71),Z6807,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3255⟩,⟨⟨(R u76 Z469 76),Z4980,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1229,Z5478,Z1229,Z1229⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7233,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R u7 Z710 7),Z5098,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,Z5621,Z1485,Z1485⟩,⟨Z2643,Z7659,Z2643,Z2643⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4368,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z5303,Z950,Z950⟩,⟨Z1825,(R Z5812 u124 124),Z1825,Z1825⟩,Z2876⟩,⟨⟨(R u71 Z320 71),Z4905,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u118 Z1112 118),(R Z5405 u114 114),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2076,Z6861,Z2076,Z2076⟩,Z3355⟩,⟨⟨(R Z514 u12 12),Z5005,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5504 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2433,Z7291,Z2433,Z2433⟩,Z3763⟩,⟨⟨(R u71 Z751 71),(R Z5133 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,Z5649,Z1581,Z1581⟩,⟨Z2672,Z7777,Z2672,Z2672⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4450,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z981 28),Z5326,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1893 u45 45),(R (R Z5855 u114 114) u124 124),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z339 7),Z4934,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5429 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,Z6923,Z2196,Z2196⟩,Z3446⟩,⟨⟨(R u76 Z585 76),Z5041,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1355,(R Z5557 u124 124),Z1355,Z1355⟩,⟨(R Z2479 u64 64),Z7488,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3826⟩,⟨⟨Z798,(R (R Z5181 u114 114) u124 124),Z798,Z798⟩,⟨Z1602,(R Z5690 u100 100),Z1602,Z1602⟩,⟨(R (R Z2714 u114 114) u124 124),Z7821,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z4202⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4525,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1009,Z5351,Z1009,Z1009⟩,⟨Z1957,Z6746,Z1957,Z1957⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z389 1),Z4953,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5450 u100 100),Z1203,Z1203⟩,⟨(R Z2237 u105 105),Z7165,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3546⟩,⟨⟨Z646,(R Z5076 u100 100),Z646,Z646⟩,⟨(R u28 Z1401 28),(R Z5589 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u121 Z2548 121),Z7586,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩,⟨⟨(R u65 Z851 65),(R Z5210 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5706 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u118 Z2807 118) 126),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4334,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u114 114),(R Z5262 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1808,(R Z5796 u114 114),Z1808,Z1808⟩,Z2860⟩,⟨⟨Z293,Z4698,Z293,Z293⟩,⟨Z1072,Z5386,Z1072,Z1072⟩,⟨Z2030,Z6824,Z2030,Z2030⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u106 Z476 106),Z4987,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1233,Z5489,Z1233,Z1233⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7258,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3656⟩,⟨⟨(R u7 Z719 7),(R Z5113 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5632 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2660,Z7670,Z2660,Z2660⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4414 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,(R Z5312 u124 124),Z964,Z964⟩,⟨Z1829,(R Z5838 u114 114),Z1829,Z1829⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z325 71),Z4914,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u118 Z1121 118),Z5409,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2080,Z6867,Z2080,Z2080⟩,Z3385⟩,⟨⟨(R u76 Z522 76),Z5009,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1282,Z5514,Z1282,Z1282⟩,⟨(R u109 Z2438 109),Z7409,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3780⟩,⟨⟨Z778,(R Z5142 u114 114),Z778,Z778⟩,⟨Z1585,(R (R Z5657 u100 100) u114 114),Z1585,Z1585⟩,⟨Z2677,Z7787,Z2677,Z2677⟩,Z4139⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4462 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z985 28),Z5336,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u109 Z1908 109),(R Z5859 u114 114),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z344 7),Z4938,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5436,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z6969,Z2204,Z2204⟩,Z3472⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5049 u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1384,Z5571,Z1384,Z1384⟩,⟨(R (R Z2501 u110 110) u128 128),Z7520,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3830⟩,⟨⟨(R u76 Z803 76),(R Z5190 u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1606,(R (R Z5694 u100 100) u114 114),Z1606,Z1606⟩,⟨Z2735,Z7828,Z2735,Z2735⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4547 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1018 u92 92),(R (R Z5357 u100 100) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1977,Z6757,Z1977,Z1977⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z415 65),Z4959,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1213,Z5455,Z1213,Z1213⟩,⟨Z2242,Z7202,Z2242,Z2242⟩,Z3566⟩,⟨⟨Z657,(R Z5082 u114 114),Z657,Z657⟩,⟨(R u28 Z1409 28),(R Z5595 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7601,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3881⟩,⟨⟨Z859,Z5218,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5732 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u118 (R Z2821 u114 114) 118),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4347 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5293,Z917,Z917⟩,⟨(R Z1816 u100 100),Z5801,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2865⟩,⟨⟨Z298,(R Z4714 u124 124),Z298,Z298⟩,⟨Z1076,(R Z5397 u114 114),Z1076,Z1076⟩,⟨Z2044,Z6849,Z2044,Z2044⟩,Z3318⟩,⟨⟨(R u76 Z480 76),(R Z4991 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1242 57),Z5493,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2407,Z7264,Z2407,Z2407⟩,Z3716⟩,⟨⟨(R u71 Z733 71),Z5120,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z5638 u114 114),Z1553,Z1553⟩,⟨Z2664,Z7681,Z2664,Z2664⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4424 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5316,Z969,Z969⟩,⟨Z1833,(R Z5842 u114 114),Z1833,Z1833⟩,Z2914⟩,⟨⟨(R u71 Z329 71),(R Z4919 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5413 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),Z6876,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3418⟩,⟨⟨Z545,(R Z5023 u114 114),Z545,Z545⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5526 u100 100) u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u109 Z2443 109),Z7457,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3787⟩,⟨⟨(R u76 Z785 76),Z5158,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1590,(R Z5675 u100 100),Z1590,Z1590⟩,⟨Z2681,Z7798,Z2681,Z2681⟩,Z4162⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4478 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z5341,Z989,Z989⟩,⟨Z1924,(R Z5864 u124 124),Z1924,Z1924⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z364 71),Z4943,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),Z5440,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,Z7056,Z2213,Z2213⟩,Z3503⟩,⟨⟨Z599,(R Z5056 u124 124),Z599,Z599⟩,⟨(R Z1390 u92 92),(R (R Z5575 u114 114) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2505 u128 128),Z7550,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3854⟩,⟨⟨(R u1 Z814 1),Z5199,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1623 28),(R Z5698 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7842,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4262⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4614 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5361 u100 100) u124 124),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6777,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4964 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1220,Z5460,Z1220,Z1220⟩,⟨Z2259,Z7215,Z2259,Z2259⟩,Z3582⟩,⟨⟨Z680,(R Z5086 u124 124),Z680,Z680⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5601,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7615,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3885⟩,⟨⟨Z879,Z5222,Z879,Z879⟩,⟨Z1712,(R Z5736 u124 124),Z1712,Z1712⟩,Z2828,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4362 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z5297,Z940,Z940⟩,⟨Z1821,(R Z5806 u114 114),Z1821,Z1821⟩,Z2872⟩,⟨⟨(R u7 Z316 7),(R Z4723 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5401 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2059,Z6855,Z2059,Z2059⟩,Z3326⟩,⟨⟨(R u106 Z484 106),(R Z4997 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1268 121),(R (R Z5497 u114 114) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u109 Z2428 109),Z7275,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3742⟩,⟨⟨(R u71 Z745 71),Z5124,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1565,(R Z5642 u114 114),Z1565,Z1565⟩,⟨Z2668,Z7704,Z2668,Z2668⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4444,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),Z5322,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1837,(R Z5850 u124 124),Z1837,Z1837⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z333 71),Z4926,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5419 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z6889,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3427⟩,⟨⟨(R u76 Z577 76),Z5037,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1341,Z5535,Z1341,Z1341⟩,⟨Z2454,Z7472,Z2454,Z2454⟩,Z3805⟩,⟨⟨Z794,Z5175,Z794,Z794⟩,⟨Z1597,(R Z5679 u100 100),Z1597,Z1597⟩,⟨Z2685,Z7808,Z2685,Z2685⟩,(R Z4183 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4502 u100 100),Z141,Z141⟩,⟨Z1000,Z5347,Z1000,Z1000⟩,⟨Z1931,Z5870,Z1931,Z1931⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z368 71),Z4948,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R Z5445 u100 100),Z1195,Z1195⟩,⟨Z2223,Z7093,Z2223,Z2223⟩,Z3530⟩,⟨⟨(R u109 Z632 109),Z5066,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1395 28),(R Z5582 u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u57 Z2512 57),Z7564,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3861⟩,⟨⟨(R u65 Z843 65),Z5204,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5702 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2761,(R Z4268 u100 100)⟩⟩,⟨⟨⟨Z247,Z4658,Z247,Z247⟩,⟨Z1051,(R Z5367 u114 114),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z6793,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z461 u12 12),(R Z4973 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1225,Z5474,Z1225,Z1225⟩,⟨(R u106 (R u76 Z2281 76) 106),Z7224,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3591⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5091,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5606 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2632,Z7627,Z2632,Z2632⟩,Z4050⟩,⟨⟨Z892,Z5240,Z892,Z892⟩,⟨(R u106 Z1756 106),(R Z5740 u114 114),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2842,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4324 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,(R Z5254 u100 100),Z907,Z907⟩,⟨Z1791,(R Z5748 u124 124),Z1791,Z1791⟩,Z2857⟩,⟨⟨Z290,(R (R Z4686 u114 114) u124 124),Z290,Z290⟩,⟨Z1064,Z5383,Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z6809,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3256⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4982,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1230,(R Z5479 u124 124),Z1230,Z1230⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z7241,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u7 Z713 7),Z5099,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,Z5622,Z1487,Z1487⟩,⟨Z2651,Z7662,Z2651,Z2651⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4370,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,(R Z5305 u124 124),Z952,Z952⟩,⟨Z1826,(R Z5814 u124 124),Z1826,Z1826⟩,Z2878⟩,⟨⟨(R u71 Z321 71),Z4906,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R (R Z5406 u114 114) u124 124),Z1114,Z1114⟩,⟨(R Z2077 u100 100),Z6864,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3357⟩,⟨⟨(R Z515 u12 12),(R Z5006 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5506 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2434,Z7292,Z2434,Z2434⟩,Z3775⟩,⟨⟨Z758,(R Z5135 u100 100),Z758,Z758⟩,⟨Z1582,(R Z5650 u124 124),Z1582,Z1582⟩,⟨Z2674,Z7778,Z2674,Z2674⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4454,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R Z5328 u100 100),Z982,Z982⟩,⟨(R u109 Z1899 109),(R Z5856 u114 114),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z340 7),(R Z4935 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5431 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z6934,Z2198,Z2198⟩,Z3469⟩,⟨⟨(R u76 Z587 76),(R Z5043 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1358,Z5558,Z1358,Z1358⟩,⟨Z2487,Z7490,Z2487,Z2487⟩,Z3827⟩,⟨⟨Z800,Z5184,Z800,Z800⟩,⟨Z1603,(R (R Z5691 u100 100) u124 124),Z1603,Z1603⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z7823,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,Z4228⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4527,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1012,(R Z5352 u100 100),Z1012,Z1012⟩,⟨Z1963,Z6751,Z1963,Z1963⟩,(R u121 Z3056 121)⟩,⟨⟨(R u1 Z392 1),(R Z4954 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1207,(R Z5451 u100 100),Z1207,Z1207⟩,⟨(R Z2238 u105 105),Z7172,(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3548⟩,⟨⟨Z652,Z5077,Z652,Z652⟩,⟨(R u28 Z1403 28),(R Z5591 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u121 Z2550 121),Z7597,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3868⟩,⟨⟨(R u65 Z853 65),Z5211,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R (R Z5707 u100 100) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u118 Z2812 118) 126),(R Z4290 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4342,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z914 u114 114),(R Z5266 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1813 u100 100),Z5797,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2862⟩,⟨⟨Z294,(R Z4702 u124 124),Z294,Z294⟩,⟨Z1073,Z5387,Z1073,Z1073⟩,⟨Z2036,Z6827,Z2036,Z2036⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z477 76),Z4988,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1234,Z5490,Z1234,Z1234⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7260,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),(R Z5115 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5634,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2661,Z7671,Z2661,Z2661⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4415 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,Z5313,Z966,Z966⟩,⟨Z1830,(R Z5839 u114 114),Z1830,Z1830⟩,(R u118 Z2905 118)⟩,⟨⟨(R u71 Z326 71),(R Z4915 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R Z5410 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2081 u100 100),Z6872,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3386⟩,⟨⟨(R u76 Z525 76),(R Z5010 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1288,(R Z5515 u114 114),Z1288,Z1288⟩,⟨(R u109 Z2439 109),Z7421,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3783⟩,⟨⟨(R Z779 u12 12),Z5143,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1586,(R (R Z5661 u100 100) u124 124),Z1586,Z1586⟩,⟨Z2678,Z7789,Z2678,Z2678⟩,Z4140⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4463 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z5337,Z986,Z986⟩,⟨(R u109 Z1911 109),(R (R Z5860 u114 114) u124 124),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z361 71),Z4939,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z5437 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z7020,Z2207,Z2207⟩,Z3498⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5051,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1387,(R Z5572 u114 114),Z1387,Z1387⟩,⟨(R Z2502 u110 110),Z7521,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3833⟩,⟨⟨Z804,(R Z5192 u124 124),Z804,Z804⟩,⟨(R u28 Z1611 28),(R (R Z5695 u100 100) u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7831,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4594,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5358 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1981 7),Z6759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z418 65),(R Z4960 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1215,Z5457,Z1215,Z1215⟩,⟨Z2247,Z7206,Z2247,Z2247⟩,Z3568⟩,⟨⟨Z663,Z5083,Z663,Z663⟩,⟨(R u28 Z1412 28),(R (R Z5596 u100 100) u124 124),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7602,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3882⟩,⟨⟨Z864,Z5219,Z864,Z864⟩,⟨(R u65 Z1701 65),Z5733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z5294,Z922,Z922⟩,⟨Z1817,(R Z5802 u114 114),Z1817,Z1817⟩,Z2866⟩,⟨⟨(R u7 Z304 7),(R Z4715 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,Z5398,Z1077,Z1077⟩,⟨Z2047,Z6851,Z2047,Z2047⟩,Z3320⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4993 u100 100),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u57 Z1248 57),(R Z5494 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2409,Z7267,Z2409,Z2409⟩,Z3718⟩,⟨⟨(R u71 Z739 71),(R Z5121 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,(R Z5639 u114 114),Z1554,Z1554⟩,⟨Z2665,Z7687,Z2665,Z2665⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4426,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z5318,Z970,Z970⟩,⟨Z1834,(R Z5845 u124 124),Z1834,Z1834⟩,(R u118 Z2916 118)⟩,⟨⟨(R u71 Z330 71),Z4921,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5414,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2177 106),Z6879,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3422⟩,⟨⟨(R u76 Z573 76),(R Z5027 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5529 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2444,Z7469,Z2444,Z2444⟩,Z3789⟩,⟨⟨Z787,Z5162,Z787,Z787⟩,⟨Z1591,(R Z5676 u100 100),Z1591,Z1591⟩,⟨Z2682,Z7799,Z2682,Z2682⟩,(R Z4167 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4486 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z990 28),Z5343,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1925,(R Z5866 u124 124),Z1925,Z1925⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z365 71),Z4945,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5441 u124 124),Z1182,Z1182⟩,⟨Z2214,Z7059,Z2214,Z2214⟩,Z3505⟩,⟨⟨(R Z621 u45 45),Z5057,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1391 u92 92),(R Z5576 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7555,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3858⟩,⟨⟨(R u1 Z817 1),Z5201,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5699 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u118 Z2749 118),Z7844,(R u118 Z2749 118),(R u118 Z2749 118)⟩,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4618,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z5362 u100 100),Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z6786,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3211⟩,⟨⟨(R u65 Z430 65),Z4965,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1221,Z5461,Z1221,Z1221⟩,⟨(R u106 Z2269 106),Z7218,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3585⟩,⟨⟨Z683,Z5087,Z683,Z683⟩,⟨Z1447,(R Z5602 u114 114),Z1447,Z1447⟩,⟨Z2613,Z7616,Z2613,Z2613⟩,Z3886⟩,⟨⟨Z882,(R Z5233 u124 124),Z882,Z882⟩,⟨Z1715,Z5737,Z1715,Z1715⟩,Z2830,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4363 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,(R Z5298 u114 114),Z942,Z942⟩,⟨Z1822,(R Z5809 u124 124),Z1822,Z1822⟩,Z2873⟩,⟨⟨(R u7 Z317 7),(R Z4730 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5402,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2064,Z6856,Z2064,Z2064⟩,Z3335⟩,⟨⟨(R u106 Z485 106),(R Z4999 u100 100),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 Z1270 121),(R Z5498 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u109 Z2429 109),Z7284,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3743⟩,⟨⟨(R u71 Z746 71),(R Z5125 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,Z5643,Z1566,Z1566⟩,⟨Z2669,Z7716,Z2669,Z2669⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4445 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,Z5323,Z976,Z976⟩,⟨Z1838,(R Z5852 u124 124),Z1838,Z1838⟩,(R u57 Z2939 57)⟩,⟨⟨Z334,Z4930,Z334,Z334⟩,⟨(R u7 Z1146 7),Z5424,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6892,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3428⟩,⟨⟨(R u76 Z579 76),Z5038,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1346 28),(R Z5536 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2459,Z7479,Z2459,Z2459⟩,Z3806⟩,⟨⟨(R u76 Z795 76),(R Z5176 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1598,(R (R Z5687 u100 100) u114 114),Z1598,Z1598⟩,⟨Z2686,Z7810,Z2686,Z2686⟩,Z4193⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4506 u100 100) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1002,Z5348,Z1002,Z1002⟩,⟨Z1951,(R Z5871 u124 124),Z1951,Z1951⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z369 71),Z4949,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,(R Z5447 u100 100),Z1197,Z1197⟩,⟨Z2224,Z7105,Z2224,Z2224⟩,Z3531⟩,⟨⟨(R u109 Z635 109),(R Z5071 u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1396 28),(R Z5584 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u57 Z2518 57),Z7566,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3862⟩,⟨⟨(R u65 Z845 65),(R Z5206 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5703 u100 100) u124 124),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2771 u125 125),Z4270⟩⟩,⟨⟨⟨Z267,Z4662,Z267,Z267⟩,⟨Z1054,Z5368,Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z6795,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4976,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1226,(R Z5475 u114 114),Z1226,Z1226⟩,⟨(R u109 Z2336 109),Z7225,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3593⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5093,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5618,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2634,Z7628,Z2634,Z2634⟩,Z4058⟩,⟨⟨Z895,(R Z5241 u114 114),Z895,Z895⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5741 u114 114) u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2843,Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4326,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,(R (R Z5256 u100 100) u124 124),Z911,Z911⟩,⟨Z1803,(R Z5750 u124 124),Z1803,Z1803⟩,Z2858⟩,⟨⟨Z291,(R (R Z4687 u114 114) u124 124),Z291,Z291⟩,⟨Z1067,(R Z5384 u114 114),Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z6815,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3257⟩,⟨⟨Z472,Z4984,Z472,Z472⟩,⟨Z1231,Z5480,Z1231,Z1231⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7246,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3642⟩,⟨⟨(R u7 Z714 7),(R Z5100 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1490,(R Z5623 u124 124),Z1490,Z1490⟩,⟨Z2652,Z7665,Z2652,Z2652⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4394,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z5308 u124 124),Z958,Z958⟩,⟨Z1827,Z5815,Z1827,Z1827⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4908,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u118 Z1115 118),(R Z5407 u114 114),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R Z2078 u100 100),Z6865,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3382⟩,⟨⟨(R Z517 u12 12),Z5007,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5508 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2435,Z7295,Z2435,Z2435⟩,Z3776⟩,⟨⟨Z768,(R (R Z5136 u100 100) u124 124),Z768,Z768⟩,⟨Z1583,(R Z5652 u124 124),Z1583,Z1583⟩,⟨Z2675,Z7780,Z2675,Z2675⟩,Z4131⟩⟩,⟨⟨⟨Z87,Z4456,Z87,Z87⟩,⟨Z983,Z5333,Z983,Z983⟩,⟨(R u109 Z1902 109),(R Z5857 u114 114),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z342 7),Z4936,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5432,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2200,Z6937,Z2200,Z2200⟩,Z3470⟩,⟨⟨(R u76 Z590 76),(R Z5044 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1378,(R Z5566 u114 114),Z1378,Z1378⟩,⟨Z2489,Z7492,Z2489,Z2489⟩,Z3828⟩,⟨⟨(R u76 Z801 76),(R Z5185 u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1604,(R Z5692 u100 100),Z1604,Z1604⟩,⟨(R (R Z2717 u100 100) u124 124),Z7825,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z4244⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4528,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1015,(R Z5354 u100 100),Z1015,Z1015⟩,⟨(R u118 Z1969 118),Z6755,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z398 1),Z4955,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1209,(R (R Z5452 u100 100) u124 124),Z1209,Z1209⟩,⟨(R Z2239 u105 105),Z7181,(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3563⟩,⟨⟨Z653,Z5079,Z653,Z653⟩,⟨(R u28 Z1405 28),(R (R Z5592 u100 100) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u121 Z2551 121),Z7598,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3875⟩,⟨⟨(R u65 Z854 65),Z5215,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z5718,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u118 Z2813 118) 126),(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4344,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),Z5281,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1814 u100 100),Z5798,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2863⟩,⟨⟨Z295,Z4706,Z295,Z295⟩,⟨Z1074,(R Z5388 u124 124),Z1074,Z1074⟩,⟨Z2041,Z6837,Z2041,Z2041⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z478 76),(R Z4989 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1235,Z5491,Z1235,Z1235⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),Z7262,(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),Z5116,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5635,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2662,Z7678,Z2662,Z2662⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4418,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z5314,Z967,Z967⟩,⟨Z1831,(R Z5840 u114 114),Z1831,Z1831⟩,(R u118 Z2908 118)⟩,⟨⟨(R u71 Z327 71),Z4916,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5411,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),Z6874,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3413⟩,⟨⟨(R u76 Z529 76),Z5011,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1302 28),Z5517,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u109 Z2440 109),Z7429,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3784⟩,⟨⟨Z782,Z5145,Z782,Z782⟩,⟨Z1588,(R Z5673 u100 100),Z1588,Z1588⟩,⟨Z2679,Z7790,Z2679,Z2679⟩,(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4464 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),(R Z5338 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1914 109),(R Z5861 u114 114),(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z3018⟩,⟨⟨(R u71 Z362 71),(R Z4940 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5438,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,Z7036,Z2209,Z2209⟩,Z3500⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5052 u124 124),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1388 u92 92),(R Z5573 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7537,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3835⟩,⟨⟨Z808,Z5195,Z808,Z808⟩,⟨(R u28 Z1612 28),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7832,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4602,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5359 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1986 7),Z6761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3069 u124 124)⟩,⟨⟨(R u65 Z421 65),Z4962,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,(R Z5458 u114 114),Z1217,Z1217⟩,⟨Z2248,Z7208,Z2248,Z2248⟩,Z3570⟩,⟨⟨(R u46 Z667 46),Z5084,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5597 u100 100),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2584 u58 58),Z7603,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3883⟩,⟨⟨Z875,(R Z5220 u124 124),Z875,Z875⟩,⟨(R u65 Z1704 65),Z5734,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4356,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z5295,Z926,Z926⟩,⟨Z1819,(R Z5804 u114 114),Z1819,Z1819⟩,Z2868⟩,⟨⟨(R u7 Z305 7),(R Z4716 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5399,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2049,Z6852,Z2049,Z2049⟩,Z3322⟩,⟨⟨(R u106 (R u76 Z482 76) 106),(R Z4995 u100 100),(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨(R u57 Z1254 57),(R Z5495 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2418,Z7273,Z2418,Z2418⟩,Z3719⟩,⟨⟨(R u71 Z740 71),Z5122,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1557,(R Z5640 u114 114),Z1557,Z1557⟩,⟨Z2666,Z7701,Z2666,Z2666⟩,(R Z4113 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),Z5320,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1835,Z5847,Z1835,Z1835⟩,(R u118 Z2917 118)⟩,⟨⟨(R u71 Z331 71),Z4922,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5415 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z6881,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,Z3424⟩,⟨⟨(R u76 Z574 76),Z5028,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5530 u100 100) u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2446,Z7470,Z2446,Z2446⟩,Z3801⟩,⟨⟨(R u76 Z790 76),(R Z5163 u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1592,(R Z5677 u100 100),Z1592,Z1592⟩,⟨Z2683,Z7801,Z2683,Z2683⟩,Z4170⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4488 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z997,Z5345,Z997,Z997⟩,⟨(R u46 Z1926 46),(R Z5868 u124 124),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z366 71),(R Z4946 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1186,Z5442,Z1186,Z1186⟩,⟨Z2220,Z7070,Z2220,Z2220⟩,Z3519⟩,⟨⟨Z628,Z5058,Z628,Z628⟩,⟨(R Z1392 u92 92),(R Z5579 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2507,Z7559,Z2507,Z2507⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R Z5202 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,(R (R Z5700 u100 100) u124 124),Z1640,Z1640⟩,⟨Z2757,Z7848,Z2757,Z2757⟩,Z4264⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4650 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5364,Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6788,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z436 u105 105),Z4968,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1222,(R Z5462 u124 124),Z1222,Z1222⟩,⟨(R u106 (R u76 Z2272 76) 106),Z7220,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3586⟩,⟨⟨(R Z699 u94 94),Z5089,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5603,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2623,Z7624,Z2623,Z2623⟩,Z3911⟩,⟨⟨Z883,Z5234,Z883,Z883⟩,⟨Z1724,(R Z5738 u114 114),Z1724,Z1724⟩,Z2833,(R Z4307 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4364 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z945,(R (R Z5301 u114 114) u124 124),Z945,Z945⟩,⟨Z1823,Z5810,Z1823,Z1823⟩,Z2874⟩,⟨⟨(R u71 Z318 71),(R Z4731 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5403 u114 114),Z1103,Z1103⟩,⟨Z2070,Z6858,Z2070,Z2070⟩,Z3351⟩,⟨⟨(R u106 Z486 106),(R (R Z5000 u100 100) u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1271 121),Z5500,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u109 Z2430 109),Z7287,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3756⟩,⟨⟨(R u71 Z748 71),Z5126,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1569,(R Z5645 u124 124),Z1569,Z1569⟩,⟨Z2670,Z7728,Z2670,Z2670⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4446 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),Z5324,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1839,(R Z5853 u114 114),Z1839,Z1839⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z335 7),(R Z4931 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5425 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6910,Z2189,Z2189⟩,Z3443⟩,⟨⟨(R u76 Z581 76),Z5039,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1347 28),(R Z5540 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2463,Z7481,Z2463,Z2463⟩,Z3809⟩,⟨⟨(R u76 Z796 76),(R Z5178 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1600,(R Z5688 u100 100),Z1600,Z1600⟩,⟨Z2699,Z7813,Z2699,Z2699⟩,Z4194⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4508 u100 100) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1003,Z5349,Z1003,Z1003⟩,⟨(R u118 Z1953 118),(R Z5872 u124 124),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z370 71),(R Z4950 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1198,(R (R Z5448 u100 100) u114 114),Z1198,Z1198⟩,⟨Z2232,Z7113,Z2232,Z2232⟩,Z3534⟩,⟨⟨(R u109 Z641 109),Z5073,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1398 28),(R Z5586 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u121 Z2544 121),Z7571,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3863⟩,⟨⟨(R u65 Z847 65),Z5208,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5704 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u126 (R u118 Z2800 118) 126),Z4272⟩⟩,⟨⟨⟨Z287,(R Z4666 u124 124),Z287,Z287⟩,⟨Z1056,Z5369,Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z6804,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3237 u61 61)⟩,⟨⟨(R (R Z466 u12 12) u42 42),(R Z4977 u124 124),(R (R Z466 u12 12) u42 42),(R (R Z466 u12 12) u42 42)⟩,⟨Z1227,Z5476,Z1227,Z1227⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7226,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5095,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1473 u61 61),(R Z5619 u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2635,Z7630,Z2635,Z2635⟩,Z4060⟩,⟨⟨Z901,Z5242,Z901,Z901⟩,⟨Z1765,(R Z5742 u114 114),Z1765,Z1765⟩,Z2852,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z912 u114 114),Z5261,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1805,(R Z5752 u124 124),Z1805,Z1805⟩,Z2859⟩,⟨⟨Z292,(R (R Z4688 u114 114) u124 124),Z292,Z292⟩,⟨Z1070,Z5385,Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z6816,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u106 Z473 106),(R Z4985 u114 114),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1232,(R Z5488 u114 114),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7257,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3649⟩,⟨⟨(R u7 Z716 7),Z5101,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5624,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2657,Z7668,Z2657,Z2657⟩,Z4077⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R Z5310 u124 124),Z961,Z961⟩,⟨Z1828,(R Z5816 u124 124),Z1828,Z1828⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z324 71),Z4910,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u118 Z1118 118),Z5408,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R Z2079 u100 100),Z6866,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3384⟩,⟨⟨(R Z518 u12 12),Z5008,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5509 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2437,Z7298,Z2437,Z2437⟩,Z3778⟩,⟨⟨Z774,Z5141,Z774,Z774⟩,⟨Z1584,(R Z5656 u100 100),Z1584,Z1584⟩,⟨Z2676,Z7781,Z2676,Z2676⟩,Z4138⟩⟩,⟨⟨⟨Z88,Z4458,Z88,Z88⟩,⟨(R u28 Z984 28),(R Z5334 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1905 109),(R (R Z5858 u114 114) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z343 7),Z4937,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5434,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2202,Z6957,Z2202,Z2202⟩,Z3471⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5045 u114 114) u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1381,(R Z5570 u124 124),Z1381,Z1381⟩,⟨Z2498,Z7499,Z2498,Z2498⟩,Z3829⟩,⟨⟨(R u76 Z802 76),(R Z5188 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1605,(R (R Z5693 u100 100) u114 114),Z1605,Z1605⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z7827,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4546 u124 124),Z194,Z194⟩,⟨(R Z1017 u92 92),(R Z5356 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1972 u110 110),Z6756,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z401 1),Z4957,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1210,(R Z5453 u100 100),Z1210,Z1210⟩,⟨(R Z2241 u105 105),Z7195,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3564⟩,⟨⟨Z654,Z5081,Z654,Z654⟩,⟨(R u28 Z1407 28),(R Z5593 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2556 u114 114),Z7600,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3880⟩,⟨⟨(R u65 Z856 65),(R Z5216 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5723 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u118 Z2818 118) 126),(R Z4292 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4346 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u114 114),(R Z5283 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1815 u100 100),(R Z5800 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2864⟩,⟨⟨Z296,Z4712,Z296,Z296⟩,⟨Z1075,Z5389,Z1075,Z1075⟩,⟨Z2042,Z6838,Z2042,Z2042⟩,(R Z3263 u125 125)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4990,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u57 Z1239 57),(R Z5492 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,Z7263,Z2401,Z2401⟩,Z3666⟩,⟨⟨(R u7 Z725 7),Z5118,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),(R Z5636 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2663,Z7679,Z2663,Z2663⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4422 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,(R Z5315 u100 100),Z968,Z968⟩,⟨Z1832,(R (R Z5841 u114 114) u124 124),Z1832,Z1832⟩,Z2910⟩,⟨⟨(R u71 Z328 71),Z4918,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5412,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z6875,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3415⟩,⟨⟨Z538,Z5022,Z538,Z538⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5519 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u109 Z2441 109),Z7440,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3786⟩,⟨⟨(R Z783 u12 12),(R Z5146 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1589,(R (R Z5674 u100 100) u114 114),Z1589,Z1589⟩,⟨Z2680,Z7796,Z2680,Z2680⟩,Z4154⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4466,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z988 28),(R Z5340 u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1920,(R (R Z5862 u114 114) u124 124),Z1920,Z1920⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z363 71),Z4941,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5439,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z7046,Z2212,Z2212⟩,Z3501⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5054 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1389 u92 92),(R Z5574 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7544,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3837⟩,⟨⟨Z811,(R Z5196 u100 100),Z811,Z811⟩,⟨Z1614,(R (R Z5697 u100 100) u114 114),Z1614,Z1614⟩,⟨(R (R Z2743 u54 54) u61 61),Z7835,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4258⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4610,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1022 u92 92),(R Z5360 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1990 7),Z6762,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z424 65),Z4963,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1219,Z5459,Z1219,Z1219⟩,⟨Z2250,Z7213,Z2250,Z2250⟩,Z3581⟩,⟨⟨Z679,Z5085,Z679,Z679⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5599,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7614,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3884⟩,⟨⟨Z877,Z5221,Z877,Z877⟩,⟨(R Z1706 u105 105),Z5735,(R Z1706 u105 105),(R Z1706 u105 105)⟩,Z2827,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4358,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R Z5296 u124 124),Z938,Z938⟩,⟨Z1820,(R (R Z5805 u114 114) u124 124),Z1820,Z1820⟩,Z2869⟩,⟨⟨(R u7 Z314 7),(R Z4722 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1099 u54 54),Z5400,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2058,Z6854,Z2058,Z2058⟩,Z3324⟩,⟨⟨Z483,(R (R Z4996 u100 100) u114 114),Z483,Z483⟩,⟨(R u121 Z1265 121),(R Z5496 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2420,Z7274,Z2420,Z2420⟩,Z3722⟩,⟨⟨(R u71 Z742 71),Z5123,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,(R (R Z5641 u114 114) u124 124),Z1560,Z1560⟩,⟨Z2667,Z7703,Z2667,Z2667⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4442,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5321 u114 114),Z973,Z973⟩,⟨Z1836,(R Z5848 u124 124),Z1836,Z1836⟩,(R u118 Z2920 118)⟩,⟨⟨(R u71 Z332 71),Z4924,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5417 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z6883,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R u76 Z576 76),(R Z5036 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5531 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2452,Z7471,Z2452,Z2452⟩,Z3803⟩,⟨⟨(R u76 Z791 76),(R Z5172 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1594,(R (R Z5678 u100 100) u124 124),Z1594,Z1594⟩,⟨Z2684,Z7806,Z2684,Z2684⟩,(R Z4182 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4494 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,(R Z5346 u114 114),Z999,Z999⟩,⟨Z1928,(R Z5869 u124 124),Z1928,Z1928⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z367 71),Z4947,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1193,(R Z5443 u100 100),Z1193,Z1193⟩,⟨Z2222,Z7073,Z2222,Z2222⟩,Z3527⟩,⟨⟨(R u109 Z629 109),Z5060,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1393,Z5580,Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z7562,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3860⟩,⟨⟨(R u65 Z840 65),Z5203,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5701 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2758,Z7851,Z2758,Z2758⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4654,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5366,Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z6791,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z440,Z4972,Z440,Z440⟩,⟨Z1223,Z5463,Z1223,Z1223⟩,⟨(R u76 Z2275 76),Z7222,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3589⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5090 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5604,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2629,Z7625,Z2629,Z2629⟩,Z3947⟩,⟨⟨Z891,(R Z5235 u100 100),Z891,Z891⟩,⟨(R u106 Z1743 106),(R Z5739 u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2836,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4366,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R Z5302 u114 114),Z948,Z948⟩,⟨Z1824,Z5811,Z1824,Z1824⟩,Z2875⟩,⟨⟨(R u71 Z319 71),Z4904,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5404 u114 114),Z1105,Z1105⟩,⟨Z2071,Z6859,Z2071,Z2071⟩,Z3353⟩,⟨⟨Z493,Z5003,Z493,Z493⟩,⟨(R u121 Z1274 121),(R Z5501 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u109 Z2431 109),Z7288,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3762⟩,⟨⟨(R u71 Z749 71),(R (R Z5132 u100 100) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,(R Z5648 u124 124),Z1580,Z1580⟩,⟨Z2671,Z7732,Z2671,Z2671⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4447 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z979 28),(R Z5325 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1871,(R Z5854 u114 114),Z1871,Z1871⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z336 7),Z4933,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5427,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,Z6920,Z2194,Z2194⟩,Z3445⟩,⟨⟨(R u76 Z583 76),(R Z5040 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1349 28),Z5541,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u46 Z2469 46),Z7484,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3823⟩,⟨⟨(R u76 Z797 76),(R Z5180 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1601,(R Z5689 u100 100),Z1601,Z1601⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z7817,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,Z4195⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4510 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1008,(R Z5350 u124 124),Z1008,Z1008⟩,⟨(R u118 Z1956 118),Z6729,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u57 Z3034 57)⟩,⟨⟨Z386,Z4951,Z386,Z386⟩,⟨Z1200,(R Z5449 u100 100),Z1200,Z1200⟩,⟨(R Z2236 u105 105),Z7140,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3545⟩,⟨⟨(R u109 Z644 109),Z5075,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1399 28),(R Z5587 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u121 Z2547 121),Z7573,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3864⟩,⟨⟨(R u65 Z849 65),Z5209,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5705 u100 100) u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u126 (R u118 Z2806 118) 126),Z4278⟩⟩,⟨⟨⟨Z288,(R Z4667 u124 124),Z288,Z288⟩,⟨Z1058,(R Z5371 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2018 71),Z6805,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3254⟩,⟨⟨(R u76 Z467 76),(R Z4979 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1228,Z5477,Z1228,Z1228⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7231,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R u7 Z707 7),(R Z5096 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,Z5620,Z1484,Z1484⟩,⟨Z2637,Z7632,Z2637,Z2637⟩,Z4062⟩,⟨⟨Z902,(R Z5245 u124 124),Z902,Z902⟩,⟨Z1773,Z5744,Z1773,Z1773⟩,Z2853,Z4319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25454 ok25454)
