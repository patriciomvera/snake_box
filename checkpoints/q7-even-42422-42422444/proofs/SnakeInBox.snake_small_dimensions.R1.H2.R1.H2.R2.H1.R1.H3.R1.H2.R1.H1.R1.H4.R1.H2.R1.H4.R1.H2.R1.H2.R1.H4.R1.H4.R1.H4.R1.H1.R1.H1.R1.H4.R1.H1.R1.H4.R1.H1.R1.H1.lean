import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s42725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16376496348) (lf 57349) (lf 57349)) (node (lf 14966595743) (lf 14630838362) (lf 14966595743) (lf 14966595743)) (node (lf 12819259547) (lf 128654940913716) (lf 12819259547) (lf 12819259547)) (node (lf 105785658228184424664121374) (lf 6272640657369000624136) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 10268778629) (lf 3211553) (lf 10268778629) (lf 10268778629)) (node (lf 15369412773) (lf 126454038577176) (lf 15369412773) (lf 15369412773)) (node (lf 14161600707) (lf 126456722931776) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 7969741114352389636108) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14026940553) (lf 3227993) (lf 14026940553) (lf 14026940553)) (node (lf 26941055082509) (lf 1144019866924613660) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 8634085149367948017748) (lf 14966989007) (lf 14966989007)) (node (lf 130307900334283) (lf 891813891356016662) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 48930482233367) (lf 3473791) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691421747) (lf 8486322023603420708908) (lf 3691421747) (lf 3691421747)) (node (lf 14564253847) (lf 1103490773510832196) (lf 14564253847) (lf 14564253847)) (node (lf 132507192074449) (lf 936849888971980842) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 17046757502) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823350956079) (lf 8634031088580233429044) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 7453277314084833198088) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3260715) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503646887) (lf 9371954879332323426328) (lf 15503646887) (lf 15503646887)) (node (lf 116561454579844) (lf 9371981922920320254016) (lf 116561454579844) (lf 116561454579844)) (node (lf 128108608643271) (lf 828747003763834900) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 1062946280693858444) (lf 131948912148508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078771728) (lf 9372063014101892137072) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906676909) (lf 7969741125347505913888) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094462601) (lf 1105948) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973625493) (lf 128654404042796) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 6272523563778688778248) (lf 66526963769429) (lf 66526963769429)) (node (lf 1666396739890462770) (lf 1044943977549987910) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079192) (lf 981868287690506264) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819292335) (lf 8486529193584326639668) (lf 12819292335) (lf 12819292335)) (node (lf 123709622460577) (lf 8191264170624869285896) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187979) (lf 3522881) (lf 1187979) (lf 1187979)) (node (lf 15637880997) (lf 864790088797028380) (lf 15637880997) (lf 15637880997)) (node (lf 58829979623499) (lf 128657088397396) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 891813891221798932) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117110136283283) (lf 3506539) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 1080987063388209180) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 134702523645972) (lf 1794259) (lf 1794259)) (node (lf 110621361578709332567638062) (lf 8560172043696106668064) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7969822190145161576584) (lf 864785695783780396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802102669479) (lf 9150566939844758159404) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026649) (lf 6124994647185017716744) (lf 136903762026649) (lf 136903762026649)) (node (lf 2023543) (lf 8781695123058330501190) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3227925) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 8043591147639215128600) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 116560447045686) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 7674512144379207122956) (lf 15772475619) (lf 15772475619))) (node (node (lf 1140957193) (lf 3342667) (lf 1140957193) (lf 1140957193)) (node (lf 10994736874783047434250) (lf 1008906378532012060) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1495239061920104516) (lf 139653278580836) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175145191) (lf 8191327227616722354196) (lf 16175145191) (lf 16175145191))) (node (node (lf 10256632912558071889926) (lf 3506547) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11879702701) (lf 6715425585324827770924) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 1103489672254357546) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203773452463) (lf 8781415882289246978086) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214830093) (lf 12214255623) (lf 2214830093) (lf 2214830093)) (node (lf 12953526455) (lf 864790089602433076) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867210) (lf 7453178234893030866952) (lf 999920078253867210) (lf 999920078253867210)) (lf 2023607)))) (node (node (node (node (lf 548869) (lf 1720444884563640382) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 15033524320) (lf 12819095703) (lf 12819095703)) (node (lf 12752142490) (lf 981883680853688372) (lf 12752142490) (lf 12752142490)) (node (lf 123710025195727) (lf 7305658325498614562824) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 106507) (lf 3195173) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 139650862661696) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 882806691430170636) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7674638256168252833928) (lf 3391835) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 15033171996) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 131407411765419) (lf 1044936278686892054) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 48929945329673) (lf 83572212072472) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170915) (lf 7822284272944942678060) (lf 12148170915) (lf 12148170915)) (node (lf 14161600663) (lf 1103500669249847366) (lf 14161600663) (lf 14161600663)) (node (lf 132507057660081) (lf 891813893100847152) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 1117009265149542484) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11732417495893667069982) (lf 8265123228703135580212) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287299617) (lf 891813890416492552) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 94567664820362) (lf 3244337) (lf 94567664820362) (lf 94567664820362)) (node (lf 11208532105) (lf 864785690750451740) (lf 11208532105) (lf 11208532105)) (node (lf 125358554259588) (lf 14227767372) (lf 125358554259588) (lf 125358554259588)) (node (lf 135805324288199) (lf 7305631310497920057364) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 1008922871206674460) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751184) (lf 1103478674856214536) (lf 123159329751184) (lf 123159329751184)) (node (lf 69826572574827) (lf 7969786161343779700768) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 101715631349909) (lf 5100503051) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098977826827436180) (lf 981879282807177260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549291054346960920) (lf 7453115184498247565320) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2007219) (lf 972891881070067792) (lf 2007219) (lf 2007219)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 1053925882802176024) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 8634112153373526245428) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976446263456) (lf 5534689831825006821388) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (node (lf 15637815433) (lf 981883680853491740) (lf 15637815433) (lf 15637815433)) (node (lf 99740291233317385788735498) (lf 125358956118106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 1044936278552674324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136283269) (lf 3285391) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452263) (lf 1053967664244621340) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1103489670912180246) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735787) (lf 8560199065293870940192) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85232590831888008332066826) (lf 1035922481624170540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 9150593961442522431532) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 7010438362724686807048) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800679) (lf 8781695125257353756746) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (node (lf 10773132750418740527108) (lf 8855247886883911794712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115624206496) (lf 128655075131446) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442787) (lf 8781316788803793485836) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731785) (lf 3490125) (lf 2214731785) (lf 2214731785)) (node (lf 15772000427) (lf 1080963973643681820) (lf 15772000427) (lf 15772000427)) (node (lf 5436465227) (lf 139653412798566) (lf 5436465227) (lf 5436465227)) (node (lf 16712016101) (lf 7969687076654419230742) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268893331) (lf 3424633) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 7822230229749414133804) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834406084) (lf 1103500667773452336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762365821102) (lf 8781442903887011250214) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214846487) (lf 12886007872) (lf 2214846487) (lf 2214846487)) (node (lf 16711622839) (lf 8412580087702768582708) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 828750301493461000) (lf 999919527894007962) (lf 999919527894007962)) (lf 206716307161176)))) (node (node (node (node (lf 548875) (lf 140204243271902) (lf 548875) (lf 548875)) (node (lf 35736342749213) (lf 15436144742) (lf 35736342749213) (lf 35736342749213)) (node (lf 532533) (lf 1053941275965358132) (lf 532533) (lf 532533)) (node (lf 17114603743) (lf 8781397851398063046664) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155211) (lf 3211559) (lf 1155211) (lf 1155211)) (node (lf 10846928735012479320070) (lf 8486457120597125791768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953868503918561476612) (lf 8486484164185122619456) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616103) (lf 1044936278015803404) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812127763) (lf 3162463) (lf 1812127763) (lf 1812127763)) (node (lf 130303739125901) (lf 16107044892) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 9150612004428334268512) (lf 1712209) (lf 1712209)) (node (lf 1071986469458493610) (lf 7305631313796454940698) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10330573015638421438472) (lf 864774700399067160) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 16577519767) (lf 1103509466550960216) (lf 16577519767) (lf 16577519767)) (node (lf 1085498367919390896) (lf 1071957878195994672) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 1117019160754192486) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 8855419039062914973748) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 1044936277747367944) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 647185) (lf 3391797) (lf 647185) (lf 647185)) (node (lf 15637815463) (lf 1008900880973791260) (lf 15637815463) (lf 15637815463)) (node (lf 1468229558381068294) (lf 15435874380) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 127008828350631) (lf 8560009907512451268628) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46730922074117) (lf 3457383) (lf 46730922074117) (lf 46730922074117)) (node (lf 7449468971) (lf 1080980466318344220) (lf 7449468971) (lf 7449468971)) (node (lf 131956429430928) (lf 1103496267042521096) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856897071) (lf 891813892027105312) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349897) (lf 125351036682247) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437512784544503578662) (lf 8486457131592242069548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 5682263782215928414216) (lf 15101272277) (lf 15101272277)) (node (lf 1859795) (lf 1044953873154637912) (lf 1859795) (lf 1859795)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 6641602569237720039448) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 9371999930721760002100) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 6124985642184786214924) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302663) (lf 3211591) (lf 1302663) (lf 1302663)) (node (lf 1044931881714614408) (lf 1053941275965161500) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1053955576127045770) (lf 126458870415456) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282196226605860044900) (lf 7969876226739257507860) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7822230218758660702340) (lf 3408241) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446959) (lf 1080990361923141660) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 1103509462792863776) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058063) (lf 8560262115688654241824) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 981871590588432522) (lf 12080701492) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653869361651925158) (lf 9150620983040286703660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 7969669054559328321544) (lf 122610379350219) (lf 122610379350219)) (lf 16712130791))) (node (node (node (lf 1630343) (lf 3326231) (lf 1630343) (lf 1630343)) (node (lf 12148056227) (lf 8412580072309605793816) (lf 12148056227) (lf 12148056227)) (node (lf 5033730115) (lf 9150620988537844842550) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 7305604284502109274124) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 5436088337) (lf 3260753) (lf 5436088337) (lf 5436088337)) (node (lf 1417261) (lf 954868679756480540) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 136355548954736) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 7969714098252183502870) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12282159251) (lf 3539321) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607917) (lf 8486313016404165951532) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 134703463465030) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913489) (lf 909828290939273254) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4228112411) (lf 954868679756480523) (lf 4228112411) (lf 4228112411)) (node (lf 12416622745) (lf 9150449850652492824628) (lf 12416622745) (lf 12416622745)) (node (lf 123160135155924) (lf 7969714090555602108424) (lf 123160135155924) (lf 123160135155924)) (lf 1121531563521933528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148553160883421374) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 16107233392) (lf 35736342732825) (lf 35736342732825)) (node (lf 434205) (lf 8043735278220454035508) (lf 434205) (lf 434205)) (node (lf 14967070879) (lf 7453250292487068925960) (lf 14967070879) (lf 14967070879))) (node (node (lf 1155085) (lf 3326247) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 8412724187497681911832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565911115702276) (lf 9150593972437638709312) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 108203214782563847118798918) (lf 5682272796012252938260) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 123151745384476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192721) (lf 9150666050922397696102) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726117) (lf 828752502127362080) (lf 15906726117) (lf 15906726117))) (node (node (lf 119307280507029) (lf 94560953008135) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557072917) (lf 119858310889516) (lf 3557072917) (lf 3557072917)) (node (lf 1108004269683425430) (lf 5682227753418909384712) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 974931) (lf 936856486981271620) (lf 974931) (lf 974931)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 810731499300290584) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691372703) (lf 8486511179185817124916) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025113761) (lf 7969885227341442498568) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385055) (lf 3244351) (lf 385055) (lf 385055)) (node (lf 12416589989) (lf 1080958476085461020) (lf 12416589989) (lf 12416589989)) (node (lf 15503777987) (lf 17046683724) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 7969741118750436147220) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 83418980732527781374738436) (lf 3359083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 1117012562409111580) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 1103466580496564236) (lf 1745107) (lf 1745107)) (node (lf 61030076833839) (lf 999900283084193824) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 6789122479188201341064) (lf 139646432673799) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957911) (lf 8265123224305089069100) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272217) (lf 8559955857719852957704) (lf 15101272217) (lf 15101272217)) (node (lf 2040053) (lf 7969930296323065118788) (lf 2040053) (lf 2040053)))) (node (node (node (lf 13221601413) (lf 3293455) (lf 13221601413) (lf 13221601413)) (node (lf 11476983971) (lf 9150359763266782461976) (lf 11476983971) (lf 11476983971)) (node (lf 1441187619047604256) (lf 8412580088802280210486) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 7010429357724455305228) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 864791188308672540) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 126459138850916) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404901) (lf 7969903248337021779988) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 30238247673875) (lf 3506545) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124826914795126800) (lf 1117021358502264860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522401300) (lf 1103489671985922086) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203773485287) (lf 7969786163542802956324) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 15944730714125) (lf 98961147199499) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 9372062976718496792620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 6125012661583527231496) (lf 122610245066955) (lf 122610245066955)) (lf 2089207))) (node (node (node (lf 1188959098322862084) (lf 3244315) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148121765) (lf 116558433779736) (lf 12148121765) (lf 12148121765)) (node (lf 13624713411) (lf 116561118134336) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 7231862344203410636812) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 11879456909) (lf 3391829) (lf 11879456909) (lf 11879456909)) (node (lf 3020251173) (lf 1035933474257109020) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 1117024657037197388) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164155175485482) (lf 828753600967917590) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 18143619768341) (lf 3359103) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686353) (lf 7084369473998944649260) (lf 16174686353) (lf 16174686353)) (node (lf 14967054535) (lf 134705745166440) (lf 14967054535) (lf 14967054535)) (node (lf 1657386792662138960) (lf 1044936279760633894) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6375858207) (lf 1105996) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184537) (lf 119858847760436) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825498701855) (lf 6493992579054663139336) (lf 69825498701855) (lf 69825498701855)) (lf 1121530463204868280))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 15033171975) (lf 10671579287) (lf 10671579287)) (node (lf 12819194011) (lf 131953475846196) (lf 12819194011) (lf 12819194011)) (node (lf 12913288357932668928030) (lf 6494001586253917896712) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 10268844169) (lf 3244321) (lf 10268844169) (lf 10268844169)) (node (lf 15369281669) (lf 128653061865496) (lf 15369281669) (lf 15369281669)) (node (lf 15235342531) (lf 128655746220096) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 7969759128750899150860) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879587985) (lf 3277145) (lf 11879587985) (lf 11879587985)) (node (lf 3288702989) (lf 622620) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 8855446078252865290324) (lf 16040730831) (lf 16040730831)) (node (lf 130307900137643) (lf 936849887629803542) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 48929945346057) (lf 3506559) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691405331) (lf 9150404810258172526636) (lf 3691405331) (lf 3691405331)) (node (lf 16577667223) (lf 1103492972534120516) (lf 16577667223) (lf 16577667223)) (node (lf 132507192074417) (lf 972878685991010346) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 136348770959436) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823350956063) (lf 8855392017465150701620) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 7674638242969750470664) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017453136398098442) (lf 3309867) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 9372062965723380514840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357547602052) (lf 9150639008433912496192) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805726957799) (lf 7305604288900155785236) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013756563) (lf 3490145) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 136347495530524) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 1103463281693196296) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080994218402152620) (lf 8560036935707285307424) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 119307280507017) (lf 229387) (lf 119307280507017) (lf 119307280507017)) (node (lf 1098979476296319140) (lf 131952938975276) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287332377) (lf 6493884492663606050824) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023669) (lf 1071965575314260038) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079184) (lf 1008889885857382424) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819292319) (lf 8855464075059188760628) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 7969930263337716285448) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 15637717129) (lf 12080021532) (lf 15637717129) (lf 15637717129)) (node (lf 58829979639883) (lf 131955623329876) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 909828289731313684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190661) (lf 3162479) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226795) (lf 1117015860944044060) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1103489670777962516) (lf 1728707) (lf 1728707)) (node (lf 110621361578709332299202606) (lf 7674737335355692335136) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7969822190145161560200) (lf 11543085063) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 135802102669463) (lf 8412724198492798189612) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930329) (lf 6272568599774962565128) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523817079) (lf 8191291228506517274698) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 73735) (lf 3293461) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 123157516910646) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 7969660049559096819724) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214731789) (lf 3375437) (lf 2214731789) (lf 2214731789)) (node (lf 11745468587) (lf 1026920777309929500) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920104460) (lf 128658296356966) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712016103) (lf 8560262109091584475156) (lf 16712016103) (lf 16712016103))) (node (node (lf 10256632915856673923078) (lf 3252619) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132503030849709) (lf 7084360466799689891884) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237781) (lf 1103509463463952426) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372026984762366017742) (lf 828759099599880230) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1946329101) (lf 12214919222) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719513) (lf 7822284277342989189172) (lf 106115288719513) (lf 106115288719513)) (node (lf 999920078253867162) (lf 7969687068957837836296) (lf 999920078253867162) (lf 999920078253867162)) (lf 2039929)))) (node (node (node (node (lf 155655) (lf 1720444884563509310) (lf 155655) (lf 155655)) (node (lf 14966579351) (lf 15301927012) (lf 14966579351) (lf 14966579351)) (node (lf 12752076954) (lf 1008905279020564532) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862875) (lf 7453232278088559411208) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 221195) (lf 3227941) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 954846689524023320) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 8486457142587358347328) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041038983332) (lf 909828289194442764) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (node (lf 130304007577771) (lf 15301640220) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 9371972926716181774420) (lf 14966972615) (lf 14966972615)) (node (lf 129207851638955) (lf 1071957876451164182) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48930482233353) (lf 774702708119928856) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170899) (lf 8043645201829859950636) (lf 12148170899) (lf 12148170899)) (node (lf 16577716423) (lf 1103509465343000646) (lf 16577716423) (lf 16577716423)) (node (lf 132506789224625) (lf 936849889374634032) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1204363) (lf 3326211) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 1117012563684425818) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96114251527134608588390430) (lf 8412697181293080428596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457315920) (lf 909828288926007304) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 94567463469188) (lf 3260721) (lf 94567463469188) (lf 94567463469188)) (node (lf 15637733541) (lf 11543085084) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 14630469708) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 7453205263087864905748) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801122323) (lf 3424613) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 1026937269984591900) (lf 7449485359) (lf 7449485359)) (node (lf 131955422773392) (lf 134702523547656) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129856929871) (lf 8560081971703559094304) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 119307817394325) (lf 116553869918215) (lf 119307817394325) (lf 119307817394325)) (node (lf 1098979476296204436) (lf 1008900880974053420) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1549304248486494232) (lf 7674476113383164837896) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 2023651) (lf 999913478834339920) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4630814725) (lf 3260685) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 1080947480969052184) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 9150620987438333214772) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013430876934635680) (lf 5682263784414951669772) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1302667) (lf 3293509) (lf 1302667) (lf 1302667)) (node (lf 15637880969) (lf 1008905279020367900) (lf 15637880969) (lf 15637880969)) (node (lf 129207314800843) (lf 126458467762266) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755045) (lf 1071957876316946452) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 810731505810817156) (lf 3309935) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16040583343) (lf 1080989262411497500) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1103509462121775126) (lf 1744981) (lf 1744981)) (node (lf 132507192090831) (lf 7969930276531855818784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10404368998033136959498) (lf 1053936880133685292) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642742935) (lf 8486529189186280128556) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 7231799291609604079624) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8523800631) (lf 8560262142076933308496) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (node (lf 10773348923200854310916) (lf 9150395792063801491480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115221553312) (lf 131953610063926) (lf 106115221553312) (lf 106115221553312)) (node (lf 8634112179769926238370) (lf 828744804203675660) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288473609) (lf 3178833) (lf 3288473609) (lf 3288473609)) (node (lf 15772016811) (lf 1144014369366392860) (lf 15772016811) (lf 15772016811)) (node (lf 5436465223) (lf 131957099724906) (lf 5436465223) (lf 5436465223)) (node (lf 16712081641) (lf 6125039690877872898070) (lf 16712081641) (lf 16712081641))) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460909) (lf 8043591158634331406380) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406036) (lf 1103509463866605616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762097385646) (lf 855785095410728998) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4228128799) (lf 12885426187) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297241) (lf 8486367063997741006900) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 7010483398720960593928) (lf 15101305051) (lf 15101305051)) (lf 206716307046488)))) (node (node (node (node (lf 286739) (lf 140204243271870) (lf 286739) (lf 286739)) (node (lf 35736342749209) (lf 15435874315) (lf 35736342749209) (lf 35736342749209)) (node (lf 532525) (lf 1080962874132234292) (lf 532525) (lf 532525)) (node (lf 15101321375) (lf 6494019600652427411464) (lf 15101321375) (lf 15101321375))) (node (node (lf 1269899) (lf 3227943) (lf 1269899) (lf 1269899)) (node (lf 10847144907794593103878) (lf 8855392002071987912728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940561512599404548) (lf 9150566950839874437184) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273252903) (lf 8560199054298754662412) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570224147) (lf 3211615) (lf 5570224147) (lf 5570224147)) (node (lf 97318390243469) (lf 16643981340) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 9371972933313251541088) (lf 62128917192783) (lf 62128917192783)) (node (lf 1062978719843958954) (lf 828753601236353050) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 88520954929301) (lf 10201653272) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466531) (lf 9371810775139363586092) (lf 1466531) (lf 1466531)) (node (lf 1108007568621060294) (lf 1103512765085892696) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1085498367650955440) (lf 8560226095687728234544) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 123708011454623) (lf 1117021359777448042) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 9150566944242804670516) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 1071957875511640072) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 385035) (lf 3359031) (lf 385035) (lf 385035)) (node (lf 12416508041) (lf 1026915279751708700) (lf 12416508041) (lf 12416508041)) (node (lf 1468229558850871302) (lf 15704342604) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 135805726941383) (lf 828752501322055700) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46732801155093) (lf 3228009) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 1117009263874179100) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1103509461182251016) (lf 1728595) (lf 1728595)) (node (lf 69826572574799) (lf 909828290536620064) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119307817394313) (lf 125351036682251) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437512784544503578646) (lf 8634031084182186917932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 6124985639985762959368) (lf 16711885013) (lf 16711885013)) (node (lf 1859763) (lf 1071975470918910040) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 94568200896536) (lf 11476967587) (lf 11476967587)) (node (lf 4362592305) (lf 9372062981116543303732) (lf 4362592305) (lf 4362592305)) (node (lf 6778806339) (lf 6272559594774731063308) (lf 6778806339) (lf 6778806339))) (node (node (lf 1433735) (lf 3227975) (lf 1433735) (lf 1433735)) (node (lf 1044936279761125512) (lf 1080962874132037660) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1053962173398212746) (lf 128657893703776) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1621357445551800420) (lf 8560172037099036901396) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 954862087049461892) (lf 3441009) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 62126769446957) (lf 1117019159478976540) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522516036) (lf 134702523777060) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507192058031) (lf 8781695102167609573408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888236565) (lf 12080021515) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925142) (lf 9150638997438796218412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 8191029983444245594120) (lf 122610379350171) (lf 122610379350171)) (lf 2040055))) (node (node (node (lf 1122313) (lf 3490073) (lf 1122313) (lf 1122313)) (node (lf 15369281699) (lf 9150449835259330035736) (lf 15369281699) (lf 15369281699)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 828750301761896460) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 5436219409) (lf 3293521) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131685) (lf 981890277923356700) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 139654083887216) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545429098570) (lf 8191075027137100775446) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12282224791) (lf 3187075) (lf 12282224791) (lf 12282224791)) (node (lf 132503030833297) (lf 8633886968994110799916) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967054547) (lf 134703731900490) (lf 14967054547) (lf 14967054547)) (node (lf 62129856913457) (lf 936849888703545382) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6375596059) (lf 1035933476740448320) (lf 6375596059) (lf 6375596059)) (node (lf 16711622837) (lf 9371810779537410097204) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 8191075019440519381000) (lf 1826911) (lf 1826911)) (lf 1121531563521933496)))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 16107266160) (lf 53328528777241) (lf 53328528777241)) (node (lf 368669) (lf 8265096207105371308084) (lf 368669) (lf 368669)) (node (lf 17114587343) (lf 8191120055436793167880) (lf 17114587343) (lf 17114587343))) (node (node (lf 42334217805837) (lf 3162411) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503515811) (lf 8486511163792654336024) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 9371954901322555981888) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 828744804740546580) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161191059) (lf 3342687) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907620) (lf 125351037075484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396644407632502292496) (lf 9372063008604333998182) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906726061) (lf 7969732118148251156512) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520954929289) (lf 94560953008139) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387137825643986964) (lf 123156845821996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568620961942) (lf 5903588682303826657288) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 811091) (lf 1044942878038360132) (lf 811091) (lf 811091)))) (node (node (node (lf 872488965) (lf 3211529) (lf 872488965) (lf 872488965)) (node (lf 123708011454609) (lf 10200776728) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117047) (lf 8855446060660679245876) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890961617) (lf 8781541966586139164680) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 647199) (lf 3277119) (lf 647199) (lf 647199)) (node (lf 11879620745) (lf 1116987273641295900) (lf 11879620745) (lf 11879620745)) (node (lf 15503843527) (lf 123159530176596) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394310) (lf 828759098391920660) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840614172431630340) (lf 3391851) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702695) (lf 1144034160575987740) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1103469879031496716) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 1044936279357980704) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7969714099905612644488) (lf 139646432673803) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091751) (lf 8412697176895033917484) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711884953) (lf 5682272789415183171592) (lf 16711884953) (lf 16711884953)) (node (lf 2007269) (lf 8781695121958818873412) (lf 2007269) (lf 2007269)))) (node (node (node (lf 11074183301) (lf 3326223) (lf 11074183301) (lf 11074183301)) (node (lf 12013854883) (lf 98966247473176) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 8486367065097252634678) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772459235) (lf 7231790286609372577804) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695919) (lf 3162443) (lf 1695919) (lf 1695919)) (node (lf 10994466657705893576714) (lf 12214255644) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 128658162139236) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 8560199058696801173524) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 30238650343447) (lf 3359091) (lf 30238650343447) (lf 30238650343447)) (node (lf 91882494649641645491191824) (lf 1144042956669141020) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530437) (lf 1103500667102363686) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407411994831) (lf 1044936279626416164) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1946378253) (lf 954862086377865268) (lf 1946378253) (lf 1946378253)) (node (lf 106115288719541) (lf 100067638165556) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066907) (lf 6272586614173472079880) (lf 122610245066907) (lf 122610245066907)) (lf 17114783927))) (node (node (node (lf 1188963496369373188) (lf 3277083) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611185285) (lf 119856968712216) (lf 11611185285) (lf 11611185285)) (node (lf 14161584323) (lf 119859653066816) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 7969732107153134878732) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14026940557) (lf 3473749) (lf 14026940557) (lf 14026940557)) (node (lf 24741897609229) (lf 1053947873035026460) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1144050653250650188) (lf 7449862223) (lf 7449862223)) (node (lf 131407546245347) (lf 7969759134248457289750) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607889) (lf 100067101294636) (lf 132504104607889) (lf 132504104607889)) (node (lf 16577716441) (lf 134706147819630) (lf 16577716441) (lf 16577716441)) (node (lf 1657386792662138928) (lf 1071957877524906022) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805829787) (lf 1138764) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 123157382692916) (lf 16711622809) (lf 16711622809)) (node (lf 12913288357932669026382) (lf 7453223270889304653832) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 2007277))))) (node (node (node (node (node (lf 155653) (lf 69826438225983) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 15033491552) (lf 12819095707) (lf 12819095707)) (node (lf 12013887643) (lf 136351522422836) (lf 12013887643) (lf 12013887643)) (node (lf 12913288357382577569822) (lf 828753600028393480) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 684626317392527492) (lf 3277089) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 99517413499013) (lf 131951596797976) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161633475) (lf 131954281152576) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 828759097855049740) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14027071633) (lf 3342681) (lf 14027071633) (lf 14027071633)) (node (lf 3020201997) (lf 14227767324) (lf 3020201997) (lf 3020201997)) (node (lf 13893198023) (lf 9150593983432754987092) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962059) (lf 972878684648833046) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 18143619751945) (lf 9328361479) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282405043) (lf 105564659515436) (lf 12282405043) (lf 12282405043)) (node (lf 14967005383) (lf 1103509465208782916) (lf 14967005383) (lf 14967005383)) (node (lf 132507191877809) (lf 1044936280029069354) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1138823) (lf 3260675) (lf 1138823) (lf 1138823)) (node (lf 87046200935750735069642768) (lf 1008922871206674439) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216672815) (lf 9150539922645040398388) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 7969786148149640167432) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 774698310208405636) (lf 3178801) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879637157) (lf 810742494416699420) (lf 11879637157) (lf 11879637157)) (node (lf 1026937276495052932) (lf 9372026958916594040896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777095) (lf 6125039689778361270292) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 139646433067036) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 1103472077786349576) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 828755800662294560) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007063) (lf 1138716) (lf 119309428007063) (lf 119309428007063)) (node (lf 1098979476296319124) (lf 136350985551916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426865689) (lf 828739306377019400) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007267) (lf 936859785516154954) (lf 2007267) (lf 2007267)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 1026904284635299864) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325175) (lf 9150611980239078457396) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764448) (lf 8191291192222633558024) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (node (lf 12416589961) (lf 98961147199516) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 136353669906516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 936849887495585812) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108257235077) (lf 3244399) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452267) (lf 1144037459110920220) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1103490770289606676) (lf 1728659) (lf 1728659)) (node (lf 110621361574202983892762670) (lf 8560181050895361425440) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1269787) (lf 11543830572) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 8486511174787770613804) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454554264) (lf 6493929528659879837704) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 8121147495) (lf 8191327257303536304202) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 188423) (lf 3326229) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 8412526029114077249560) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115624272048) (lf 125356540198966) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473613) (lf 3391821) (lf 3288473613) (lf 3288473613)) (node (lf 129204361732267) (lf 1035927976698888220) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 131956831289446) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905372803301) (lf 5903651740395191353366) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10256632915856606773254) (lf 3375481) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460911) (lf 98967589650476) (lf 12953460911) (lf 12953460911)) (node (lf 119311307415701) (lf 134702523875376) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017710) (lf 7305703377987562766374) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302559) (lf 12214255627) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 8043645206227906461748) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253801626) (lf 6125039683181291503624) (lf 999920078253801626) (lf 999920078253801626)) (lf 1693419988264484952)))) (node (node (node (node (lf 155659) (lf 140204310388927) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 15301640203) (lf 14966841503) (lf 14966841503)) (node (lf 11946770586) (lf 1026919677798481972) (lf 11946770586) (lf 11946770586)) (node (lf 123710025195679) (lf 7674593206973476683784) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 352267) (lf 3309861) (lf 352267) (lf 352267)) (node (lf 56628540137507) (lf 8043735262827291246616) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042086981) (lf 8855392024062220468288) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3473755) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 15435874332) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 9372062998708729348180) (lf 16040714439) (lf 16040714439)) (node (lf 1071986469458690250) (lf 7969849206241004863510) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10330573015638421454868) (lf 810731504870522904) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499315) (lf 8486367059599694495788) (lf 1499315) (lf 1499315)) (node (lf 14966907031) (lf 1103500669518282826) (lf 14966907031) (lf 14966907031)) (node (lf 1085498367919587536) (lf 972878686393663536) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 87046201075363972785569808) (lf 1117015862219309152) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11732696719070564040734) (lf 8486484157588052852788) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457315872) (lf 936849886690279432) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 253969) (lf 3309873) (lf 253969) (lf 253969)) (node (lf 12416589991) (lf 94563100622876) (lf 12416589991) (lf 12416589991)) (node (lf 1468216364241534982) (lf 15033172044) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 131407143526599) (lf 7969714097152671875092) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29139004497941) (lf 3457381) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 1035944469373550620) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 1103489669972656136) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856929839) (lf 855785095008075808) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119307280490633) (lf 116553869918219) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297240) (lf 7969624018563054534664) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2023635) (lf 1044949475108126800) (lf 2023635) (lf 2023635)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 1116976278524887064) (lf 2885984291) (lf 2885984291)) (node (lf 140200551833759) (lf 9371981916323250487348) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 5903624713299868942348) (lf 1859683) (lf 1859683))) (node (node (lf 1433739) (lf 3342661) (lf 1433739) (lf 1433739)) (node (lf 828759099600830600) (lf 1026919677798285340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314768067) (lf 136354072559706) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642343) (lf 7453367392674450538516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 954846693886673028) (lf 3342703) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1450033) (lf 1144039658134208540) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1103469879971020826) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192090799) (lf 8560226086891635212320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14698143899) (lf 1116987274916986924) (lf 14698143899) (lf 14698143899)) (node (lf 135802505322647) (lf 8855464070661142249516) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 7305586267904576503816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7986798647) (lf 8781695128555888640080) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1237127) (lf 3277079) (lf 1237127) (lf 1237127)) (node (lf 10773348927598900822020) (lf 9371756720948718764056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 136351656640566) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 6125012663782550487052) (lf 1876069) (lf 1876069))) (node (node (lf 5435957257) (lf 3211601) (lf 5435957257) (lf 5435957257)) (node (lf 15771984035) (lf 12885426204) (lf 15771984035) (lf 15771984035)) (node (lf 6376005711) (lf 136355146301546) (lf 6376005711) (lf 6376005711)) (node (lf 1117024664621465828) (lf 828750302432985110) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10671562903) (lf 3473785) (lf 10671562903) (lf 10671562903)) (node (lf 11879686289) (lf 8264952087519248678956) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 1103512762401538096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372022478413690945710) (lf 882806693175001126) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6375612447) (lf 12886040640) (lf 6375612447) (lf 6375612447)) (node (lf 12953526453) (lf 8633941016587685855284) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 7305631303900850290696) (lf 14832853205) (lf 14832853205)) (lf 136905775456473)))) (node (node (node (node (lf 548883) (lf 140204243140798) (lf 548883) (lf 548883)) (node (lf 53328528793625) (lf 15436177510) (lf 53328528793625) (lf 53328528793625)) (node (lf 532509) (lf 1116991671688069172) (lf 532509) (lf 532509)) (node (lf 14967070927) (lf 828755799051681800) (lf 14967070927) (lf 14967070927))) (node (node (lf 1400971) (lf 3260711) (lf 1400971) (lf 1400971)) (node (lf 10847144912192639614982) (lf 9150539907251877609496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940565910645915652) (lf 8412724209487914467392) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 65428391780423) (lf 8560226075896518934540) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 10134659219) (lf 3244383) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 17046683676) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 9372063005305799114848) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071985919098699946) (lf 999900282681540634) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84122774184073) (lf 10201686040) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466515) (lf 11543347244) (lf 1466515) (lf 1466515)) (node (lf 999917878626533526) (lf 5460866824533992112136) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1085497268139327664) (lf 1044939579503476798) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 1144050654123114616) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114341567) (lf 9371927873127721943092) (lf 17114341567) (lf 17114341567)) (node (lf 123710025179345) (lf 7305793433487435923464) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647179) (lf 3424567) (lf 647179) (lf 647179)) (node (lf 15637880999) (lf 1035922479140667420) (lf 15637880999) (lf 15637880999)) (node (lf 12027736546106338197510) (lf 16107044940) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 7969732111551181389844) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 1144030862041055260) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1103512759717183496) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574767) (lf 936849888300892192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119309428072601) (lf 128649974218759) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437512780695877238806) (lf 9150539918246993887276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368537) (lf 828743704423596040) (lf 14564368537) (lf 14564368537)) (node (lf 1728691) (lf 1071984267011932264) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 7822194189957278826520) (lf 12013838499) (lf 12013838499)) (node (lf 35738356162593) (lf 105565330604086) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806307) (lf 6493920523659648335884) (lf 6778806307) (lf 6778806307))) (node (node (lf 1695879) (lf 3260743) (lf 1695879) (lf 1695879)) (node (lf 1044936280432230536) (lf 1116991671687872540) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1053962173196812426) (lf 136354475212896) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621361843598311524) (lf 8560181044298291658772) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 954862087250813060) (lf 3457393) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 62126769446929) (lf 1144040757645852700) (lf 62126769446929) (lf 62126769446929)) (node (lf 1531272257522515988) (lf 1103489671851704356) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203907735759) (lf 828753601907441700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18143888236557) (lf 12080734260) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076626847213796245654) (lf 9371999926323713490988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439179) (lf 8559964864919107715080) (lf 121510733439179) (lf 121510733439179)) (lf 16712130743))) (node (node (node (lf 9739988966106397196292) (lf 3162395) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 9371810764144247308312) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570617411) (lf 9372026953419035902006) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 7305631306099873546252) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9731940489) (lf 3342673) (lf 9731940489) (lf 9731940489)) (node (lf 3288703019) (lf 1008911876090232860) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 139654620758136) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098538) (lf 8560009908611962896406) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460881) (lf 9150395803058917769260) (lf 12953460881) (lf 12953460881)) (node (lf 14564352199) (lf 134704134553680) (lf 14564352199) (lf 14564352199)) (node (lf 62129856716849) (lf 972878685722574886) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4228112407) (lf 1116998270033264704) (lf 4228112407) (lf 4228112407)) (node (lf 12953526425) (lf 12080218164) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 8560009900915381501960) (lf 69825498701915) (lf 69825498701915)) (lf 1121531563521802424)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 53330676293661) (lf 16644104312) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 8412670159695316156468) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 828759097586614280) (lf 17114587295) (lf 17114587295))) (node (node (lf 80999653353768227677749252) (lf 3195179) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282355879) (lf 8855446045267516456984) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 8855473088855513284672) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 8559964871516177481748) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907596) (lf 126450682920988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716465226540220432) (lf 9150666053121420951658) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177957) (lf 828753601639006240) (lf 16175177957) (lf 16175177957))) (node (node (lf 101715631349911) (lf 98965375057948) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973740181) (lf 125355869110316) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568218308758) (lf 6051162634893771505672) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 811059) (lf 1071964475802632260) (lf 811059) (lf 811059)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 83567984214040) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200686117039) (lf 9150593965840568942644) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709890961569) (lf 7674755336560062316552) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 647215) (lf 3309887) (lf 647215) (lf 647215)) (node (lf 15637815461) (lf 1144008871808172060) (lf 15637815461) (lf 15637815461)) (node (lf 1035941177349128326) (lf 125358553464916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 7969786154746709934100) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516071190675) (lf 3441003) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 1026943867054456860) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1103473178103300116) (lf 14295916739) (lf 14295916739)) (node (lf 110621361578709332567834670) (lf 1071957877122252832) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7969822190145161576596) (lf 810742500255236140) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 8486484153190006341676) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 5903633718300100444168) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007253) (lf 7674755370644922777670) (lf 2007253) (lf 2007253)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 13221666949) (lf 13221666949)) (node (lf 15235080355) (lf 810731500911099928) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389089) (lf 8633941017687197483062) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 7305577262904345001996) (lf 15369789635) (lf 15369789635))) (node (node (lf 7600842271574581133446) (lf 3195211) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884478223274941366282) (lf 100060658843676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 131956697071716) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 7969930269934786052116) (lf 15638257893) (lf 15638257893))) (node (node (lf 84022336846697872777953286) (lf 3391859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124835161333678096) (lf 1117024657037197340) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530389) (lf 1103509463195516966) (lf 119311307530389) (lf 119311307530389)) (node (lf 131407411994799) (lf 8191237164420267802660) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888187405) (lf 1035926879670681652) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 9371765743541136310324) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 6493947543058389352456) (lf 122610245001371) (lf 122610245001371)) (lf 2023655))) (node (node (node (lf 1188963496839159814) (lf 3326235) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15369347237) (lf 123155503644696) (lf 15369347237) (lf 15369347237)) (node (lf 15235326147) (lf 123158187999296) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 6494001588452941152268) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10805715081) (lf 3490133) (lf 10805715081) (lf 10805715081)) (node (lf 3020251149) (lf 1080969471201902620) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 8412724220483030745172) (lf 14027448523) (lf 14027448523)) (node (lf 131407546245323) (lf 7969786155846221561878) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 48929945346069) (lf 3408255) (lf 48929945346069) (lf 48929945346069)) (node (lf 8855301943827497320592) (lf 8043600165833586163756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967054487) (lf 1103489673596534846) (lf 14967054487) (lf 14967054487)) (node (lf 1657386792259289136) (lf 7969876236634862157862) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405433594008) (lf 125356405981236) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12913153249393756454942) (lf 7969732104954111623176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 2007261))))) (node (node (node (node (node (lf 286725) (lf 1720444884563640414) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 15033171979) (lf 14966579355) (lf 14966579355)) (node (lf 12752142506) (lf 139650057355316) (lf 12752142506) (lf 12752142506)) (node (lf 15101321435) (lf 7231871349203642138632) (lf 15101321435) (lf 15101321435))) (node (node (lf 1138699) (lf 3326241) (lf 1138699) (lf 1138699)) (node (lf 125906229502117) (lf 136349643374616) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235375299) (lf 136352327729216) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 7969786150348663422988) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027202705) (lf 3359067) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 14630469660) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 9371954912317672259668) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962027) (lf 999900282413105174) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 48930482233365) (lf 1105931) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482931) (lf 864785691555921964) (lf 1482931) (lf 1482931)) (node (lf 14967005335) (lf 1103512763743715396) (lf 14967005335) (lf 14967005335)) (node (lf 132507057856721) (lf 8560226092389193351210) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820312) (lf 1008922871206674443) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 69823216672799) (lf 9371900851529957670964) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332689952801) (lf 882806691161735176) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 79174300680324) (lf 3211569) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416508069) (lf 819749693805658140) (lf 12416508069) (lf 12416508069)) (node (lf 1026937276495052932) (lf 9372062987713613070400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777063) (lf 828750302298767380) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 981901273039798300) (lf 3288719399) (lf 3288719399)) (node (lf 131956429430990) (lf 1103473177297993736) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856929895) (lf 828759099197227040) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88520954912905) (lf 5100503047) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002839869819446395028) (lf 139649520484396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769369) (lf 7305541231908302716936) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007251) (lf 1044946176573243466) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453030032) (lf 1035911484024258584) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325167) (lf 9371972909123995729972) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714698912) (lf 8781695088973470040072) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433745) (lf 3195205) (lf 1433745) (lf 1433745)) (node (lf 15637881009) (lf 954862082686615580) (lf 15637881009) (lf 15637881009)) (node (lf 99740291179273090748661770) (lf 139652204838996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 972878684514615316) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3260783) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 1035953265466703900) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1103500665894404116) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090855) (lf 7969903254934091546656) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10404098780955983101962) (lf 11543863340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841239) (lf 8634085127377715462188) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 828744803935240200) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 8781623067663315697738) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 319495) (lf 3162391) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 8486313005409049673752) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624272032) (lf 126456051843126) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772442819) (lf 8559955859918876213260) (lf 15772442819) (lf 15772442819))) (node (node (lf 5435957261) (lf 3440973) (lf 5435957261) (lf 5435957261)) (node (lf 11611234467) (lf 1053942375476805660) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 136354877866086) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 828747003898052630) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615582834835) (lf 3408249) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686383) (lf 810742496027377708) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 1103489672657010736) (lf 121510330671253) (lf 121510330671253)) (node (lf 8855513644349823500462) (lf 7674638259462424887334) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214846491) (lf 12885426183) (lf 2214846491) (lf 2214846491)) (node (lf 12416639129) (lf 8265006135112823734324) (lf 12416639129) (lf 12416639129)) (node (lf 990912328639266970) (lf 6493974564656153624584) (lf 990912328639266970) (lf 990912328639266970)) (lf 206716307161192)))) (node (node (node (node (lf 286731) (lf 140203773386943) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 15301959780) (lf 1318945) (lf 1318945)) (node (lf 104465551409306) (lf 1035926877187440692) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101321423) (lf 8191102041038283653128) (lf 15101321423) (lf 15101321423))) (node (node (lf 614411) (lf 3162407) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 8412670144302153367576) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021381) (lf 9371900858127027437632) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616135) (lf 972878683977744396) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (node (lf 130303739125925) (lf 15704342556) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 8412724223781565628506) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458690218) (lf 828750302701420570) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10330573015638421454856) (lf 810731505138958360) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12282388643) (lf 8855301941074556616748) (lf 12282388643) (lf 12282388643)) (node (lf 16577716375) (lf 1103509465611436106) (lf 16577716375) (lf 16577716375)) (node (lf 1085498367919587504) (lf 1044936280431722544) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 106113677910169) (lf 1053968765970890854) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575607) (lf 8634058110177997701172) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401054597152) (lf 972878683709308936) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 385041) (lf 3326257) (lf 385041) (lf 385041)) (node (lf 11879637129) (lf 954857684640038940) (lf 11879637129) (lf 11879637129)) (node (lf 12027736546106338197510) (lf 15301640268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 8191075026037589147668) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46731190542357) (lf 3506533) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 1053958868151468060) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 1103490769484300296) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826572574823) (lf 882806692772347936) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 119309428007061) (lf 116557561364508) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987481624) (lf 8190984947447971807240) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2023603) (lf 1071971072872398928) (lf 2023603) (lf 2023603)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 1143997876691763224) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588483047582) (lf 9150639001836842729524) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 6051198665889813790732) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695883) (lf 3162439) (lf 1695883) (lf 1695883)) (node (lf 1044936280432230564) (lf 1035926877187244060) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 981897982089117834) (lf 125359358771296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642341) (lf 7674728321559367811092) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954862087250813074) (lf 3375473) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737416622125) (lf 1053968763756265500) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 1103489671583268896) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735783) (lf 8781587015776552484896) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14698111123) (lf 864790093830291508) (lf 14698111123) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 9150611975841031946284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350227) (lf 7453160220494521352200) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114800375) (lf 8781695132953935151192) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1368199) (lf 3293463) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 105563317338136) (lf 11611185315) (lf 11611185315)) (node (lf 4765294659) (lf 139650191573046) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 828747003226963980) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 3244369) (lf 3288604689) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 105558217064476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 139653681234026) (lf 7449747535) (lf 7449747535)) (node (lf 1925227) (lf 7305631311597431685142) (lf 1925227) (lf 1925227))) (node (node (lf 12282175639) (lf 3506553) (lf 12282175639) (lf 12282175639)) (node (lf 16174686381) (lf 8412526040109193527340) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 134703329247300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 891813892429758502) (lf 1974385) (lf 1974385))) (node (node (lf 2080595991) (lf 954868679756480519) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703129) (lf 8855301945472603127860) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 7453205256490795139080) (lf 15101305045) (lf 15101305045)) (lf 136904835801273)))) (node (node (node (node (lf 548899) (lf 140203706269886) (lf 548899) (lf 548899)) (node (lf 53330676293663) (lf 15704342535) (lf 53330676293663) (lf 53330676293663)) (node (lf 434221) (lf 1144013269854945332) (lf 434221) (lf 434221)) (node (lf 17114587355) (lf 7305676339897124077576) (lf 17114587355) (lf 17114587355))) (node (node (lf 1663115) (lf 3309863) (lf 1663115) (lf 1663115)) (node (lf 10847144912193109417990) (lf 9371900836136794882072) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681115943859833552900) (lf 8855446067257749012544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61029808136231) (lf 8781695091172493295628) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 116553870311452) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 9150639029324633423974) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177963) (lf 1044936278955327514) (lf 16175177963) (lf 16175177963))) (node (node (lf 101715094462613) (lf 954846693215076376) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 1108007568621060246) (lf 5534653800828964536328) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 974947) (lf 909834889216999492) (lf 974947) (lf 974947)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 774702701744455704) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691372719) (lf 8412724202890844700724) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179297) (lf 7453376393276635529224) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385031) (lf 3522871) (lf 385031) (lf 385031)) (node (lf 15637733513) (lf 1053936877918584860) (lf 15637733513) (lf 15637733513)) (node (lf 13893165251) (lf 16643981388) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 828753600833699860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83417800140907063963435012) (lf 3342697) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 1080983764853276700) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1103463281961631756) (lf 5704933395) (lf 5704933395)) (node (lf 69826438324327) (lf 972878685319921696) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 119309428007049) (lf 136348770959388) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107957927) (lf 9371900847131911159852) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 7969660047360073564168) (lf 16711950553) (lf 16711950553)) (node (lf 1108019663920054450) (lf 7969903271426765963326) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 11074117765) (lf 3260687) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 8264916047727113371672) (lf 15235063971) (lf 15235063971)) (node (lf 4362477601) (lf 864791189114060854) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 828743704692031500) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433759) (lf 3293511) (lf 1433759) (lf 1433759)) (node (lf 1044936280432214152) (lf 1144013269854748700) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8634058124478159274122) (lf 139653010145376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621361844068098150) (lf 7674755343157132083220) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 1080992560946429980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 134702523793446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203907735727) (lf 7969759141945038684196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214830107) (lf 98961147199495) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651826838) (lf 9150666019036560490540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 6051225685288554807304) (lf 121510733373595) (lf 121510733373595)) (lf 17114783975))) (node (node (node (lf 9739988966106397196292) (lf 3195163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565667) (lf 10201169944) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 12885524544) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727093284) (lf 7453205258689818394636) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10805715085) (lf 3375445) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131661) (lf 1026926274868150300) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1117021358502264908) (lf 6375989319) (lf 6375989319)) (node (lf 1630361895557480490) (lf 7969732112650693017622) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 16174817457) (lf 9371756731943835041836) (lf 16174817457) (lf 16174817457)) (node (lf 14564352151) (lf 134704671424600) (lf 14564352151) (lf 14564352151)) (node (lf 62129454063665) (lf 999900283486847014) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375596055) (lf 622599) (lf 6375596055) (lf 6375596055)) (node (lf 16711688377) (lf 116560312827956) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 6272631650169745866760) (lf 69825498701903) (lf 69825498701903)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 53328528744465) (lf 16644137080) (lf 53328528744465) (lf 53328528744465)) (node (lf 69823350956087) (lf 8486457135990288580660) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161129118) (lf 7305703361494888349704) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 81000833945388945089052676) (lf 3244331) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 125358554259650) (lf 9150620994035402981440) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407277777123) (lf 5903651739295679725588) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 1062944631225090188) (lf 128649974611996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 9372063010803357253738) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175177901) (lf 7674593220167616217120) (lf 16175177901) (lf 16175177901))) (node (node (lf 119307817394327) (lf 105562444922908) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517816152213) (lf 126455380754476) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 6124949611188743929864) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 972886383511928902) (lf 679987) (lf 679987)))) (node (node (node (lf 2483101701) (lf 3260681) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821472912) (lf 954846689523630104) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200686117023) (lf 9371954894725486215220) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890896033) (lf 7969903241739952013320) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81605370723245044590002182) (lf 3350935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491657) (lf 819754091852234780) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 126458065109076) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 882806691967041556) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117108257235091) (lf 3457387) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 1053965465221333020) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1103478675661520916) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 7674728328156437577760) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7969822186296669536392) (lf 819749699509993516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107859607) (lf 8634058105779951190060) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 6051207670890045292552) (lf 123709622493337) (lf 123709622493337)) (node (lf 2007221) (lf 8191264204709729747014) (lf 2007221) (lf 2007221)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 13221798021) (lf 13221798021)) (node (lf 12013887651) (lf 7822230218754297856024) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 8855301946572114755638) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 7453151215494289850380) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616842) (lf 954863182198259740) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 44535388872717) (lf 136354743648356) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 8560226080294565445652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10256524826167014998022) (lf 3424627) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124835161333661712) (lf 1144046255204073500) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 117112149942421) (lf 134702523826218) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773485263) (lf 828755801064947750) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2214830101) (lf 1116991672963498036) (lf 2214830101) (lf 2214830101)) (node (lf 101717107974297) (lf 105565196386356) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 7305604282303086018568) (lf 120410684874907) (lf 120410684874907)) (lf 16577781943))) (node (node (node (lf 9731907717) (lf 3178785) (lf 9731907717) (lf 9731907717)) (node (lf 12148056197) (lf 125354526933016) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 125357211287616) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 828753600296828940) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456905) (lf 3178841) (lf 11879456905) (lf 11879456905)) (node (lf 3288703013) (lf 1116998268757737500) (lf 3288703013) (lf 3288703013)) (node (lf 14027448519) (lf 8486511196778003169364) (lf 14027448519) (lf 14027448519)) (node (lf 131407546245291) (lf 882806692101259286) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 18143619768329) (lf 3441023) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 16577667271) (lf 1103509464806129726) (lf 16577667271) (lf 16577667271)) (node (lf 132507192107241) (lf 7969786166841337839658) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819112095) (lf 14228217940) (lf 12819112095) (lf 12819112095)) (node (lf 12819259563) (lf 126455917625396) (lf 12819259563) (lf 12819259563)) (node (lf 12913288357932669026334) (lf 8191093033839028895752) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 1941725))))))
set_option maxRecDepth 524288 in
private def p42725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c840437386e603728a7c103047d234e34b912490ab02fc428885512e6258c41c88d300ee0024256514b817e214442a897312c620e4469914b0959135e04b84d6a29b01bc19d80dc80fb01f4871822aa28b07c40459144a297002403c514988aa2bb28a3c3af212545160889143875e21aa8a0c45306b944fe01d80a0a27b1884301513b907a227a89cc0eb09e2433289bc4e900c6430a257c063095d44d607584f70d264332899c8eb0a39216e42d80bea2632014216512f817e21444b9883900f144b6031817f02bd44ae37884c8a253189c7fd5127907a23ba866c0632199449641684b2a1f7214405f5081a1020a4a4aec97712ba1e8244bc09d21f6225a88ec0632239448e41e88a8a24303a488fc06300f9447601f8074a23705fc07483272125446603190a8a22f018c0208076a22b11541ae51138c4e1482849c0632182246444b82910026001c84950c180c6210443790c0a16342c414b511180c605fc0b148bb929222ea84dc0bf213608aa887d0b510f1428600c80bf2142207a451c919114523264b188c8a21b045487548d9917e2362869d0d3017d214e42980be9ff702fc2908ffb10a1442e19f878ca213438c111510780c6038404e8077220b20f442451038222057216dc08d05b5440685a8882a1ff23d445f884ea1fb228c87dc919109920a641488f4a0d714d42d2906aa1f31f0c3f3490992ee24224b4c96b12d1216642c80be91f325dc47c50f78dc21e5287ac3e108c943ce15283d0a1e31b2c7f1507781ee41da4bcc97b12f2419242fc85f12ea20ea877c50301b943b6287861ea15b03d485650eb80da08241de8174a1d306c422e80fd0479226e4b9889aa1cf11441ae50e592c6224a871c883107b258c41e50e182fe088a435c06510d5437e0828641048921ae05f88551047208c4358164a1bb227485d8358908f25d4423507ba0f60d6286dcfd5124d42263d09089124d43160468067049e431416e889121b325d444e50b1a162224a86bc067218943560f381d5017e027c869c85112e62112868c0e506020d62856c091009a0292447c72916a920b646c8829817e20b442d481d911e225c40e88291072235c85650cf90aa02fa866c0bf10a2215440e88231072234c856d0ad00f1432e05f84af10aa43264b188d2a18f225c48c88d6a18b093c14950c388e612d2811c04f2045430603a800502b942fe04e8357217b211c85dc975114d42e604b90b789fa0372859d0b3017d42be85780bea16b258c43550b390d642c64b18854a15f215c80f815c915b20a445650ad801212ba83bc09120ed219e4b98866a133019484c50ab80ca00fc074817f215301d483cc0bf20f220e243dc94910f5423e847888ea14f07bc0ae50a592e6223a43bc97510ed233e4b988cea14702fc42a882311a612b2850c97510a5427e43f8224a13b03bc11180bf213741e443f50998222425e05f8855104621ac0af5095822a05d2436c86d12922252849c15d00ea4246433908f92e620e2846c881211725d442f508992f6256a843c0ef20f942164148896a10725f449dc9771275420644b80bf1052216283fc24f052141f61ab907b817e229483cc97310a141de02a80a492ab26043bd88319062255283ac0f5010941ce3e188091fae1f92838c281206141be2cb85990a163fb27edc7c31fb522de3a78812906b20d445b506d8f7a16cc3fa425d84b609743db506b8aaa20ce47e87e9106625ba41bc83712f141a610d862ca0cf05bc1ea50658f86202a458c9771161418e3df9062906f20dc4b287e8a0c70e141d250618faa1ee41f287f4a0bf1ee437587f2a0bb1f0c3f4505b84aa00da82cc7cb101522ce4bd88b2a0af0fc482ac7bd070e051c1d2495f92be1e82829c7cf1025414609281230f6d21ce4198872920f25ec483504f920e25ec4b2482f905e22d41d9504d8f42242c4b5895ea0971024205839305dd41261bd836901b9411e3bf8800a08b00c4019866aa08709841a282eea0830d04177503f900e1de44bc897b129d40f6315853192d225ac49045278a4e0324298503b803e00cc25050398812103404a825306860bba81bc435081140d62c68585024d166e23f859aa067025c282847f09ad40c63df83ed074540be0c9902d822a052a815c3592053223c4b988a4a04f032406c823ea04b01c43ee84bca04701ac07e81a70109408646a901f929221b280ec4bd0d421aa43db501b870e0e8a80cc0950819405e06780d5006d095612a82570f6d40563e987f0a0271e343ca833f2023143c06e500f8f561ec42cb500d89d2147a805c0fd03fa066c11f500981fa01ac0d98084835306a41d08154a00f06ac2e2491192e62442802c193048f04540a64241848e031412047f98f721fe2801c7b90f9e1fd2800c6390a0214ba7ffc51b1ffb233c7fdc97311d53fe63e787d70dd9166e04b8505099d16562cd87ad0b293fde31f88009feb18c44004ff38f7e0a043454ff18b2e16543ee8fee9fcf025c23c8fe69fdf13fc7f6c07108ee12f27f5c06b09fe12f27f4c06b020202127f3c4fd099d3f963e385a70fd13f8e3f386731fc3259c494c97712513f7e35b8fd09fbb1f0c36086c50d8e1c947edc7e71fb320247ebc9651fab25ec4bc4fd3824a07425c7c7c70fd12ae620a841b171d14fe57e8413157114f629e853f006d3f4612c83410545) (q (ReplayFast.packedGroup 6 0x482e287920aa437005c2565219875a0a5a90bc3cd078e1eda90ac3270d221dcc39f501186964042909c65b0e2548464308848a41f1984360520d90da0a5a905c80f23e546be17d91aea35b03bc0ee80432359482626f809ea35b0bdc8d652078c520892902c15f203e2092901c4ff0a5148063c38800a36f46dc41c51ff8d0220028fec477094147ee01a84a2a3f3002425651f78f722002880c625044a44040af502b864e1a443b9902b052547d6492909ea267249489951f386961daa8f8c551027147be1fa844ea3db057c88781c8a3d724643a051e98e26196c3348288a3cf093c44d82e0a3cb477488f4317862e20028f1c2550511478641e8078a3bf14347f6516581d645928eec83910ce057a8edc67f05a947660288084a3af11bc25a51d58fb220428e9c20923a304540ba51cf83de04440af51cd8c9e3f8a8e5c34b2393143406e50dd864a437416e51c791d6146a8e2c1ef02bd470e407834b089d4706018811f074a0a228dfc9070b9546f643390a6a37720f403b51b988ee128a8dbc86712b546d607d80a4a36719fc8d8c477094946be022824d235b027487e82dca357041411f51a9a12201da8c1c47d08f61eda8bec1f3124945c603b9091214d45963ba84ef0a3945163ec8611102142fe0728045060242fa89fc1050a5144e644a901f02c944d60bf90a6a25b01548cd512b8fc20f621ebc7e107a10f3e1e787af07ad446e17880a4a22b0a5c863d0c70969444e088816480fb018c03e50bf811242fa44bc089112d434e04490d2a103019c84050b180ce42c286ac0e321a94076038901ca20f013c04250fb81e64592862c08f2271430e1939134905b13c4416481d80d22072855c1e9215510b6033842ca03303b428d501589da444a55cc329222925ee047912a92ef0ccc8a2497589e6430a4b9c089220d25ae3dc901492c7024c80c496183d2460a4afc07122e1256e0f4912c92af07a488d44af89d612ba4a6c089227d252e19690c48353016c0d4407980c601e203dc06300f501de0318076838f022c0e3429180ce0a42050c08901410b7604682dc8393022c0e441cb8116072a258c06909610276044809c898f023c26344ad80d212b225ac069096912ce03484b2852b019c14a429980ce0a6214bc067052d0596032816482bf01940af416180ca05820b1c06502c50576032815c898b023c262409f8112027a051c08901450b8604682e08993023c26442df811a0b7a29fcab90a7d25260ce917c928725ac4af48b592d622d2495c96b125523964bb88e49043258c410493392c624ca480c9631201222e4b1888a90c3258c430492592e643ea40dc9731035236e4b98942918725cc46d48c191862302491c9251245243e492890e91fb249447e48e9924a23a249fc957127d24c64ab8930925b255c496482b92f620aa49cc97b127122fe45f894c926f22fc49b491b917e246a482c8bf120923d645f88f4919b22fc46649199232252a49ac9191269223648c888c922f252448b49039292240a442c9491109207e4ba881e918f25d4463488992ea22223d0c9610f4120ae4ad87a0803320ac00c4827904e0062412c825003120864108018903f207c00c481b9036006203ac0e900c601d28abc06722ad429e0888065214d46860f391a0a1d307fc874506d8fa641b2821c0952085410604a9040a003041480044cf812e133a055c09101551a163dd8684874f1efc1d343a98f7e0ea27efc06f1fbd134604b84d089ab025c26a42a380de0a8a177c09505dd1fc63dc87f08ad71ef42b544bd80e212f20bac06d02e9029604880a48153024405446838f761a0a345c7bb0d151a1e3dd86868d131eec34445718f7a15c22b6c7bd0ad915a63de85688adf1ef42b743a58f7e0e921d5c7bf07550e8e3df83a28fe71ee43f947f78f721fda3fac7b90fe93f4e0498fd283a3024c0e8510d832e443280dc7bf2035469e02990089fa301bc7e851a5869643ba8d1c18b0449442603681fd033a05d203ad10900e942560fe806d032642528d0c08b021e074c0e3407d8c5201f28cfc667006d467638b8794a33703dc053c091014d466603681fd033605d2755ceab03aa074c72f4eab9cee076475550bb865203bc22a8356913b42ec44e4823811607c408880670666093c1d78822a20707c403383af2205465e0bb9075809a01ac83a51958cfe128a8c9c027006612f28c8c781231f1904297518d8c7a20028c5c2010c6e08fa411c2e11046227a8c4d0b51171461e30f85410bcd41fe38d831c917b1d2440b4893923222f2216c33303e241fc216889312c622e2470c8bf11c121d64b98874912f0c9c072907f05ee225a8c2c08901ca0c04022809ca30704340bc815ca303024c103916ca2ff045c01b517d80de07f41df8174a2f707f406e5179806a129a7f4c0531fd145de1a2876c8527019c149517581fa0216035808490af01ac8ba40bf90ae02fa8bac5b9010945ce03383af216145c6083916f89fe03728b6c10722d7140406e50d3a1a602828b4c36501b9459e1b380dca2cb1dd428e516388aa088a8b0c6370b31457e046886aa2bb233c41c482d80c6023c4169136a2b721dc4685159a20208aa895c473225542c685880bea2af0cb483f5155820e45428a9c8d111bb25d446e5151812a0ce406e44d3812e134a428c063017e21444b9883900f2) (ReplayFast.packedGroup 6 0x1d0ca05c91910b150262f5823ea80f19443395405812e024c30585e4a807168c4edc5350aa926be04b80930bda500a4cbc9af13b6263c09a899693b704bc09689da935f26244ce8133135d500e29d85e68d3f1a7c3db540187f64cd29ffc71f06394ade27892b6906b20d43f35249812e025492453fd84f20c7a417c82f12fd20d641a8970a7f7184432253f9807601dc882894ca7ef1f4c2dd87f4a7eb0164052506f82de14e4837856884bf097c13087b6a7e71edc130840ca7e3247c31653ef811a0c9442c53ed89e211cc25a915309914fae23d853909414fa6083852ca7cf13d49f2c4730d2e12d29f1c69709654f8604784f312494f7e19981f9219d366e07280ef1b354f760a183aaa7b7060c0b153d98c46180a9ebc0f9061202929eac7c910114f4e08193d183fe03729e7c103279b080406e53cb9d22010c76453c98d9e33929e3c6cd0d9633724bcc97912c94f163288fe2a787321c2098ba4a783104c5ce53bf8d9e4ef633b93bb9fc21f9a9cec06d27394ee63288674a76f3f4416853b5a6ee0374049840ca76727e42468a0aa763136c26c8e5aa75f4b3c37a53ad8ef64eae418896ca753259c47c8554a74f07fc11e53a588e613c49d1d29d09594e8673181831c914e7e2678714a73b01c42ca539b8a1a20429ccc10501ee39829cbc4eb272b4acc259539385e60b6a9c8c6f124fd4e3e01d84db013d4e362e484c4a1fb0bdc87e4f6186563d8287ec09d21fa0b6a9c5c6b705454e2643d884b013d4e1e26d9256a70b449c28e5383882226f29c0c6210a354dfe31c8528a6fb1dbc296537b8de20b828f8c04923e14de63788740a6ef02541a180dca6eb03ac03b53738aa216a242fc55110be01da9b8c10d0222392a42fc85f02714dbe9298076a12f019484b513ba2760b6a9b6c2f7049e0b6a9b5c05f006d4da612682fb05b54d9e33187df0f6d4d9606480c7101e1da244ec32506ae227416d5363864a093417982dca6c313e434784b4a17b42f41ac535f8eea0d7299bc505266d42ce0f490b302c54d7637a935b883a0b6420353598b6212829abc0f901494d562179353871a101a9a8cfd5100d4d3e2e187f8a66708e42f79332a69b193c339534b86d611aa9a4c3f70ff14d1e13c83a2a68b051c1f783a4a68717bc40053418bde15a20aac5410bc5053e0aa801f029d4cfe3948808a67b0d0c227533b8a7615a299cc71710014cde23f84bca66b1f4c3fa53338c961914235923708cd4cc63908800a65f19c4996c92b127912a638e8794893f127c01184a8a65711e425053298f661a22993c5f50c594c962f6853b0ad54c8e1c3840ca64323e449486710f36154a98fc53b0add4c763dd8800a6370a1c1d45319870e0ea298bc16f262b1f842ce53138fc20f4a988c3770f1d4c3e29c856ca61b24fc37b530b8f621a14341805f08f61282984c5390ad54c1e3f0816f07a54c163df8800a6070ba420653018cb61c3297fc93911c54bf648f862aa5f71f840b785b50b2d4be638d8800a5ef0ddc23552f592ce1fa2979c91f124223e44b485550f321fa2978c65f0cba00da977c53b0bc10dce1b18372a5db1e8c40052eb8eae0372974c34b0ecd4b9e95f8646a5cb1f6440a52e385020e8a970c7a50e1d4b7e174870ea5bb0ba420352db870e101a96cc3710f214b5e12982ee89c7023c04484e2a5ab0fb480d52d3811e023496352d18dee1f94967c96912794b361b5846489c7145427152cb921625a43f452c98a02149406e52c78ca21bda962c5350b994b0e03388d721924214867800f05254b0604784f512494afe04880f701b94af607d92bb80b2029a91ec10524794ae642388d0a56f11cc95ac4b52567457403c52b1840204148b552af80ca25d48108164a55b219c42252ab83ba0272214c32908aa10a2954c041254f03ac03c52a58cc21c32951c32908aa4a8642c889308514a7e02084b5253b457403b4e77a53a37bc0708e76a53b03a40718da8a53717ac0e89299803e029a94bc04d014d4a5608e9198a52718542a085e08bb7176c7e952918192031c8f986610ed14a3e04e922104494a362bb85e0a517065c0ba528988aa07ac03a528783ea0ebc0ae52858a8217ac30385e0a50705d42be81c2a503039c02384df0141484e38c9212a4ff0bcc12690dca33f07f422f82448c7718ec4004fc38f0a14ba7dfc669233d3ef67df84ed09ee3ef27dfcfc309d63efa93ec6ad0d661eda93dc66b0f6d49e6081927780aa029a93ac7bd1001489e0f99226a4e7120c24087b6a4e32364256508fa11e0a4a881c3af220621b4148526f875e04348ab886d02b949b68c184a0a4d713fc25e52698a7215a2933c315014949963aa8810a4c7092c88e908f052149861c283a2a4bf13b4492525d80da082406e525b8fb2184440a52598076137c92bc07724ab441404f5253908623d42905251841605d2927c19d0479427e433909ea49b196c341524b8e2e49263a48710a48f064c11e517b80da45ea922c7891001490e070803b00ed490619890cea47f036c294523d8c72090a91dc44f071a103291cc43301b948de19e820d22d948d61069010a46703fc04252318ed61da4917c6610e2548b6314851aa45711bc25652298e960372913c4f72101489602f84a0a34b082403691a4a4471a3425e5221908e220290fd1830949487614980170969))) (q (ReplayFast.packedGroup 6 0x42ce3489492a1330cb486b506f8fc241ba79ec97921f13ce644488a69e631c7c4004f2d8f9e1fc2788c3f502953bfe3ac88129ddf1f84a554eeda36e4472775d40f09413abe46a90c9203e433c006815e9d5b19643424e758f621eac2cc4e7181164352722c333228d247e3ee94bc8d87247c25a46bf8d861eac35f492181a2030c4904e279c9a07a47244df3802212d20acc1dd02b137b66f68f1103b239d26f6c1dd03a639c26f5c86702b937963e1880694330ebc19990b29423092ca4b49918052006c38e84a2931b1f5ca564921836a091248fd1530989247623984c491a707bc84c47ed8f6a167229bc7d92979123e2f688008033006446c84b482b3027c908813882631c5c26840619d5a52dc75681310fda1fbc037806d00c20e341ea406181a205640618177048a3ab409887ef1c8a01c4037806d00d601844c394af13c63cc478e8de91dda3ce427583af01da056c79691c31e7a0cd4469413182b23ab42cf8e4501a2030c038806f00da123c0bb82450fa616cc40d89e3140a52bc4fe862d123e247447c8fd50a6e03b449087f31d5e185c500940302f604c477a8eef1dd61a4c9cb4921944252d482c453782ee52bc50289e901a2030c122807100de01b40358df31bea37946f68dbd0d260ebc29b8a1090370fa4a5847cd802e001c95a4537a97e37aa247d4b307f6123ca5945138f9e1fca247c15913220fcc4c6448b8e3a1a0a1c1c493118e20ea0acc159132616ec756428d8c9e19c210ac37108d50566756806f00da52943f78159085e0f3a0accead0b665294a618215140a3ab4014801b1c8a1ba425287ef00da01ac03086e3130e278c4fe8a0b14221bac147828d143214642898dc71c4e056c0ac848f0916428210ace4501da5294a6186e91d5a1fbc363859f00da00a400d84a5130e28144f189fd14161b8c3758a1114321f34147828d0c9e144c77f80610082122c03c8839124a206c10a83830a6e24843164eff9dfe4c840bf93f0a9873ab4a5287ef298605dc06880c300de01b477c817f047e3c72a62c839119e12b2a61c06f00d63812a60d2b9013d52ee3ea83e50fe552963e9944ca80304cc2ac4eada802529406880c300da01ac013801b13264cd41fb83f3048a52bc7788df102f61f4c75694bd02a1529e88e8839051e2492a52d4010fa652ea94fc46f253d3916a5283fb1c893d2e89183589c8b1f4c72287f1294e035406880c3048a1bac29794bb295e3d2aa5dc993297a52eaa5fd1c30d8552f6038806d0a721662a5dc9fd0b462812a53c3f7294937ce06880c300d605dc11082451be5529672293349e7f38bc0c08dc69c8b52dc79f8e44a76705e46e35139a27205fc0c28e9aa2733a9c0bd8eec9e8744e414c4f3f8b6615eca5d94a70fde3bcc1fb807100de00a400d84a1297a3d347a18f3f1e3e1a4c4fe8a11294a4ecaa5ec177295d529e06a80c30a52529aa5dc0d102ee52e6061823e9c8b16cc7224fab8ac62002722ce451f563bce06180d50a513916a5b806b01aa030ca5d8eaf0a523912757c3f702ee009c00d8ef329723aba779c06d295e3bca757c17b02fe3abaa5dc17701a2030c1fb8244a9730fcc0a854b78b76264a9a8d351123952d6510841f13d152ce3e987f2a9631f543f954af940a264c11089e8931b10444c654ad80e201bc3a786c2a9570e341ec53298e420a1c99483a2a95301bc036838507a924864a18920a94f01b40358f031c5a05fc79a54a580e201bca51c6590d815286037806d08760f3aa4fc83f11aa5276256800900ed526e384870b0d7510a60f58428a93342440b15497864e420240ec81d052552561c68408a927092ca48c3350525523e28d91e1a3c223baa46c023005200bc01a853d0ad9522e80b84bca913143425e54878192031c407876ca90b11e42675483821e07640e454818fb6204aa3fc32b01ca433aa3ec5c9039544c60fc8337226143f619290fca22707bc889547b80ca07dc42c54798a86121c3db54778bba166aa3ac32d053151ce02e84a2a8e307d40b251ed83de04440e9817923d9502ea05873ea8df50a43db546d8f8e496c2228c6aa8531424382848709a14fee308914524b616c4a0793fb2852190c84a83c70a721ef42c985691fde1ab43db546b87c2119aa34d46928d629140998b2aa8d704b409a8a8ea8d32994566812f1839519e4b389290ce151963a794638fae2042a30c7c50fc9517e29c945d8fc21edaa2dc7d507d21fd2a2cc79d0735515e3288670a8ab0f7c83154538fb610ec40a54518a82178499b859ca89f07fc9bb46758f861f922a7c79b0a9e19d2a26c3f70fe5512e474892ea8931a14341805f2655511e3f08592a65f194499786f2a88b0e2c0a083a8a88717d42e554418e4e195c379543f80b202aa917c097012a48baa1ec46528770d343bd54399ebe3dc43788f7a92a724ac4a95437812202543908287063d50d613c83aaa11f423c03c48b78fae22daa19c9df026a26daa18c7d320bd50be3e887f2a85b16dc99a542b847206f2a14c5390c221f642cb5427847211aaa12cfd51011492638b9248a84723f42a9542186ee1e52a0fc7130e2a1c5c3b5541d8e4a2022a0dc7470f1d3a867538ea103aa395aa02c5eb2809506638b8710a82f09f418c5415812202541b893fea8270fd41f6814aa8231ffc18e540f8bde16c4984540d89ea) (q (ReplayFast.packedGroup 6 0x5816567841517d5580e36695e92b6356c44bf56018b42334aaffc6cd28c157f63d887ab0b2557ee39786cd20e557e61e995f7840604740e8479f8f3e1552afac6cf0ef557ce56a841517e157c62179494abdf167c2c95569aad224f2986d30d288557b64b387ea97db51e426b46db8db61964af14afb95f62fb2af5c419168957a63e4872f100d579e20c8b14abcb10645ad55e38fa21aeaaf0c41908222c02aefcbdf083e2f6a672c7290e6e3392aeec1350266293aaedc48500661ee43e9859d28f20e340ba54438a6a510aaecc0372baf0e54aeac5450f6d574e3e79264a65b19449968670a5db4bb493255d18e6e3f6aae7c54502e24c52ae6c73720e5572e9908966ab93017c25255c785861e52ae2c0f322654c36328930d1219570e2848790ab8320cc2ac55bf8b421562adec5310fd54cb699686f6ab7725e43f455b98cae1cdc37c552f86d60c82675d52f19d556de36e8684ab6b1ca483955b3927e26044044bf395ae10545f955b192d243e2ad7c72f27a956b60fd80dcab5756ac20c841115e956ae565841517cd56a63738684ab4f4bb440a55a59626568e3678b10ab43168466f559f8822321aacec7c31fc5566e561841517bd56664b387e494e3086c538559797d2565620a8acc97c72f8c20c841115e12f8e563841517c52fb6568841517d9564e1a2878eab231f3c40a558f822e054aac6c1fb0485562e20e846895f7104420c8afaab130d143b45587883226825eec7c30f8e2f7287bd0f70ed956162d08c04a91f03b4a47519580be4652947c0e3251d4a0e1059282a20307b4880407d81da01f28e0c1152381225e0338896aa1b1424a8654678d96519aa6dc0ef29b5527e076949ea1fb039487e547f811251fa9afc0f326bd4f7e03393dea34703a48d153d989da4f629cbc0ed272d41be2da906ea55f07dc957526f83ea49ba881c333220546b619291acab07040488350fb89de43ea416c0ed105956063d98408a0230244808540983f65022a81c71b2a05467e081919ea993043ca6454b3808a52caa3ec1f328f9517e3de945ea7c713e49f153c98d964f22904c0e724114f4e19e93d2a557010c955525981ce496280ac0f120292ae60778ab892f713c44bd497580d225d2a88c4e92a2154261039508a997081ca784537a81e14da9fdc04329954fde3ec93fa9b3703ac6cd534d8d924d329c5c3492715470e10691c2a47b080491e526781f6499a4b0c06512c12536070894ca6031c6498043f987f24fda2edc2070bb5410e3839042aaff1c7cabf80c9015155fe38f871709a2008c055557d8dc212f2abdc4790add55e601080232aef0bbc06d84d0aaeb1a5c1ad55738bc655c63da840caadf143c1a280dcaadb1454315556b8f5e101aab4c9690fcd4b9621a92e4aacf1ebc81b5565871a0f42ab1c6e30a255586a239094aabf1f44a26555d8876520242ac855000600449d1555b8fb2204aaacc01f0066128aaabc9252aab00442565553a59e1fa23e6c7cd052955463d986c0aa9f196c38c8684aa9b05fc722554b8efa4eac3f5554981d60d6aaa3c7b507a955161c38408aa8711bc258554181f602a288dc2f32175207628483450e121d9a1adc7cd1039085e47787750656433c290821722360d6aa9fc50f041a203c30f5475849e51d2a9ec7d90a82185c2c9553b80b6054a9dcc48d277154e620c841b16e954de09a8a5aaa6b17bc2b55533820e040c3245531aa5e33a43938ceeaa5f1cbc3948ce2aa5b2a1c3668a80aa5710341839038aa532ff465e81351615549e3f0858d07a9549636486cf19cd4f1e66f93c719b125ce01d8972a02301ac07a9010aa4721b40b15521834641d2a8fc24b06660a42a8ec0f5252d546e0278115032a0532a8ccaad1566123455755178a76178aa8ac7b72306544e3328036aa2311c426c84c4aa1f1a94a44550d8e121342820c2592081491e0fe80f7248d542e025866f0925542628385dd0c3d541e08e90eaa81350240e85375807a4dd2945c11507724a2aa82c7dd0d751d9612882a28ec71d8c06d8764aa070ba418d4eb39d7636d415d8eb2a21f443c0e54ffb865203cc3bb8ffaaa03137c02380e709d611bc91588d12192231c47784910b46146aa7fc08b022207bc85054fd80a60212a33c7c50c9e519c3f354918d2e5242a6dc1dd29b553ee29a8552906f20dc40354f983be0892a7bc22b082a0892a79c10d29e553d62da84a0a9a30b1ca6854f3864e53a2a78c5dd03a153a60f494e8912721bc214c893085153be16d88a327dd53b619589248a6f01b4038859501aa034429b54eb924618ba29bd3250a6e187aa74c0ef212d539e2df823ca73b19049ce4eeb9dd614a2a72c1e929c704340af54e183ee057aa6fcfe729bb4c9425054db86020272a6cc41306b1535e0e88408a9ab0ff416083a8a73b18e49ce54d38c8214a2a68c2b90d09533e2a58138a99b08441ab51bba376220aa65c1dd01c6027aa64c04303b204e2a63c86110f1056602180e302b1530e349832701de4b0c25a8011002e525aa5fc7af081152f6038806f0fba1b02a5bc327065a384aa5ac3af12ad1bf637e84d0a9670c040504ef38c823bca9d3c45d274d52c64b687eaa95f216ca56c91b0bf952ae1258290a8071cbc20f93d4a7e31ed495ac7af0b394846075832721af249484b8839000a01da86ac24f2101) (ReplayFast.packedGroup 6 0x138625f8ad1158a2b34246865108262b0499686c706ee4c443ca87250a221bcc97f84e0a65b2b14566848d0ca24cb433882fd2895139601484e516e710645b952ed86ee30425b0c6e50f192b2e36c95c30d7e0a943c944e5883214cc01484e52c261344565850909fa1e3437295389597106cb0984d10a1213f45bb931d0bd6175c3c68b6d08161b1c36c85a1083a57345b8492b89fa1424473c6e70f19238e32b87370de51396299962f005212fc27288e30bae102c206841d0f660e349768651083654e45bb8b610f9624ac39287372c6e2dc2471c4e5005247dca9c44e58a6600a425f84e50bd6175c205841d11d24bb43288acb091a106c5bb8b6d0f86238c2d084e12c66593c288897d0d8e50743c644e58a6600a425f88e910021ea420392ed0ca21074565848d08362ddc3e188e309ca13840f0851111ce24ae40490830de5239e392879108be127c6a748e38f86239c471892b1faa19c440495738d8e1c9498852ed88362dba565c41b16cd23a620a8aca8a6700a429988e916c72fdc4a0c417155d23a620c80290a66177e20d8b688a6700a42ef853305b212fc5b195732b5657bcabc92c7127a250420b892b11d22ab4a8c92ecabdf2b145528acd091a4b1c182c93d128224ac47493b9060a1392ad5cad1156f105c55b5579882e2acaab9cb630052177c29982d9097e1064ab955778fbe5592ab9d57316e7106c5b9557388362dbc5b3848d258e24f44a0892b11d24bb6a2b84e10d8e1444a104b6396c600a49768ac128c3105c55452ed96c600a42088413154943de32687b696c700a457dc41508322b2e20d8b628bbf00c401995768a6755e4b0984d1202e098412984a10d110d8e02b80a68053025c29983630bbe47dc2eb840b081a0e345658afb2ba61344014837301ba0c7407d86eb0f292bee1b190f7089d2b2e06280d909a2008c05396268bbf177c5658c4917c52b2e2ef853321ee2f8a2efc5df18922b2c57d52e7869a0c6a565c53306c6177cab5844925ce3124a3284bf15964bb457f8af515f2168432b87c50fd2259c49d86f30e4a4752976c53306c6177cab5844925ce2b2ca3296570822591456a52e7812e17ac97684d1005203741b9852525ce0c72565c5df0a663124a3284152cae10645f88be717d22f845f585a1091a1b2cae594608bbf177c29990f715f5177ead5853321ee0d8c2ef962f2ca62b2c5808aff15de2bd42f5955f2ae61ea43d187a50f7607342038af7089e194424696592bde593ab2cc6c70d962be415086c095972b2caaf87a30f76104456a95ef2cb1594e29990f72ca556ae29990f70c42595cad54363818e036c1b184d1063a008c05350f786e2304418d831d00ae029c06380fb21ed177e3da85df0819595e1b7962cab57595cad54acb95ea1044565565795f657cc29985a12ca659642088af71602595c5775659959a2b5c56296578ca21234b2786c706de0c6c18e879504f6595607d80a6aca71054b28c41917bd593e3388fe10ce9593647e8558ac8f4ee4a25d44b09c959165668ac52c762b3ab21c4870cd514ce299836f1822134424386e7289158fe6128419166558f616b951d0641584e24384792c1b1b9c34155c38cb21b6434255a7958a10545f0555f8bd62002608c4fd2b8514ce29996131892304497ac419160914ceb098c4906e214ccaaf86eb2c7914ce97a9613189230441b882d92c5e12fc29995a7091a58345ac8b5b0f86519c5a796490fd2259c47c85590732153e3f48967125223e42a78552ac1b584c62484191821569e20c8b1e8a674b1c20c893d128224ac474964512d219445918b250f86590c58e95a715ba0e044a187e90a66167cb0655a7885e11941f187e90b4a28f297ad61318923044627c4191615312621a95a7102a175cab34c11ac262ff45fb962f2c8e2b446288c11091a4bd462791f70baa175caf8964d2c7e557c624564d8fa657bab1fcc1115a20dc4b1784bf2c6625f4b2684692c7e1192b26cc512c5e107421993d50e4a0fe496c95db2c9713f426852f5891a1f0ca338c4925ea59262cf85412c194bd625f92f52c67239447c9632ac8f0dc416c84bf258e24f44a0892b11d22fd4b22c48d2772139413180990641590e3e196418d961f9aaafc6df2abd58fe20487af072a44242ce563d8f2a1e3c27e9176ac771234a335639888a1f6c40a561397c6566c16c84bf15f6104420c8af715de4b1c246893d128224ac47493b909ca098c04c9612ac6f1b7caf1563586de1e52996cac5159a123499656338ab2078c2725631871a4d9ab17c47f0a0a1342b16c27d063548ee0e8923aac571ebc206556baad6205295ad2b5081941368269442ac53101c10281d0ac4f0dbc18e50f7a1ee4b62b12c4fd0c855586ab08594ac471f643db5621843a086454c561f8d9e300aaf9d59f2be555ee04b8037029655ea538ca7115ed587666785a714fd413e06c844e8a6318b429887e48b9b413c2e6517f812e15a42b5847922fd586e1f083cea5fb242497e56198066008c0a8561787020e6a06ac02901a958562a18036a0d704cc8354ca78822329a649c4111925584e1b78320ac231f2c20f8808ac1f1b1ca2b530d988a314c9868c3c81ab035426b560d8fba164ab05c7d30b2558262ab88fd125d581e3eb86c4aaa709841298684a8831f14aa99440a5971f0c2d092cb2885)))) (q (q (ReplayFast.packedGroup 6 0x191ca73864292571f7ca8a490f8f7a1c7c24749098bda14ec02f88e980b615ba182c71d2c2500a6182802912562aca014c909005223a4269850909fa1bacb2048e38e6e238c84193d491d300a426980db1212574c06c84d5090a121c487844f206600d42a682ef080e1ebc474490f8f720e343ea87b6921300a44848939121e0c14014903309a6135427e8509090e2b1c5be8b6d082e2ed25bec4fd0a122b1c27e8509097e24f45b68417175e2edc4ae8bb0958f2b1c5b6c71f25b12dae2fa890c927300a4182893916d6134c20b854d17112dae208893895a3113c203495d8f861b2cab488e292874eeca2b493d8fba2e0a49cc30517ed243647190831219243e0148435121e205a497d423125d24ae014854d09a5243e28484d292131c7449546f990561be2474c485178120ae208841928c11e8620c95788df323a45684305860a00a426985538fb249922a6c71f121d0c16014895d0ffe1c7c18284d309fa191c06d84d5006a0bbc242803301b240cc4a09355047207440ba92b4860b257438f830518020f9620b8ba086ff246446b43058052257426a848709a6142481983052c6e1c7c06d803505de1c7427e84bf06fe15342a986510df20f9420b8b990a6a24245c08bc507021f2c82646f9acb6242420b84111719154e6648909082e2f2a2a6c54d16da24e22a6cbe512122fac2098b7086ff1c7c6038417174d0c16014895d0e3e12fc1828943171624f46004305897e00a44ae871f2afe1c7426984fd0a12135423c8023006a0a2406d82ef0aa60c1406c87fb16d61be49aa87a10f862df429a837f082e19445d58b7f091a0e04415854d11ee155a5becbb9082e16843e18ba916fa12341c087e90a9a259c47c95be8df300d41778487090a40cc37c9631089e101c5ddc7af17071b8435d4b6b977630a2182d65917060c1461e8c1516ea30cc98685f5091a0be47ae43058ca22dac5e3837f1816123418292c705f20bf473c4bc798122db6363964096d72db41bf8b6a970730ac6224553897e154c5e38b828aa7314c60b8c47187e2ddc61a848d0b4214d42a9830511f64b1c49682f927712f1e20c841b16ed2f06aed85bb0b252efe2468cb2927b24f420b8bc697172efc20b8c2e9287314420b8bd4927b4b2c20b8bd2921314d432b87370f92238c484893d12fa250cb24880896e7104463b4939980e2ff449c892728ae12345fa4939920e24e45b9495d805225745c54bbd89fa134a5c5c4d309aa036c06c8c11006a00cc1778b8a972310445c84b8b86ee25025c1c4171579257601484d3121f0dbc60846f9897e243c37c8c931706591a37cc4bf121e1be420b8b9a9213195c29a890912762574962923b2b71260e16c840c8df34b2c2d084170f862e2c5de86570e6e1fa44b3896512763f5437c961110120b645be841d26a5243e5f28bc1288617d4965890f1896260c4864bc1aca62f9a5c1d4430bea243c4c1890d0822327a486c7370f92201a3d0cbc10a6a1e8420b95ee8f431944486890f127e4b1c20b82d926aa2e0c1c087cb0f412f0620b8bc09853105c5e74bb9882e2ee25e1c48d26412eee5dd92cb082e2f0a5ddc4171775242e150957686ff14d432887c3288617d4485890d121e250c49f898306fe4b1c9ad9064981330a460485a1091a593a615cc2b259630da5c8c4171721596e2088417171559665f28bdf2ca64b2cb2bc41316e9594e2098b6c97cb2f942098b6aac9b30442695649883a0dfc20356478822326291dc2d9247524aeb09892b09ad57be5e09443179156ae0978a6ca47707141bf840c928307444a04b7391c630b4a218c38928348ec2054029ab5600a45b995ef0e3e2502af7c4192b5700a438f8b73158f2da420d8ac6a11310d4ab54b7380521c7c84495ab0e3e2dca844d5ef082e4222b22c93511ad4226af796450051153eb26892e8a9b123432883990a9e4ee42a69088ac8b1c7c20c8aaaac830ddc3c943e5871a4d5421787d507ca41041e855ef80521c7425f95ef2c4e59042468305258e0bf417c9646860b1234182564188362b125f0c41317c157beaf78028ac67106c567562788362b32af7c71f16c943c632787c521e157461bb8464926724cc867510ba2161e52ae6c6e70f2955ce2d08b08a8971ecc81c532d8fbe0f524b5c5bb12d54bfe2a09446a2cf04cc51d4c4988262d92610d0412ac92ece3f0816f0b2d2d8e1bb87908dbf1b7c3f94b61868a101a55bc37922cd2aa63ea86eb07d21fca270c7cf102100a601484e1156e2d846248aa896c33124568caa508262b0255bc02909c2106462488e889cb1f14b2044e1805213842728b6295672ecc20b8c2089cb138401484e48bbf144439287908a67015c05544e58832177a270c02909ca138455b80290a661394270962f1566584c26884fd0a122b2c5b08ad11577105c55d4ad18a1213f43dd88010f1a175c363840b083a105c55e95d115692aa620b841115512ace014853309ca1384b1784bf25fe1384b178417097e2acc55d8abd2a3210448fb8aa90bae4d54568840d08162a9c4be87b3083a1f2c40487250e6e58dc55a52ff882e2acc55e95190f8610445549467156a2b444b396490fd12b4632889291276515cab986f289c358bc04b84bf15ae2a9456884e10f76584c26880db09fa14245658acf0e6e238c49f898127aa107482585d71001) (q (ReplayFast.packedGroup 6 0x5752b61c6850f660e8a5cdcb9b0b422e5ab60c389071600dab5bc38f2d6d46d602c91b4ad7f0ee43db56bd81b212f2b5dc0c701921db2b5cc5030a515ade1c88036ad6b140429456b38eda1e4ab58d6b114f2169c65d56b18b4a168453e4fd98f863f6241bc7c3106d484603392109ebb3d7466256afa88a0ea41c48036ad5b1f842a283910f6d5aae67a969fad3e331ab54c16f176616542a184bcad4f1f8483356a582de0f3ab51d4470fc21ed41e85317a62e1712b50cc8718f2168463e569f8b42335a638c7c918e121560348854ad3b05cc98a48b5916a25fab4dc11902361edab4cc0c901b20912626c7e721f23132b4bc27d063d56c6ad88de4a47310c491c569587ee50b2229c4531fb55a4e20b8c0294a72e5c2d28a52ad2333042d28a82ad1f1f7435e56138f9e584ab46c59924a2164a63ac7c30f8e31d2b45c30112e55a2606380c5089d5a1e26c948ead0b148c29293b4ad071944379568185aa4764167546b885e51aab3fc3ed25ed59f6b2f83a2acf71ca49d68674acf3111492d5677891a32dab3ac61128c959ce21a925a982b105c60a567185560f52b37c8dd11d959b62238757102559ae20b8a52acd3412423556678fba1edca89c6632a25599636795b1177556ee3e195baa96352c43395663865203cc83e493d87c224f2b30c3e12ba1597e138827f006d59761319030acb7113c1a583470d7d59661fa92f6a6b71f849ad56578a864d9ab29c3dd2035593e87f851aac9303cc44e56478e9e51943c792370f1959064618844a96324b4a5854ef864a53bab1bc0f30eea0cac83d5633882e306ab18c7250de93f863f28fe1280d1b7e3e886dea84b123465651bfa37e249a4a7d425129d584e1f987f4ac1b1baca2646e387ee1b8ab05d0db280d4d469a8862cab6756ccb02c6510de94fce9f98938abdf414c2879590abb71b1cabf51c980e24722841d08317ed574e20b8b94ab732ff42088c7eab2f0fec2894c4988223122ac2d183094555fe1f98512aaf7165c2cc850b0c3d3f667ec87e8aaf3036429455778e4a17cc2705569868a556aab3c5432c45554e1c39070a5fb4bf42e552e3870e0fcc97155158a861edaa73c72916d552fe84588d0a8c3104c5cb544387ee4bda4acc92312b150be1f487f6a8471ebc3f9533d881a4cf420453bb86a61dea9dcc6e928992f9e21a8be6a75f141c268535d92da24c434d535b87ce419a9a9c25317e14c3632c8686a5db0f8c98352d98e3a570a965c71d0d1540f681e87e8a25705bc89552c5a6aa410495ac42f0fc25592934c5150e521de291dc021006a1282846d55305dd420e20b8b96a09b014c168504b8dce0a0c3454f5d9eba2a1a5c8d3af0fcd238e5c888e29ebb168c66a4ca79a0e169c54b4ca3a12a3fc2626c7c51899324e5fd958517ed31ce605840698a71f0c3e387c518e531462838bc09897169c52d4c3d8a2a2fd25f0c4c117c22d9a61ac6570e4e1bd2619c6cd17fd30be36086bb053e1da2615c409081602546054c29812602542054c218a72588a605c393072a00da5f3c40b081202543d78be69813559c5e34bf3886a119a5f8c33905dd2f9e21a904b08160d144094bd5880e410c3db4bd3827242341124bc7886a20525e2c71d2c192f0623c84d097771ca46f24bb98f760e4c32f87b697430a9c3f94b838cae1cdc9ae93d496ef1f7c15086590dba1af25b8c65f0cb2522a5b5d3ad21f12d6638e931c8dc71b8ca174af3871a11142044acb871a1114203495d806e0e4ca8a493da6aa10bc610454d865641f2014c02918022e84269854d00520f92486cb59082a328a0d7c7250f1d035621784648053243401480d509aa121481981ae921b00a429d80d52c5e06be2d9960a81ab00a45d080d5035e17bc5de86430b7e135401a803300461214abd41af835e30145d084d3121a142440b8435035e567a486cba109aa121c2698509035e40cc25f895d186630f462985f5121a24f4625495d974206bc26a848709a6142427e9033097e25745b68af3194e24f42088aca95e72db46494acb99322dac64f495d835e2eaa471d65717e1154e3ef86650f6d06be5d084d30aa62e840d7895d09a6036c26a80350a1213f45b68487006603648198097097e07448258acb083a2bcc4718af5ac662dc2579cb7708362b5a4aec1af174200a43de8af509aa121c242803309a6142406c80db206612fc0e88bf312ba2bccb024af5974206bc26984d500662bd406c80db1282135423c848709a6142427e95970e3e1a24183879095eb2e8426a8033006a134c06d82ef01b2036c4a04acb977624e6206840906860bba0d7cba1005224e426984d5006a11e42428023006603540d787ff25d906beabd856f0ad206bc0d592f692732e8426985531742134c014893917421354243848509a6142406c80db083240cc01484bf159600cc3de81d108222c044ae8af915e758c422794bf17052b2e5d0841909a6142427e9033097e104457a8af716022bcc38e8acb0bea243457c4bb7871a517a49cc0d90bde24e25d8c59f24d12ebea9c8ad49757106455d4ba197422b0c5d080290bda1ef4400871f1753106c5b24ba180521ef42f688010e3e10645ccc41715552e2e7f087e4970317b429d8569264a11e4a394b7f882e2ab25bec65f04e61a12563c71d0cb21b643414ab38fba1eda49cc0c909fa) (ReplayFast.packedGroup 6 0x1ef4922846aafb7141c2ee9484afb3141ca42407583d205fc03a57cf85ee0c941ab512388fa128a774d12306ad378ebe78de302fe3ba2bebc32921353c4625180331e215f56442822aa48b4914083852aafa7026c4e657d188e613c425a57cf831606046dd57cd818a03642954e9989fa2f026d8ce9902fe36c2bdec20f0bde5ef408085b10c955f2e43b8880af9319ecbd457c7849a0bcc44e48239cb239247258e511046394a8acc1e922b20572be2c1791cad5f0e046832505e641f2be0c32506b95efe1258292af7b083c2f794fd0b7e192c1fa864508d61404bddc3770a555ee6466884ea40f03c4903502d809e40b2bdbc01f01095ed63489493113224dc3694c9ba58612d40088b45802e420253acb45193629d410d8b00968b5ed45a2821915415ed6110821d149d0dfe1bf873e8c5713ec277862aaf2b1c74bca57558e325d52adbc6592b6d0ed6032806707695ece83a82ccaf631c7c18d480787ea57422fbc7330bee201ab12c6092c4a1782bd7c16f038147363e291cc96cf10645b34f4b81d63d2c03c517980be45e414457ada68a5adcb5357ab89d21472bd4c05f05115e9e1b38379055a03743a886bcaf4b0a7c06e57a3ad8200dc09e83a4a68b198c25c86c0a00b0f7c3ed83852f0a5e1c21d934500b60f4c8028466af431f6440886171793141c2674bb58f6a1ebc2cb4a57af42295c2d08a5494b32ed45e485a314b15e862d385a51759244e2fe81c910ee244aa1ec72f28795e7e3bc89530ce15cce7ed973316d55e761a682d4af37198435e52a183f213b49504c1198221d2c386566389da07e4b314439845e10e4231579987ee50c2bcbc36b2a055e561bb86e70f1d5cce20e9732af2707e42129782af230fb4b8d543da69a436c494841d12a250f2bc7c6cd21f15e362a28598af17102c23481fb2e39436ead790db26995e2637183f70dd252ec7e882ceaf0f0f6c831578587b64982bc1c0f309da41f2b9cc651125a24fcb9c8672af030dc4234577f80be3d5abbec41119255dee34b86911f41552619395488aaf24a447c86770732155a417c7cb105e4162bbcd2b12eef13fc2c950b783f6024c08290b6aeeb11c40258824803302f405b80b3003144be031912eaee723d44575771807a043c0e980e903925bd403b576f89b2542abb6c1f729c55dae27b922aaed313ac915516b820201ac106916aaecf02541a080dcaecb13c423984acaec7043c0f381c8a4af137492b57618c4a07b48d1575f823a532abaec4fd2a82029c01180572a06134242fc03d10bd5d6e0fb8164aeb3040431a96b4aeaf03ec27e80a70046133abaac65b0e1d5d4e3a4878eaea309f4166574f8e921c3aa8bc5ed2a2d3bde0bf8ef6ae9b248c2f9862cae97198496f5745ae8a0f62ba4c28f0d355d1e27c824b2e615d1620e95ba85ff0bfc83e5743804e006c0a9574187ea0702ac3d58713a152a63f094a8ae7f17cc4bc573da7561f9aa54c3dd29515cee0bd81791be94ea69d487e4ae73581413182d906355cde38f83710f1d5cd60538320ae670d3423252df8e364b7aa6dc04329b5527e275949ea6bf0cac9af54e582f25392b92c7d32e493ef62f98fbc9eff1c5c7bf57038dc25c0a825c71d209540461069010a9670394a5952ab81c64aaa9d9c5eb276509de3908276a67717b499d43eb8faa0fac2e142179152085aa53c067294d28660338a18a81b023ca0650af80ca42ba951c1eb2545479e19691e6aa6f04bca9b4eaf80ca3abab98c697218e5242b97c895107e01dc0038292a74705fca4f901f12b6005400293a291a7022c469572d8e8e1342b95c05120b55ca602e926cae4f017481d814cae4b16dc3f857238fae1d844095721a8ca1d3c45b86d9246e1e3a2e1c5c30fe95c7e02e84a0ae3b0414877571b84f2406aad4c41515cd54d638e95a8a5d716fca9a47558eaa4baab8cc4652e2f0cfc9e75715887e10f406e53f78bde4fdab00d60119815c4e7638e2f02f63c124bcc9790ce95c4606380c90ed15c3e06b80d90ed15c3604980970bcd5c2e0b885992da2165ab84c17107a95c1e1e982a707b15c16b5b96c482cf059c1ea570386ce1d4c3c957018f5a1ebc09356ff8cba126c34156fd8d161a1432e84a0adf7320439b8c82adf3277c20889f4adef1ecc3d583d2adeb21dc41d56f38d6a1edab78c5350aad570e373871d2b86196415096ed050647f2b77c4fd0a515bb63ef86c0add7040416a56e999265b9e20896a084ef197c13b8684adb301740a855d5871a5a9aa8ac7e12a294ece30381549f8b44e46f493b31b693dfe3a3870e9eb31f74aea4f57812e5b62743c61f2a123a0e10684089cf739ec7bf8e8705f63d6273dce7b05e60c047414e7b9cf60bdc7ab4fb79f6e3f127e3d6b728b93ede7e388051f6d51762a0945ca88f461c2f25317a62e511ab72c339067e1c3ab71d449260155e60629578adc35aecb5c56df80be1a0aa0dc71d0db2506a904c04724115b761c383a4adb7080c08e8174adb311e401b56d782be00344924305860a133a778c37106413746b6b8dd1030a3bc2b6bc17902f637c27dec4f31f795b5637882dc98e31214267480b9016416463856d386961db2b68c50b09795b3e2cf8594ad9b0e14a2e56cba4d652243c94c6198c2318c2d08c6cad731e54b5c878ead931f7cb5b87b6ad8f11dcb6056c58fc2))) (q (ReplayFast.packedGroup 6 0x55c0b78d4f105e164c27f850d0f220ddcb74482f8f46358c3fd85f30a1e14045b1882e9ac7186c9324d4f8f7a1ee43df96e91a22167cc10816d303e352406e482f8f7a1ee44178c609a930fd421895d0905f1ee43de96a10f7e324c1c0882f2d5534e63de87b91a22167c0948d632cb23544b508d491afa34e26a4d26f303e1e8c3fd87a71a9e35240b68d6b0f1e165c22a92351afd353ec0f8d4f28660372937c7fb06ce35ac3c784552a51358e0bb87fb304e50846a796e706ce56843c7819b068a0d241a58d4b1ac635749378d7eadcf609cc0f87a30f4e5de406e54218ff635f4a108242ab4305dc3fd83670f1e0d141a4834b1ac6357416a8d7f24de06746a55529869635fa688c59f2a521ff429298149a131efc3dc87bd19261eec5d282671a12568468855298f7e1ee43de8c932dce08d4b2c5013999e568465e4b618b3e1b1ca9497a716c234e480981052cb25dde3dc87bd0f7e5ba2809c6c72a52167c69c8d7d28661e8c3d487a7202605b47418596a867607c3d187a730565dda809c59f303e1ea43fd98289afb030406785289a7304a43fd879506f20ddc6a48d4f012602444d282431a71353e3fd878d2216607c3d187a72026037428685929a9305b4a199827058a06f25b0d7a7305a54a42cf981f0d8e1ff43dd87bd0ff62d842a88cbd13fe1b2cc198cbf1a92191430998312591352629285230ff608c4c174b618d8e1ea45b08d4912c660ca6a4c7bb0f461ef43d3849f1b0235bc6a48639033a165a6a4c3e707ea1dbc09487fd0ff619146a7858d0376352416294e50f1e359c43791c3115a2ae46be4b61b03e1b1c3d187a90ff61e9c25585990b2605b4c1098330a4a2d82bd3d82d0f7a5e9cb584b61a5920d9c3c791a516c15e9ec1195290d8e167c3de87bf30665e9c2a8983594f22fdc0968b04b067607c3fe87fb0c86442c32587950c1e4f3abd3d82d304654a4363859f0f761ef424f8d6f306616940c38cbd1a9e1b2cbd38cbeb0671ef43df8a5b14f2606609a8a3aaf4f607c3d287a30ff6609cc0c97a70f1d60bec0c982f01b946c63dd87bd236160c63a9982f86ce1e3ac16c7b90f7a1efcc168cc4b05703643fd8501202560a606e836730561e3aa94c7b90f7e54a4c14982d980a04d4589582b868a0d2c20358298f721ef46625529b0521eec3de87bf2a521efcb0f86cf026a2c42c14c7bb0f7a32f43678cc2b04f1e8c3d3820103fa165ac12ccff0b4e2a4254dc5a10b4a2a6a599cb3302662b52c11c7bd0f7e265a54ec5a10b4a2a72a19c7a30f4e05b42cb8201037520be20f882e94531ee43de87bf286628a2c10c7a912c5607e3d187a700da01c42cc581d86ce0a7416a581bae2e1e32c0cc7532e39605e24f8d2cb02b08dc32558138fbe0f62b05d60b267d3e5638d86610e1d3c267bc8f09075e3e525c8c6570e4e1b345c8571983f6453aaf7c3ed2ba1564610081fb1811414e21a95ef2b225c648294bd5880a176c5ea581187ee4b32b8cd71917e5603e08b94caa5cf0b6497356318c9a58c2242c4850bb2135ac06c43b2599602e21a8464b013097c1775321a6425662c03c7590d7547ee01091fab00b03ac88e58038e420c82c00c27d0e421a12bffc0fd047d5c16b828036ae431d3c36c871d2e421e32b8bc50f2e2d5ff63ec861d1029239e38e88e69d07081c74157fb8fae1d6435e57f98a8231c2bfbc0632fed3da6198832d064a3da2bfbc06500d23732be0c0eb0eee5f02bfac62704515fce03180eb064a02fa85fc455065242fabf8cee922392d1e3678b46afdf14e4bf6c7e102de1662247c7bd091d37962fa8de497a704340f48bd2afd717ac0e852fb8a724bea8dfc5350ca2123433884c1237d5fa6a0785ef0b625f7602e8568ae631ca437a4f7f8a1e372277ec6611efd39beb988efd1cdd5ef63c1881caf77045c08d85e2ae831b2439787c9207d4a963a392a4ae7b02541a2971cae6307747374e6d83ba074c736557586660a5a9a4c6931935445634983332229491638482eea44313e4aba4383808211c426e8383241f038403c51ff83d603c442d4f3f8ec61d9c28788149e231b9caa74d4d8dd64d2269dc643020a191269ccd3b1a9a077469c4d3b83b2074c69d4ea39d463972754c769241e1daa751cea903aa3a8a737ce7303a639ba787c60709a53c361278f0589f25cc277ec1d91e1d3beeb9e877c9c4b192c08086450a025eec0d0846a9bfb038c0ee93fb244208b26f1c3a108d537261a587689b7f5ef4a0785652fba5d0471285ef03c2114431087bd1bfa0bc44008dc91e2236fa455c229110a22aa6e4c0e3008a0274422884b1136221411480b903d6079c0f48de326d237240c58efb08063c326e4cdc90806370a712cf3f031605fc7824dfd9bfa17bc107940f0aca191432587bd1ded37f6ba097dd281e15940f097bd08a218846fe8e25041e11aca07974102ee01742f787bd0742052c01891ff2f5137f66fe818b02fe3bf26fecdfd1b893bde28092449c4b38946dfcdbf03163bda712c0e3230a42fc42580b9110a08a26fec1811c4936fe6fe81811b7d5f9e018814aafcb17bc93a4f1180ba0e843408f10afc700bc25157e180760272ba0d7dd041e503c2b297bd2e82078451d57df82220722beec5ef041e503c2b286452fba045402e819724a20f6c0a557dd8bde159432586450a02) (q (ReplayFast.packedGroup 6 0x10340ba87b50f66164ca8281a5033e4bdc3b44d8f88e613c43dc4d8b875a0f2ca3a8dd90b92383a6c3c68d1ae6025c0498dbb1ba6373c2e484f708e61b0c04b8dcf0122365c017801d09ba128c6e54d8391b247fa6bfc0cf01965c9430f4d798822277a00cc0950126006420547b9a19212d200cc0190d8e144c50f4213812a024c99140199ae6287c21a8d830f721b1c6bf87d70d1a024404a80931af2006410982a7055a0c646c3880f2bc61ec43d993f29b0f004c0498d8b049a375c6c38dfe9b1702540498ddb1c36361e4ba8d85a2b651f26bcc6c71e5a084c15683fb137f032c04889bf1b46366c07990df1b5526fe07280e701c6388c86f8de684271f5c6bc40198d8e02546c182130126376c4df80911b4211cc27887d70d1a01a4065802b1af20a9c6fb83fb008a05d400c8dc29af31b1c6bc49bf8d1a0eb41dd83bd0d7e370c4078111255e386a109cd8308e613c436387d70d1a084c6bc498b8f66258a109c06901960244015809501260eec15383fb055a05d418c82131bba368c6fc8dc5008a0066088801929fd084e048821305ee0bcc6ce4213819600ac0ba80c1131627044df94ef0426056c11e8dbc9b071b1c79680cb0182025c04880951b5238646c18d85054e37ec37183fb055a011412682fb063238844c589c121fa086411e8dee9b0b025404b8e190126378434680870d8e382c35f832d049e203c9138e409b07025c0488da90196039c73b8e3d08ba06d486f4d819b4237dc1808e129aff1f5c33098069afb203c6144d79812602543608d758f6610326b9c02f003a128c0488da7012e38dc71a84dd13f535c62a085e89adf38ec3488e089adb1c7c8fb4b8b9716515a639cd6d05ce31ca6b6c037039e30aa6b5c7212639359604a80972425358617495031abb0c7c07c80a69ab309e418d4d558c2e47526a9c6430ffe1e326a8c48d28ad352e18490ac9a6b03f48ec4d338ffa461c04980dc9a6311748e14d2f925219da696c8cf11fd34ae39292de9a530dfc2594d27a2ba5d92692c0fb1a1313f42954b618b4a296a117c22f16c23424c0c8d090f7e54dc51c4d098f721efc2d28133025e2b525b0c7bd0f7e2d845f1c41917ed2d863de8b0486cf105c529422f97c60fd41b38b610b3e04a43dd87a50f721fec69280711a4e020c6948d2b0dda1a9416182c9097611ac232822f26ee0c6c387962f1a1134ae1fa8d789a531ff411c8e250379349e1fa859f025206fc0e181fd046a60846bc87b900e21eec37684bb01ba0d9491c84649a4b2f8c1fa836716c2167c09487bb0f461ee43d38d791ae21bb43468d251afa070c69593971aea40042c94d2587ea3494164846a9a4b167c3d187a7033616625f1cb6117c6020469291b10f7a1eec25284791a4e11b41b387b91a521bb416182b705921a346a98d571aca35c46b9824b064e13c486382929a532d845f180811a4a46c43de87bb094a11e46bc8d2782ee0b2c16281b1056606846c58d8f1ad635446ae8d4b011e13c4a794d2597c62d846938d85059635ba5f1cb610f7a1efc6b08d2d02ee34941b38d7d1a52358403d8839214a233c3dd87b90f7a1efc37682b505820b1c3468d2f17c61a346c08d591aaa1a94bdf8335064e35b2697d543096612c46ac80bd002e0a4a696cbe31b0934a669387bb0f7a127c6b74d278f7a1efc5f1c55117c534966bf8d611a5634b42a88d2506ce1eec3dc8b611a661bb43468177056a0b1c6938d29064e092c14988951132240c46c8d2f0f761ee469986ed0d4a34d469487bd198616a43ba86210a4e34c2697cd2d2a8634ba6bfcb611a660b046954d7d8f761ef401e8049302d14b6310852c9af7233c4624d6789d6357e7ff97649a9f039cbb284db298135260fa94e29a2303b488b4bbd84a65dfa417c4db291d0d9e4178367047259621b3c59f303e0d9c4178b611a2204a43d487b90ff61efc4b18409080e35242f986130c1e181c06e9151068a0bac171878f0f222ef437086391a9e357c47187bf2b623124b7d4d498f52258c3fe87a30f7e1e9c2cb86450c8605b40b496e703a20bac514c0290bc10d9e4178d110b3e0d9c1f38a290f461ea43d3981f1766419c307834727690d9e2cf882f14526084c0f836694531ff4118820d0c890d9e4178d110b3e04a43fd8367145248d46a4878d0f220b1c16481be9a931fec31c92371a9e1e3a514c3670b3e1e8c3d3859686cf28a44178d110b3e1ff41b38d490c890d9e20e882f16c234443fd85f3246a3cf46b38d5f0f1e1e341b3916c9abf16346af4d67a46a1e943fd850726ee1c3c7874d5f905e34440bb87bd1ac2357c2a88d831b0235bcbb282cb058e23646968d6710864dd26b0c7bb0f7a127a6afcd39198d28a64178d110b3e04a43fe87bb0f4a1ee43de87fb0f7e28a450e8d5f0c8a192c91a820d246e148c964878f26ee127c1a386e11a9e1c3c2c68f0f1ac2154461287b92b3d35863fd87a50e1e1ee46b08d591b0636046c386f10d2e345a6afca29046235263d287a30f521fec3df87a71a72113c99e840306ce0d2c38787910c72165c01492852bed34e63aa9144905f2d84688859f02521e8c3d3981f1a72608441785970b32142c6a798271a920372684c7a50ff61c343de8d531abe35cc6bd8d090de258026a4cd492eed353e0dd82cb037920be3de87b90b3e1e8c3fd87bf0f4e) (ReplayFast.packedGroup 6 0x84c4ea80190d8e1b3c3668a0f142a1964c0086db882e271a368c01d005a0fa2360c0f32f8d0fee9d9823e87d30dbc144435381821c74901878c8033006450f4087812e025404980870bd21ffc3d88712810f033c06580970126511a00cc019003a00bc016802b29161b8c4f68415134900661098018804b0dbc048809527fd006600c8a1f0d8e021c012874506a60fec065802b02ea030400e8093029608f44ca807307d205ec0c28ee487d336c474f43538d8e021c2898352804b1b1c4b5802486a70334065809501261b0c227840a804b1b1c04380cb018208f40124087812a024cb15944c804b00ac06586c7004a265c1a981750b66021a1a9c5b300e626540c48dd0810f1f54a174025803a00ac0a580970122024c04383531d56009420c898e804b1b1c01289ed019a024401682191c9a3a9c070803b07d24adc346869305463a92043c01d0056052c3638989133a0094208899e804b032c01594bb07ee05d489c40198d8600643638087004a1964c0086c1019a03041be92d9054a2772360c6591aca033c04a8093185210d420687af06ee30ba012cc2900321b1c06080cd0db6021c012837d0e3a032c22786c105721b42360c019010e1b04066802d05461b1c2898a311c0a1a4c71440258d8e006404386c1012a024c614843500491b6e00c872101220254b4b46c18122025436087212d2d1b0616282130d8e1b02368c98b0d091b0604a8093081a508c4ef40878032025404986c71852084c3dc80870d8210343d7944d13bd1b063638213019a032c060801d089e1fb4b7c43539bda3a8a043c7d1042635e400c87b918521b0436d84350fa2033401682a31aca032c04b80870056025404986c71e5a565c0ba89bf11c627244e083531c3e38847098ddd1c063714278832d049e07bc8404353afee00646b2866d012e021c04a8093069e0bdc1a988a11bb638646e186d103de13c449949c1812e02440438095012636846d48da71b32368c6cf8d97049e13c40f7949691c702444e088e31b4e1a4c6cf49c19c3e1a4c70148e3afee033c0668097010e025404988a10d1e1a4c7008e0b1bb2370470882f7064a13c40f787670ede41ea450d7f7012e02540498e371c2e377c7048dcd065a093c17b81ef0222272c16d94ef1142130c43d81ca8fa330a400c82130db610d44e787b9082e270236dc6c118520334065809501261b1c2278025881a00943d7944d14611b0661480190d8e1b044ee87b904261f4447186db13bf277c20b89cc91c710d44fa89c10a260a9c47149dd812a024c4ee840c8fa319646b280cf012a024c15482b325b210343d79423185e10d44fa46c18032196461480cd01961b1c228844f0fae1b043dc87d10566144c4f947d1803230a406680cb08a2113c36386590fae1b043dc82130fa2144c153938311c7024404a8d8111c636741798da291c70bdc17d8df88fa311444714025819a00646b280cf0eda00b415180251add1b6e6b280cf019a1b6c3e8871d0ed1009634980248fa319643e886c117423ab24f9c41313991ee60488095282d006600c87b9143d27763d79550928b030400e80848fdb3cb43f6851290370bcc72a47f79c9e19bc72d47b98fa61ee23f9c1ad02991ee636387f30f72030400e87ed836e02123dcc6c7018200743fb83fb0109006600c8a1f0e8b1b1c40d46c3871a258a00cc0191ae6033406586c70fda1d140128693146230a4a26844e804b03340678095012600943b68d750d850096066802d0546025c7058093012a0094708868f145e35d438a4745819a00b41518097012a200c4ee89f31c02382c0128e1109e211cc34783310e8a1ee44a249f38d2628524eeca2d0d2628c434986c70a260fdc1f989f308222772516c0cd005a0a8c0498dd9019600ac51a8dc102ea28b40878db3032e3812516c0cd005a0a8c0498dd9012e382c614880f1c1e17240f98a2c946b033401682a3100628d46be8e0e945b025c705847309e2024c6ec81cb145a21e251ac0931bb207bc04b8e0b08e613c42e48605122a28b686484ac8fdb1ebc4b146c3819e033404b8095283d009670086f11c21006604a80932c5600646bf86c302ae1fb44b14019812e025404980192ae217a200cc019185228b436380cf019a032c01280c1012e025404991871a661ffc2e787dd146a48c44c586ba946b02540498d7501961b043db83c52cb6505437189cd083626da516c097012a024c2f595710bcd1b0e3468d73012e0244017801d145a28d46cb8dcf1afe171c4d786c3094a372a361c47309e213743614d7f80321b1c6bf4a358d8e1f742be8a349aff35fc50f4d8783aa089251ac7f1143d28b66148019012e025404986c7145a376c70c8dc31c3617246cd4a2d9852006404b809101261b1c6c38d9b145a36a46cc85c91b5d28b636380191852366c0658097005602540498d8b1c82363cb2d840d02ea0fe43da87af146a164c2fa85b91459363e04b83bd1c55362e3638019185235cc6c78d9b01961f746c58661245e1b0438d83cb2cb61b8cbe989b69b37032c04b802b012a024c6cd965b081a05d41fc87b50bd228aa6cdc09701261f7c1de83cb2dda1ec42f487f31455363e6b9847309e230a400c868d0d8611cc278868d0d8e363c46f84c70dde362e23984f10d1a033c06680cb0056025404987dd096a235c8428d8b2cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x376c72750fd802a005c0af886d05253bae08083350d2e13e487393e71b4612d472f8e5b08da13f40298eeaa1cf235446b901f210a057c870c0130525435647788eb216a5b5a863c7cd0d1a1a4c3b587831ccd419e03580ff01b93fee0f5832912493d7640e97bd0f020422792c08d065e433a787c19d1cad3c36193832d1caa45547294ee5a3064daa76bce57077e3922369d1a71cb606cc2bc8e5d01fa5d6473091d91c9e1b4c7524ecf83d23842756c57d1cc53aae1e58e509d4b36ac7334ea184960c9c275806901e6143c2848e651cbe023c7508e4d03da433c751d0c92ec93a8604784eb00d25d9446b90c9210a433c14881f703e60eb472492951c953a7e25a86931ccd39de72a80f3007e01e441c88cf1b7a39a428497651cbd39be07e93991b2a389601f8e409c37118472b46d388de13ac256866f009611bc46888c72ede397c46c884311ae24d47208d951c3638dc2848e550eee38943694e4181da01e2712c68f1cd21a4c728834900de236442190c9003213ac03480f3255238946ca80fd01ba07940ff90cf1c7b0ca472c4e1b9c56398c8d38e5b08de39a46e187711caa0aec70d41b18362395a715c01901fa01ac27580691c7a00442398e5f1c8238ac2848e6f0d2639441a480dd03ca08040ff8e651cb2188c7fd8e3a9cdf13ac2594e3d9c7a39067348dc31c7538f627584ad1c57006407e806b09d6235c864908511de38f471b8e551c5638d271ed0c911de13ac2878e650c4638d471dce551c6f0b1472b4e3581e61ddc2904e2b8c46399410080dd06460d141a48e531ca2093c34982929c530d142848709103a134426980350bae3cc41774e258d1a022c725808f1cbe02347298d371b861a4c7348e510a121c2440e84d32082175c7984e2385e60d62710c3bf1cad387e27c84b29c371a3c3fb93612c8a1b4a70cc1a31fd1121628384849c2f0eec72b4e13811a4352708c57d1c9137766fd8ddc9c1f1a5c27c90c921ca382e25a8dff802e52420dbc1b71cad37ee0798335244137e674c8e5a9bef0bcc4a54dd18a0201ac08092350032399c6ddc7810a5524de2ee90328daf02b43489099113222fc36b86ef0de2397c6e890328daf10743b9869100320c9c90a873d09f213bc27d88031cba39847328071041a24dc003824f1ca60d0c958916b1c9a365436b8079052e21041d688ad21ce113a49bc7730d220c9c815829321ca22a46dd46d79132429449b88390dae447c0c595ba9bdf1dcc3488dd91bdb02340458de79ca637862018e4a9bb30c9c033908110b241ec124824f12320bc4729873f08061bbc1ff893893eb1a446e789f49ba3079405d8dd10a22377c9cc8e4d03ce07b46ec4ddf8a0a01c43b98691064e4ddc7299099113222fc39f86ef2c5d37766ca8ddb857e395a6e8ce611b8639742cd8ddb1ba239626edc1f903e2376673285dd1c9537467308dc31cba1dcc1938dd11c9607bc0f98dd79c92374e2c68e649ba31a4405d85dd1cca100c7299099113223d445f85210bf21d0a6e7c003001e423a6e6c08f09d221426e5ce492742451a6e2cdb11cad370e6e1935f1b860cac3ba80f329b1370e34784eb115243242594dbd9caa0cac07992211ca236f46e0c2a71cad36f672a832b0eea03cc727803f00f2210445683591b77104c1ae4db3856a395a6d8cdb11c9a44240ce811d1c9607cc0f88e651cb211749d396890c2209026d8c1e703da07ac7258e651cb25b6c0bb81a10b1a365472e8db1219220f4a4e4db18806394c44f88a91b62394415382ad1c9e36766ce8e549b6316342018e531cba5b6c0d08d9502ee161c2c7809300da34dc6d88e69246a203c8e1845108b6100472a87b706ba1dbc9484db19e1a4f8c004929c9b5f524472e4dab8596395a6bcc7751af1251e19b84ef097a16342c0868d1cca398c40281f90e864f6448b89469b53068472b4da780321dc43b98e611caa0cf44af4da38d2e11bc27c84b49b431634abe8e650a5e13ec40281f9227936761269392915711540f588aa9b3745842ce469f8d461a7a6ccc3790f2a040416b4d97ad623d726c7c6271e49290e51f8a430b4229326c5c3a320c6016c0a64cfd8b4a169c67e4d898e3e0dbc6ac4d819cde3a826bfc57f0aea1eda6bec5850b1609726bcc0f321b935d63b282d694b303a48704a5794ae296254bc99d152d35ce2c887b69adf05b40df4b6983b25462557c173154b1f842cb4a37946e2da4557813315492da6096812f16d128de52a8a37026a29426a2d3b11d9d34ce6998ed709ba3982699c4df09b2397a617c0ed23c228525d0c46f26c128d627586290a4128c627d8924945f03849fc4a2d80aa054a50fc4d9142a1bc447688dd098d286e02e8152942b1364bd549f5866a21424f9c0ed26dd08be6c4822f1a89277e87f851c93bb0cc49bc49cf839a55124e5c7472f35271e84b8eaf002a12b24e0c40d040a101a4dfc2310c9126f631f913e933f291c5968133159d2676aee95ab15ad265607d96b4931f1ecc383840c93171edc1ff87129313098ca81496b8aa229e2499c66f1979238e640841117fd2286209841515551ee6a24849e8ba31744bec4353acea19643a787d706a61aea012c539156500663dc802500311fb615082d48f73271c109841713a91b6e36d87b913391f4628a862e8f73106c4de4745812202549fe40199436) (q (ReplayFast.packedGroup 6 0xcdc9bc8e4d03f608047258e6509f64e5c01f8e4f054a3ce49edc0eb1ca94e5e1008e6509f60cdc03281e5215203ac9c9d36f1ca94de62148db31ccd44d614a820d1cca13ec1028e4b1b2a03a48e588d288534dbc21450c1a26a392a214d3791cd236540748e5903ca035c72a9383075a10a486053839b2a396422a832901d23704727803f2fe20bc41798e5304b23f7c7e882ef1cba1a3438492b71cbd4de66ca80e91cb24dbc72a8773157222a46e0883d26eb4474727536f855a395a9b5c2ad1caa1154948c77306b93ce604581e51e72446290ac1ff041208147268e491c9603a40bf88d2a397036406280d11b2a02bc19883370656394c72c8e55289e08241028e4d1c924dc40bf82a51dda393a6efc071003203749bb8323068e0cf47298e511caa093c8e58293113222fc90a86f11bbe397a8fbc33509ce142c27f85050e8639947308e5f01da37342fc8520a3c703b48975175866239a41928e55178247da88ac0bd015e0c8c23991150d1a1d94727803f298a01e288ac0af256e3ce601f913c9c570ca419b8e551cd2041c281914c8f9b1a4c3e64df78a2a53da411c10322f5206e2748471098d1b4e1588e54856f0abc15b8e551b86399a216c1b1052b0acc72b41b19b56399c07e8e5126d606c473181b3234e0a5472e92912012476472980230072393c3fb824f10350a560d88e630da639948d38e5b26d639446d58e67003203f4035869308de13dc25a88d72192421447790991ca60d1414a8e4903fa45ecb8e85091cc2397c71b8e5501e61ddc50a42959ca236ac73386930362398c8d38e5b08de1b4c73284f7096a235c84290991ca6235480f936b052a0ebc72b8e59057e0b140ff8e4f23c6395214ac29500265d6a0d8d36b1ca236ac733801901fa01ac8ba8e5b085a398428181b11cba11bc4118e53289e0d1472c92b122f6399472484f7075e4452411ce511b56399c0d88e5d0d2645d472d909911322364aa1442da2ea4dac7288dab1cce006407e806b1c56397428692911ca60cb41278f3901ba45ec0ff81fb1c9239647258823075e37dc21686ef0d1a200c3b64f39a6d639446d58e67067e395407987771bb6093c1968e5b1c9e1fdc02582f31c46222679c826a836339449b592911ca6093c6d58e6722ea03f40d891d9010a393c3fb80230072206ea44868d213222444448e5704d60b1440d536ba6d645d60d8805322e94dae6d58e671ca239a49b78ddb26d54dbe6d58e670ee638ea9b5ce4f0fee5ed2991ce55253b0b1c72b520da41a058a94ac4bd08ee396a948c50d01fa01ac04a944f068a396406e917b066607ec7248e4b075e444c4379085295643fa8f1c345012a03f4035973d1cc23a8406e51cb80321a4c3488e5d239639a24a3ce690eea13bc079868d0646036c4a38e4900ca07d49378e510682394c9f789190e7e1d0c37888051cbe39948f1859aa4df07d403283af1e86433c43590e500260a627a1c00d001e3d0a814c77501e60c8c1a383431ca2394c6ee8e4f213240a471149478972251a932c08d049e525a8f1c4b905b21b5c734868d011a0c8c063858d0c0e17747248e4b00ca07bc8f18e552d6a4ebc73086ef0eea03cca0551e386460cec19e8e511cb2093c1d78df7853221b4889475d8eea571236bce6901b6031c27784f909f613d47308e5d1cca397c25c962f0cc23bf49cf86070a5d034e72481f71cca07bc725868d049e398c8f18e59067a39541a58e690fba036c06980cd1a6e166425c875d126e397c3788df71c9e095401b8123203a1b5c73351e38646031c0fa83af0532225480f816327b605dc0428d948ebb1a3416c80d3019a34dc377875d0cc23e546fb97550f6e393cb6091e2a45f1a34191805300be365472793a101da447441c90a5245e394c1a097bf1ca148be727868d245e0a7c7285231a3aa08aa767ce49079639625e0c08d0d6e397403486a71cce037c06480c5018e03045e08d95020203f48338e611c9a39542758777064a0bcc83d835903da22bc73288f51d9e28d47314bc1849a098c35b8e5d0d4e399c34680df019200fc03c92b7107220ec72f889b2462222472a82f326c609ac3778bc10fed48c60838e61246213ac2778e5d0d6e39a2918c1071cc200fc3469231272e3972918c1031c9a037c031808d0d6e39a419890ab124a39240f68dd2a45f09341968292a44f041c73084eb09da374c72e51f781fe365401f81031c9a041c73080df018e07a40bf91f71ca2489c8ff82a3075a01dc8489110a44f037c07f8d95020e39840818e4d23ee39440bf81e9007e031c9178e5d244e0a8c1d6949900ed48be0818e4d01fe36540838e6101be4e8a913c035019212f28ffcd3709d613b472e8d7d1cc947de046817f03d20cb493190ab1c8a0eb427684ef1cae39647328e6923c3116c8e151d582ee05fc8d8c1751c91461e1929392a2d707dc0f981ed1c92392c72692951cef39dc6ca5161868e34dc018812322c21edcb6287dd0545458601883470d5e385c151515b919e385c7ef8fd11cba1a34259515581d620e4475911f031639349cc84ed0c4638d2894c4ed2251451e0c5911ea27b395c1538e4ea27315e47314eeb866a04047758e5d09fe367489c86911d4936760358891112a436480f816302be0ebc9b88e571cb2024c15f820526ee393c06e8e53067a367289cd49321ff) (ReplayFast.packedGroup 6 0x7f472680f109d6080c725808b03ca082472c8333219e43240628a3103460214029922b1cb528c65068e6112ee39240fe8e4d041639943138649146205b453e4a3192ee39241048e59141a398427582fe92ef283473089771c9a03c427584291ca2019c0f28feb1cb20814725808b146244942148e51064e39545068e6112ee393427580f1274638da518ca0d1cc225dc72684eb01e24e8c6ca84291462394289ac2cb2f893fae5068e6112ee393427580f1274636542148e51066649bc518c6931d4925de5068e6109d610a472881b103f607fc6ca8e4b1cb203b44bb4a0d941a39545188e379c6e3652506d7cd146236542168e4d01de10a47288327226a399c03381e5018a1dbc6ed8e4f049647147f480850fee4b2c0118a0d14fe502c45488a521ca2494149941f0d1a3fac72e540b9c9a03bc2148e51064e0d7410c8b0aa38b10a47288a311b2a44d47338ddb1c9e092c1a682cf085a3934077832700ce079406c80c502ee068472491c511522ae472c8205041a392c732808b219e3674a0f84f305263974991ce5f0d1a4cda8e2c4291ca20c9c85a90e505220ebc72c82052389464627b91911cb944d651890a79b563652518ca311cb207fc10482051c9a39249b890a72207407c4ad50a7a206399c5188e59041a3994a19820503fe393407490a71cba4644725808b0852394403381e5107e44747279135017d464627d84f31e7339a479c8e5ea26b10a472883272841429e5188e59040a392c04581ff1c9a03a41068e65041239249b894332206399c2148e5103ca13dca709211203e395441f911d289128c68818e6714624c8a79cc47f2a1d28c679c90a71c9207f472680e90406392c045820b1cca440c73381e501b2031422a91350456188429784291ca20ccc03381e50ede1e0455c8e691462229289acf39214e39240fe8e4d01d2080c725808b041639942148e510666019c0f2887f110a2494b9784f70d1a502c72e4f39a14e39240fe8e4d01d2080c725808b041639942148e510666440c733806703ca03640628f39226a39a472b87810a5e18842c08e5d09ee02fc44282c71caa11540eb8228a14f440c73380d9018a429c79c913502fe39a48c88e4ca14f10a472883af0666440c7339447214e393407494b524c6508aa24c2bd1c9d511e4379085085239441d791031cce0794722951f01d6508e7279421857a3952881c4291ca250840748e4d03fa07ec0ff8e491c9639641d79423214e440c80f8007285f20fc03d5423a84203a472680eb1caa03640628f39226a39a43208fc2a84350842148e5103ca508c72e869319364ffe1998e5928664ffc848d091223d508e2148e51282e3994a1081e52846397c047942f226a50cc72c93df21ca511c2c08e48a88f0ccc1d78291002621aaa19c1ff041239340bf8e48a85f508c72f808f284210a472894171cca447c41c883d10ce4f7c9ff8e58a38b392c9b891c4a84711fc2148e510d8e036499b90250d1a508c72d804100f220e485290991ca6134433087090d79508e99b847f01b20314abc852b2c5e503c09886610f71508606c80c50162508473494171cca13dc2798e5d1cbe11fc99b972d0a55505e2148e5103ca082c10682011c92505c72c5421816202f42148e5103ca13ec9f98e65041608346e58e58a83f02f42148e510d2613dc14b8e650416083472483af1cb1505eaa68e4ca81713cc9fcd3371cbd10a60f2842927f2393421681fb040207fc6ca8e4b1cca396479c808b1cd2395c15682a71caa393c0758329007e44bc27b84f31cba397c35b9336a7f34fe49bc53fd8ffe1e529fcc42903ca05fc89a80e91c92395c104820304160a9c1568e591c9639947278e550652022c01f85811cba13dc8974429a72610a49b5c0ef01d64916726842d1b2910a69fe81e501ae395c15982b5054e36547338e4f00c64fe49b588411cca22b4a058e5906524f8472f84291c9207f47268455223642ec9488e5305e239a412c92448853395c159940b056a399c9b58e6527fa219c2148e4d03f64dc4a70540ba7fa219c9ffc1e504120814724937102bd4ff641c93f926f14a461959290a7f34e4c9edc0eb223d429e0fe81fb1c92429c72550c183fe08241028e4d218239229bece171cb14dae105820d040239242148e4ca42b550c72d42ff9cc644d46ca81e5085a39340c08e491cae080c15982c5057e392c7288e551c9e022c033833308aa03bc17f51cbaed6180c48b88d49e733ce489ace632742062c0fe8e4c9e7348548e58e67226a39340fe81fb03fe39247258e591e72395c72882c727b625da89ad2152396399c72b9135056a394289ad21502fe39242c08e5d01d2079403182091cb20cdc1018e4b0116433c87290c9243a1a5c89a521589f64fcc732820b2741472e0f280d9018a472c72883350d22485472493a102fe39340fd820103fe392c7328e59011620141d782972162226407688bf1cc21d0c320937ca42b0cd40f281fd1c9a03a44fa51cb80c601cc0f28f39239648547248e59040607f47258e4d011603a44928e57114a4daa9f9c4f909f639749cbc5791cc944d62c08e5c9e733ce40ff8e4d226a05fc9bcc2951b293ce614a8d951e72022c72581fb1c9a05fc9bc4f399b2a396419b81e51e7205fc72b8e4d055a0a9c1008e551c9e3994075803f09f644ba79ccd951cb2))) (q (ReplayFast.packedGroup 6 0x39742848e5f08e6143c73280b3017a042c019801f004e00ac69b868d096a234443b8c0b28fa0dcc0928e4a91c30de43b344c980560c8c01381b101ba02cc019801f006234dc605854506e60a8c3b3876d06f2111471e8e5486e71abcb7940b3815e0c8c0858033003e009c01580310362394419a8333064e0cb47348e591caa394c05993d301ba419c7268d951816100c72584c905de54ac1b98e4f26ca1da43b3803f1cca203447081210a92392426b817f1cbe4474b7a947c91c31a340578d370f6e49f472e92b72852397a264ce51065a394c1998e59080600cc0158027003e302c19a8e69006234dc38384c91cca1514aec858f024d1326728832d1ca60cd473487091cbe0ccc72c84031c960c9c72a802b0166009c9e98e4d1e1a398405e80b90216189c2e4947d295a21f2059ce51066a39a42848e5f0a1a3974239850f1cca009c1968e53064e39541998e59017a02dc059810b0066007c0158c0b0806392c2e4947d10f221f486488e109921bbca958e4f0496208401f8d9505923a7a786c3351cd206c42818f0ca38b20443d5870c9c6f34dca8390eb1c96042c08f85450b02160c72e87b71c6e397c6c297649c6f43ac0198e371caa47147348335055a39428e2c50922e71c142684e3786560c9471b8e68a27302e40fc8db1077a3962880c1ed22513aae34883350526226447a88bf23ed38ae03280671d56392245cc4ef09f213d47308e5d1cbe025c4af442b900639340f483ad01be030472a81b100e605fc0848e57077639647158455085622e441e82a726e943560fa8065143220e4006892506660ca49c98e50a16700fc840c2a51c9d3fae2778337219d3bae193842d1c9a03bc28681e900ce3abc34684bd266e15e423684771cbe399472d93e127620b2c462950b1ccd3abe19380ef03d2092c1498895210a245c2bc8e6509da51ec3138e13011e394c72f870920663a962e385fc9ba31a4c1658e669b5339441258e5d2922226446c93e29b3b0cfc8774a3181d2062c03b4a0d8e4a12ac94e86be92ef067c86f47f786625b52214ce53011a0bcc83d41d79d5e12b20dbcea503ae11fc72f84771cb611b42148e611a6613a453b81b71cc22864363842d1c9a398c3148cad0a3623bc464950b1c9e0aec72a8777196a4ff4325442983ae008c0808085085236a4724442983ae11dc0d8857900d6142c017810101ba0c8c01180850d8e120c2168e4d02ae06f415f82c507ea1fdc3438e5518fe115472c8dd11cd210b472681e905660afc7288e4f1b3a42ca0ebc50b085a393403581b12da215e42c68e631c92075c72886b70d5639a4733801912ee10a473081012f4910a6277842892ef06c4191832b141910a60f48065143218a43b890d50a41075eb68842d1c9a075c73084291462399c3528e69066a25da518c42903ae3984285842d1c9a06c400c897706460c9c506d0671ca925deb68868d0b1a39240f482ff1cb2286470988d31bcd10a60eb8e61085a39342c68e4903d21614b68868d00d634dc27784e91cd2397c93e809705fe396491a807f18150bfe1d795232ae9075e2168e4d0a16163472481e92da21a3403581b10202075c734950f1ba2399c72c8019075e03740b1834510de394c147d08528e9075e2168e4d1c9207a477541b1941a398450c81b109da39940eb94171b29075e5068e61036213b473289771cba44e42148e51141a39840d884ed1cca083472c820b1c920ebc1008e4d040e4dc450c862903024a1c8ac41b1941a398450c828f036239348e28d9505fe39641048205041a392472593711cca45cc5188e6303ae4402518d1c51b2a06dc8e28d95141a39840d88e4d05fe39641068e650c4e28641479245085239440f280c523b2021472780530496284472d90811caa0cd41648e691cce3fac5185173a48a28347308a19085239440f280c502ee5f148ec82c51c9e284472a42ff941a398450c828f238a365492281b11c9a25dc72e84291ca2019c0f28333017e22148b98e490416399431392870456160417f528788aa38ea8b9c4291ca228347308a19248a07941999172a48b28347308a190852394404580b31c96080c1028e4924de39628e2c1b11c9a28347308a19085239448e2808b000600347258203040a392472c817f23524a1a8e2ca0d1cc2286414784291ca207949ff8850a18323d428d41b1941a398450c828f085239440f281b103f607fc6ca8e4b1cb2022c1998850943303b40789244851f1a341478a191b293fae4bb8e5d08fe10a4728832d1c6f54347294a31941a39842148e5100ce079406b8e5f1a6611c428d88ef11da23ac46488dd124a5dbc263832d064e393c3778e531caa094c18382ee943310b472689771cba283473084291ca2036406284bd266e008c23b84811cbe021404793b102ee05b47248a191cb208141068e4b0bd239942e48caa851f1a344bb8e5d03ca036414784bd266e11dc72f8e5b011e28c2147c4291ca20ccc1478e59286642448604a31808244ba4bbc4291ca225dc72482091cb20ccc5068e6103fa39340788a311b2a13ac1ad86971cd2283473089771c9207f472680f109d6080c725808b03ca10a4728806704123964199820b1cca189c5188d9522521dbc05f891701b2035c346876b100618042e385c91cbe44bca4280411cb528c62148e5100ce283473089771c92) (q (ReplayFast.packedGroup 6 0x4840b0901f274220fc6d74dd9943200cc25e868d0a8a048472480b3021634dc0fb84ed10d6022c7a18e4b1ca2048c6c24dafa6d6447a448c02b036234dc0ae833b229a257c45c88911cc12d165a280789ae74a9c5a2c007052105860908e49021615e49d0816090db373c858415d82423924085803302ba0cec19e83391ca2396472984bd0d1a51c4436947482bb048472480b30216009c01581b101ba419c06f81031b2a39340bf81e902ba42bc80f8003107e01da470d36f1ca122462748e691cbe1adc92288e08c0b142c2828e650b92397a264c2a3075a444a207c3af0521048609084c91cd20d141a5811d023e103a264c1210c0a395419c833b1ca639442648891168a1a3484c4b458992224409086051caa0cec72883391ca6093c6d7812101b6464a264c11d1c9604843028e550672394c19d8e51049e132406d80b3021600cc86c887705c2072c37786f10b8e135c72f4605968a39743028e510242036c019829f09792d163028e51168a3654031811d1c9604841a38e590682394c9b584c9018e022c05981b109f221644568d7308a21154726924f1cad35ce9b597c7252243325a2c1210c0a39441a383411ca639642168e4d08aa4dacbe382a91c9d18169b584c90242036c08e8e4b011600cc3028e6509f62d146ca8dd91cba488c9b58d729bb34dac34b8d73942243fa5a2c4c900ce0474725808b0166433c8648859210a2d1472e86971c152d16264811d1c96022c059812101b62836428912f0d1a263e02092948c0b181427c93748c0b4dac2648067023a392c04580b3219e16347078e5c89930484063811d1c9602cc013802b015a07cc0f381f11cca393472c9235085a0d1c7348d951ca216349108e5c824304747258b451cba04840f98dd2824300ac01381b1141a03740908e4d2732181473488231caa1dd427780df250e39642648e51023a392c045898f1bb104863028e6923ee04824c7cb451cba283401992228243047472581e7141a2d1472e8033244613247288067023a392c04580b30056009c0d88a0d01ba037c05f887b168a39744c78e5f0242047c08580331a6e384c72981cb0b8e135c3858d72968b1814734802b004e06c450680dd01be1324728811d1c96022c059869709f237fc72681e725862d126ffc0df199710b49108d94931f181473484f50056009c0d88a0d01ba037c2648e5100ce0474725808b023e02cc085898f1cba40d46658e64931f181473484c91ca21a5c6ff4605823a048408f8d371d3e18144c787b68c0b181450693e50ed61dbc0d8811d023e4a1c72c8e9f22e6397c015802701ba037c72580b302160f342278451209239541ae88a710ee51f42c78e64a7cb34dc08e811f02423a7c8b98e5f0d1a49f46ff8e5ca2e71c242064e9f8c0a28349438e590242047c0198d372da61a3493e8e5d1bfe134472f4dff8056009c0d88a0d01ba037c2648e51023a392c05984f11936079c726842d06b63652302c02b004e06c450680dd01be4a1c72c84c91ca2019c08e8e4b0116048408f80b3006634dc401880d101e1edc73281f322e6397c27985c9017e245c3024ccb83e602fc43d947c941b37fc2648e51023a392c0908a1926ca398473484ff0a0213f472e8e650bd2397c34b85c91d3e36540758e55141a332a74fce69085a39340778e551432398427f82bb1b52393a6ffc4e7250e39640598dff1cae0ef46d84dff89ce13247288067023a392c04580b3017e2164867887b210a432474f8e6927ca141472e86971bfe139c25a53e5823a392c04580b309ce13247288067017e21ec74f8e69219e43240858e5f28fa399428593e51cb94df623984b49d3f042c28785091d3e39929bac58d1cb94d96013802b0362037c50c80dd0a0639825a2cb4509694a1e08e841d023e10228fbc11f023a13ec27c8e65206a3972264ce210242047c0188d370546132472e8d858d621ae43db44c99a6e048408f803105460dcc734868d023a392c05991f7099213e40858a191cc213f42808e5f1cca11cc6c284b489930a542648d94a3ef34dc090811f00620a8c1b98e69004e00ac0d880dd23ee365415b81011cc147de01580270362037406f8121023e00c4151811d1c9602cc26450cd9cce369e1558e4e899334dc1b98e6909f21a340458dc5219902ce0188d37064602cc8fb8e69250e0a8c2648e49023e04841b944c980560c8c01381b1099247dc734803101664a1c151875b01ba1a9c73387470d1a369c72e80bd0172042c9b293751b2a057c0bf84b31cae393446c82a7108639bc7275375885a0acc15781010106393472a8e612f8a1ddc5425365864600c4059928705461a346d38e5d017a21c446c84b2a50f02cc9b78e5506524df26d3c4c9016634dc6d38e5f248a47dc734524580624e2c38296aca3ef47dc0594da78166369c9be8391099234dc19b832f1cd2394c38396c4a2df009c015810122dd369e25f84c901660c8c019801f004e00ac01881b11a6e0a8c9c586610d561ae473493011cce0cdc1958e591caa302c6d3895f054a0abc3db8e611c9e365429e803f185e129c72d44c98166132473491f786564e4a74fd47d1cbd38f68fb8164899302cc191810b00621324286850f0a1239747328e5f1c7a0a8c1d68e9f1c925d6c8fbd0212ec93a7e01880b3064638f4151811d0796525271ec4c90a1a) (ReplayFast.packedGroup 6 0x394c0fa83af22bd0ade1568e51036e399435c8e4b02423924059810b0bba397c04782b7058a39a41a58e5903ea450a162c2b70d72392c0db8e650bba397c2e382ad1ca2057472e81211c9202cc34b926f27da396437883431ca50ade06d81b71cca0484724810b015a28649b58e611caa383c19f833902ca39a4729886911ba0b12159d0a71ccd0ab615683411ca60234059833b1caa4dac0908e4900ca0d1c72c81f5219e42d408582b71c9a425c4ad97c505663652162c6b91c96057472e85c70bba25ec72f42b7885a3654156833b1caa4dac0908e49068e39640fa83411ca6023406381b71cca02cc085909702ee462c9d042ad836e399435c8e4b024a048c0908e490166042c0188d3705320ab473483731d5e0a8c1d6886b03ea458472c42ad855a0adc6ca815d1cba4dbc6de42b782ba0adc72e42ad836e399414c81211c92009c01581b11cc24ac42808e4d01ba07a40808d9502fe057472e80b310a90a66013802b0362037c50c80dd0a0239820dbc2c51ca206dc9b59392836f1ae47258299036e0eb401882c51ca20d1c15184031ca6023434681211c9207dc0ae8e5d00ca02cc89241b7858a394414c8347024239240fb86b91c9602cc08581b710d6023444841b782ba39749b59365036e39544498e6885330b14728815d1cba009c01581b105320ab406f8a1926d6398472a8d9d067639a40db88938d1e0ac473342ad9cb20ab40ae8e5d0216048472482992eb621c446c90b5058a39440fb86b91c96048c03280b3006221ac79280111ca612d41a0868d26260a8a156c29902ba397408581211c925d6c43888d9058a39440fb80b3055a3954256936b002221aa14cc2c51ca2048472481f702ba397405983ad26de395472b936b05660a9c6ca8e4f007e01e44218299225e23643468df2858b25d472688931caa057472e8a111cd21a5c0908e490166395c82880e9058941460fb8c9a92eb284473488931caa0484724810b12ea0cf472c83af22624624bad497591263954081815d1cba28447348697024239240fb86b91c9602cc01381b120a228640db8e61075e42dc72c8e571cbe116c4ba823d02ee439a828c15d1cba28447348697024239240fb80b3193528464498e55024239240fb80b3021606c419f93651d5e425c4358a1102ee0ebc7268e5908be040c11e4eaf8d72392c0198eae9423224c72a833f26ca048472481f70166042c84b817f2f8a0b161628d949127048472481f702ba3974059810b26d628446ca842d1c9a530c7338893226a425a449c08d1126394a7a1c6971935224e35c8e4b0242392408584031cb20ebc449975a94234dac0908e4903ee057472e86b91c9602cc0198c9b0d2e1a4c7348e6714223abe046808f1ca6397c2848709039e135a508c1211c9202cc0fb8e570d72392c091810b212e21ac0bb817f27420eb41d78e4d0fde396422e94d48d7300ac0138121038a00cc00f8c0b1e8506de0ae8e5d024239240858027005606c406f8a1901ba398428084fd1cca4abc72f416188a2470a0aecd3702c2057472886b90d62575a0aeca111b2a0584346815d024239241d781b71cb202b40f7815b1c96100c7299099214a1ace41c911e836f00cc0158027003e0484724815d075e396405981610d1a06dc75781b10d663954605895f1cc228647098e5308063d0e2a2812690a3373c42846b382c2414435686b31e8541469b581b7024239240ae83af1cb239a46f78e6702c21aa43508f438066007c013802b006234dcaec4eaf867a0d0c72a8e5326d6384a508c15d024239248489035036205840db81211c9210b472681e91d5e45bc7308a190d1a34dc72b82c5057e0b2c72a8e4f1cce28446f7808b1cd2392c35986ad20a13abe346833d053e0d0c72a8e511ca64dac93241b79e8636540ae81211c923abc0db90919cb20ebc81ac2951ca106de7a18d9509ce0584013802b036206dc06e937706961b5a0dbc101036e39842768e649d5f3d0c6ca842d1c9a058434681211c92007c0bb81812f8a021473182c505660afc08093f31caa39447278e611d5e39a27a1c161024200cc00f8027005600c469b8f4327424fcc73486b30d5a57627a1cf430162447a7a1c10b017604848ee8e489c1f04847248027005606c470741618066058425e4e9fa03e50ba707d237020e39648a683af1ca137fe3b78775241639a26ecc041185e51dc72f48918806394a14cc0b31fa2394c046912e82c305741d681211c9202cc085801f0062036c06484e70a16141427f82a31cca397c7308e5103ee023c50c83af1cb2395c84b8177010a4e9c6ca817f1c9905760908e490166042c0ae84e70a16141427f8e651cbe39840fb808f143221aa0aec1211c9202cc019801f036212f434682991cc205746ca842d22de0404726808503d20a7c0bb920d1ca105760ae8e55053239840198545097a0484724810b02c215e473281f702ca407c448817f1c9a4e64a694891a6d61a340908e49016634dcb978e511b0a1adc0918e691c9613ec469416182ba39549b580330a8a40940908597274242440b0415d8532398401984bd004e00ac0d8815d020e257c6ce91510dad0a6601984bd0d1a048472480b31432376473285791cc6382c6ca8dff02c24e8472a886f203e2244842883f1ca201dc00382989c1710b40db81811c9937fe6ec8e650af2)))) (q (q (ReplayFast.packedGroup 6 0x439488f8d7302ee4e844bac3ad02e9224e23b936b1c6a148473387752a1e39a2437ce670d4a39a2435ce5b008237fc61793f88df739240fa8dca8d4f3fbc72d43c38cb61a2214bc03f06564dac91080791ca220e4037889b03620cac9b192211ca65d9c72841a59cce140c3c084b51caa4dac72b83c31c9a21ac06381011b2a018c15a8e51064e0b04727803f034a398c0c58297223e1d9c41c88410dde226c45693630d4e394c72c8f5d2416397c1568e64834b04046ca8e4f018e0f0c72687810a061fbc37d886f034a3972437c6a51fda543c3b386ed09061c6434441a58fde0c9c9b580b3036234dc437868d0ece1bb432d81a51c9205fc855911d001a46da0d2c1a502ea15dc2c196be90df092c193936b016606c414990a5107244740bf91d51c920ef472c81eb19351bee8c88e6502ba384214bce670d4a3974346886b0202365425a8e551cae0f0c15a8e51064e39349b5818b223e5cbcaa488391082221405d9191214a22b437d8e65052e114422a83ad23863962435ce670f02140c29546fb86ae106c11146a7831642ec20d9288878721bc731810526d61e0428186fb0786394c41c889b10d639441a486a690df04143c08503231d0f0e2168d95020a1e0428180b31a6e167c88f8079274200e4020803f2212396c72783c3077219fc90f940f0a5d21ae05990a52132455c34683ad221239241d78e5906961d9c37791e68df710b46ca81050f02140c0d88095068a5cf48bd80711cba3bcc9d0911f22ba5d9472f881d0e121a3474c92148d4f06c403786a72ece0aac3b38e531c9e1bbc9b146d388ee543a25ad29d1ccd0cee0748e4d1e1e0cec00c936b1caa286473081b100e60bfc4af8e5d01be01b46ce8e690d1e45b436380b302ea1f842c987b10d762a0219dc0e91c9a286473081b10da625da058c33b1c9200649b58e55143239840d8807305fe257c72e80b1015a02bc37d8e6522da01bc728869321fa439c25a46fb8676392400c936b1caa286473081b100e60bfc4af8e5d01621bec35c84b300de1a4c72846fb91aa236480f884329c2001403d46d3a6d639540748e1b1c990cee0748e4d26d6395450c8e61036205dc9d08e1b21bd0bfe9b58e55067e0cec19c8e691ca2394c34890991132236417f93e31cb90bfe6ca936b1caa0cec728833f1cd21a4419c8e532132225445d833d1cb203a472682ff1e1e118605981b102ea16341d691311cc90bfe0748e4d26d6395450c8e610362392472b846105fe05dc86f93a085ff4dac72a833b1ca20cf472c833f1cd21a4405682fe8d7306c406f8a191cc200649b58e551b3a39a44af80dd1cba13f49b084731cbd10ae0318fd10eca394c727808d065e00fc85442c5913610ac1628e52885713d4369808f26d610ac7e883cb1c56392449281ef1bc110ae467868d0d564df472e42c58de21b4c9b18da6856f06c403797671ca62104456883911b6018c00c80dd229a0d241a38e551cd239649b5877309ea4b04948842313b90ab60f693e08533189422a822a82cb041c6ce415d9c9a36540bf80b1017602f40ae806f02ca394472a8e57053239648f083ad21250a6605880bb00de0a3e7228e5082bb06dc0d8815d067e45b20dbc0b3005a007401780970032397c73384f11cba1a94a45416582fe02c405d80b3036201bc0388e511cba255ca5a84f1075a396472f911f238620fc22894cb110a4dc472592310c4205920aece4d1b2a3954090817f016202ec27381b101ba057472881b71cb2115414c83ad08560a3c310863522b208ac7318005110620f4518428f875a39346ca812102ae02ec27381b10c3e0a3c2e393711c96443c88842999b2a04840bf9382851f139c0d88d370c3e542472f84f11cba1adc2bc8d7d05460a643b541b79c9a36540ae8e5109ce04840ab8d37101e06dca9f828f2a12397c2788e5d0d6e15e46be82a323e60a6673181bb264a2aa46cb428fa6e2059472541b782ae139c0d886352592482c35b86b51cba13c472f97f90b310576090817f016202ec05e80b30362255ca5a83ad1cb2470c228815d26e2392c0b28621259248c490588850d1a5cba0b2c0bb2a7e171c887895a82bb139c0d880dd016634dc20094cb1cbe13c472e815d2a7e16142c585d324fa1edc40086fb290d0576964920b0bb649f2090c34906963944a5a8e58816700cc0ae8e5d0d72392c05984e709ee13c415b8e6481671ae472581211c9202cc0858027005606c40db8e6502ca0a3c7348eaf0a1e037414c8e61273246040808e4d1caa36540bf94e8853305940db8e65051e39a47578299055a39440ae8e5d02423924059810b058a39340f493a31936425c6ca8dd12f890b160b2828f1cd23abc0db8e6505320ab4728815d1cba048472480650166009c015842d2e2e365472a914b058a235c46c9085108635cc0ad911e858b057472e828f1cd206dc732850f0d72392c0199765056f397c2ee84ce851f05940db8e6502ba39741568e510d2e0a640908e490166326c0f48ccb1c9905961568e5102ba39740908e4901660adc0b282c51cd21a5c9378e59067a0d0c72a8e5320524264730889911b24f9c6d18e5f1fce396a0b2c0db055a39440db8e6502ba39740908e49021602b450c936b1cc23954707833f067205947348e5310de1a5c14742c5855a39440908e490166042c1a583451cb2) (q (ReplayFast.packedGroup 6 0x23427580671b2a02c4193936b00c6452c27580671b2a02c414b8e51064e0a7c1488899214a20e4953800924e10a7e0fa8e4901620a5c728832726d60eb46e2429781620d340338d95052e0d24734842d1cc20a7c15bcdbd1cb90a7e6d9829701620d04729832326d6019c6ca8e6705e60a7c7279337056d0bce01f82f3049a44ec03c442d852e0d0472983491cd202c49b580671b2a36cc73387731b82393c93f842d0dde1bc44548e5f107a3a649548e5a856f094405880671b2a0a5c1a08e53069239a419180db019a01bc0598e5f0de20adc9548e5b00be00dc23b847d1cba1c54347829f19c50b162958efd1d310a5e03781b108c2398485c8e5f058a0a5c72e42c588c2398403781b109fe037401780191cce1aac935429788c2398403781b1058a3994280976701ba394c00c81a51cd21bc400c81a51cd2399c28080b100ce365414b8da6858b13c404784611cc201bc058936b00ce365425a8e67034a39a419582c5225e00fc6d342c580ce365405981b1199607e40fb8e591c920b140ba88390d7305dc88f44b589e202c49b580671b2a06c400c80dd0a0639a4347832b218a0cee19d8e5688c301bc058834d00ce36540d88db31cce006406e8461142239746e18e691afa143c28482a31cca397c1d68ccb1dae38f4bb2800511b2210c72044619cce118425d8e5c88c31a3427380671b2a02c43bb936b0362370c734850f0a121d6c7328e5f226e235c86488d9115a23bc4218e35202a447c3108e4d02ee091422897c106be394c1789040885b0c94711433ba27207dc72440b19caa02c425a42ffa3aa393214ac62324a63902058c8e1016200640d886910d2639a472e81a1867e4722058c0671b2a0684036806f00e202c47288e5d1cae0ae4727824b007e01e441c88cf214a0a4c05e84b28343068473480190d8e019c6ca81b1067610b472886bf066a0a548a880dd1ca60bfc19e90991cb2225485288bb1072447c0bb84611c924e840fa83af27e621b2216c33b034239a400c80671b2a02cc0d8914d0976397435c8e6109fa397c239936111b2210c15082a51c9e00fc216807b016205dc0ba46b9943210b4840433b86762382216c0671b2a00fc273939486770684734801900ce36540d88335052a454406e8e5305fe426485288390676397427c835a8677019c6ca898f00f10a5619a801900ce36540d880db09ce0a541ad8e5d12be142c2828e611cca397c3b88dcd1d5607cc0fc824f1c96224472c429580ce365405981b101621ae419d88d702ee421490c8174834300640338d950362059419f8e6101ba2864273850d0a12143c72e8e5f1cca44dc04788d7219223648428843256e00fc72782a51ca24f7c84c81a11cb2394c3af840307fe54aa0d0c0671b2a02cc0d893df0f9a447c72c83ad23aa113c22f8e4c816b11dc23f8e5b142a397a033ce3b1bb636ac73381a11cd2006403580671cc204040d880b509fe037472790351b56399c3b9832326d610b4726869104960a4c81590e505e622a47298ab9068639620d0cdab1cce006403580671cc204040d880b509fe03749b5842d1c9a0d141a58e531cb211546ed97c71c9d02d60338e61020236ac7338019085a393403581b11cba02d40d08e690a0603741a48345069639447298e5921324394454911b21fd06866ed8e4f052a36a205ac1011b56399c00c806b03621a4c3478e511cd20d248774067a06a36ac7338777085a39340338e491b3a02d472e81a1115e23d480a8dd2834310b472680b31572396472b81a121d502d619384eb0d2638d447790c921ca4872033c32726d636ac733842d1c9a07a40338e5d09d64d22033c42d1c9a07a419380671b56399c3bb936b016a372c7318dd110b222b455c8e591cae37bc15f8e691dd6393a6e8c4ed272d372e05a842d1c9a07a419380671b56399c3bb936b2252382c73240b5811e397c0458e4b011a394c05a832726d64cdc346926f080639626d7c5791cb92d1627581e903022d1400889c6968b06045a24da38a120cfc8334d9d885a393431386291d5a39925a2c1e903ad25d627591d68567397472889751c9e36747348dfb1b860aca4bac32700d228642738ddd1cd214242878e5f1cca023c23990a3016606c40f681f71c9a39242168d952eca235c46c90851086447c5a2817712e936761a68ea11ced35f61a68e690a12397c2878e6508e6023c0348a1909ce094412c8e4f1ca60c948518ccb22d5284672a877726d614342828e691cbe284412882591c9e4e447294a118a0a397c2858e650a1a39a49b580b30546332c5089378999707dc0fc8ece9423018c047832b09ce1d7489793b1007211dc80b44c9a6de15e4731850b00de018c0d88d371caa16346be8e49274236bc41c883d10ce332c2648e4b0126284406e4ccb94320d1c1a083491cb2394c73481f5011a3faa617c17f1dad2aa69418e64942328442cf80b30362395472b842b02ee4e841df817488570a9c7278841115a20e444d80b3155239646178e49077e252421581eb1c9930be41c889b155239641538e4f108222b443381f50856058e1d681628857037c063842b05463f448ff8e532732446c7264aa9818e0a9c72783bb05463f4412491871ca5284689e89dd807e0f2606f807884b7096c1e482a292f7167c0598177274243ac72b4977864e4dac05981b1107a) (ReplayFast.packedGroup 6 0x45543b988db0e860a544018805273239648f781c281a705dc05880df00ce365435981771caa02c406f80671b2a02cc4678e5712920a9c08497651c9e397c88e842b0d1a12ccaa184f91cb639a474c8bc10e12394a058c0b126d60a7c72e8121036a034c285833b1cc9034e14f8e5d00e2019c6ca80b1052e39449b581b1039639649bb8e5305661a3484c90a51072034c2c08e6312f6447a069c0671b2a0a5c72881b71cc206c414f8e5d00e2072c72c93771ca60acc3469099214a20e41628e5b036a39240f781f71c96399404985850af2037491780d28567072c72c81b5036e398414f8e5d00ce365405882b31c9207dc7328fed10d50ace0db8e6102420a7c72e82971ca202c49b580671b2a16042c68e631cca188c99b89771cbe23bc28d88932761072e0da829f056639720dac121053e397405882971ca20c9c0338d9526d606d472d8041225e373c0479322836b10b47298095036e3984090829f1cba01c405882971ca20c9c0338d9526d6018c0d88477036a433c0478e5f0a0a4ddc06e8e59068a251c14f8e5d011e397c2828fec836b10b47298095036e398414f8e5d00e202c40d881b5097a4ddc06e8e59068a251a0dad0e500ce365403180b126d6048414b8e51064e0a7c72e85051cbe023c42988770a1639949f088a5036e39842868e690eea0d7422880db085a394c0d881b51cb21184401844f075a100c1488e4b002618140e5446181620a5c728832726d6019c6ca806302420a7c72e85051cbe023c42d88bf123606dc730850d1cd21dd483d82f10a16399406d842d1ca634dc9ec87411cc61bbc2ba857f301106d605882971ca20c9c9b580671b2a018c090829f1cba141472f808f10b6246c2858e6527c222940db8e610a1a39a43ba835d08a2201455c93d90c06395c7268e630c4206d4b4c442d836e3984090829f1cba02c414b8e51064e019c6ca936b00c602341278e1327de433c34688a3107a0b1472d8477266e522472f937b1cd10b160208e40836f048414f8e5d00e202c414b8e51064e019c6ca936b00c606c427f81b7034a006406e83451ca6023416290cf1c2620f434692a90d4d0b160db829f1cba01c427f81b1034a006406e834b058906de14f8e5d09fe06dc2168e671a6e14ac901878708c239940f68ff71c9911862c686391c4d06de05882971ca20c9c9b581b71cbe023c0338d9502420a7c72e84ff141910b60db8e5f011e39a414f8e5d09fe048405882971ca20c9c0338d9526d6018c0d887730d22377c72c82c5281a4b04858841f114a4a42162ce59056707d40fc8dd6836f0a7c72e93370d1a0a5c14f8e5d016239a40db8e590242394419380671b2a4dac9378e490b1a39940fc82b313ea399a159c1b71cb20a7c72e812101624dac14b8e51064e49bc724858908fe13fc0338d951a6e407414c972f122e368214cc0b3036205dc0ba83b91cad06de14f8e5d09fe01c40338d9501620a5c72881b126ee394c99b868d058a426472d90a5008220e49534121853e39740908e61036e10b473484f527f104861598e6501620a5c728832726d6019c6ca829902421bec72c829f1cba01c427784e91cd2397c04b9234885b06c414f8e5d00e206dc73484f51cbe42e427380b1052e3944193936b00ce365414c81210df639649bb86d6836f0acc73280b1052e3944193936b00ce365414c81210df6396414f8e5d00e206dc91a42b381620a5c728832726d6019c6ca829902421bec72c829f1cba01c40d884ed09f613cc7308e691cbe0d2c85c412185323924273829f1cba01c405880671b2a06c49f98e690566399427684f31cc2397c85c933702421d4c8c78e4c85670a7c6d74299853e397403880671b2a02c414b8e51016606c469b829902ea0eb42c4858d1cca13b427d84f31cc239a472f81b708fe42e41a28e5322ae429441c92a7255200e472d96b712563fba14cc0bb053e39740338d9501620a5c728936b02ee16042c68e631cca13b427d8e611cd206dc8d289771cb2220c72b819d0532393214fc29f01760aca14fc2971ca20a7c73082e101620c9c0338d9526d60d6a1a0c3ad016606c40bb815b23610b8634b834085670acc036842d09e20b8472f442d853e398405882971ca20c9c9b58c9b1e860d0634981a51cd10b8614f8e61036242e414f8e6101620a5c728832700ce36549b592211cd206941a286931ca6426444c90a511b220e42588009254d0ace14f8e61095602c414b8e51064e019c6ca936b1c92395c159868d05c239a40d286c700320d6c27b8e6502ba18e41a08e59246a11744908e7529790d061d79575112a429480f883928e2001495342e181620a5c728832726d60b82159c0b1052e3944193936b056639a4170c4f91e850ace724829f1cc202c414b8e5100ce36540d285030d26284caa490c31cca4dfc0ae429f895602c414b8e51064e019c6ca936b036237ec15984eb1cd20d6c34686931cce0a7c7298095068a03740368e4905c2261c17942e183ea10b472c429f852e39440338d9501620c9c275936b06b61a4c733868d1bf639a425582b3049e0a7c72c834b068210b4724925d0126392c0f98e65101e15f4b6989770dde227c170442d816606c469b81ef03ee392c732920b0efe20042e981d086830a5c728808d09d6019c6ca80b1064e4dac179c06322950a7e14b8e51049e))) (q (ReplayFast.packedGroup 6 0x39340818e57077611749cc93a1238639a46de8dae816b019c6ca80091c92395c1dd80b102fe393422e8103273207bc0fb8e4b1cca10048e180b5056e39a205ac0b12732002472481f71cca019c6ca8d37099216146c2403980720a5c41c889b001239240f78e4b001a001c7288ded01a639542018e53227a02ce1269186807300340038e511bda034c72a80091c9202c406f80671b2a018c8548039000a010401f90af1cb6393c1d68294800f019c6ca80071c9e092c05880df001a02cc41c90a5052202d444d81b51caa461c7298293001239246f68403294e07bc72540b5800e393c12580b310724294148800d0162037c0338d9500c60d046f689248167001c72780671b2a00fc0db40078012392405880c300ce3654059828f02fe39349cc829910720b1472d80071132421446c80b5011a023c7298bbd1cbd02d60338d9501620024724817f1c9a4e649d080df28f639942bc8e5d23f23902003c0b1001239240338d95051e05fc7269399053220e400388eb020639540068e5701be0a4c148868d06820b040908e671cba37bc3bb80b5291239a2003c0671b2a001c7204299801a019c6ca80091c920a3c05880df00c642946f68925068207bc8ab8de6851f00340048e490162037c0338d95036a39541478451052e20fc4208299110a22b4726835703d2106c52c429988ba395a147c1b51caa00340048e490162019c6ca8ded051e07bc0fb81e91c9639947269399052e20e485282991cba37ec73491c3075a455c44842998162002472481e91c9a4e640fb8e6503de392c00680c30182019c6ca80b31a6e161414c8e5b1bb21ddc3ba886f1bfd0a6602f8477006e162c12a42978162037c033911f1b290a3e0da8e550012392403392111b2906d60068ded01a7002472480b1020639340f480df00ce365403190d6801b002472480b101be019c6ca8e5903ea003472a81031c9a05fc1479393001b02c406f80671b2a018c0048e491cb207d400690cf21ca42d40698e51075e103c009947081a7034c0048e491cb207d40338d9500c602c406f800d124a20e40078e5b036a00e401f8e4f052b094405880c7018603040338d9501660a8c34680371eae11dc72f90c51cb906d60048e491cb207d40338d9500c602c406f800d124a20e414a400f80ce365402081b4801b034c72c80091c9202c406180b3011a023c001800f1ca6397c0068e4f04a65dfc72d81b5107242942078dc11ca106d605880df00ce365405981b1058a01dc9cc82fe801b00340048e491cb206d472883af2a3e225480f9470836b02c472c81b51c9a4e640338d950006037c72b82b51cce1ddc03c8841115a45020dac0671b2a00340048e490162037c0bf8eec81a739640698e51036a003400183ad0012392414a883910ce51c214ac0671b2a06de1e480b0836b0eb40048e4903ea02c406f80671b2a018c4928839036e06d41628e5a836f02c406f80671b2a018c7309399020e39349518e54836b002472481f500ce365405880df018603040598d371cae0edc1e081b51c9e00fc89741b584a23b92069c00905163bba004c0b101be019c6ca8063016606c400481031c9a034c4678295036a47540c58c2f1cae398c72883bd0b02396472e81eb0666555a0dac29501a64294058800901be032406380671b2a34dc0da83ad0fc206dc728836d22ae394c1c68297066a0ccc7348e59208611143db90c70b12397214bc1b71ca2034c85281b5075a455c72980b100121f8414a81031c9a037c0338d9500c6498c1488e4f001e0ae4492956503ce378214ac0b1244e00220e5c6270c0506de71081b5801223840d880b302ea034c48880b10012040c72681071cc2037c06380671b2a06d472e85810b1a398c0e18e6503da4f6440183f50572113c03e8e4f1cb2108420f9262836b034c46780b10012040c72681071cc2037c0338d95016613ac9f19765096639a472f868d0d26399cbde8e53065a21540f68db11551034e00488e1107202c400481031c9a041c73080df00ce36548a38e630b0215f472e8e6509d607b488f812102ee0ccc72b8e371cb100260338d951caa002472e85810b1a398c73280d3107223ac0da8e6109da188c16288931cb506d605880df00ce365408291471c99034e0048e5d0b1a39942c08e6300ce365472a80d31ca202c406f8977110623bc0da8e6109da188c28d8521112638d49d887751e72399a0dac911001239742c68e650b02398c72a80d31ca20c9c0338d950162037c03181051c9a062c0f68625055a08ac72f8e5708a2115472c83bd2d12200c30185ff09f6171c73493370eb240ca004ce5501a6394419380091072233c85281b505c20a4c00b84b0836b002441c88cf1caa034c728832700ce02c485280b31cc2042427584ad002e0a441d691091cad00260338d950162037c05981b100121ae40ba400980ce365472a80d31ca202c406f80c3018202cc69b83ad0fc20024732858713ba01e488f8e4f00820a6412a8ee51cb5002619380671b2a02c427b812103da39349cc8e411ae600249388898824302c406f80671b2a018c64d82e102423982069c0b30362034c71081748243452c0018e4081a7395405880df018e030c06080671b2a02cc0d88d3702de034c72e85810b1216442c68e6304ba3994151938b0d1a12e43558e69006e399c27d832b0072) (q (ReplayFast.packedGroup 6 0x3d343f78f34853b0a7415087669b434eb43f34d9d8a1e1da26cac2a12c3535f61db84a29ae716c43214d378a0602ca5decbbd268134c6ae18ac69a4309cc3024d1f8b621912455c0ef11553476390836b2c59346e69d852b0c85346652c8fd1080d345e68b8d190e6e347268bc7290e5e345a665cd1b1a421c9c68f4ca38a063f0a4bcc1ed03d625e264dc5032ba24bdc08280b2929f253c3bc4c2f8e5e0a4260cd81b0f2923862b288e09783190489f4bbd8c86328c3224b278cb22aca564c599022a5a3255cc71d0d092aa678e8ef902fe381254dc2cd14b30d1c1514a198876103a0cbc539261215a402e84a3006611f423b85930b32082c0cb81752516517a50ac435142724845e34a11846a263a1e1c7190785283602384912f72027a4fac64d0f2e507438748ab91562ae24eec48d1971267e3678cf4931f0dd4235498789d64e8a4bdc1e9044925de0c3920692af061c8f84949830a5dc24a3c3b70cd64114010814a92575c54bfe87549243119c23297171025245e03896c691c30174b0c84a491b70084018814c917f2ff45fa848d17ed22ee4cf88bb025e04d453348bb952204b460f48b981ee02a2457c7292c0922661f783a2912b03f4a27489389ee18942568d2d0b5122463eb881490df065c88697fd02e9217e087885e90db13cc9c6486b9c8213aca62485ba5665d923e6c11b2c291d6e1f3829d086e5a92359c3e70d651d0e8bb96d3080d1d061f993468e7b4bc414381b68df70a1cb5746d780aa595235cc11703f6074235bcb150832158c603841519120fb4b6e46b594ea090479b46b385425752353c7492ab51a262fa93508d0f1424a4246738d9e3f6a30ec04701c607549c481c88c0b4bc434346038e360ba418f45ff8a2a1de2243c48709a9174e49488b128b219ca270c749102513263a3974a896b1c7c1b8879489631d349144461891a19c2227d78500b65e1a1efc38507be4c1a216c6e12e6d10ae1c283df2d4d10a613c9652881f0e14bc283db21e611921e9c5110c910f0621d925a87771874b4e43b78066008c0a54341868204bc0998ad286832cc40968c2286770cec593812d18310cee097813315910cb654d982485ff025c28393cc85c33c0c762817b1c590ade0fd97fe85675c4c1598e9b0312371a159c18302fa36d214fd39f09ad0a663d687b507a50a5e1b88464852b199ca8a429383f608fa148c6c90c9e5e7a147c7172602448c38642858b6a4c220dbc7210d1106d601f908e8363218409c41a58e363e5418d87252875058e38d82e90e2505761428149075104860fd96dd0213045c0e840d38f661eac1e840c38e4209f4adb40b589da07e449240b386964f42058c1dd217d019e19f878506f900e6078925e801f4f1c9e4952519e100363b1876b0a121c4a004cd971d8d001e01c8e5126de02cc1d680391ca2002472480671b2a003c726817f000e02f405880df1caa04241958325001a39a47298e5d034a3f4488a86c70d1a1ad472f929f293637e2059c0091c92019c6ca800f1c9a05fc00380b101be02cc72a83250652394c72c911f080620e48de8e4a816700e472880070012392405880b31ca645d484040b38166396401c8e51001239240338d95001e39340bf80b101be100c72590b322e102ce05881071cc200e472880091c92019c6ca800f1c9a05fc00380bd0172037c8598077107243546f540399cae001c1998e59066a39a405880c31e1a39841938e55001239240338d95001e39340bf80bd0172037c01c8e4f007e447441f8843110a23d405991e11cca189c80a8df7291d02ce00380091c92019c6ca800f1c9a05fc05880df0072393c88e883910ce02e40b14039800e0c9c15c8e54801f001c05881031caa0ca472c83251ca60cac73483271ca202f4007915b1071003e05881031caa001c1938e511cde44f2006c007065239641928e53065639a41938e511c2e3f7a003c0090162037c0338d95000e00e472e80d3001a4e6427684ef016a39947348e510af21bec72b8d311cb100360038067024202c4084800d1cbe393401c8e5d001239246ca80b31ca2003c41c8867214a4cdc34690e112b500360048e4900ce13d4279800c801f39340598e51001239240338d9502fe0484058810901a6001c01c8e5d01be01dc00780051cb63fbc34691032e5d02ce89e80091c92019c6ca817f0242395405880df223a20e444d815d0166394a0aec841115a20e446d81211caa034c00380391cba02c406f8fd11fbe1a343558e691cce1dcc9488359157211441788e592d12410440186ef0e79048606980070176002472480b101be031c0338d950362041c08188b91cc2393473484ed016a05fc7328e511cae47847228e5881a7001c1d680d31ca204842768e650072397405d80091c9202c406f80671b2a424c2bc93a08243002472480b100ce36547309399020e39344ab8e5481a70eb405d80091c9202c406f80671b2a370472780b5273239340bf9499223902d601c8e5d00ce365427684ef1cca39a435b84c88073002472480b100ce13ac27c84f71cc24e64006ce6902ba3992003c0071ca200340048e490162037c0338d9500c600e40bb817f1cae39341dd82a708ba4e640818e4f2d12395405a80d326320ff415a84e11cce39bc3bb883922b610a2069c00d000e394401c80b1001239240338d9502fe) (ReplayFast.packedGroup 6 0x1c9c6d04ef1815a01da777c1472b0d3bb613c82cc9dd707b41124db180e201bc0368db126293b5e20a89a09d9f01b403581b91f8a264a758c71f26093abe327935c9d5b17bc3214eab8e4e1de25b7c64f0d9219c23d0c7a12c4e2dba750c53b1fa53a6e20287b6942b10d46148a1494230fd45084e9587de4152740c727099b13343bc4bb98f762ee4aec444d889a5ff2495c92b2e2a556a73dc4db129939de2dc89be98e3024cad649c7938e3a340798e84938f03940738f8a83af271c00881d68bb317642838c708bab189c2ea421789de085a737c7e10b3239d43da8d7899f71ca467d4e578bde15c26bcd5152e09345646888c70929343603484f9219515262a880490929151e3db85490a8e00da630cfb30eea3e325ecc4ef0eea14825ebc10308be0df25e8cf531e8a1a5c7914bcf823654ea0cec5eb0a8250b43e98607033a165a5d5c8150c8a34dc3214b918f8a1c9c2728b73239a36844b697c7106203cc3bc4b738f8a2e424c4c34d13112da696f8e5702c52cce5b995a6931714943c8497f8832310a4b4c18323c9252e0fb97828e2b0ba483f4127839e15240934701aed24ae494046f3a01e5a3a304c0952add178e045917c8bab13a407882ad238d173e0709220899b136437944a7886a101a21ecb8f1fae58421e5d5ff259e30d21a5c0291bc10bb6599900e85332e6c5d241c580a6129a043c3cb14b102060e281ff01fa02042f98299201608fc0d9808706860d2c17683fb8a82165a1f5c00f0dda3ec2176c7ad0f56178c3ff870e853307149d942439f6a5dec7bc4081838a408c03583fb0336021c0668343069610f404087b105d902061fd81c5010e0d0c1a5843d048608e4baa80cd0366066c81190e903fe1bbc38787fb0e361c5c1f584cd0102173c305946281030334035829901025b222e7c06b010239ba266c1c5047217aca8e834706960d0c19e80db019a06cc87481ff083a01ac0408d1b2002003c376860b059e39bc1319063051209242668d0d1a29133600784cd1e7a2e9a266cbcf17ae2f6486d8bd087d71fd480183eb0f5e4cf221ec667099a1c52121c1c507f6021c07e81ff048610f421b834306965d541a3833d019a408c0d99325033643a420e86ef0b9e1ffc38d87170e021c540aa85d9266a175403581c52da2003c3768599059e5c04b2f86091f611756a8e868d2d1e0b0c24f86c707561754304cc932d56318482c897f12d243e45d545d59cf617547be8e8116d23ae22eac94b1f05173e1a1834b019a066c0358e770e1e1c442ea82ed8f6619a46bc40878336408c87480fd03fe1824121845f00d6602c043898b0f6a15242a3840d05da173a4c5c4cb0bce17a43ff850f0e1a1c443d982610cce049c2e7c081202d021e06e8e9b276a025c04398210ffe173c3d787b31315182607e81ff00d617ac3048e9487f703f40ff81c507f53a6e2188e9581ba4ed43da970c8c13132c3044e878682292c09a8a688e031ec438085e69cef0d2c1a192e1100135e60938081006d1d76277875c9a2b3e1c74a82f71f2534367c78e911af23e122d1cd0d0b463452737cc0b267935e607382f721ba35e43bb8fb48c1317ac30485e49cd319846bf4e67807a03a40c280769a2f023419290ce9997345c6654e65923a454cbb24921a8a610ec1ed89208a9f12342a784609cc71ebc3d986bc9c6f1f6423b8e370979398628a877c9cbf14e414285b51bee38b423b85689cbb1b844c64e5b931a2ffa72cc01d2fc5395e28484ce9cab09f41b78a97a596389c95e8320933b184c557412d933a2a5c59a812d184d394e0a78ddb02953946019802302a5393e0b8812696675b4473a419d8c8a06740fe8b329c9339244414e4d8b3631c42cc429985320d1c6d84e4b80be46ca724d0b5239d2a3681d8a1a86770cec546813514c1309629c9340966734ec11e8644952b14e47f8934094d729ac599812f025a3092535ca95149a04d45354e45ac3e3012720ceb12e763bd2199c65b0dd26002197c333065e3d7a71eca3b15da08845844e3bab462d2a71bc61b273538b609f8145006d361e0f38d869a6f041469b4e2b864e4db24a4c1e7129121be08a886e9c4f1c74ae64b4581e22d12711c1e9222128d60788a3486a71b641a940258f7a0092710c0e52f9d386e04697f29c2f03ecbae4e138bd65892608c717182126364c688b6923b13c448e481b89b2206a651c107194522560358894932b06b488346318c6226526d1c0971b45019e08380669c23203c7bf4e0f832a40b2705c3e1301937fe33097fa84af095cbe44dfb86e25ec26fcc03b241d37de2da97ee9be71f749a24def82fa5db26f6c1d32ec537ae38b974e88730f8c21c4de78e3e3bc26f0c5ed25dd377e38c924c9ac71f646b14ddd8e2e4a926edc5392fd1085e07782169bb301acb954dd78a0e3a1a405d0651015374e27796369ba316fc999498d931a591a6e7c43d2ad101f60c5807c9b97007c8e04b718f7e5b322a9c65d16e10e3e1c785529b8f13fc5e04d759aea0b526e2c0f72575370e02d905a9b0f038c6c34dc18296053c02e933a9b7b0bdcbf0429580da0254129811500b600dc1a1820925ae0ffc14a91d0840b08149bb4db5868a1c2496b4db381ca42f404e4db18f5a551a6d7c48d0b424c826d5c5a72b7a41a26d4d5cb0fd5369e1f08a1299375cdc64d84b48fdf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40b600d9666a057006cbd644b1803612c2495c01b125540a600d90b89dcb006c772501780365dfa0b2c01b02c902ce00d80b298e7006c639500380365b227f5c01b25e13f7e00d91689faf006cb904d39803634e27e3c01b2e293f1600d971c9f87006cbbc4fbf80365e8a3aac01b0ea93ee600d97169f2b006cbc54f5780363d5a7c9c01b1f8d3e3600d92389f17006cb604f8780365a127c1c01b2d5d3dfe00d96b69efb006cb344f5d8036597a605c01b181530ae00d8c2a92bb006c4ae4f4d803645fa7a1c01b289d3cb600d91509cb7006c9e74deb80364dda6f1c01b27a5374600d8dd09aab006c95f4c49803648d24eac01b246d263600d9180920f006c82440dd8036037201bc01b006d14f600d853c8e8311246d78449052204bc6048741082231244ea8bf50e3e19c436386cb1cb523de3a482e9120d17a620a8b088b971b1c365898d16191126097829111420e1c3df87d91d6217c430b85411aaa2054b1194290bd2100c6c4419d96261064602412f852204bc2248c7f0b6e45140ce87490b9631da224ce2f05223484097c29111ee31fc6438aed13da04bc2248a6e825f31dc24685a5025e156447d892d2cea3204365828c91ef23dc71744498036112247bcdb111ed241e48388109b63111c45048f78522346c47b96751b622a1c53b963b150136c668d8daf0b4a10445ff86cb0f8a369c5fa48f78f7e084c47b8bab882a28ea47bcd1b0522228420a871f1e622c4c58185eb0b4a1234583946729f62c3447d84c9131a24b4b078b0e8893184492d91450b7211243aa8525046e1922148c2910f5b31e43afc41516090a46148875f15da0f4cb2845cb9906172c63d47999342320a1e9c3d311411d7e71788a107a60a423a0c41117f50f4e1c3874085230a446d88799052236c41e98dea888f0e1c1f8934687a710545888b090b42378a148c01b228a1c9492d8449088e1844b1c8f2d0f5a2eac63f8c85190e27b449f8c7718aa31ec24687c711ee369c64185a50eb21d7c5378c8101ba0a4411b83d29757384c68d8eff228a1844b1c84150d9e2b6c58187c7091a250ca338bab161d3cb62cf8f4318fe32147968c869e8737ac2cf8d1b1dfe378e4978de29e5b24bc63b4eff882a2c42777c415161d36c668d8c7e970b33c465b89fd1b623352450c8a115da106c5c24eed9c5e3b3eb288aec9c5f1044714c4151585384e6438deb882a2c4a6f1c415160536be2088c049a3710545854a0b891a2c0a4a9c9530bfd264e3ed8a208a631b3c3f2853112da083c4188469069a57d23d6c5eb0c161eb2497c6cf14151eb64c98d1b0f5a384a3cccc77190e5a8449f867118f911863cd84608ce312346d787970f3224bc3384db18a2a3ee26d3cbc32b3135ce2d28a0a9a431bacabf4c6d88322ff2604c41117f92eae3ac8b0c9443006c21d8da694331f6c50c495998d61b3c636493f990a1b3c6434907a49625646f548f789824cba270c01b0e2e1d243c6891f2492471438692370f5613822e5c4c1091a14d451086c71e5a167ca7d88fb11ee24fc48396832aee172a510c48d098246fcabb932e9243006c3ed8920943b408c23540618b0a0182505cbc32bd928163eb8efe815702aca1f805707852806094931893fb3314b3b8cde93f327443db49e9872a0e1c0a549e3843a29f24e8c01b1f7d264e00d860b280a2eac4c949c5827a26424d0c7592e95264e30588109323006cb3e49598cce2f2248fc7172ea519f65e387a30f5a10d444888172ad630242f58e290bc118de3ec81552db65142038c9590bfd01b600d8d2080c31d64a31401b93d2006c1fb801b285a006c03085f3140a27a4038806d0fa616742a08a010bea4b9451045cf8d9250f219ac3350b9d14de237849086b70af480d4287858e406a0dcc2870e425b0a00dc01b13d226841b589c481a30fbc11c846680df1eec31d401bab0e006c06889e907da4e74235406b850e0c82013c8312f061de200dc1b901a2503c50e81b901a217bc4f4806f00d6009c00d835b0b3e192c11c814b13264c1416a82cd0cfa247c61289910dd90d6e0dc80d10bde35cc06881b90a6e098c4f4807100de01ac013801b13263d340a58de31dda0a0431b907714163e347cf8e2f1f523dd44e390f1064e13ac1ad499393d2009c00d94128a6f27a4037806b004e006ca0982cc81a327a477781b9132614dc76780d12971264e50e81b90a6e04a4502806f00d6264c16a82cd0b4e1b1c1318db113c62e3c4b388b12c2e274477689a1138b106c4e241b99eba06e4013801b13f205342dc8f4293f328747ae81b900de01ac502974313fa0b54166828129521b1c50589e30f8e36bc4fc4f5d93d23bbe1f6958683732874037806d00d63bbc5028f7f037e06e42cf820f13420b543638db113c61f1c29885f31eba0e947be4db193d201bc036961b294236c420e973f14413dfe777806d00d6171415989929ddf26847778f7d88322742777c9e900e201b41d2846b0f6a1ebc6cd45378b6a3bbc29b4f5d80e201b49f84f538e361c3a116c5a5025e153a113c22d015a089a187c30f26313bb64f4806f00d60dac7764f4d8b7e3d0e4f4806d00d608e40e04f39870e129a79ac5eb26713c8e2f6931e9e1f1c9c9dd4f0d89d612b2781c3511de71b347794efd8b8e133a77ac5c703913b5e13c931893d33b5c4f44ef38f8a) (q (ReplayFast.packedGroup 6 0x23dc49584190e3e1a9c13187d91ac60c84b368d5482433a54090492b86e21c7c58690f104c624ac07b832091ef06d421a9781025e1ef4798871f2fca30a45858ccf1ac624ac97289bd046a17cc25a8a7f0d8e36aa448cbff0b97105c5cf43d387ea326a187c0f708d109d613a8c871b5e09d418789ed150d09d613a830f14de2bb44f6965084eb38bc1e9830f1142084c1c381b5025e1ef438f815d1756051c98c945504c609d429e841521e2172c56d8b0d0f8e1f5c87b8fe287a70c3c53f89ed18110c3e18783d3082a321a1e9c3d3061e2244b2843d3861e05dc1e98241036a04bc4488c7d0436169c45088f70bda3ac247bcc7b0f7a0e1c6b187d911423ac463b88f719062fb42608f470ac63b5a448c415061d0f4e09785ef061e06d43de83d31e622bea1e9c12f0bde06d475888a0861f0f4c1878177036a04bc3de8b1316162bb43cc82411c7a2c244488adb1fca104c4b78aab12463ac4316862f070e17cc5819465161a519c87887d90a72588c26c8263102250a47a385632631224644886c70d962c341ee874f28ca0a8435f85791e6d22463f5896f2e9a58e21e9ce2f15d906d60da83d30a631f3c1fb8a1487a70f4c0da812f0a623a540ce889106ab0d54588489191222e6421a83f5259924863ed83e31425224636789a51586105c21a8aab12962c343eb83f5142514c62988b11036a10640908c028a6306d42988419124210d452d83d31c8a30145cc812f141e22442f98dab27ee2fea507c1b507a639146028bff0d4e098c228836b1722264ea818c00924304840da46099e7e204a090c609024114c61e995a5162606d44908ac3082e2aac21a894b161a1f5c4489723102617cc392850f086a2694589899306d611a4ac880dd04761e64298494b88a243c41318b9106d6540c587492187a656944d28b13036a248456d87c70fce259c49d84351e72551416c96db12961f5c40987250eb25814587494b95b656943768fd107da3c221e9ccdf161631b466e8b0b141e06d409787bd07a6259c49d841b173a10d41c38f3902ba0b6417482e719b614f461a8cd90fae204cb1887b687a7283c4908c65025e0f4c74a8a7e87a704bc7f293f7199d06d60da8aed2ca20f4cb0981b515da59440979057036a31fc49f8c8715da279c4f583d3025e29bc9fb824118fa086c2d38dab0fd63d4479b841b12de0b0416382b510e6248c98c8f291e4218bc0948327129606320dace2f036a27b682b812e86ab106460141b587a606d4b098e2e836b0c3c1e984151a36090458895a51c7a1e6479b8f510dda0b0415a82c705961a3478d8f211e5237c4193824b06aa06d23f7c53920591e665898a3b0b4e2c222e0d61d19bd1576bdd8dc087a704bc1e98c7f0aba17045378aed0b7a31f410d8f9908322f7caed8c7d190a31dc29385150fdd1576642893f190e2bb42cf87eb12ce24a42ae841911422f7c0a3931904c643c4a03879919011576643859f0fd625bc4918aed14de157463e821b0fa231da2aecc870b3e1fac2f7896d1062259c49d892915da27b43de8419114220045ef871b1dae0e1c63b8c830aba05240a0865128ae3a047ef8c8087a736c41e98e2e9b6310547fc8db11c5d3fe6589859f1a3656943f5896f12462c4409793f7161238f43e88b029fbf1f5c81987b69f97031c1a4808505a13e662e085bd04813e5e06480d9047933266648e8b9d16136c26c8e889d173e5c26f8e8a99933a347d284dd1f3132f61928f5e9833087c83e4be78b66516a5f1cb811bc12ea6b5e91d0900f0b4c167805324651a9e60290f117fd0c3e9fb812f825e10d4614830f07ee40d2253d53722cd0c3e0978435094e201c187812f17521a9a253c30f025e1f6450a84a707de2f1e97a8bf6894f04bc1879673198a32f466186cf0b8a365c3f5896f1246129a353cb0502422f8a253ccbb198604bc65485270a2a55b47e585f31ff22f1a187c12f086a30a418787d92ce6358c35392e52ab65ff449589070c2e11a411a81050b8a332421a8c29183212d43fd8be717aa07441ca84a6999310d4614899312565ff46b1890708d203dc11a92e50c2e1f6450a955b0d4e0b046f38be72db6176c0e885990066543a4e7c8db075124ae6b1892a861f04bc5d4830f139e365a298cb1116122b6c3e38530861f04bc18789cf8fb20fd450a474188322c0a33ecc4f17f90c3e5d4812f086a17143ec92e52ab65ff42f98617199217c433e8741086a1efc79c9545260a2f54084830e8e83053c3a04121886a0fb4090980b17e6273c1ba823e9993332466f4ecf86ea3f7a664ccdd199e32bc66485150a6a4bf481e84c10f8a336c5028cd8975359cc0974b9988322ea24ffcb9915851eb611d80dc8e83127ca9b8ed1083222fa33ecb13162224bc58146098242182c33e4121886a55141f6812117e511261c387bf13fe0fc480d96dd04c609fc138813d21e21f348168cbe852303e4054412f8f5a04bc2248ece825f38bc1488d21025e1124bbe87408037006c3044c71803631c2737c01b1cdd151e00d8546942b006c50a4d79803635e25dcc01b1771397e00d8e5e9b87006c6e14e2d803638b281ac01b20a534de00d8d36840b006c1024a138036284a60cc01b1831326e00d8c9a956f006c55b46fb80361bea302c01b0c091cf600d873c85ff006c17f47cd80361f32819c01b2a25) (ReplayFast.packedGroup 6 0x1b1c35487df05421afc25d8e6310a201fcb3a8c0714521bcc2c083d908861aa400c86c7156e1e4c292844101b91bce36387df0542272c6f986bf097613449428e6318825a3c3d88c010d6600644ce86f31aa62adc292878f2d021c7c1de8fb717c22f92514c85100fe1acc5148c4b17f528a62cf807f0d661b1c1508df310a22d843d28bf680ff1acc36382a11be601fc2cf841114de169c2d28c7d18f21e966ed8c6080ff1aa403f8445116d01fe35486b3072e1b1c1508df30fbe272c2088c890f8629bc03f8a291cc61afc25d8c4109a24a1463d906b0f4a31e2514c397082201fc35486b314de32243e186c7054237cc3ef89cb003228a463d906b18f21ef429c8ddb0b6230947bf9559205928a63a884d1250901fe64486a90d661b1c3ef82a113961f8c63e807f1cc61afc6208a290b8a16041ec841d2b7617d41a58c7a94531f7c15086a90d8e01fc73186bf188212ecb4787b118fa272c00c8aaf156e1e4c2888bcd145231ea5e6c7c30bea40f2514c7fb0f6228a23fdc7ff0f1d01fe63e86a90d6641744b28fd50f861f8c3928809106e379420e85f318f601fc5e685c480ff15043a886c7054237cc3ef89cb0032165c5578ab70ff63dfc1dc807e8f4b16c43d24c6d8d8e37cc3ef89cb09a24a141c698132bee1022632cddb0b6231862518c24988317cc2c697448f4b0a8436386bf09765a3c3d287b11be61f7c00c8597155e05c455b903317964c3c6e18e0f05a12fb63d885892dd91ff693e93168ff7150497f927d0ff61ff43ca964b0bc12fa66e1856e979b1b1c15087df13960d2a5e5c05f209901fe3a987510542006436383cf02e6037455b807f0fd91ad660383dd0d692e8e10680dc8d531f8c354800e973b10546424afd88322bf2354cb9d0d521f8c722885187ba21425cec4190d521b3c71d4b9ba8a6143caae4adb8a1e0cfc06e4ab3882a325a529c38d085e57e4af849e59b16236c0b88e6e93c3050401b499f87c20dd4231498f885e119a4bfc419188d059e1c8816692430a846f948b38876248244cc42f07c2242a354c89916961aa4214841b17991aa644c86a8915f0ca405a489996161b3444c83dd0852214420d8bca91331b3444c842f07c2242c20c8c409133105420c8be890a3406c13f84290f7e0e3400c86c70fbe0a841ea8dcb132240cc93996ec8f3b04541ea479b9eba5e12354c97f1695107e62a841117b5009620f8025133e003c3548e450d9e1cce20c8b108d53006409ec3ed2dba0e1c818827104fe5e443df87cd0d4e40b43308141027a046a353c7cd1565114e2a1902c88935a4c5d14025804a22bc4a543eb8476263a08dc38720620fb413f90392dba045c0a64025915e0094068cba308362c42012c453115e267c20f80d10a4e0e1c3e1903104c643c47f1864d023600941d9cb0d08362e7a08dc7c3070e40c41318fe30f360fb4b6e812904fe1efc08d83b311321c941f58fb108922e6a1f5c2bd07d60a64224c41b13d90fae6308fa88767167c9d4844882370534b5885c502360fac7d88fa9057a1a7c63040d1836a114c3538965116622bc4cf841f13c2226439a872f0e66084c1c387c320620fb413f827104c64efc7f184890c9a1e74329865501a21aa42f7853d0b6215a2068c3ed0f860344a138239083a0aec15e8f3d07660ec47188f3b03ee03a442846a9adba1efc0a681172d36551420e83b11e0a2b6c3548a5308361f7458646a99f6227943548f9e95b7167c3ee89e493c32dec20d8ada915f22bc588841f08325e4460148af973a107c2288453133e06d4353896d106227844b28fd512ce24ec49482f1115e2c3c20c9791180127de10d87d0915f1f0c39496651286501c457933f2d0657d43bc84ed049a109c07984d913ee53ba5cec99f036a114c353896d1062107c5f6841f08a6267c0da86a7173a5e445de4bed85d25d2c0d287252bea3f6c1a6841d0e2a11a45e9c05723352ef6586841917fd2e764b6883112ce24a4397934d131257d25ccce47160741d474b49e5997e24bc65849e198d627844f28b032bea3f6cad88779065203cc950499f933e107a4eec3f5284d267e47b8b0b08325e445fe493f87ea374244cc3ed2e65114e0da84532bce301a229c1b5083e33846378cf3133e1a9c229889919d20e1c3e3893f1fc61934012493f870e597244cc38712ce24a449f4453836a331c679838718de1f1c670841f08a62a2444c826313ba4efa49fd65d2699114e66385a5125e32e220fceed08a61f1c5ce841f18fe24fc64288a121f2259c49d8b99083a4b6c16c82e9115e320a20fcd1b083e1054ad2441f88a62e7477f841f1fb61c943978729082610545558b0d2e962c3a5cec1b5162a10546444b99a1f225947ea8fdb2b5e4cfc3928c812e96320a5c8c17917a52566330802488a706d46378c6b18ca25643e18c5508262dec58184531b412c0e392872f0e52319cba58c6895db1d1c9884a138b623092507c5ef0a72503c2d88bbc93ff181c1fd49edaae62c124cfc1b519c2267c67946a78fce43e43e38c6e836b06d409087cf2c1a1a9a4ded5f707b124ae939901c8d4f06d40908d211dd904be21a87db28a624acaae41218d4e09d40978121033924ae5ea93548d4f1a9c495894b973227fa495c275024204ba47bcb9d08362c2a353c12f036a09d409084352f0256441b888b71852))) (q (ReplayFast.packedGroup 6 0x28ea0d7c3c5074e01fc3f181af004a0fbc1e995b887df307420c8b2a87a741744b3871f12de248c47c87dd0fc600643639737096a326c39287510ea6144422d9469106e5e044ed85f3041e04147e2917b046618bc2e283fb1a1d06be1e283a7178e01fc82e896712760f4c3f1802506de1c7c36383ef035e41744b388f90f8629bc5ef81330f3e19bca0043efa0ba25bc491896712760dbc38f80190d8e5cdc25a8c9b0e4a1d443a9851108b65e047ca820f020a0b64317874f2c0a334a1e9c07f0fc600941b7871f00321b1c634841f2e6e12d464d87250ea6116cb0282d91f290f161d3807f0fc6009477680190d8e0f4a0d7c1af08790e9e1d3894a87773d7498c43a7803204f4450436786ce065a1c7c3ef08663e3411a8f7c853b0aa415f83d4850754b4542425bad36053203fc7fd00fe1ccc3ed828304b614e43dd80190d8e19641c796ad0d690a0e141876100fe096e12d844318650a0e3b0807f0e661f6c3f180190d8e1c742268d6308962adc14180dd0f1e12a489f8757074e4c2c71b9317101e267c14e827d0df10a7625481010e3a2ddc6cc8c6107ce171212dc07f0032248412d85391442127424d8f7f28be3fac63685611ad61ccc12d83bb0d8e01fc4488a210032127424d8f7f28be19ec4908bb3053a20aa1ddc25b0a7201fc510849d0032126c7bf945f1fd62484636856116b1096e399967904b50a0e00c86c71ac634e455b85250951096e510807f12420e5c12d8283077609f43ad43bb80fe1b1c1e296fd00b20eea1e2cacb00fd0eee3f185c500fe1ccc3ed80190d8e1a145f081730eb60c841b0836d01ba111430d8814853b0f845cd843b2ab60a7440343b98a8a31b2141ca2100fe1ccc3dd87e300320ee413e828304e619ec6bc87b51efe11dc98b83bb0c360f1441543b984b624841cb807f0e661b1c1dc8acb8e421d6a1dcc16f07ce1a1422296f684b7288449087330fb601fc3dd87e300321b1c38e844d1ac6112c5be8ab701ba40ec2548101159617146308b771dca096c1dc82d496ef36641df82d095971ccc6b1844d0032112c06e807f0e3a1b1c98587e31242288471b9317156e1e3c40784a9227e267c1f38d9904fa20aa510c7330fb600645658a2100fe1c844154acb80fe1b1c34586830f66197400c8cdb0e661f6c0b884452e0d1d5e3ed80190d8e1c742268d632596122c8258ab70f6619747f5878f2d9605c4ae7880f2e0d112e22587572901248639987db00fe1eec00c86c70cb25ab43b08539071e1ad635a930d12422fa235ac49b0d691d8603f87bb0e661964b5680190d8e22441508b77018637cc3b08cdb261a48ec1778aca8ed3184432347338e661ff403f84430ed230ce6198c028e671ccc36687fd00fe1da463d47338ffa1cca5d9c5b520de2ecc3ff96fe98f710645864a9d953a340c2d38a9291231f843dd80190d8e1c64aa78ddf18f62df41c68ee48eb711243668890878b0f9c00c86c70eb603740418375046a267c1e282d497970e34a2e47698fc21eec00c86c70cb20a845bb94a31be612ecb568c9719b2336c38c8bcb0ed1336e1418273006d2f2e19f930d17963f2a66cc0190d8e56dc5be8283006d325e36387e10542528c25d8b7700320f9cb52902b1b920a0caa74c878a7a321a3cfc7e912ce23e4458879f073501ae390806a97d31eec00c86c70d061ffc5f446b58cb2127435a46fb86961bea643ce2d25d532163068646933b14e42d8899c8ffb01fc38e86c71caa01fc38e83a70df2006436383e106ee5e54b3087fd09513206292852324b931ee3dd865b2d5931de106861e88870a04b29416b82d6110c1e743a78d8e2df400c83dd070a0a047f98685074e19741a5971e98c31c749858be10b32122c23b8c6098db1f84b854c618e3a122c9128684976714e45d996d12fd900a69d7802898970d8c18e445b883a116c0d78fd898831eec00c86c71fd63b942454bed842a00643638be5ae6e12d469b829697c319741764b8d86ee12a25b0d0452d351aa682296ac80ff1aa403f84112b2a10a49e04aaf86de540a354c07f0d5231fa54cca990b422a3a514c41b171901fe03f86cb0d5227866408415161921463f087bd25f637dc93996d08d531aa4404c42f2cc11ff669b846a8fdb14e42ce474f80321b1cb9b87250ea63f6406e841d04665e0229dc7bd0a761eda379c04f0add1ad63de853d2005110602a83208847110422180dc8843063c7a6434b829227820cbcb6117ed063ebee856a824354cc29293fd1a7501fe35486c705421acc03f83e106ee0b3c3f68d3508d501fe35486b30d8e0a843ef89cb0d1a1f8c00c807f10a22f7c5148a5b0de62fec11081210e4a1d3c3a88c0720ba3f6441b896f083a108c21085f310e6248c1c6802930260d2c0ab817317da17143fe818f156e18bc6ad8d691b1a03ac6e641218d52214403f86f317f61acc52d8a2917be1b1c3ef82a11396006473186bf02420d2c2bc95271882301c72e87ff032d0d2e1109465180e41744b7892306964c9c5fc412185421b1c35f8e6310a201fc51487df0fc61ad46208121180d1ad635486b30de61f8c2e2885100fe0a8436386bf09765a3c3d88a5b17be2fec1108a290032519455786b5156e41743c9896f0a2253aa379ca2900fe1aa442882a12cea301c3e1905d12ca3f5437987250ea2202420e8c6c8de7) (q (ReplayFast.packedGroup 6 0x154e39087450fca259c47c87e30aa660047f987b309124c6c094805d2b8220cc7f5862f9916156608b89830795154e1408c790b8a0e2c99481b7058e1ec43d987ab17be01ac98d8ac900aa04542a9438b8e421d142448559025250d498d82c70f5e0e2c0358059122d18b622d8721031a1d1414086fb093a126c7c1856726090d063e3818d08b60a045f984892a6a1ecc0d78a910c5a0d0422cc45928c118b60c6845b05022fcc24495350f6606bc54883410f8e2bbc22cc3a9025257021a0c2812a6a1b9c38e8b7d0f6619741d482130695063637c845901a21f1c3f2896d1262063422d428b9d0e0d04549418d8fc609f4061818d07fa105420888e305162b4a22cc6f901a2116c3f1827d018606343e387e512da24c41fe8be115f9109e5008558875f30d464842f58f8e323c64689ef13e2322cb3d95b51776109c5f697831d55093e32b83cb0d36093c17a42f38fd21f6c1f7404b80961c9c5b98eab0d3209344469768832332743ed8ca4831b0ff45f4415b844206340c8862f0c5a056c07684ed05e61a7434c83af1ba6116222dc45b114206bc0688bf90f8e1f9452ac41514a9267e5af899f16a12fe63e38c7f01a21f940da802501a225b40d7836f0e3e5ce4b7d8c8888b7252c0688c2508b630221e2c7dd0a7216c41e2445b8f8e1f944b389290fc60ff4a03826308b6501c1318bf8984b034461280d10fc630cc22dc02506de1c7c370845a98671f8c1fe8bf9184b098c3e38fe118fd2fe60128be986de1c7c5f44afd95fa2fba548c6e70d6d2a3e1d5932902521224ae04a5592ca3f544b3893b036a2c543ed8b0c894f54dc2538ac2911b09a444688d6913b2a4454986571e1e2dcc7798a5505b20d346ac8a8b0e423a04a2b8a8e85eb0bd444e4bf38dce4b2a553c41508262a9a5f6c6570e725d225f4c31b06423f44bd94be191c60a2e32b8b730e4e3bcc16c869b069a0c6414597b28df7511439e81b70f66057213bd4370e425bfc13b868b093a1bea538c41918012916522962114e232525cdc0db17352e4e0708b9291230e1c44847618bd61d823abc6e70ead2f7e32c8be08ce316843384bd981e62f6254ac5b115292dde0708dbc839713b40e54b4781e22dda4cec0f1168d261e07489868c77267431d4bd78c2639da5eac33d17ad0d4e1a98fd6978f06d46704bb988062f525d9c7e12055287e2748a1e8ebb0cac3ae4b9b819e3f0a5c9c04724ad244e0f989129713010442d485f8312217a5c3c0ef1ff500e60f68038839707b40e54b8389ee472a5bcc71b1ac12dde275922c968f07b4bfa4b41811e5dd239ed4370e792bde6148c72948b2bdc5228221167904f6109813c95e331e42d28a6e8fbf1f7cb2941af914209e498c81af0852030c012c7e300492b6656c841b16f12bbe5c4841b15e12b465688aef08362e1a568c413082a2ab20d7c71f0dc20dbc0d74acb81a22c7c6d38b2e957317148074ab393822b4254cc213070e5b740a084a8952f198cab347df870a1f7c1ee82a107aa1efc0b896571eb928a61a58f5d0755273e01b80dd046220524e2c3f11f162712419ca21139e2a7441995be94432cc420a8c8c939f2acc5a0443d8e5210f24e2cfbf006226424cfc73708790c4e189935691230fc44e296dc8d9b22443668b469243086c97987d091ef54749db489196a21b2c5a5483786d62772415d25b25d2451240ac1c3022a07023fec3271e95179e61b85a1183917960e685e70bca1ed474145e7839a179a137c02104de5cd23f7cbf3301656448a747a5821240e2196c32d0d961e9233ecd0b0b42344a1f7c3ef0cf91fa63f48ab508262be23f4c41514510e5662d841515c9049e1ca81268fb70e1c5c147a599fa2a623cfc37705ae0b543b2834708c90e2e3da838b2d191d861198c8487df10541f7467d9602106c5c943ef88262af21d3c5a5165106e606b82ef03710a0e1c489ce837310cc96d4197882e2a9a068c7e300321b1c0cb867d0ec2003c1f787c701a21c8413b81b930023fcc1f887b30cba1224141931b02520d2c1d385a52b8103463b0879f0d9a03423cfc19707651d8633e879f032e1d84363828115721ecc83888a08f3f19f40cb876107661b2c47b476180fe1b1c35bc71f1b1209e41b78fd106420b4416783f120e919f60cb867d1866106435b475b82d22f823a7cc4b063519f64a5871f032e1b1c5de86cb06de1d3c33e47578e3e39523a7c27d152d1cce7c684688d6f2c343668b1087df01fc63386cd18d50e9e65f86cd1985065e1f783a7032e0e1c0ae801904f2511425443ef874e030c363807f032e0e9c0da87e3004a1c7cbf287bd1dda243c1b89737096a2fb479896b90ea244fcabc80fb2f0243b418e83ff07de1ef43ee853924fa164a35ac4c117f11abe32c87dd0a7216c46ed8c2509362ee2353d46d18e9116e22d83208c77184c50744a98f7a1fba22dc3fd20ea0b5a226c0fb06c5112e716828487df167c22d86b6878b503c3d284b91591065e0cb80c31142252caa98197836a065a0d7c3210dae1e520cbc1af032e1efc1d387dd00fe1f8c00c86c7004a1c7c1c3827906de362498c832105ce015483a87cd0d4e0b4435886af15921e4c31d85c4835f0e9c2238197878a065c6638c071512338403f8c6f0f8e04cc2d287e90f3e259c33788f92801065e1e281af032e4bd42d283d38832) (ReplayFast.packedGroup 6 0xfb40ff839f050209c43768d1905a907fe1f685e882875e641bb814283730e143df85c513c9060e3ee90330d89050e1f687bf08d611940c1823502864014bc29787089e0e14215816f086e06ac12881b9019e0a8415596b90ffe1c3a0a1c3ed030611ac11a846503fe084c1c3838f2dba406c0a181ab212a094419a84b713890cd62ca8e750a1e18546088b6d0f49094690196b50b29060e1f68465085e060c1f682510fb65b72128c3ed08d611940ff81830b8a08fc06f80c1204e44fc2a98d550ede11443df83870fde5b7480d805b0282158c54c8eb126721db43b2903925ae1ae41388a290fd211b412883350aae39fc6fc8841115a0d747108f608aaf0c9c1ae88a9107a4a9c6fc80411d110cd619a8e7d1eca3d9c210c03b10d50cd67c88f89066a3a12128c557296e38741ae88a721b236947158e1483070fb4232842f030506e63f083d504a239bc3e682ab24e63614b65418387da406c14083ed2036098c232846b03fe5b748e8805b0fde0e1c11f80c1204e44fc2a98d55083a1efc09e879f2f220aac13886c70f9a1a2499c811b0eda40e40dc81410ad210842e38be31dca12247f685f30f82060c2e087990cee249c7ea841b10162e9a0c1c88d030629fc5418b8b150d22366d68e431c7e38e426d8e648d130fb4b6e87ff0d12159c24f468987da11ac813913f0f221c9423281ff047e0304b6e901b00b609c409e879f0d8e5e443f783870aa6355420e820f0d12365c0a68117081a36d46648cb720e632e2344c72507da5b7480d805b0f9a47443f7838702824cec0e8957b081a1f046da8689199232dc53b85a719591a26664868890e729ec54485f514f920ce3258ef70c891fa62bc962f1bc11f6e2b297268f631974a44417f9c8206140bf8e9c8f0f4514281882a8efb198422946f5893e1bd23afc4d91959114e7ac8453006d1d5699b948926011a266568cb90d1232aa3a2cd331a8a3b3239ec7b10f661eac32e8bdf07522ea4564470fa6725aca37dc1bd20e91bd6012852717091a766788cb70a2a3352316d73b1ba906e61c38939037204221b9c62d04290d1eb3f823306ee57bc13887bf068e0e1c7c382ab14b20dcc3c94459aee6147a213c459084d1a660da86988aaf155c70141838d361a740c18f011cd60cd4785469d9d1e3e7c19a8fb28d373dd40c18ef88d27478c89780e11d191a4634d86910d263e8a34dcf6f0d1e3dea34cccb9196a32c42e78cae8a9f00942a7400d801a1c3a32bc6e108c1193e11d87548c5f1e1c7fb91aa8c5b50545f245e987460e24230455981c6426a17dcf551cfe0bec7af45579c0e367c7068e091c020bdc3804553818e035c11f45478f7e084c1c38546860f0c1c9a9454f9626106c5d2453f807a00ec0034459aa62116228bc0e90455118654d846488b71ca44a7445999ca33ca21ec727111d091e1d183a500b6091a213cceb19dd107e364864f0a9d104e7f583cb9efe517a1d7d3672066400a1cac1b5180d0e4e2308556871714542ff87d12ada1df4315832b03da42721a0c09501220c7a17ac7212fc9012e4508eed088e012a0efc1df0fa10b9e1c982e7035f10344e08108809722840258bab14dd012e0d7804b0b4a1d7c0d78af1009506be17a85ef1dda1efc99882f50bde06bc77642f58096169c2f4804b0b4e31f20d7c7bf035d0bce52f85a114c506be798802482b749f42ce404b82b6012cad48c5c8097056c1a080d102b60bd417981af04f2012c390838b072a105457483cb25ce3bca1c5cc5b18be57fc39383cb12da0b64418943b0635012e0ad82f505e606bc068839705e2012c62c8c5b18be19443e295ff1716259c4b6893b10623a0462b4341954e2b62025c7eb12ce25b44948931106210541ca8ae315d21f1432b8b6f00964d3217ac2f3035e056c0688a9118aa29543f542f382b6107a0c6c7292cf656d45dd96630ef1056e0c6815b1ddd0a1e237886a849f2b2c5a4419196c205320c6cc8302b71f1c068845b031a06bc14083410fca259c4b688f9126220c40ad824f0322518429f87e9070e4c6432b94411d561c9c22c812909b21a644ed8e64849f056c06887c706821f944b28fd512da20c44b3893b031a06bc0c88413082a14fc3f48ad105e63aac9fb8515156106461a0818d02b603443e387e512da20c449881af0f8e14fc3f48ad11d563bcc3938517049d056e06887c706821f9422d818d0e4206444b3862d0e8a24ec47c81af082a056c14398011fe61ecc244931b02520174ae08feb1442156459642878e420a040d78287265206dc163864d1ab20b6437a8725228a267c21e8c3516a90a1e14081af09120a1c4cf843d084e2cd20adc4150e420bc43e387e512e223044b7892310e625b4418893112ce24ec49482f530023fcc32687b309124c6c09488332b82227459689ad13562ca4781815a85eb1c843a287e512ce23e414087e30b8a2c14547838b058e06dc03587b317be4c6c08a80551fd50646316845b0e4206343a280d10f8e0d043f289651faa25b4418893112ce24ec47c81af0aa60644c008ff30f66122498d812900ba57047f5862f1441064639082f1050206bc068869b265206dc163864d0f6601ac6ac931b00aa0b64094873d0dea045c39293b3228a0bd40c889db075d1a6e1788281035e03442448287084e0bd2143c2811056032495d828700d5)))) (q (q (ReplayFast.packedGroup 6 0xba417184350c1211a43d58dc5036d0d566008b731176307c4ed8c2c85eb0b9c1f687212a5e54741b580c31a3a3f4416886e700c20d5417383ed0e4254bca8e836b018634747e882d10dce0bd416683f505b2018413b87e3081e10a422084190f31110616c842905e211442208c53083210f6584843d163e2dcc58e443d8fd625bc491896d1062259c472851509c617fc3e8956d1df618ac195843d03da03bc4da907c8883373c21a87d90c1110a66008b7317fd103e17383ed05d23472206c7bb2685102602984a087e70e9c56243f1acd6294420d8a3887db01844a543dd94e22c7a1ddcb7f15890e9e20d8b66873b17c438c931c86cb106459243478a0616c2189c69711750b9e02583c311420ad65bc80590c050a963dd955e854708c411b84b084a3168412842838d4a166c9804281937a102213fca850b4a330a13cccc70b4a2a22116c22d0b4a1e5c6d342778d8e553c0684271a30606ba110d33729121c42109cfd32bee165a0d7c25524f5056e02b8312824f290c2d383a680e314f4975406b80e21f42030c06b04261f7c035844f00c20fccab1406180c21efc0358387089e2a5c30b8127081a35c4a8697a0824f113c11087bf070e1504b11861700d61f5c10996db039e049c0ad83ed15710186035844f035e018406181b480c30e1c3df806b152e08843eb8213081e19843ac969b0f6e26440309607056a54120adc7d7228a18440ad422180d61f5c1c382130f7e0fc4223889106ca406cb6e80350cc617042a3854e824f4c6413f8271042601ac2a38663024d06be065931904f21a220c8c5412c4501ae035834682371424408406b87ba0fc4214838704f24c6414084a9089e1f643df806b0c2e15041fd839d0b3a588c3f49273050619aa035c42905460f741f88279263201ac1f985a30322046c390844083230fcc15285a301960fc4035842904f24c641c3821307ba0b9c68c8191035e0b8c25482a30502113c3ec87bf04ee05041dd92730fda149c007861b0ece088464f855717a1088635082210d31168e06583f100d610a413c9319070e084c1ee82e71a32064415184a9089e4fdc3c387692e4e1ffc7f981b4895312a4214440f8b46308446d854e873b0e7413c806b081d1106b938ff2881f1efc390980104ee3fcc3d59728854701ac1ee86b6832306bc7cb86b90812378c44a82d0824f4c640938f5c82930084151406b8852103c31782c705820f7422783f10f7e1f640a4806b0dce1c7c220819080d70fcc376862f081e10a40a482c705820f7422783f107e601acb938055014e06dc064873d105617120a4c3dd089e1f641ce87bf0a72588c0a48eb110de158c0a182ec829305040a487bf073a0f7422785392c4618b4a1b8fea8d43243420a8b5316462d745a187270a2a3d3a34cc41514991a2615293c28c5f0b0421482c72a0518b61f986ec88530a941f980cb27850a9615280cb0852012c254c2790952183e5bc80550c0512a676b82a486f30de425445e98eb245122e0c6670fae1d64939960705561aea153c2c1054e37fa110c22104322d0a10dc21b0aae08845a144a9ad76262a227c2a50196113c1a383f3095116c628786428b4706bc130854f9272153c084455794e6086c57f454f81ae0bbc4e0453599da32dc2608ccc896f1b043bd444f870e032c13c82e9089e540a146c48d0a6a582414644a98096384a235d33723be1c32229d40f093d113e1b08ab2888733ec67b440f85824c6210ec21d149905fe0bf862d1b710eee109834b07750fb60a484a887bf1db43c843d1a3b20aec1e843d5960a282c58543d18a4a1e5206dc0db209d0eae06380c90ed50e8e19f837c871f33a467a86cb178d0e266ae831a86cb09fc9ee421b8436086464c421d953e0874539435b93c629ba1a3d71b05490cd6a1885c4854b032c4504281adb6474c204425b83ee3c52128c5a51541091e2d18aa283ff132c94941b993b62cda065c3ed2dba032c80d82bb1439050e9398598827b03ac5c4411b9b2e171437a40d5a84a32ea065c11b07da035408d87e10196117c20740cb8236032c1f687bf028604f42dc97ae827b1f841c29785048e0a941ea411b87da032c0ff942708d608cc11d81b9042611943df813d04f209c413f8387074a1f341a396810c5e3e343078a0f02361c5c2588b6283ff0ddc0dcd2d504f20fb406592d5050250b42a7413d84260e8c3d787b5075611ac2f49095027a366a0a1c5b10bde20ca09ec7bf027a016c1cf827108a61a8435882d4827b0b5c35582cc81970fb409e9785070a1f8406583f920da52ec1239670819704f41f680cb070a1f843df9273089e5e1cbc28443085209c444c948b2da200ac0a085451b9607fc55240cb827a032c21783de819704f4221814307da226400786ed089e5e1c065814d005606e2065c1430a4e04f4bc39785085214cc50c838528be050412890270aa61dac12d80c1019608fa12dca19089e1e6c4e8846d084e3a5c7e08fcd0842391a128c13d2f0a0fb412882a508d5094609e83850fc20fb421783d0827b4b5413183ed027a1f4c83683f90286149c3df92e30dc609e413f849f0a660e1cb6e811b04b6053408b840d0e16332434c41ff8f7e17146bf84831f7d04f609e81ff06ca050c29383ed06b60944140800f004a1a747d6425187460b4c1c482a283ff050c1f6813d2dba) (q (ReplayFast.packedGroup 6 0x8b43f3896f12460e3c61b85e714ca30344fb8acc871f030c030832d03720bc4116815508a20e3c1e1844e865b01840aa80c3085a10f436380d10e2e4c443a38c53065a08ec20c84172106546451b95c0887b10b41eac15508322c243f1812700c2030c3f5896711f210f4a348b2b07aa56fa21ec7e302aa106409380c308322c141ea8da8885b01840aa80c317ba10b436380d10e2e4c443a3832d0476420c3d083f3091a1b2c45d95c0885b01845ee806101862ff403087e712da0ddc1c7856b2a061c7c60089432e721cdc392842d0879113e2278c008bcb099c04d8e7884ff09fc841416782ce054a1b3c56b2106106420b83672a3236a22b5c38f06ce15aa0aac1552f0a0bd44a5456ba1f2259c8418bc307e512d624695c087bf20dc03086db127d0f0e328806117ba0e3c3f38fe30e52539c4b3896d127620c4b988779049a59221d3d7970f410e3e5368c271ae6305a18dc4191662292c6b98b2086270184bcb844885cf10d4502422d9886308c5698c13045a29a213fc92f07e508ee1b5952f11ee0c6a041c08306ea0b5a117c1010a5506e61b3844921061e844978da9074e546420b8ac482ab030c01281550d8e0ddc068919d0a4600642928f8d0d8e0ddc068919d0a461c5c988874d037105561bb81550dc20fb4a0a84b52e6e1494291875301ba10cc0dccc2905ce11a20aac37702aa030c1f694151bf6379c41b8fd117d241d4168822f047606e413f423ba82a1c7c5b6898b0a463f1c40b86392f0108be41b8377045e1c943c0838f0b3e08ec234864b083a17bc7ed827884770d14119823b00363554053850d003e0c4a1c7c22f068a1c9462983770fca0f0c20e9781071e08cc11d801b1aaa029c286801f221216521e1c96d0e3e01847ed842906f65ce417495e4871f1c7c1bb9781046608ec05383c3003e1ea4a6b422f906e505438f837700c22db44c585230dae029c00f8023097a0e3c11783df068637ac640820d2d9d0f7ebc0863906274424b67422f8a46262c7e897e50e663fdc6c98d471ab60c4c117438f8c821cca0c7c56b031e35f42b441558bd6030c1bb81550d8e00640688717123e46743c785250a461c943a3874d01ba08cc30686450b3e0f7c3f1838e87bf562c7ec41558bd60fb438f9415106e20043d1815507be1b8425a8d910a4a148c3208f8d2f010f7e1f688370bd60f7c305863682ab17ac2cf89ff0c0e5b6c0aa43b980660ee2016c0210059177e3de8d848b8303c488045b188e2287a097c6590eb501b609795f0805b00b4036455d83ce18721efc3ed1bf63f441bb8de72a3a0b341fa871f05e21dbc03080c3121e557c0a7849f07be04b46918d3f1a8634f402087fc87bf0fb438f955f0f4e17ac6fd8fd106ee379ca8e82d107be1c941a287812b621d842f985e10c8e14246aa43df87da1c7caaf87a706ee379ca0a8b6d1316385c29185eb0bc2179431c83de89c317b42ae9324887f14e4ab0437b80c2301a1b4c4e1123e1d2438b836906f61e34814843f102622f43d7898d206d15062a08c128b471c942ff45a18a2a1facaa5896d12de20c4491838b0bfe55b43e8872d0e5607b460c42b585d22de415a860f003e008c7918b690f6658a498141a5965e2cc459682e90349167687c896f124625b44188419167a26c44d98b1b16962cac2d0838a8aaf085414b902701ee3d0a1c9c929072511063de84408aa737942ef8bcc88bb24a460094570ca224ec22e8c028a9f43e44b3893b1bf6243c16c92c70d6a2fd22a3cd510a8249a460d444f895243e44b688310f86540c174834d089e540c1a682e921f225b441887c30a8236840d28e610e5e30e22a0cc3b0ce2308a254c3712a05117639484cc889f304c0d28da10e5e303a223cb3d169649a45a444418e364d0a21ecc0f091a307a214c97f16990e4e2468392881f360c256440d920e3e3423243df920e1cca1e5c7e32dd1030e03080c31dd90cee19d8a40878746342344355893a126c20942f587c20b8e21792cc81870bd41b580c305c60d54962439da0de17b429c85b50fc205bcabd435d8aa6409c89f83de86ab0f8406142f5818610bc87a42e38186196c17183c30936359424e83ca85c70b8c1ce87bb0186196c5e542e38e32103417142e784661eb2171c7190f760f0c06183e120762004af8898f04665faa13fc4352f01077e4b7892312ce23e42d081df2b7d065e20c8196849730f45fd41b98466193a0dbc23b0961030e173845100c209dc33687e307da0bc4390952f1a3a030c1b5951d1fa20b3416883f50dce0bd40a781b70a4e365c2e282e903720a2c6db8edd1d723af475a80ed007e092c193888906b906e63f18d9705b20dac17884510852106417181b918a610f20dcc43508d2409cac88d54836f0bd417383ed0e4254bca8e836b018634747e882d10dce0b341fa806104ee1eecaaf81b7051609fc35387e512ce23e41aa841903722cc21aacc2313b630c20dbc06105ce0fb4390952f1a3a030c1b5951d1fa20bd417482cd07ea0b640db969116e62ef20dbc06105ce0fb4390952f1a3a030c1b5951d1fa20bd417487bb2abe0b341fa82d904ee1fac4b388f906aa103c20c81b708d210742208b5b16e62d52220d5b52bf62d3a0dbc7210f7620046e28233047611740db929b2b01103e1f680c305ce34741b587212a5e54747e882d10dce) (ReplayFast.packedGroup 6 0x1de440f81f9084a13b40798852842b08540c681270477087c3e3808304c63f8c20c8651163d087e20c8adc842b06940efc18d024e020c13190f10373106458e418d97ea049e09384111c52049e0938419031a1b2c36780d1024e06e45f78beb09922bea0dcc18d0d960344b0f81a517fd063609384190319065e8fd97a8831b0e5477681270106098c0c687c30832093a0c6c7c3024e020c131841921f243c47f1896712da2594326892910623f5433b848d031a065c0128717091e069461c8c2d15ea34ac6f24197a1f225b44189083183e306c26492df0b46308a0c6c1b90c9a420c60f871b09924b7c1748c230e4a27d4afa841d069a1c54187874e824f1f8c10f81970d9e1b2c0c680d10106077c09386cd0fae0a9c50a41df96aa06945af4197843e020c131819700962c048788af913421be20cbc21f047609640418263042a065c3e390f103be1f9c7f1896d0ca220c45ad8b4f167e1f5c21a88b71026168c5ab41978106098c5758ae121e22b940cb87d7086a268445b881315ce2ba43928953280d0856041826304de1f1c10a808304c643c4220841707be0f1455a426fa7ee2baa12cc08304c609bc025827f04b209d213fc7c70fce3f8c4b3865107262cba137c08304c609fc1378b0121e217a4471427f8106098c13a87c721e21f9c4b38393165a420c4d08b3484eb2b7c3388ae084df09643e390f104de1f9c4b3839305ce2cb2137cb35091a4ef212cd67315d508ee10f8ac115ae08ec367812715a508ee10f8ad715822afc3e3808304c608ec127d3c5180108ee041826321e20b9c567421f8f86020c13181df01a208567f18651161d077e041826321e2252c58684c9004906e63de85ef26720092041c06101063bb20c6c275191105560da8cb88137026c2608e92824f1b1c1b480d08107020c06181b48107030c0418087989e01845fe408382aa063404386cb00fe034406180250106069454085a719a1021e04395e706f6021e093808701860852093c3ed024e0fd406187e3010e1bb410f4127831a08ec2d381b9024e106451e4127810e0fb40c6823b0b4e06e409384191496291c15a81df149108ee0dc8155045b1064584421f86d60b5c16784652a3a0c642178fd08373021c06181b9042b226401241b980c22fd40c68127010e05541f682150b4e030c030836b0f86167c10f81b90049087e5348a670a2a1cbc81f85f30bea1384530421580c205545fd41df8e52194487c946712ce25b449d88310999021e0c6859f02aa077c1bd83ed010e0fd4af585a70832293a0efc18d0b3e049c030815507da37ec48782d9010e0fd487c8967127612a40ef84191612169c5208a490ca21bdc2608a3c83bf153c60040879bce54746fd8377042a0a5c1b98557059a44b43708259010e06fa0dcc439073906360c686c701a201fc36786cb06261c5c0d2823b07650636093815508a206340ef81b90832105c5848b5f164a26e44dd8abd056a16845ad41df831a049c0dc8419082e2c9455e82b5101237ec4878b5b15d60b6459d86510f8e130496841b986f60636093815508a219d44b6896510623f540dc8419082e2c240ef821f045a2c844d489a7031a0ad458f422d88a2106420b821f2f2e2c4433a896f124625947ea896d1062259c47287c324d2138c2fb87d11cc217fc4da89790656421a10fc67512de248c4b28fd512da20c43e18061089226644cd8aad0bee0e2c3e88e610bfe087c4bc854c83bf0ddc0aa81b908322c2433a89651faa049c1f6871f0aa6243c58341b98cea25947ea896d1062049c03084510372077c1f989d713b2304c178818d056a30020efc1b90cea25b4418896700c20fb41b5950308b906e61bb812700c20fb42a78992834b1c5c3708aec824f0184061812707ea06e40d286c701a21e841b5871b2c7906960dc81a5024e05dc030815508a2030c0ef85e70b3a19f20efc1b9034a01840aa80c303be10643d08b1b169a0daca8186752756111a0efc1b9034a055403080c3186e311c6218c0d159a307433a88bf03bd06e60d2826f045a05540dc822d02aa0694093817700c2114413f836b08322c241278b5f071e2c92127c2f101861f0c33a896d12ca20c47ea82e3164226a44d39503031a093a171c96f124625b4418896707262cc44d689ab071509fe20c84170892420c4978aac845b0694116826f81a21b3c189422d80c206943f18155045a324c03081550a82114433a896712da259413f8929127620c47ea82f106d6540c600854725a6275c0c6422d987e309c3388c16837310644f6408387ea0ddc36380d101061c5cb5c41a59012049c03083f506ee28444a5871f1bce0dcc137951d0cad049e09381a500fe0f520d2c12707c201840a7815501861f8c0d280c300c2049c03f83e105c60d9a0d2c5e728d21714763412780c2030c196812701a20c4c36783a6824f08b43f18155065a018406184190372049c1b587eb12da20c40d284291636540c22341a58fc60554196822d0186018420c81270fd625947ea896d10622c240dc8417063606941b2838f925e2cd20d2c36b0fc60554093806108a206944d489a72a0606341ee41a58fc6049c934892f0bfe1cbc0d2422d82aa0cb403080c317ba08b41c78c370bce310c5328c0d159a51a44908c1c871f1b3c54e828b184612d4609422d80c22f740aa832d0186))) (q (ReplayFast.packedGroup 6 0x149c35e91ed0db251cc75b43e983d2037c88c4213820238140828f1d1eea062c0838f630656018c07d8e7f0112037c0628f770c4a13ec0f691f5295e07542e382131e250f5e78e8e05155206148e88eb6879f1d8c7da4371894e60d21a4cf7f07ad0b9eb72874e851b54fc6eb8710846f4cfc4c088312b66582c25b845a83531f8417a83751279049e324828d01062f4c173853d0352001c0938ed11dba137c245412787d21e0c321828d0106192411b8349024e3bb21a4c7ff012a007404b821f23d108de0d484c307d21e0c29e82e70c92190c146808317a617ac3ff8ead2c9a1d1465489fb0b4a29dc11c89bf046e012c06e87532d5106a626186490c861ffc146808306e23ab40a78e512a7606a40c9805b047226fc11b80310056273c05984b106920f3c02544c38a7a0b9c324828d01062f4c756850909161d140d48cc889171d045fa43e98a7a0b9c3248643051a020c5e987ff06e217ac7568621221604843ca84c307d2122c26980dd0a1a13945e7956089a700ac00c953b1dc5122e75689bf029e0ae476343e98a1250a4267848b006a008c1f444c38242190c3ff910b0bd6192426180970b36142429984d28987048432187ff22160a3432484e10986006429980d089c3190c3ff853d051a14342708ac70f621a0a270c6430ffe1e54090910b0106192436880dd04663bb2261c6430ffe1e54090910b0a7a0a3404186490986377c36885328987192475686430bd60a343ff808306e22f4c173853d0f2a1dbc31084c32a761ae408c952a8987001c76987451db63b7c6dc84e11daa32ac65984c32a0227ca29ec2e70c92190c146808317a61ffc1b885eb1d5a1dbc3108a8d093e017c34384a1000e19fc017847722160484272853301a23b5476d8edf1b72138427584db13e6169465445338e9645ecb6744e5800e3b8476e8db71db23ef429f882e85cf3ab432484e515862fdc173953689cb4bd425382e784723bb2146c28d05ce1bac32187ff0f2a0ae43fc43718576571a173cc051d5a14cc33689fd051a098c32185eb0ffe192427282e72c7e5bc420c8b3885cf23ec49686770d8e1e54af9837105cd14ce1468519188a2b5420d827d16e9146620c8b1289c7577c603428d8c861ffc14686e725961a14adb91df2bf90a3614687832e4a1924146836f11723ab424f84e2851b3ab432185eb0ffe1e5436386eb0dc20a32272ca6b047257ca146cc0519be32dc5898cc5199a339c09a828c89c72fcc6028cdf196e2c4c5d289fd0bc9138601d80431b7113562ee8bc8899b0764087808b00d213e419580bf10f63bf40e444cb9096105c95544c988e213744369641013d13062808ba2896b06b4254c5652db112965ff86c917f9126e2ad84a4891f1f1475784e488cf0084bf3446580c23012158c08d24810abe25582b105920abc15d86911eb63de4ba38fb4856338cc34786971c620ac4702445d8e72131a004c5c50011113e91584b31f3a1a5c7b644498b92244a223c1d51d210dd61f08375088e1f849428a52888f0f842178465071a57c4217946b25da5c621bac42f07c2119caf88465071a258c0fd8ecf099614149aa82eb06ea0bfc7e995f726290b9e1738bae888b2c4420c8c0301962e72220c41d30210ec63e583b1116a416221ec27d018510d61fb843488733534375944303661e7a21ac6eb06e510b6068959c84cf2f6c1338b7a848f14fc03b41df83be091a214cf9302e90fd607894f687e701a404784f1219d08660778301230a08641ab43df822a460c6e143dda4c25b62128c6c304a10f561818db2878b161480e43c3a91249ac3c643bb8e2e1e3a1dbc25300c20a221dac5870b1e09521d9c58b0b0a09521d7c39b2cde54421d3c4df1ffe25d21cec0e51a2d0e6e27484d920310e4e02080771a2203a478f438f818e48fa1c5c3b702963dfc3ce437b8faa1fd21b4c5ef0c8d0d9e7b784f71eed0d9603f8fda85170a2c096872f11750cb604294fd0de50c761db948c854f1f84153431b8bde16fc643853d093615a211dc39104750c662928e2685471c7432d82a32dc50c4e291981d01b90a4685682910a660b5a187c71d0dce2df43dd865b061d003632d800c861f0e34341868500be35e2179c2892f5223a2173d53915750b8e2bb921685b31b244aa93d4854f0e44b844297a8f21352137c391022a09ba13fc38d25b909d61c6844525b909be150932c84b71f8c649425980b60a22128c38d075d093e6bd853684771514727421f812a024418e40d981ae03643b64215a20a37e20efc251194d046e17f811a837306e412d8ee6837307bc0f98f06836f0bcc2d285a71835063646191c681e719b403080f2824f08cc0db40f3824e2ccc0c6812701e61b3c0ef40f381e60634093808304c6085410f87c721e206e43f38fe312ce194c32a8d2f08320eec5908b190476020c13187c70fce259c4588381083226a41cd804912ca3f544b68831106a0ed438d974b13420ba43928b2513ea56c43bc85f70bf2109428c80b521422314095849081e7049c59980f30d9e063409381df83be106459041df8d96034436395d32e6e1d1c65840f3824e2ccc0c68127047608540c6812703be087c3e383810106098c41a83b50cc23f8c3f384190ca619544b3896d13520eec59085d31a5e20c422092df1342012458b8725164a04ac33995b116d6) (q (ReplayFast.packedGroup 6 0x355c07a80f71c0a3c749ed8e251cce05dc5548f551d6e0c3414a453d81f63dcc06f851b09b6136473f8f6d01f23d8c195853c800703ec7b98f7709da01e473f80f501f203dc7028f6300062f6471a81911ef63de47b886d307363db2001ce051e3a03ec7b980df0006062c29fcaa9090b16047ba400380c623bc475883d0072000c03b41918b3603ec7b980df1aae14845ec8e350ede3dec7bc86a5285206441d5407981f63dcc7bb84ed01be022403c8ef900ca07dc24244e59d4a166a03cc0fb1ee63ddc27680df0192031c06084e51e3a03f44118e051ec600ec03c948f1086137c47a8f6d17b214f671a8f7b0da63de2299c1891d6d147e702803b01f63dcc276882e89cb3ddc0f6808901f63dcc27680df09ca121649294af11d6171c28d84db0909139610780fb1406160432444d79d6e134e10c8f70890b166c7b8416183ba427ca72410581fe3d8c03480fb1ee613ac07e8f1d01ea39fc04484d3108a2e1c7b5884f11ea230c44d805301be13940828f7702c23dc4239891d098e171c377953f1c2218843b7900c82c303fc7b180fd1e3a03d473f8089170e3dac6ab8479090a3d7c26b8160820b03fc7b180f51cfe014c07d8f7301fa3c7426988451136139442788f509d6037c31381ed0a3e1dbc08244858e120ffc242869f290d135e022889b011203ec7b980c9064a4d8c73880390dde3c4c7bb85dd09ad139607d8f730192136c7b884e188f2543426884a31ebe1bbc33f93631ea9134e02983b509b63dc423c84d30942159475b43b5a96605861618f54820b014c07a8e7f011203f478e80ff1ec603ec7b984eb00d2037c0828f7108f20ed40bb81ad03463adc77c81dd021a134c4248845109642d45c3888512c253847b58223075a05847bb44d38946536c33f8f54876b03d473f808901fa3c7407f8f6305863d5418083b5108a4aac24dc7db1d6d0ed623c80df124a0c94109d50d1ebd041602980f51cfe022407e8f1d01fe3d8c07d8f7309d601a406f80c9018e355c26d847305863d5402294b30602211486988c3170e0c942638f6b1ebe1bbcac4876707fe203436e869f2306126a07dc0fb020239fc7028213020a490a108c56508ee5c7a083c3b71ebd041641d88471072233c44d81011c0a03ec73f803b020a3c740838f6301be355c10880b9017607b40f581e703d23ddc7b58f131df2100cbaf8f5f01423dc49b484dd1eaa3db41da848b8b1a3dba10cc1d51e26045ca78421181f639fc0808e0504223dec10c8f75107e22140828f1d09161e04293862103c2468a245c1072dd50f2651794b305e20bdc7aa8db51ebd08660828f1d091608642698f71079212da269c107020a3c7408082111ef6122c10c847f2a1e0b521e4c1051e3a122c06f81071ec603ec73f81011c0a084c41f88851072018c1568329064a3dac7af83c90446075422bc4031e250f260838f63020a115c78e42199ede20e4433821304223dec0808e0500c603ec73f81071ec6086427883671ee215f477c91cf02be0986789810b2995086641c88cf107a0e747af84ad2eca11b4a868f7084270404702806301f639fc01d8089020a3c740838f63018a03046ab817703162aa40c283d71eea3adc08a85810afa3dbc1b38f7703da0f2441c883d119e2e1c1ce922b095a3dac7af8f6d08da0b8c130805d006d08460808e0501f639fc01d810501be08447ba82131eee086403b84c38afa2aa210cc4c31ede13e41098f77020e3d8c19581011c0a018c07d8e7f0112041478e80df1072086449281e71e25130e1088f75042612de2bc8f76842708447ba8213020e3d8c39281011c0a018c07d8e7f020a3c7427d81ed28fe432441e844f9c0a490c5548581089e3dba108c1071ec60cac0808e0500c603ec73f803b0112041478e80df146220e41088f7709f607b4492421181be041c08080fb1cfe041478e82131eda381401d8a31042220fc442883b108e20f40c580631ec603240638d5704323c4c0ea81e717262ddc04e822310be51fc7b88f5f05e2115475b84f90bb24b5c7b5805b1ede0ffc3858703076e11fc80e8682843320ec423883904263db40838f6306560404702806301f639fc01d8089020a3c7406f8219170e24947b581e91df2028426e975f1ee1028605082f706af100c7af421989f213d47b794771ee1084642088ad1076211c41e8f63065638140318f5529b652cc8c283011d6e13740ea83571ee23c4c108811728fe532c27d8f768427041c7b1832b0202381403180fb1cfe00ec04481051e3a037c6ab82131ede13e410c8f75146220e441d8841119e2e1c4928847115a3dac0f681e703d23ddc7898ef9076a3d548c2830129990ed608e8101020a030425b92830fc20f1c1da8ee4896f0474060858f0b0e12b42368dc28433041478e8219091707b40f48f7708b715f477c421984263dbc27c81071ec60cac0808e0500c603ec73f803b0112041478e80df018a03046ab947f10a6249441e8847114a4464733817715520f5c10c8eb70aee160c0b88f550aca0954772839f2db10fa69fd8eb68427041c7b1832b0202381407d8e7f007602240828f1d01be084c2bc85811eee2aa427d81ed2231084e0648477204a3fbc0838f6306561c940808e0501f639fc01d8089020a3c747ba818b0426163477c83e909ea3dc47f38e9909aa171c30386611e26) (ReplayFast.packedGroup 6 0x3dcc26f846f0b8e0bf478985dd1cca3dc217ec0fb1ee6137c07e8f1d01be07542ae8a0d0216043c2a58eb7009e1fca082c45701fa3c7407f8f63079a39fc04480fb1ee6084c7b784eb00d2000c06f80c900a6041426d8f7108f25f6426a84a10b8e3c4c2b281e71d6e37b4266887b1ef602fc17e8cbc820b115c07f8f63079a39fc07d8f7304263dbc27580df08ba3d54a59884f11ea43ec28e8f7b0eee04147bc445d88ae000c6ab80530af615cc8c187b70cf6128a22bc3cd1cfe084c7b780031c0a115c22e80c10192031c78e8e5b1ec637e441d884706062532257cf631eaa0a5488294b288bb0f347028e7f097a000c1e68e7f01f63dcc26d8f7109be3db423c84d51e2631442ec80c10192031c1098f6f08ae3c7472d8f6309d601a46ab857b0afa1edc77c870503de51fc7bd44579c0a03ec1d38f72889f3c4c1f4d7db1ee10f7606f80c527f6027c48e84d6879b03ec7b9800304263dbc07a8e0501ee3c741d3c57d130e3be21cec41d08aa2e1c23189ea849303d47028f6f01be010403b883901f63dcc4679768842715e4001c0fb1ee6032406280c71aae3ddc27680030c4e188c78e8f7501fa35540818e051cfe3d8c0088f6f042608542bf85751255085607d8f7301be3de46fc87772709084e00180111ede031406380c901f63dcc7bb86271e3a355473f86231eea355c26d8f712c5e39a499b4011818a031c06480fb1ee63ddc3138f1d1aaa39fc07e8e050076040c7b180111ee2084c28a82491ef60cac7a58f7309be3db47b182f106020bdc7aa8f5f00be12ba109c0111ee2031406380c901f63dcc3138f1d1aaa39fc04480fd1c0a018c0818f6309da084c178830105ee3d547af8db525ae3dec377832b0eea1d7487d85f923d623ca109c0c5018e032407d8f730c4e3c746aa8e7f01fa381410a894c802303ec7b986271e3a040c7b180c5018e03246aa8e7f01fa38142768473002239ec7518848802303ec7b984db018e0bc418082f71eaa3d7c96b86ef098e12f446f40039eee000c7b780111cfe084c78e80fd0142147c7b840a181fa381401d80a101f63dcc276948f0493040c7b180fd1c0a022403480fb1ee613b406f80c9018a03046ab84df05fa50a47b68f5f08f2521419284d10dde092444f90d9114620f4429947b24860a540f98ef902ee017c789811d0851092617b832500d20b749b182491eaa405c25e839d03e607dc789811d1df1084e050808900d203ec7b984ed01be03240f682130b8200e4867885311d6072c86c851b1c0a136c26f80ff1ee23db47b180530eee13847bc4213814203ec7b984ed03c2381407f8f6306520c947b58f5f042623bc47690c9108e0e9cbb28f70874f03ec7b980df018e1c2417e94b31eaa4b5c178840308ae028a17ec4df2a1a11e47b6421381f63dcc06f8d570a36148471a84db0ede3de41f48f7083c3028407d8f7309da037c01d81cb109223bc28d84db09be3dc47b684792a1a3d7c17e81e10139072e01d8073041e03ec7b980c50182355c864883d248628c40bb8aa9030a0f5c7ba8eb7022a1f842bb97691e1a3db423685651b860f72050c06901f63dcc27680df1ef602847b181031e3a072c7b8847309b6146c2ea88ef11da0f3446e845c83973dec0508f6301fe040c78e806901f63dcc10983a7202a23bc47583cd12221cec0e543a781423d8c0818f1d03da03ec7b984ed01be03243988735074e3db41e689150c02171ca4243cda192387a109ce0500763c740f6808901f63dcc27680df0072433c41c90c9248628c40c28f751d6e113c02e856526550286044806901f63dcc27680df019203146ab832b0eea2f642e088ef11da23ac78e883d108e249405a85e301fa0a540fb8f6b1e26381428f8ef90076490c7b8811d014205dc26f81751eda0f34bfc8255202d00460018f6f00d23ddc07d8f7301f203dc7b18f1d00223dc404782131ef60cac3ba85c084273dc407a8e0501f63dcc7bb84e504263db2272c4ed00825a1a109cf71011e03dc78e81ed01f23d8c07a8e0500d203ec7b980c9018e084c7af8325105a1704346876f07561d9c90981b4842701647b880f901ea03ec7b98213052a0c34257d1db076d0a567028e251ea9084e23980fb1ee613b4a62401181ee3c740f680f91ec601a407d8f7309da037c6ab82130a4238d45ec876f1ef23dec1f48f5f064a345c00890c905290fa6a86881d0d4651e2008c0f91ec601a406f80c9002211bc4298f6d21b20164270429581f63dcc27684ac842703dc78e806901f63dcc27688ef11d6432410995550071084e07c8f6301ea381407d8f730192355c194832b064a3dac7bd8f5f0e1213442369479095e2034346874280073ddc00182951ee211fc1f48e7f01f2084a1f4cf7700060a547b8847f07d2381407f82139ec60cac19282131ef50fa614a8f7101f63dcc27684e51ec6040c1f444e5832223bc25ec83d1bf10fa614a8f71017203ec7b984ed07d220e448884e488af075478943e99e3a00ec03983e8852b03ec7b984ed0a7a23bc476883d11ba211c14a8f6301f2040c07f8e7f1e3a381401d83e9a48628c429f429581f63dcc6ab832906560c947b58f7b1ebe0a5473f84db29663d5412984571eda017c6fc8e0501fa12f41f48f1c88af54442e48456897b03240608477006e12f481286ad2d350a567af80fb1ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x482494081d505e20bdc7898bb91ebd02f605e80fd1e3a04147b785790b1a3dd40c08ef8820b00fc7b680f51cfe011c07d8f7309be5da446888dd108e0f3205ec03f1eda03ec7b98e05017a3dbc0208286817b15e42c6869a807f03ec7b9803f017a02ec27784eb09d23dec7b78f710da615e42c68f751df20444702869b0209044623b80030182014c60541059ef2000c3d987af0f6a03ec7b980df0192031406380c11aae38140828f1d1aaa396c73f8f6300761ddc4b48f4b02220bdc78981519d363d7a082ce0500fa20e4433895b239e098203ed1211c0900fe00180fb1ee600fc03e8f750af215f47b78ef902a2075c702949f203e04120ebc1511ede000c06f80ff01fa3d8c78e81e903ae0c940c8c3ff1ebd0546001815101fa064478e415182ee000c702817b1d6e046402e8565070e054203ec03f0006167c1148e0500fa062c34d81891e3a0f1c84a8eb68453167c00187af0f6a030402982290b3211dc605422981fa3c7407a8e7f00a6000c3d787b501f63dcc06083c7023e1634b468f6f032a3adc0ee80431a9e3dc423c8c0a80fb167c01f800301f63dcc702807d1e3a18a41148ef9078e047c2c692831ede0174a4f89030b52152c0a9c06102a508a62cf807d1e3a076c80f8215907e44820edc105000501f600180c9018a031c6aa8e7f248620e4467886700fa3be4082d1cf08023c4a03ec0030f6603ec7b980c9078e047c2c692511ede08d478697652d12470c2368f7107fe54f414f403f800603ec7b980c9018e03047b5803f1cfe01f478e80fd1cb638147b18329020a07c40fa8f131df216347b781db248620e44678f0d2eca11b426a8f7083b705dc1c696da820b381401d808901be44ba03ecf6b0006037c10781eb00fa381407f80531ec6118c19481051eea15e42be8f6f1df2075c0c8c1791d6e063603081190969041603e8e0501fe3d8c22a832903d600fc73f8089000603ec7b980c5018218a40828177030e060475b8ef90b1a47447b78f7f00d211b420741058112279c2ac407d83d600fc73f8089000603ec7b980df00c600ec0028f750c52062c5188839107e2494442832f1b0e1014789403f81f63dcc07a80f901ee38147b18f1d08aa07ac002807d1ee900162bc83a71edd000e07d8f7301be000c0828f75031a38140ed8e7f01f203dc7b18f1d0c52062c0c88005007e28c47b5883f08aa07acbea41919aae13bc27584e91ef63dbc7b885850b1651ba01fc1db1cfe06447b68059020a3dd40c68e0501ee3c740c580fb1ee618a407c8f630006355c00289f30ede1dd43bb8f7b1ef2482c9f5869e800b06447b681db1cfe03dc78e818d1c0a000c07d8f730182355c002803d007e3adc7aa82151ede261c77c858f0b0e0f7a10ac1db1cfe03dc78e818d1c0a04147ba800301be163477c81e912d106460828f75031a38140ed8e7f01ee3c740c580fb1ee618a407c8f63000609241c9883f1086221447a8bd907363dec7b881910176145c22884551ed6203ca93968883b7063470281051eea000c07d8f73042a3db40ed869b2a02122a0edc2151eda076c06080c90006031c1148f1d1cb63d8c0c68e0501f63dcc9218a2f1072210c178830105ee230c47a8f551ebe459496b8f7b0dde1c2440d8f70842b076c06080c90006031c1148f1d1cb63d8c0c68e0501f63dcc17e9243145e210c178830105ee23d47aa8f5f22ca017c1db92d71ef619fc384821509d23dc217ec1db0182032400180c704523c7472d818d1c0a04147ba80fb1ee6355c34d81891d6e04542c785872306370c25741db8182032400180c704523c7472d8f63031a381407d8f7309b6137c7b88f6d08f23144bec84d51e260bf418181db12e50bf60c68e05020a3dd40608d5702ee1a6c0c48eb700ba0bf408a89d085fb0314060805d022a10a2114c18d1c0a00ec0828f75000603ec7b986291462062c41d883f1086211c44288f51b0e3c4c1148f6d05fa136c1f442fd81f63dcc06f80c527f6027c28d8eb709d2134a114c18d1c0a04147ba803b1462210c47a883b108e03ec7b986290006031426f920907364fec26b421984323ada0c6c1051eea000c07d8f7301be031407a80fd1cfe3c7431482fd1eda137c11481dd03aa3adc789821902123dc42e384e9031a5442114c0f51cfe03ec7b982fd1eda137c1148f6f020a3dd407e8f1d0c52000c06f92091096213c44288f50a3602ec903818106a3163477c42fd84523dbc07f8f63000603ec7b980c91aae11dcb6883c50b0a3de493e87770f261112114c0f51cfe022407e8f1d01fe3d8c0828f75000603ec7b980df0182355c17e8f6d00a60f7426d8f7108f2176462897d909aa171c78981d503ce08a40e4810b022227e42c78ef8845313ac034862910fa21ec43a88f5017e21fc51a835104510f7607d8f7309d603f478e81051eea000c5a388ef11da432446e884723f20f3607a8e7f01fa3c749fd8eb701be031404f83dd03aa171c1dac1091e250bf607e8f1d01ea39fc07d8f7309be13345a34213a1925da2082c00304263dbc1e68e7f08ae04147b680fb1ee6137c07f8f6305fa3dec3ba90fb088a23b43c9884707690bf603480fb1ee613ac26f845d1ed6037c17e953f0c42138628d84cd9ffa5da222ec0fd1e3a03fc7b1808901f63dcc06f832903d62e1c89988450eee0ed47bc42fd81f6) (q (ReplayFast.packedGroup 6 0x7601d948f0c4208fa00bce7f002e381426f82c51076211c904841b1299005e73f807d003a008c028804f1eaa3adc0468f790cde137c02380031e3a05dc0009681007e028444588c92a16005c24c40a189be039c0018f1d02ee212447792090a36076431082b71e25023626f82c91ec652cc424884f219223d487d8f7b2a1e5da47b7407d82ee0004042403f89de13b47bd8fb91eed005e00b813304d9000e0bb80010006381401f8ef902f201f203cc4df141900fe0018e0502ee000403c8f79007e3dcc046800129fa3db42c082c305923dbc83a8f551ec639fc1808700807f01e47bc803f0126000c702817700020b0cac1907505923d5475b8e7f1ec6061c04480e303ba42fc8c28f751ed621142c0857d234a3dbc7bb83671ef601a40f694ec80f305dc01f96db0406024c0018e0500021b1c03f80a10b0253f42be80791ede3db41b38f732456235c8ec9681126a3d540b2866f0d221b52050c17700063814000808d9eea061c03ed1071d6d01e6078820300021604a7e857d1ede3db47bb83672ed2189c86488ef1c6a405428d8f630ee21364022cf7b1b463dc201fc0031c0a05dc000803f1d6e061c7ba97b70afa3ddc75b800129fa3db40248f1303a6355c8ec907500c23d5473f80e309923dc40228f7905923d8c85f91851ed6211410481750b020b8c7b78367285201a42f1832b1ef501167aa857d1eda19bc02485811ede0d9c237922b094e345201fc0031c0a00e60bb8001220d000e107807303162aa47ba858100050046030814e800701cc107818b1eea130c1b38f6f030a3adc554811501d205dc03084a91eda0104959922a8003030406280030f5e004478e80011cfe03d4702803902ee06141eb8eb7070a01541c54039800239fc07a8e0501f23d8c01f8f7700223c7407d8f7301be011401c8f5e808b018c0f684ed1a2e20f48904039800239fc07a8e0500c603e47b1803f1eee004478e81ed01f63dcc31384ed00061ecc3d787b501be355c74d83ff1e263dac04584552fad000601f8f7700223c7407d8f730c4e13b406f808900fa146c47688eb11e2211c4428079133a027c0008045007600e47aa8e0505763d8c1a780a280f3023475b80111e3a01e406281d5076901f607d8f7309be01f47b6408d81f63dcc01f8f7700223c7431384ed01be010c0ee82291eda01f4b27809e80fb01e407d8f730192136c0464011807e3ddc06480c5018e35540818e7f1ec601f475b801110f2028405e8f1303e6076408781c68143004442480c5018e03246aa8e7f01fa381403c80fb1ee64a0473d8f6d011b52147b8401180fa3adc06280c70192355473f80fd1c0a00fc7bb90c9107a490c0bd81891df23dd42c08f6f00225d94050407d80f200fc7bb86b91e2607cc00180c5018e03246aa8e7f011203f4702803b02063d8c07d8f73007e3ddc276869306520c940c88f6a80f3171c03e80791e26023473f81d503b23c7475b80fd020603fc02d82cc81ff000c2e3807d00f23c4c0468e7f03b23adc08c803f2a2e054a046c03f0006171c03c95171e2601f407b8f1d03a63adc08c8387145901e607d8f73007e3ddc2768003018a10047b58405071a07e47af80791cfe03d407c80f71c0a3d8c78e8e1b0c4e1154442851702ee0f5a03cc00308023dac202832f1ebe00fc7bb81f901f63dcc27680df011a3d8c08180ff1e3a3814313806300f23c940e58f6e811b000c03e84051ebe02342008f6b065e00fc7bb81f901f63dcc06f81811c0a03f478e8627043211540ee822b1d6e05dc02789e8830303ec7b9803f1eee13b401d91e280fb03ec7b9803f1eee037c03e8e7f0112060478e80fd020638147b180630076063431180111eea3dbc0ed85811df208d4bef8f13017a078404e8f6b115e211211ac4bd10f10786200800283b700fc0088f6f1eee03ec7b986231eea07dc2c08ef8831b060478e80fd00fa39fc01f8f77031a02e403c851f1ede02860508f70831b03ec7b9803f1eee13b403e8e7f03023c7407e8e050bfa12f448a418180fa39fc07d8f73007e3ddc276800301be0314107862703da07847b581db1df208a47b685fd122a246c85a888729ca089475b8aa9030206347ba422989be593c90441e1807e3ddc0f680fb1ee6189c107807d1cfe037c10c8225133a11547b180ff1c0a2aa4bb08f750b0207847b74219807e3ddc0f680fb1ee6189c04484ed01be21fc443891111ea180480a851b100620143b784db1ef65c447b88709065e01e449280691edd01f607d8f73007e3ddc276800301be031407a80f901ee38147b18f1d00c6189c03e81db1ed611544ce839d10fd076e08f81ed078e05d42fe81771236221c112407d81f63dcc01f8f7701ee3c7431380f501be3be4554897b110620f403e41d79ec63c747b584632291054623c8f708223077410c410592923c4a05ec0030f661ebc3da8d5705ee054201fc00301f63dcc01f8f6d017a04147028d111072210c4678867118623d4bb48f6f0af216347ba8ef903b6473c7b58f131a92048c75b81111e3a1ae42e385dd2a223dc2088c6290736532c7b84105817a00fc7b6800301f63dcc06f80ff01ea03f40828f631cfe3c747b7808909be15e42c68f751df218a403281e902c21d7475b8f7b009e044442490b51202473c2d48f130a960e1cac7411180061ebc07d8f731aae) (ReplayFast.packedGroup 6 0x3ac1af40d580fa4cd40168f7500c2324c20884172d420a641b59750805b00b47b9800100fa4cd47ba8d97032a5ad47ba800124065b3a016d0231e3a3dd403e933501fe3db4314802d01aa404a016cf7500fa4cd407f8d97032a408c78e8f6d0c52282450381472d9e00b43ee9337030100b65da900f20463c740788f750c523be40f48065009e355c2cb969b24e61f340bc802c828f3dd48118f1d0c5203fc7b6807d266a365c0ca8ef903d2000c0a38f6f2ed2235444283f4828f3dd407f90231e3a18a45038a09266a3354078807d1b2e065477c81e900ca013c030858b028e12e40bc8f79176603446ef89cb0049051e72896d082374aec73f40ff81fe017403e815281ff01f481d40df80c2286a03ec00300fa29f40a3822d17f501f603e8f6f02a211dc2b3855f01be3dcc0bd8e0501da03fc7ba811b1df2000c0008d570c52188c78e8f770a160804b689025030a3c4c8e7901f107e490c88e8e7f1eaa02441d9844b047d061602e8093022e25720a8c17b1c0a037c7b980ff1eea046c77c854b00063db499d8d111072219c0be862902a105f60018d11107e240c2d4417b81be3dcc07f8f7500fa3dbc08d8ef900ca0004811804f010a3c7409f80f10c5207a4503817b1eda05f40bc847f03031d7c7b8417d9eea3dcc78e86291ef205f415d8f630eee11143fc8cd525ee01fc079804b1bbe333a0becf791eda28247aa86050cde333a0bdc0df1ee603fc7ba807d1ede046c77c90231e3a18a45038a0903d203c40278001010a04fc032855f08ee05e47bc817b05761fe466a807f01e609dc667417b9ef23dcc6ab8f63059e1ddc6ec8445204a14343c941798592543c7b18f7b17b213bc1958828823703fc7ba80df1ee601f47b7858d1eee188c0018a7d032a381407f8f7501be3dcc03e8f6f0a96000c2c68f770c4629f42d481931206085478e407d81fe3dd406f8f73000201f408d86290c463c747bb8201032608fa03ec07d0a7203fc7ba80df1ee612ac0008ef90b2a16642f987e10fb205e47029023009e021478e81470c522d145fd8cd718c610941c083b082f3000ca4f8987203e054678e91cf0d723c4a03ec0ff1eea037c7b984eb0956000c00089af00fa3be42ca86190c2a03741918b451e3a408c70280ed10aa234c0fa8f131ed610c4ac6407d81fe4cec02e89af1eea037c7b98001023618a43118f1d1eee08040c990950c2a091403e80dd086e0d2208dc0ff1eea037c7b9854b000629f42d481951206527c7024119aed2011c26f824e820718a478e40ff81be3dcc07f85b501be3dcc2b28f6d0a96000c0008a7d220e38140208d11107220ec43388c70a6e124424c8f6f002a19b40da8579151216047bb85f902be3be207fc5651eda03f600084df01f749dc73f40df8006000406f8f6d01f63dc423892030a4e14a4b5a8f771bc203f42da8d6310e503f67bb8f6f0a96000c7ba8893087e3c7207dc0012ddd03e63b786ef00323dbc00080dd09620c8c7bd869109f234a207acd2d0b55037e00092030aca159c02e8d572af20e3c29385292052140c14792011ef21fe435f869101a2339a06dc02b1c0900ee0ca8fe88073473c789402b9a4e490a00bd24300ee39fc07592791ec5000e000817700063c7400b8f73007238140158f750d3606240fe8eb7212a1f8401d824520c2365c29c8b9b227d00ee0018f1d005600e4702869b1eea062475b800102ee07f408a823d0196394a015c0031e3a005c7b98641227e00e4702802b1cfe00ec07080171ee613fc27e8f6f10b63dc201cc0171ee6000c78e8177000200e4050c6412af208fa01cc0171ee605dc7f48f6d014200e475b8e57000201848ec8f551eea15441cc8bf68143005c7b981770142560c75b40c1868a3d7a050cf7500063c740be900b1df100ae00b8f7300063c740bb8001232e3814015823f0c823dd434d818901423ada015d1971c0a000c78e81fd01823be200bc01700560316a8e8e04805700ac00b80031e3a05dc00080c5047e18f47ba92770a6500ae00b80031e3a22e40bb800100063c74062823d005602b405c84511aae005ca8e82f110020c5c18a8f631dd20a52062c01702ee41d400180db1e3900ae00b80031e3a22e46ab80172a3a3814076845100563dbc2758069062e20047aa8311062a031206dc1fd1df2005c70280c182f60302062cf632f863d7a015c01702ee41d400b80031e3a00ac060d12d1d6d028602a9247019640ba015c02b1c0900ce6f182d4805705ec0c484851df1007600094fc802f007477c80031e3a00ac0008177002e3db400e8ef929fa38140bd849a80573dd434d817d1c0a408c75b401d80063c740fe8177000202840ba91d1003e3adc00e85811eea06240428e04803b39fc0018f1d03fa05dc05091d11d6e010cb6d8f1303b200747b7802b1a9e3dc2015c0031e3a07f40bb96db02ea00cc00f8001185607f40ba802b067a117c6f180db0fb2046a05ec33f0a1245ea051d19f242e503c33c849e8143000c78e81fd02ee000495a823c811b5d947b7407d80ba11ec23e8b71205d007600b8f6d02ee0004a7e801c80a3039c4ef809e803b005c7b6806100063c7470282cd00be00747ba869b031240bc75b401d802e3db416a82cd0cfe017c70280611cfe000c78e81770002238475b817b1df207f42c08f6f09d6007426d81510945))) (q (ReplayFast.packedGroup 6 0x3f6bb594bf23e103ee000809518923ddc0028eb7000634dc2818f1d040a03bc0f68f1303a6172411297cb1bd9037ebb68ef8818339fc17893f480fb136c25080591cfd01ee00c80010a4238d43b88f6303423dea01dc0051d6e000c1058201040e3be478e8f1303a625ea01cc3630105004668891270735001600280391eda00ec7b780111df201ec7b98a132a3638140c084ed025101ee01c800500f6284c0088ef92a360304702407b80763dbc27f80111df2045401c81851eea001431080031aae20fc48180df204a284c2c4951b0b5a01ec7bc801900f901ee01c80111df2001401d8f6f1426162408a8d57203a01ec04140df80763dbc01c8185000a12049a0817880fb370c16940118002061c01c800500fa3c4c00880fb01be381207dcf1d00723db40c28f75000a18840018001008e20fc4428d8701f5036e030814a802301f478981851eea00143108003239e21c480f8905107e16a42a580c11c0a069c00840c18006000492180fa80fb019401c8f6d030a036c7bb81f701fa1ae499d807d034e38140608f7309da0602060c039030a1ae499d807d034e381400285c700763dbc31080030002355c27f8c7106460304b2a8ff71cfe022492180e110724f84a578f7109f611fc37e8f7a81830c8c00286210006015402d8e7f1eaa022492180e1107252bc44d84fb26d203047bd40fd830a3dd40ab80391eda001431080031e3a037c70281c1008e20fc48185a90a9601f206fc04f1426054a06dc1570072061400282072996176c0848f712682171c03e80db0382013c0a940db80723db400286210c72069c7b983af1c0901f60a7814d00b6406a023c041146100ee002803b0072284a01dc003000249dc73f803b1ee2011c77c951b01b5011e01d8f7109e2000493b8e7f00723db426e804708de06147ba80050c42000c9158e6511a223542e388c7203e240c0088493239e16b478980f302d6042201dc00124ee39fc01d8f7309560014310800301be3be403e83670c723c7407e980f1e2503f67248d8681bf00ec7b981851eea00e47b680050006546c70292431072233cbb58f770c72082cbaf8f1d0222051a03ec1851eea00e47b680050c42000c91588d5203e240c8e785ad1e26020c08b807c807700e47b680050c4213ac07e80e709c100e601c8567031100e600180391ede037c7b992bd1cfe04fc7b880db00723dbc09f8f7109e2037c7b992bd1cfe06140028621000600ec8118ef91e3a038c01281d5250a165430983b4827f00040c280df1ee604fc7028479257a39fc0019243107e240c0c6854b2e3d06360c28f75000a18840c5c0030b5104fe23c8e991fce025c7f4971f1702342409f8cdb1e21037e01c80df03135c7c0bcc0611ca1037e7b784eb000a188400080df08f23dc495d8e7f01ce136c6af40df8abe152c7b781851eea14440028621000616a447f88cf2eca3dc406f86071791037eab08648807301740c28f75000a188400180010316062470280852046037c0ca854b1df205e432485a911fe2f5c3038867021200e20c4c1891ee605e627f805d000205e20c4c1891cfe062c02e8005031a136c7b880970a0a3d5c7f680df0d5e47ea0c6c0032486210c47a883f110a20ec42380e1000a188428d84ed09de13a47bb8f7b1ee2532c04b83c91e263d8c6c3803f1e39062e000818781f6045477c81171e2607bc08580050c42000c0af90b5203e220c41f8d871e3a408c9218e04830b06140c382111ed9061e00281871ee618d40c285b90b022a540084187830a00044ca81871c0906260009276830f060427684b6830b00044ca8e051ede06147b984eb03023db42b281811eda03b400286210006000495d971f1cfe11e49218f711086136c8604185800a06147b685b90fb5061600286411e3a18d400089951c0a03a41b38f6f0006010403b8839119e48aa0c0c0050c42000c07e8d11224e406200bc0e10006490c00b883f1eee2214775417b9ebe2ddc7b14179a3722d64295402583d225ec012887e82a33dec1958f62828f3c4c2cf80050c42000c92c8b9324863dcc7b8883f09fa22146c38f1d0c7242543f097f92766166c2c941298b1a3dda089d24301c2495207fc76f0f161e047b18f7b0656434203ec0612a7500b63378382804b233c43384ad002a057a00bc0f10006490c41d883f108e22149c78d87089d0016001800101fe3db401689951c0a001478e81ab002e3dcc6888839119e219cbb48f6f0b023be48e782931e25005e03e802d000a3c740d580ff1eda00044ca8e05008200947b780171072233c91584e70a51005e0018016804b13fc19a852e800b00b400180250196044c2dd800482270d6c51d4025805a001403e85bb029d001601680ff1eda01f42e29007035a3c7470280250ede001206ad2031ee501ee1cf953a800b01040748003000201dc41c8843119e23d40028f7324065ad47b7807586ce48aa002c005202a3dda012c0ff1eda00b403e85c5035a381402090071e3a03a40cc8ef90b3e04a40018077107220ec43388c71c46256c00a8113004a19b424a85550a4e23f47b9896f171e1a72012c061075a00946028411083201d2016c0ff1eda01f47ba93351b2e035401695d5004a27f2016c07d1eea4cd407f8f6d005a3814020800300f621044568061192610440308c930ede5a841bb8f63082e) (q (ReplayFast.packedGroup 6 0x43c7898093021a3be4005810b002e3dcc073804300060004089924309b620f47b884791eae13541298f771ebe13b40598f1d017a2f547bd8f6b03f20ac2022c013002e3dcc1618f7905763d8c3bb84448027001475b8051021a3be40878f130406007400b8f73013200047aa80790162004c17882fb06023d8c19c837d08a23de40028eb70006201c0d1819b1eea3c7431484451bfa1dc426d8044802702c47bc80791eaa001475b8051021a3be4009801d002e3dcc073804300060274424888b120209a4135812b100e068c7ba84450d9e066c08185ae816301e47aa80051d6e01440878f130126043477c801d1ee6039c021800300020b24a7e8f630346066c18091851eea3c744268629251e02c445680b903da3dac1ac8f771892064203cc079013f3814001897280f3062470280051d6e01440868ef9021e3c4c10180151ee6039c02180990006000417d8f2d00ee20e441d88cf108e4e3c7b885051e1a3dba028c0051d6e010c00180511c0a01e49214081818616b2028cf73003a01447ba809f000a3adc0218003030a04e442e886510ea24140408f770c4616a2040c479000a3adc26a97d9275e3c4c2e38ded29063c740f880811ed5061604f801d0a96063204fcf7301ce001475b804300063dc426d809f109221840c2813883231dd47bd4185803a000c0028eb700863dcc7b884db02263814029854b1a9e47f47b740519ee6039c0028eb70086000c0288e05030a4e1c7b841858146007203cc18512e5014600e8f73000a3adc00091a729fa3c740d18ef90326039c02181a6803b3dcc7b6800324b238140028eb7003a3dd402881a11edd0146904821310910076904884910c2039c2a891f1002a01e200bcf7301ce001475b8043000606547ba80171eda15449048079109200540d840178ede3dcc0028eb70086005c7b884db09d2014200bc01d08ee06547ba876f1ee6001475b80430006005c7bb862309da27cc702859b00a6537200bc01d032a3dd47b980050002064478e8629002e38140298085033316340de4191803a000417f9703266d03e604b80032486166c26a85c702f63c4a00ecf730ede06547ba8f6f09d6001475b804300a2136c7b8847903223c7400180f91eee165431189f31c0a066c00e40f98ede3dd47b784eb000a3adc021805109b63dc423c81911e3a039c00085070ba24ebc17f820126121bbc07c83231ef246547aa91af1ebe3cb40c68188832313ac0028eb70086014426d8f7101ce000c3148a3511e222141128d8703da06420cac76f1ee6039c0028eb7008600040ca81a11ede06647b691a729fa028c78e81a31ee23be40d3c4db29ca4ab404f419989d606620d0c0051d6e010c00185790b023ddc77c80df021a21a4423908b241204e47b6854b00a647f20ccc4df00a106567b980051d6e010c0018e0524b23db408984db0327028c7b840df800a3adc001858101bd06267028f5500065a2c7b140b580024aea051c479000a3adc0018001014615e42c08f771df207dca71901f107e490c0c48e048147028c7b984fd00ea2f0478e40a38002028c702818d0b6a53f2051c0e71ede13ac0028eb7008611e4001949f00ee21ec41c88cf095a00540c98ef90afa3ddc0598f1d01463c4c0f981d9038d02ce0028eb703ba189c00b40a388f23dbc0738003000a3adc021807709d620e446784ad002a064c77c82030afa3ddc2bb80690112025c000819f2db6028c28480dd01660c8c05a8f6a81473dbc2758003000a3adc02180e700ee20e446784b300d202247bd86911ef2028c7b583370169028e00180051d6e010c0738077108623d441e8d570146485c7b1867917b251fc0da85f91511064e001949f203e473ca7081919e2613547bb418d88f210220c4c05329ea53f20c3c089000a3adc0018001021a07dc84b94e3064621a4638884727f63c720bdc0051d6e07640878839107621d442381c9000a3adc0ec800103e607c47bb8f6b0a0e3d0c6f1817a830b20ec8458181882e04da0bccef90223001475b810d03ba010c00194e510d2407c84584cb026d02b6a728ef880eb3dbc27e8001022201d470297590a523ddc056816baa3a39fa03ac1111ede001475b80e902ae20e441f88cf110a05ac0ee8e7f2eae4af42ee80751ed905ae27e80010a52000c3108635044a07b47bb4157800a399c75b41119ede001475b80030222381401e80e923763dbc0888e0501d2001475b8f1303ce074c27e8003000208940a9c6210a51044678984fd00025d642948f7702224a5c73f413f800a3adc0e9810f00063dd409f91f11c0a051c7b6414d800a3adc43c91a0828f11e402994de827f001475b81e712ee3dcc074885f1eda3f9c2e389488253171c7f3411581de458a056c4f709fa188404b80050006000404c81151e3a19040fd8c71064604a405681f903ee3dac77c83431bc604747af8f6305ee108c8cc8e05048e20e444d88cf24360b6a094c08909fa025c0028001025203840728e051ec605947968de31ef63dac4028b831eda11e47f38e99264a5d540e2412989ee01a486794af2192171cbb58fe71ed9045604484f700d2001475b8003000207b407181dd23ea08941918883205242d410194e31df104460028eb70c42000c0ec81111eea190478e8d87110221dc8d04111800a3adc08784f70006244c2e38fe71eda) (ReplayFast.packedGroup 6 0x22e04b800100ae06cc2c08ef90af23ddc28280711eda001475b808b03b202847898f7309be13b40c34097813201c47b680570006381407080970af23ddc06f901f107e445a04bce0500e23db402b80051d6e000c7b782471072233c433922b01760d9ca71845a8117004c6e380568113538443888d9245501c602b80b5014639fa02bc0891cfe015c02680b880af015c7bb80891cfe3dd425f8e0500e2027c0758f731ec602c40ad8f6f000a3adc00192bd01063db42a880f52ed5015e0448e7f000202a40028eb701663db40248507012e3c4c087808b011239fc001800105e202f4011804d00ae133c9d78e051eaa171c377806312923c7417f832305ca3d7c12682dd113e20f44108d1108de3dcc0588f6e817b022473f80b98002029a059c0891cfe00046ab93f50ba24be46284097811239fc00080971eee4a64a654097812e3dcc0448e7f097e547404fce0501da01c204bc0891cfe00046ab84fd012e175c053954100464be4268409781125d5c73f40899eea001475b804301123c7407181dd0172004c7bb84fd012e3c4c2ee8fe71eda1544baf8ef917221884a8487d91c99025e0448f1d000a3adc0ee80131eea043c0f3814d10c2255c09f8f6d11023f9c43b8ef481133dd404b80051d6e000c0448e0501c2490c04f8f1303b2217c0bd801302523db204fc0891c0a000c7ba809f1ede490c41f89031076231c41c88cf097e02cc7bb80051d6e17740608fe71eda1544237922b2a8616ac2a484f90d96123a04fc4bf011202cc7bb8e0508fe03e2044c0011aae022404f8089000a3adc6ab801303b23c4c0fd80bd08fe141481280e529960fec0e840e588fe14148129337012e00c400f81250246165c3be8936811300140448f6d028e0302044cf6f1eea041477c80051d6e043400180e5020603047bb8089245640047bc84f90f023dea082cf75000a3adc0018001033602140298f6d261e25aa044cf6f08de001475b855100d2010c0448003000204340728f770402040c915954301761a44a719205003621a44388f5f118e2414126854921e216aa081c8d12116078c8f840e59bde4084bb540c1800a3adc0f18012817b07ecbaf900b023a5fac32140b9897e02cc0028eb71eea000c0008d5701c607b40ee8625002608940a388831eda4324bb5809f1edd02ce70280e100e1027e23f85050b36027c29540b18002355c2cd847f0a0a349404fc529010304c4aaf40798a0a00046e38f1d01d2038c7028e7f0a52013442b40719eea3dc40028eb71c0a00f4031800300e23dcc31184ed00ee27cc41c883f1206020403c8f6d0aa205f2040c911119e13b43118f71000614142848f6f1ef61dc470f86950e5e3c342d687310fce17ec23a85e30b9901e67ba80711ee6188c70284ed0006001475b803d00ee20e44338def1df220fc481809700c60004a4285c7264a01e406e83230bc63c4c08e849f2476405c0404079800a3adc0fe8203020a3c72038c00109fa14a43108f75000a3adc702803d000601dc41f890300e24dcc7b6407189fa001423c8fe71d324c94038804502621ee432d849e80e3000468440459c0a01147aa800300021dbc3c587811ec63dec075832b300a210445690d101820d62022c67f000a114a00bcf79002e005416940179ef2006417880130132001400080531fd2005c17d82cf067201141be82391e3a36fc91d8bf12a9e0072022c3390f120074aa7908c803b127c8fd8070802f004c7f48017269e01840298f7905e20aec12b8f6305ee3d7c1db86810f1e0edc3408f7b0ee60004684870d01a22d7200bcf790032188417880130002140c00b82bb1ec60bdc7af8db5068a3dc406e80fb04623dac78e88ab0ede08ba00bc5030132000417d82cf1e5a1e14be64015800a3adc02180151c0a0aec7b180171ef60cac3b983d4802f0054702801305763d8c0728fe90032001475b80430002140c00b8845013a0bc417b8f5f0a5236d41a286211ee2037407d823103ad005e00980151c0a0aec00c8017003a09f400985031ec6000402280dd18e2080c0bc8f1c808b0d147af82f715550076281849f000200747f480050509007629485ef093d005e43a80130a06005470282bb1ec603947f480051d6e010c789810f002e0bc404e884d003a22b43b783590172071a00bc8cf0026005400b8e04803b001475b8f13021e000c42588850026000429786211b0e3c74800819b0372071a00bc06104ae140c7f4805f00321b1c000822f032e14a438e8273063612843dc8477011a3dc200ac0190d8e004c0028eb70086000c000807301c2490c4b98839107620fc17888cf10ea422c442979d1ec60054789810f299204dc2a5839704ae45e400b850302ca1e141d193e903ca114411982231e39005e34080051d6e043c0008045060e0ce4386902903ca071a00acf6305e2017c00c80051d6e000c00b801d1ef601148dc8f6f26c211b400a94cf2b9101167bd86c70cf65d5474c8f71008a3dbcb478fee808b11cc9b0401d800600042818785067e0e8c9f48c7108a218841138f1c802f3d8c178805f000a3adc00183b7060e094c340867b0302001475b810b021a3d5c77c870d04060592009c045002e0b5400b8f63008a381400e801300be000c33f897305e20bdc0834051857a3de200bc045013e0bc4702801d0026017c0028eb700a2)))) (q (q (ReplayFast.packedGroup 6 0x20fc0ab401d8f161e040a840178126000419180dd0a063dec19b833106ae3daa00ac0171eea00747898093002a080c0128e191c09009602b8f710016001475b80030002018c01e80e900ee20e446782ad0646037427f808c802b05e400a401d802e3dd400580571ee2001475b85c9129237b470288791fd242d40d180ac802f009400581ed0006189400b822501c6005200bc881108e4af40028eb7001607b401286250076381473f92ab1fd2014c00289a51612005c00e82c30dd2030c589403b807a28c487191a2804b001475b81dd002b4af473f400b80ae3dc40028eb71eee01d47ba800b09e23dbc00a8e05007a28c441c88670b1a02b200ac20f1eee01d402b8f71001613c47b784e91ee6001400a8f6d0b1a006e0028eb71eea154410780571ee2000c77c81bd021a41d40408e7e802b06647f4400b80163dec00a8f6b03d601d47ba8f7700ae3dc404780051d6e00040128e05007a03a45188097107620fc194832f108e22147b1801b008600ec1038e7f0c523c4c1848f7303a6217c8da8f6c804b002c7bd80151ed601d47ba8f77041e015c7b880051d6e0004039809900ce0ca41978f6300360aec103820b1eaa3c4c0de810f03a600941648fe91ef23db4337847112ae15244668864804b001475b8f7700163dec00080151ed601cc04c8067065e006c1038f1303a6082c77c80751eea083c0018f7300f218a473f8025011502667bb80691ede01941a840739eee01d4107800501e2038c0778f731cfe3d8c048816504161bea033cf7700163dec28780151ed607ac03a8f7500ae3dc404780051d6e00044298859124a211c456887f008639fc048804d00ce074c0528f1305e2081c06e833f21763d8a033c1eb00ae3dc4047892510fe000c8fa8115240e18847b18ca31ee5010e0f580051d6e000c0ee80792556045411182f11ec61144033400b802a3dac0f580751eea3ddc10780571ee2023c0028eb700061c9419b800b1eda01cc73f804301c6077403c80971c0a3fa40de858d1ede01a42398d0d25820abc43f81151ec5025e0319079146101ce00580b51ed9002e00a8f6b066e07ac03a8f7500ae3dc404780051d6e000c2a880471c0a01cc005816b010313740ac407380ae3dc404780751eea00547b581eb066e011c70280051d6e15442448f7700e603c407180ef1ee639fc7b1804d0592499c7bc82bb0c623d543458571126501ce02b8f71011e07ac19b80471c0a11c40028eb70aa2012486788c90922014626e816a808f018c0749079008d005603a8f751eee083c02b8f71000a3adc000820d00e614046f58f5f002a3db4024855108e2014470281c300c603a4023883b107a231c24884dd1cfe02446248f7b0562079c0f48f131df20474211925080a3001475b80751eea00547b685511eee015c7b88003000201447bd9011189239fc04984dd02b2043c7894051800a3adc00a8f6d00923ddc106800100e614046f58f5f00ea083c02b8f71066201444ea809301223c4c6c08e7f130a1374738405180ae3dc47af86f1000a3adc7b1805105863d5412691ad02d501467b18f5f00ae3dc43788725000a3adc7ba8f6d0aa23de43b984450ff615c4a0c8cc0802b3ddc106800100e614046f58f5f00ea083c02b8f71000a00547028fe9037a16347b7847300a23de400c8c4913aa3deca1c8f690d223d8c9b0877306fd014610680010a0237ac7af82c305923d547b180511b763dea028c0ef00ae3dc400093910ede14aa00ac0e9000a3adc01e8f77041a000403985011bd63d7c03a8f75146220ec42380811cfe077404e8b7705f63d8c00a8050810320e444d820d000214046f58f5f00ae02448da8c4909820bc4a1c832305bd01ce03a8f751eee015c7b880051d6e000c0008f7300f218a473f809118923dec0398e05007a004451889f31eda20e43ba805911363d8c05293d702b60bc47af8f55049a1fda039c0571ee23ddc7b980f100ea3dd431480791cfe02047b7847300e600040488c491ef6025c16482af1ef25f443b890c911de28d204bc07500f239fc7bb8f7301e23dd431480811ede01a40268001012231247bd80571ee2023c7b18ea3042d0206000809118923dec10680571ee2142c04080dd1bd60c8c19e8f5f1ec62f643ba88f30b6224647b6873f08ee488a045d07503323dba040c057000240441068deb287101d603a8f7680f3001475b81dd002501d62bc8f6f00ae3dc40028eb70afa5d9404b8ef880e3006400087770ee23d8c56d8f7a80af015c0388081096d01c60388e7f00f23c740028eb703ba004c03a8056810301e478e81ed00e239fc0028eb703ba004c27e80e300ae000c00085811df2054c0b0407181023dcc03c8f1d00e23db402b80051d6e022c2bc857d1ede3be4275922b012f4084a72408b80f23c740408f7301e2001475b80031eee07b431394f9012e21fa040c0791e3a015c0008d5709fa01d423f859b1a4a0204901407980ae022c03c8f72807f035c7b98e0501da018c00080331ed607d416a803f1e5a3c947af407980e23db402b8003012e20e46888e05036601e204bc0711eda015c46788672ed23dbc2bc80df1eed01e603c90751cfd01e60388f6d00ae001475b8097036601e47b7808b1ee6004c07384df2ed213ac0ec90c91e2623bc9c082b6811713f45e0407980ae022c07380791ee5) (q (ReplayFast.packedGroup 6 0x143698477281e50b48a284bb1c96127c3aa80c31995007600d8f73002a005c3698f7b08ee015c7b880051fda4a14a07942d228a01f4725849f01860a0c96c844319f1006e00b8013002a000427f9203008a14aa00bc001002e3dcc00d8ef9257639fc0028eb7021a3de400c80131c0a000c921883910ce057c6a481f71ed63ddc4ea82d4803700547f784ff1ef2006423b80051d6e004c702803d00163c7402b8f71011e000c00081fd0b1a16048bd8f770ff20c8c279801b1ed607e400e81651ec603ac88c401d9ed63ddc00a90251ef65a3c40c88050cb2034c67a80f3178d006e00a84ff1ef20064009800b00663c7200bcf79000a3adc0098e05007a00540058f1d00ae3dc400184e901da01dc42188f5002e3be40fe858d0b0201ec7bb86231ee9005e00180131c0a3de40028eb7007a03b403b883910ce20f42888019002a002c78e800129c6473c0fb8f131eee142c01f8c708027015c7b88001002e3dcc00d801309b6046a009c015003611dc0028013281e1022009c0150036004c23b8053000a00947bb94dd003900960098f75002e3dcc3118cac803b005400d8477002e3dcc0058f1d0402142cb68861f036a0d4c36e844500e23de200dc0051d6e3db402b8f71002e3dcc26c80131eea15446548013000a4c3a009c01700163c7402b80051d6e000c00081b3234e402483a801f1cfe3324030801314ba076409a8f13151607ec75094090659005e00a800b1e3a371c00a84ff00163c74002801700a611dc250940f227d005e7ba800b1e3a015c0028eb700063db42a880171df2066c80590751cae4a1473f8a3f2bee076478940179eea3db40058f1d002e0b0c7aa801b1cfe01348cd401b800a3adc086806500ae3dc4238804900163c74047801d104e207c45688690035007602b8f7108e213740028eb70aa201240128497021a002c78e800304ca04ec42e801d10c500960028eb700163c7446588c5003b22b4433801b9bde3ddc07f9000802f001475b8f751eda154402b8f7108e2012400a84ff00163c740008f790032547473f84dd092223144338def1eee080491e840d2001005600a8f6f00163c7402b8f71000a3adc00180171ee6006c8058e05007a03b49d2401b802e3dcc7b780571ee2188400d951d1cfe039c26d8d668037005c7b980571ee23dbc27880111c09005e00a8f6f00163c7402b8f71000a3adc00180170c42190431c863f1eea3ddc00d801d033638140158e7f2eca4af446a8f6d12064dca00ec00b1e3a07f402b8f71000a3adc00181752db64c24942811f1e260e942e4833a8037002c78e80170c72000400a81fd003608f4a2980052f0e19041bd863f1d6e57f498496a30fc2265c0968a6b083a10dc64083651fba0a2a00dc16f0029005e0058f1d002a07f402b8f711ede001475b80030002402c11f8e05033e3dd40158e7f2eca4af446a8f6d1206154401c85aa8023002c78e80571ee2001475b8003007a03b400880771eda210c47a851b09b6371473f4015802a3be402b8f711ede5d940028eb7021a015c7b8847309e2000c00088d111aa237480f84c729c2473c6a48f771e263dac0498c49080650e200ac0051d6e3be402b8f711ede13c400180151eda137473f951d1c0a012491588d511b2407c4218ef129c5005600a8f731ede002c78e8001002e39fc00d8e05234e165431c96b48037015c7b880030055005e00a92bd1ee5005602b8f7100163c7426d84d91cfe37147b6400b8002005403c8e7f00164aec7b6400b802a01e473f800b1ee6189c02b8f71000600440624015803600547b6800b00ae3dc40028eb7002e39fc26e93fb1092211c85a802501be3dba00bc017003a3dba00bc01b002e015c7b880151eda11c40028eb70092002c27981ed011e000c2c080df1df2407c032810d017e2094a7480e91ec6010c702401d802e002c0f680571ee2007475183f2804b005c02b8f71001613cc0f6808f00d2214c00ec01b002a3db402b8f71001613cc0028eb70006038c0748e7f1c0a548477c810d0111006e00b80571ee200547b6800b09e607b404780051d6e3dd40238e05003a3c4c01285c72bee006a012cf75004a23fc0028eb7001600547b685510c4a062a012c0571ee2023c00a8f6d001613cc0f68017008e381423888c300a2131200ec10f03a617244ab94c71bd9005e05780051d6e00547b6804900ae3dc4001801d1df2005c70280250b024e947b740259eda002c10780051d6e000c7ba81c30c4a154453e8e5714f1005e00e8ef9000a3adc012810f1e26080c00b4025803a3be40128f6305763d5405b80af002a3db400581ed00ae3dc40028eb70006000401d8f5f065e0cc41268f6b1ef62d048d28ca3110a024c04886211cda089201dc01d1df200947b18323002a3db400580571ee2001475b8003012a00ec7bd83371ed608244af8f6f00c603f47ba95211cfe0b2426e8f7927f64ae45d04063800a3adc0ee8d4b1cfd00ee02b8f71001613cc0028eb702ca328c10186211e26074c224402580020ca4192832b1ed63d7c7bd80952349007605b80571ee200547b68471000a3adc024800b03da023c001810d29ca48140128e05022239fc0218f63064a00ec7af801d059e0c348564043809a0aec7aa824d27ae3d7a01dc0571ee20004194832506563dac7af8f7b01f6140c2964025a03e) (ReplayFast.packedGroup 6 0x52c02a8321229e49d42f6898f01060a5c03c8f2f1bd23c6479d8e73005a3cca00ac38d28be05c400d800b0fc214e43de83bf21d6010c20385ed2676005412f858128f2590ca8686be803f05cc5f3838d003e042403e815d011357c4040c0832be501f60b880da803f05c41c687e10a721ef42f6933b0afa1784a3c801f02962bdc1de9260803f1ef43f0838d0bda14e42f094792a2e14ec00d800b00420154335831f0642100c163890a80370e34390945f0cba006c13e834100fa05c420983550d16007c02a82c73005007e1c6945f003e09f4390834100fa05c41aa801b21d60efc3f08f23008501f61c6827d00fa030c98d801b17ce0f84af9407d871a517c5ef85631ad5007e0b785b517bd006e6b5801b093a0e34a2f904b1bb62f9c00585ed087a149c243869d0a6a3e9200dc72104fa0d041c6945f0cba14e400d841302e20ee49898d6b0ac60e24201823a80170e3438d87e128be256433486670016503c15a8963260609d4174827f1382088400f803700fa573a00fc01f12120742005c7e100c2517c33486670e3614e43de896326060ba471681170016370c18f407d8e3614e43de896326060ba414681cf1e4627e402f82b480f7284c0b883910a721ef43f0978d154a4cec987850b022e0ee46c283d915e631da03cc21b043901de1f0826e80eb01fcaf94019829e00644cb8ec880e73504400407187ee4cd2037c0270f2101a6364844480cf1c1c3b340658e3e1bacb1a40638f921b24008400d8cb63d4c00683ab05cd016e60080d1280d01060da800f084e1d8c3768fc11f9a3eec275922b08de234486488c711de018c310805b0a96124408c80411731018e80c851b1c8e039c581405b8b8a365c7e7405780fe1f9a012c3d3004900f61d0803c80a30f6c1ba92c4809b1b9c5c6404b8a86050a023cbb11b2d0116b7087fa807f01fc87c403b8e2a0af4301403986d6347413e97888067144c1e7402f96de24a44a889271faa1cbcad78c2f2bd2500cbc9877a805729ac0799468804b018452d401786ea03ca009c71d054a1b9cb928061033a030c13e80250056004c00b96390095005e061871d004a004c01580172111004e03080130e3a011c01788a1007e00940688013005600ec01c817f008a1c74afb80c30066512c3414033a07605d41bb8032808b00ec2f78d1e8073018400983f0805f0184009871d0f7600e432c802f2d5a052c022403991421c74012803f26222e341f08379007203641894047afca053a022d40f1a61004e2dc871d002600bc01580230cb20f0cafe402fadbe1a12009c71d008a1a0c015803b0c8a17bc250802f24765bf409080250c9200fc030827d151a004c0dd81c32bee534402b878e808b00ac090803b0c8a029c2f7871d2dfa00fc01287b30f56197432f87f1008a018415c89dd07ce012c0ce4045902a070462080372bee01344d2403f805600ec38e87bb008a1b9c01f868525961ecc3d5805324da17bc2df8644807f1c7437382bb0f2a14945be802504fa004c8568045057e4d3c3c7964d055200ec4ee804700a206f4afb80011b0200fc068804b1f0a3e3c74893cb075a225a01fd5f7007e015e8d2840a80a30184022802b0076011c32285ef2a762a340978bc4809b3c5c2238f3a808f1c7437382bb00de1e52022c6e7005600ec38e83d10d0a4b2c32e80531fd20da4250402b8e3a1eec0158ff51c4d00ae3ab802a80870e34140403f803227344db8a331446026c515403d80b6052a01dc71d0f763fdc38e806111ce009c98e4039819a033c3b6402b80c20ddc37c40258cb6359438e8061004a0d340158ddd2602058c3a587830f0a02acaa7868304c6017c55b94d10c76184c5eb8127029e4d64235846d06e2001c7598ec508423b02015c0251aca00ac2f593b3039a07fc55b402b860a148c3a588e6804b196c6088025060a1eec79a4025a83600ac38e8061004a196c6b2871326020bac18c84b10c76389c3c0954f0d064c2c02f8a8d007635d401c823305460ff201cc033007100ee30988571fd205b47f840399aea0ff42dc816d037500ce21984688057359418740278c7a18cc09340258dca5c9200ec6910485006e3dd8b26802f094c00940158afa4a32009c2ef17e2564a008c729046d002e02a81170295001601a80230511000e2288cff1a0e28945138d030e5e1b240028bad0006341407983652c065e3c5b5848f03f225b41938026800b0184b19400399fe1b2439784510f9260441fb836b083a173c13182372a063402000c0171eee001475b80131c0a00f400a800300023a7c06f400180223db4009801500163c7402b8f71000a3adc00180011eea4c3c2a88a79037e164400d84dd1cfe007426c80d4803b170c6628bd30105006e001800500224c3c75b8f6d1eea154453c8013037e05a46b780571ee2005c7bb84f308e2381401e8491118a230c262886d0b8e0744789401780223db40098015000a3adc001858d0af216140df8f750ada25aa008c0051d6e004c702803d002a000c00d8f7301da009400d8f7300ae3dc400a80170da63dec27a80131c0a3dd400e8f770c46004200ec013003a00540058f1d000a0004100858d037e08fa012c5791eee46a406f401d8026381400d8f7300ae3dc400a80170da63dec27a80051d6e00f43108003003a1dbc4f9401d803a005400b86d31ef6))) (q (q (ReplayFast.packedGroup 6 0x319c5ff87cb082e00442208b9e802b19b43b786ef08a2000400a841d30221c8a00ac7c900210006030801500023bb44a582e9002e3474043400180c20004007cc0108322c3a000c015003203cc000896712520344007940680371064603401380262fea00cc08707da10f400ac51908c9001e0308eec800b0fdc002400180320054000807f21f2001c00d80150cb22eda00dc01900fe015c3e290f919d1006600c801500021ef40364019802a018400086f8802b01fc3f58019002a01841e54019acf2005402b87c500fe43e400d8ca10822006200dc07f0fd643e43598278803301fc0308c4c802b015c3e2801b003a05bc00f801900c210ec6ca88b3002a105c4e440198036006200fc01b00fe1fac87c87e31c165aaa00ec01b00fe1fac87c87e303be01840db84171c16295a00dc07f21f20f043f5827900fe1fac2cf80570f8208e41f1816f28565ebc027801b0856059a00dd7af0552020a003c087000e2e9a00cc07f0fd643e4b4f401580fe096c3f54013987a300a004c009005d003e1318082801b0ba4006400b9b1e3e02004c061134610644e940078012001c20d82f101e6105c56b805107dd002600480f3007e259c49484170106098c030801700b5002617888a0800f19b40da400586ee05dc404980b25ee57442198007002601340048373233a1e4c11f97ff05225aec16a82d70dc60a6cbd4800500520052004c177000e004c02695d108664bdc40486eb0dc2003c00485c50a7208fc81397ff01ee006c00c8031006a119c0ba8f2305c2133c745800a80334bdcae88433047e03dcbff90270dd6003c3708013009a0ddcc05880908c200743ff85ed06ba00ec0028018803b3cc4179401b90120ddc2b091fb1e620bcc23040098dc21bac0bb800700260134ae8843325ee20241bb823f204e5ffc00480f7003647ecaac846102ea017c0a582b280371bac18e933b0033133c00accc90015004eae8843323564bda003d5d1086610c497b817700260fac00a80071f0e148c320863f0f6a1ea4206818f2402006200ac3eb25ee20241bb86df266a417c375879f0f5e5a0480480211a31001e0bb8809002a0fac00995d108664bdc1bb800706e61e543c987ff0522006c0a7802b00323b24762840d01a21d4428483470f3e3b0c8d393b1182a2e5200dc37706e60fac009940f08ce441c12c82d6800f05dc40483eb0026188497b837708a21dbc370801b0e3e1dfc0548007281e119c883825908c1001e4e3814f0056127c75d8ec51d96001c75f935f09de137c22c401b80265f943c8814f0056009c6a09046802b004c97b83770e2e0054bf286eb029e00ac6a080731fee01ba00ac375034a1c5c1bb919d07761e7c1e885250e9a02140a482ce8013053c0158008801f1ef42e28d971aed002e04380f3196d0006011802d002a006c5f3838d00161f8429c87bd05ea517c12a81af04e21934b2184831426090401e8061128e15bc79187ff00020aec8ec907505860a7415480c701920404a0895f70f2a33240338d81003a2c72000c24104c60bc400782ab0dda0af4000876f003e06d401b401f9e5e37a47538f2700921ff2007c241003e003c1b78040803f3cec7188fa11f4e007c7cd403d85ea00b43de85390fc2002c1c6801b002a008c5f382711426517c0d7848304aa590c32686a9007a15bc987859f057e090413182b905820104021807929622912021cf491bea3d047a2813d1e5501063ff800f036a0112011c01504f614e41c687bd26ce00b400d8be718ca128c011856f008e036c00d838d28be193400a826317ce050403b95f300fe52c4adc403780f229142168a74804714e41c687bd26ce006c251802d0046158c03d80da8047018429c838d0f7a4d9c00d87e118ca0a8400a8255005a2f9c17a82410046024483a803702e20a9c160807502fe0092011c0150ffe14e41c687bd26ce0a843f0825500820ae410f9411004600da020c5390f7a0a841538250805b0e344288df70a721ef46c2935a802b00b400a85b502de0e343f085390f7a4c3c2b481450ffe0d041c4804b04be38b2016c01525f637dc28585b502de006c1c6853923f6556472c84771cbe38b401b96d10ffe177c02c805322560c846f181ba802b0bd400a838d07522f9c04040238fc205c411d840307b1005600d8be7071a002c3f085390f7a005438f945f004600b412e80430cd6590c8c18a130a4e003c37681b50082109c3b18fc91f7613647e64043854200b600a871f071a00b402a80230086002c35f9711220e5c3ca2f94290ffe1f84168830b06c20dac7548d9d2526573c4a04055805a14e41c687bd17ce008c34f8055009e0b2c4a2826f03050156030805506d63bb202ac061059a0f840404043803606d2016c00b00360e34a2f8061128d008e03087bd0a721f84005838d0036517c011927304ba361433540238a721f841c68be7003600543ff87bd24e651cc2b4858107b210bc040401580360e3400587e10a721ef41a08015005a0084011805506422edc33580431b0a12ec1ec836d084500b6016805d068200dc08b834b17ce022202ec015071a517c01687bd0cca3eac1764043802a1f8429c87bd1f561662016c38d002a1f843de8fab0095007e0748b88802b006c1c687e10f7a005402e9584802b0e3400f8a1302e605c45f3800b0fc21ef400a92611c1e) (ReplayFast.packedGroup 4 0xb62001c3ed00160184001841d04fe138a001c06100020fb4199868d0022111425280030c421cbc3e48013129d000e00a800300c2566a00ac0090007000c00083ed0666021a001c00100e200442db800b195a11140658bfb000201c42cf868d07f216cc01280030266107a008c01100020fb4032836f089a1c52008caaf07d9002e0308eed0a620002002c061000900261cb8eec800b3bb43ff8001035200440028d6d0e361c8463481b5010e33bc00486e319c500266598a17088a0bc400080710b3e01a4397800907ee4d2c5df820f198201ac2de8cd2800b00440d4800100e2167c06586e307ee0014222801518022d945ff871917ea021c1ca84a50b9e1cbc00b852717f6092c03597411f5e0be410786ff0015005eb4a8000802b000437185cb002a021c0da81a9000a111400083f70196005c63782670b9d005e00a8087035200140348001088a06d40388417174e270c5ca8009091a16cc5cb401580221c641f240118002004436394a4802306a40088445000b032c00086e307ee001421c8024802300443b786ef000201c42cf80cb0dc60fdc00a81b5072a109c20b8ba726960554107806b0b6e335a00ac00107ee1b8c9dc86e90f9e109c01940118ede1bbc00087290022021c37183f70dd200ca008c1a9002a032c22880010dc6)) (q (ReplayFast.packedGroup 2 0x32c5de4003800e032c001800f000e114400283ed000210d4c088039088a10740318086800b002c58a8415083232240658c068007000c0058061180e5784001800b162a000c00580cb0035000e1f680010006110400884452b5e25f4494872f07da002c3468005001a004a001c0090005004e043934d1312) (ReplayFast.packedGroup 0 0x400186e3000d000e00189e10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42725 : (runProg 6 (evenMask 217) (s42725,get4 s42725 0) p42725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h84 h93 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z740 71),(R (R Z4482 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1485 93),(R (R Z5359 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2425,Z6806,Z2425,Z2425⟩⟩,⟨⟨(R u84 Z181 84),Z3470,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z905 84),(R (R Z4844 u36 36) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1700 65),(R (R Z5593 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z6967,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z367 71),Z3727,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1088,(R Z4990 u78 78),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z5770,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2751,(R Z7250 u28 28),Z2751,Z2751⟩⟩,⟨⟨Z553,Z3884,Z553,Z553⟩,⟨(R u57 Z1239 57),Z5217,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2224 107),Z6602,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2910,(R Z7647 u28 28),Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z777,(R (R Z4510 u36 36) u100 100),Z777,Z777⟩,⟨Z1562,Z5378,Z1562,Z1562⟩,⟨Z2454,Z6833,Z2454,Z2454⟩⟩,⟨⟨Z270,Z3522,Z270,Z270⟩,⟨(R u84 Z952 84),Z4888,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5646,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2642,(R Z7058 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z428 65),Z3760,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1128 u94 94),(R (R Z5009 u78 78) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2055 u36 36),Z5872,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2816 126),Z7419,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z580,(R (R (R Z4074 u36 36) u78 78) u100 100),Z580,Z580⟩,⟨Z1328,(R (R Z5254 u36 36) u100 100),Z1328,Z1328⟩,⟨Z2254,Z6719,Z2254,Z2254⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7752 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z807 u78 78),(R Z4743 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u93 Z1590 93),Z5403,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2498,Z6871,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z318 71),Z3619,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1011 84),(R Z4939 u78 78),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1879,(R (R Z5668 u36 36) u100 100),Z1879,Z1879⟩,⟨Z2663,(R Z7130 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z476,Z3808,Z476,Z476⟩,⟨(R u71 Z1167 71),(R Z5039 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6130 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2849,Z7466,Z2849,Z2849⟩⟩,⟨⟨Z597,Z4204,Z597,Z597⟩,⟨Z1376,Z5290,Z1376,Z1376⟩,⟨Z2284,Z6751,Z2284,Z2284⟩,⟨Z3018,Z7832,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z88,Z3415,Z88,Z88⟩,⟨(R u65 Z856 65),Z4791,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,(R (R Z5444 u36 36) u100 100),Z1649,Z1649⟩,⟨(R u121 Z2544 121),Z6896,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3670,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1049 u29 29),(R Z4959 u78 78),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5697 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u84 Z2699 84),Z7167,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z517 u43 43),Z3840,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1209 84),Z5193,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2173,Z6462,Z2173,Z2173⟩,⟨Z2869,Z7577,Z2869,Z2869⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4321 u36 36) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u84 Z1425 84),(R Z5341 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2342 u125 125),Z6773,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u121 (R u107 Z3060 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3233 u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R (R Z4488 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5365 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2429,Z6811,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3489,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,(R (R Z4848 u36 36) u100 100),Z915,Z915⟩,⟨Z1712,(R (R Z5597 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2611,(R Z6993 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z386,Z3735,Z386,Z386⟩,⟨Z1105,(R (R (R Z4995 u36 36) u78 78) u100 100),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2761,(R Z7255 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z561,(R Z3976 u78 78),Z561,Z561⟩,⟨(R u121 Z1270 121),Z5237,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2230 107),Z6638,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2920,(R Z7690 u28 28),Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z782,Z4584,Z782,Z782⟩,⟨(R Z1574 u29 29),Z5390,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2472,(R Z6841 u28 28),Z2472,Z2472⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3547,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u84 Z999 84),(R Z4924 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R (R Z5653 u36 36) u100 100) u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2647,Z7075,Z2647,Z2647⟩⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,⟨(R u7 Z1137 7),(R Z5014 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5986,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2827,Z7440,Z2827,Z2827⟩⟩,⟨⟨Z584,(R (R Z4079 u78 78) u102 102),Z584,Z584⟩,⟨(R Z1339 u94 94),(R Z5260 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6725,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u121 Z2953 121),(R Z7759 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R Z4747 u78 78),Z811,Z811⟩,⟨(R u93 Z1595 93),Z5408,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2505 u128 128),Z6884,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z3635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1015 84),(R Z4944 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1897,(R (R Z5681 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2667,(R Z7135 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z486,Z3823,Z486,Z486⟩,⟨(R u71 Z1174 71),(R Z5043 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6202,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2853,Z7477,Z2853,Z2853⟩⟩,⟨⟨Z621,Z4236,Z621,Z621⟩,⟨Z1381,Z5296,Z1381,Z1381⟩,⟨Z2310,Z6755,Z2310,Z2310⟩,⟨(R u57 Z3029 57),Z7842,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),Z4796,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5450 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z6900,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3677,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1058 93),(R Z4963 u78 78),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1981 7),(R (R Z5701 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u84 Z2707 84),Z7184,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u107 Z523 107),Z3860,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1217,Z5198,Z1217,Z1217⟩,⟨Z2183,Z6518,Z2183,Z2183⟩,⟨Z2875,Z7587,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4422 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1429 84),Z5346,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2347 u125 125),(R Z6783 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3258 u125 125) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z761,(R (R Z4494 u36 36) u100 100),Z761,Z761⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5369 u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u107 Z2433 107),Z6817,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3500,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),Z4863,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1734 u36 36),Z5627,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2620,(R Z6999 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z398 1),Z3750,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1112,(R (R (R Z4999 u36 36) u78 78) u100 100),Z1112,Z1112⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨(R Z2769 u125 125),Z7300,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z572 u28 28),Z3998,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1277 121),Z5245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2235 107),Z6694,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2928 u128 128),(R Z7696 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,Z4704,Z791,Z791⟩,⟨(R u93 Z1581 93),Z5394,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2482,(R Z6846 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z306 7),Z3564,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1003 84),(R Z4930 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R (R Z5658 u36 36) u100 100) u102 102),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2655,Z7080,Z2655,Z2655⟩⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,⟨(R u7 Z1145 7),(R Z5018 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6010,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2832,(R Z7446 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z589,(R Z4097 u78 78),Z589,Z589⟩,⟨(R Z1363 u28 28),Z5272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2269 107),Z6732,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 Z2961 121),(R Z7764 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z4768,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,Z5414,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6888,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3644,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1019 84),(R Z4948 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1920 u102 102),(R (R Z5688 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2688 u20 20),Z7148,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z490,Z3827,Z490,Z490⟩,⟨Z1191,(R Z5048 u78 78),Z1191,Z1191⟩,⟨Z2151,Z6342,Z2151,Z2151⟩,⟨Z2857,Z7484,Z2857,Z2857⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4266 u36 36) u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1389,Z5305,Z1389,Z1389⟩,⟨Z2323,Z6760,Z2323,Z2323⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3430,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z892 84),Z4832,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1666 1),Z5501,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6925,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z3692,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1076,(R Z4981 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R (R Z5705 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,Z7198,Z2735,Z2735⟩⟩,⟨⟨(R u107 Z535 107),Z3864,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1223,Z5203,Z1223,Z1223⟩,⟨Z2188,(R Z6542 u28 28),Z2188,Z2188⟩,⟨Z2884,(R Z7591 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z719 7),Z4431,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1434 84),Z5350,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6789,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3263 u125 125),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z770,(R (R Z4502 u36 36) u100 100),Z770,Z770⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5374,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u107 Z2440 107),Z6823,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z247,Z3506,Z247,Z247⟩,⟨Z943,Z4883,Z943,Z943⟩,⟨(R Z1738 u36 36),Z5636,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2634,Z7037,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z421 65),Z3756,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),(R (R Z5005 u78 78) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2050,Z5866,Z2050,Z2050⟩,⟨(R u126 Z2803 126),(R Z7401 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z576,(R Z4053 u78 78),Z576,Z576⟩,⟨(R u30 Z1305 30),(R (R Z5250 u36 36) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2239 107),Z6715,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u57 Z2940 57),(R Z7743 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z803,(R Z4735 u78 78),Z803,Z803⟩,⟨Z1585,Z5398,Z1585,Z1585⟩,⟨Z2489,Z6865,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z314 7),Z3609,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1007 84),(R Z4934 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1805 107),(R (R (R Z5662 u36 36) u100 100) u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2659,Z7103,Z2659,Z2659⟩⟩,⟨⟨Z462,Z3801,Z462,Z462⟩,⟨(R u71 Z1158 71),(R Z5034 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6038,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2838,(R Z7450 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z593,(R Z4117 u78 78),Z593,Z593⟩,⟨Z1370,Z5285,Z1370,Z1370⟩,⟨(R u107 Z2275 107),Z6746,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7808,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3388,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z4782,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5437,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6892,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3651,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,(R Z4953 u78 78),Z1023,Z1023⟩,⟨Z1925,(R (R Z5693 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2693,Z7159,Z2693,Z2693⟩⟩,⟨⟨Z496,Z3831,Z496,Z496⟩,⟨(R Z1205 u20 20),(R Z5052 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6418,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2862,Z7518,Z2862,Z2862⟩⟩,⟨⟨Z657,(R Z4271 u102 102),Z657,Z657⟩,⟨Z1393,Z5312,Z1393,Z1393⟩,⟨Z2332,Z6766,Z2332,Z2332⟩,(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3445,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z901 84),(R (R Z4839 u36 36) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1692 65),(R (R Z5588 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,Z6951,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z363 71),Z3708,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1081 30),(R Z4986 u78 78),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1996 7),(R Z5750 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2745 u61 61),(R Z7217 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z547,Z3880,Z547,Z547⟩,⟨(R u84 Z1227 84),Z5209,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2220 107),(R Z6562 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7595 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4470 u36 36) u100 100) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1439,(R (R Z5355 u36 36) u100 100),Z1439,Z1439⟩,⟨Z2411,Z6795,Z2411,Z2411⟩,(R Z3123 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R (R Z4485 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1487 93),(R (R Z5360 u36 36) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2426 u43 43),Z6807,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u84 Z184 84),Z3471,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z906 84),(R (R Z4845 u36 36) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1701 65),(R (R Z5594 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,Z6978,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z368 71),Z3729,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1090 30),(R (R (R (R Z4991 u36 36) u78 78) u100 100) u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2013 71),Z5771,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2755,(R Z7252 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z555,Z3885,Z555,Z555⟩,⟨(R u57 Z1251 57),Z5220,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2225 107),Z6606,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2911,(R Z7648 u28 28),Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z779,(R Z4548 u102 102),Z779,Z779⟩,⟨Z1563,Z5379,Z1563,Z1563⟩,⟨Z2459,Z6834,Z2459,Z2459⟩⟩,⟨⟨Z271,Z3524,Z271,Z271⟩,⟨Z969,Z4903,Z969,Z969⟩,⟨(R (R Z1761 u100 100) u102 102),Z5648,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2644,Z7061,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z430 65),Z3762,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R (R Z5010 u78 78) u102 102),Z1129,Z1129⟩,⟨Z2064,Z5958,Z2064,Z2064⟩,⟨(R Z2821 u102 102),Z7421,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z581,(R (R (R Z4075 u36 36) u78 78) u100 100),Z581,Z581⟩,⟨(R Z1336 u94 94),(R (R Z5255 u36 36) u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2255,Z6720,Z2255,Z2255⟩,⟨(R u121 Z2949 121),(R Z7753 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z808 u78 78),(R Z4744 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u93 Z1591 93),Z5405,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2501 u128 128),Z6874,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z3620,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1012 84),(R (R (R Z4940 u36 36) u78 78) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1885,(R (R Z5669 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2664,(R Z7131 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,⟨(R u71 Z1169 71),(R Z5040 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6138,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2850,Z7469,Z2850,Z2850⟩⟩,⟨⟨Z598,(R (R Z4205 u36 36) u100 100),Z598,Z598⟩,⟨Z1377,Z5292,Z1377,Z1377⟩,⟨Z2287,Z6752,Z2287,Z2287⟩,⟨(R u57 Z3019 57),Z7834,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3418,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z4792,Z864,Z864⟩,⟨(R Z1653 u94 94),(R (R Z5447 u36 36) u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2547 121),Z6897,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3671,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1051 93),(R Z4960 u78 78),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5698 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u84 Z2701 84),Z7168,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z518 u43 43),Z3854,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1212,Z5195,Z1212,Z1212⟩,⟨Z2175,Z6486,Z2175,Z2175⟩,⟨Z2872,(R Z7578 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4322 u36 36) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1426,Z5342,Z1426,Z1426⟩,⟨(R Z2344 u125 125),Z6775,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3234 u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z749 71),(R (R Z4490 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5366 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2430,Z6812,Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3491,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z4849 u102 102),Z917,Z917⟩,⟨Z1720,Z5612,Z1720,Z1720⟩,⟨Z2612,(R Z6995 u28 28),Z2612,Z2612⟩⟩,⟨⟨Z387,Z3737,Z387,Z387⟩,⟨Z1106,(R (R (R Z4996 u36 36) u78 78) u100 100),Z1106,Z1106⟩,⟨(R u71 Z2021 71),Z5778,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2764,(R Z7256 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z564,Z3984,Z564,Z564⟩,⟨(R u121 Z1271 121),Z5239,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2232 107),Z6646,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2923,(R Z7692 u28 28),Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z783,Z4644,Z783,Z783⟩,⟨Z1578,Z5391,Z1578,Z1578⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6842 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3548,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u84 Z1000 84),(R (R (R Z4925 u36 36) u78 78) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1765,(R (R (R Z5655 u36 36) u100 100) u102 102),Z1765,Z1765⟩,⟨Z2649,Z7076,Z2649,Z2649⟩⟩,⟨⟨Z450,Z3778,Z450,Z450⟩,⟨(R u7 Z1139 7),(R Z5015 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5990 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2828,Z7442,Z2828,Z2828⟩⟩,⟨⟨Z585,(R Z4081 u78 78),Z585,Z585⟩,⟨(R Z1340 u94 94),(R Z5261 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6726,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u121 Z2955 121),(R Z7760 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3376,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z4748 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,Z5410,Z1597,Z1597⟩,⟨(R Z2506 u128 128),Z6885,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z3639,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1016 84),(R Z4945 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1911,(R (R Z5682 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2668,(R Z7136 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R Z487 u78 78),Z3824,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5044 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6226,Z2136,Z2136⟩,⟨Z2854,Z7479,Z2854,Z2854⟩⟩,⟨⟨(R Z625 u29 29),Z4240,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z6756,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3031 57),Z7844,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u20 20),Z4797,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5451 u36 36) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2556,(R Z6907 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z340 7),Z3689,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1064 93),(R Z4965 u78 78),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1984 7),(R (R Z5702 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u84 Z2710 84),Z7189,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z525,Z3861,Z525,Z525⟩,⟨(R u84 Z1219 84),Z5200,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2185,Z6526,Z2185,Z2185⟩,⟨Z2876,(R Z7588 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4423 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1430,Z5347,Z1430,Z1430⟩,⟨(R u126 Z2377 126),Z6784,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u125 125) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z764,(R (R Z4495 u36 36) u100 100),Z764,Z764⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5370 u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u107 Z2434 107),Z6818,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3501,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z4865,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1735 u36 36),Z5630,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2623,Z7025,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z402 1),Z3752,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1114,(R (R (R Z5000 u36 36) u78 78) u100 100),Z1114,Z1114⟩,⟨Z2038,Z5842,Z2038,Z2038⟩,⟨(R Z2770 u125 125),(R Z7322 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z573,(R (R Z4002 u36 36) u100 100),Z573,Z573⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5246,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2236 107),Z6698,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2929 u128 128),Z7725,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z794,Z4716,Z794,Z794⟩,⟨(R u93 Z1582 93),Z5395,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2484,(R Z6847 u28 28),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z309 7),Z3572,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1004 84),(R Z4931 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R (R Z5659 u36 36) u100 100) u102 102),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2656,(R Z7085 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z456,Z3795,Z456,Z456⟩,⟨(R u7 Z1146 7),(R Z5019 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨Z2833,(R Z7447 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z590,(R Z4099 u78 78),Z590,Z590⟩,⟨(R Z1364 u28 28),Z5273,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2271 107),Z6735,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z2962 121),(R Z7765 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),(R (R Z4772 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u30 Z1608 30),Z5417,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2515 57),Z6889,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3645,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1020 84),(R Z4949 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1921 u102 102),(R (R Z5689 u36 36) u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7150,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z491 u78 78),Z3828,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1197,(R Z5049 u78 78),Z1197,Z1197⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6362 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2858,Z7488,Z2858,Z2858⟩⟩,⟨⟨Z653,(R (R Z4267 u36 36) u100 100),Z653,Z653⟩,⟨Z1390,Z5308,Z1390,Z1390⟩,⟨Z2325,Z6761,Z2325,Z2325⟩,(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨⟨Z141,Z3437,Z141,Z141⟩,⟨(R u84 Z894 84),Z4836,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6936 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z3694,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1077,(R Z4983 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z5706 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7199,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u107 Z538 107),Z3866,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1224,Z5204,Z1224,Z1224⟩,⟨(R u107 Z2216 107),(R Z6546 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2885,(R Z7592 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z720 7),Z4452,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1435 84),Z5351,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,(R (R Z4504 u36 36) u100 100),Z771,Z771⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5375,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u107 Z2444 107),Z6826,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z267,Z3517,Z267,Z267⟩,⟨(R u84 Z947 84),Z4884,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,Z5637,Z1746,Z1746⟩,⟨Z2635,(R Z7043 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z422 65),Z3757,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u94 94),(R (R Z5006 u78 78) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2052 u36 36),Z5868,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2807 126),Z7407,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z577,(R Z4055 u78 78),Z577,Z577⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5251 u36 36) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2240 107),Z6716,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 Z2945 57),(R Z7746 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z804,(R (R (R Z4739 u36 36) u78 78) u100 100),Z804,Z804⟩,⟨Z1586,Z5400,Z1586,Z1586⟩,⟨Z2491,Z6868,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z315 7),Z3610,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1008 84),(R Z4935 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1808 107),(R (R Z5665 u36 36) u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2660,(R Z7118 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z464,Z3803,Z464,Z464⟩,⟨(R u71 Z1161 71),(R Z5035 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6042,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2843,(R Z7451 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z594,(R Z4119 u78 78),Z594,Z594⟩,⟨Z1372,Z5286,Z1372,Z1372⟩,⟨(R u107 Z2278 107),Z6748,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7817,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3390,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z851 65),(R (R Z4787 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,Z5438,Z1637,Z1637⟩,⟨(R u121 Z2538 121),Z6893,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3661,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1044 u29 29),(R (R (R Z4954 u36 36) u78 78) u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1928,(R (R Z5694 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2694,Z7161,Z2694,Z2694⟩⟩,⟨⟨Z499,Z3833,Z499,Z499⟩,⟨Z1206,(R Z5053 u78 78),Z1206,Z1206⟩,⟨Z2164,Z6434,Z2164,Z2164⟩,⟨Z2863,(R Z7529 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u30 Z660 30),Z4276,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1421,(R (R Z5315 u36 36) u100 100),Z1421,Z1421⟩,⟨Z2334,Z6767,Z2334,Z2334⟩,(R u121 Z3057 121)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3446,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z902 84),(R (R Z4841 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1694 65),(R (R Z5590 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6955,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z364 71),Z3712,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1082,(R Z4987 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5752 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2746,Z7234,Z2746,Z2746⟩⟩,⟨⟨Z548,Z3881,Z548,Z548⟩,⟨Z1228,(R (R Z5210 u36 36) u100 100),Z1228,Z1228⟩,⟨(R u107 Z2221 107),(R Z6566 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7596 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4472 u36 36) u100 100) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1440 84),(R (R Z5356 u36 36) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2422 u43 43),Z6800,(R Z2422 u43 43),(R Z2422 u43 43)⟩,(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R (R Z4486 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1490 93),(R (R Z5361 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2427 u43 43),(R Z6808 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R Z189 u100 100),Z3472,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z907,(R (R Z4846 u36 36) u100 100),Z907,Z907⟩,⟨(R u65 Z1703 65),(R (R Z5595 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,(R Z6982 u28 28),Z2608,Z2608⟩⟩,⟨⟨(R u71 Z369 71),Z3732,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1093 30),(R (R (R Z4992 u36 36) u78 78) u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2016 71),Z5772,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2757,(R Z7253 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z557,(R Z3898 u78 78),Z557,Z557⟩,⟨(R u121 Z1265 121),(R (R Z5235 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2226 107),Z6622,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2914,(R Z7650 u28 28),Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3323,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z780,Z4561,Z780,Z780⟩,⟨Z1571,Z5380,Z1571,Z1571⟩,⟨Z2461,Z6835,Z2461,Z2461⟩⟩,⟨⟨(R Z294 u78 78),Z3545,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z997 84),(R Z4921 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1762 u100 100),Z5651,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,Z7069,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z431 65),Z3763,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R (R Z5011 u78 78) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z5974,Z2076,Z2076⟩,⟨Z2825,(R Z7424 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z582,(R (R (R Z4076 u36 36) u78 78) u100 100),Z582,Z582⟩,⟨(R Z1337 u94 94),(R (R Z5256 u36 36) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2258,(R Z6721 u28 28),Z2258,Z2258⟩,⟨(R u121 Z2951 121),(R Z7754 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z809,(R Z4745 u78 78),Z809,Z809⟩,⟨(R u93 Z1592 93),Z5406,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2503 u128 128),Z6875,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3632,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1013 84),(R (R Z4941 u78 78) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,(R (R Z5670 u36 36) u100 100),Z1893,Z1893⟩,⟨Z2665,(R Z7132 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z481,Z3821,Z481,Z481⟩,⟨(R u71 Z1171 71),(R Z5041 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6142,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2851,Z7472,Z2851,Z2851⟩⟩,⟨⟨Z599,(R (R Z4206 u36 36) u100 100),Z599,Z599⟩,⟨Z1378,Z5293,Z1378,Z1378⟩,⟨(R Z2294 u100 100),Z6753,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u57 Z3020 57),Z7837,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3420,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z4793,Z873,Z873⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5448 u36 36) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6898,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3672,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1053,(R Z4961 u78 78),Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5699 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2703,Z7173,Z2703,Z2703⟩⟩,⟨⟨(R Z519 u43 43),Z3858,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1213 84),(R (R Z5196 u36 36) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2177,(R Z6494 u28 28),Z2177,Z2177⟩,⟨Z2873,Z7581,Z2873,Z2873⟩⟩,⟨⟨Z705,(R (R Z4323 u36 36) u100 100),Z705,Z705⟩,⟨Z1427,Z5344,Z1427,Z1427⟩,⟨(R Z2345 u125 125),Z6780,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3255,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),(R (R Z4491 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5367 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2431,Z6813,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3495,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,Z4860,Z932,Z932⟩,⟨Z1729,Z5614,Z1729,Z1729⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3738,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,(R (R (R Z4997 u36 36) u78 78) u100 100),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5788,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2766 u125 125),Z7261,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z569 u28 28),Z3986,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5242,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2233 107),Z6658,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2925 u128 128),(R Z7693 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z784,Z4668,Z784,Z784⟩,⟨(R Z1579 u29 29),Z5392,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6843 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3550,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1001 84),(R (R Z4926 u78 78) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R (R Z5656 u36 36) u100 100) u102 102),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2651,Z7078,Z2651,Z2651⟩⟩,⟨⟨Z452,Z3780,Z452,Z452⟩,⟨(R u7 Z1141 7),(R Z5016 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u102 102),Z5998,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2829,(R Z7444 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z587,(R Z4083 u78 78),Z587,Z587⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨(R (R Z2267 u36 36) u43 43),Z6727,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u121 Z2956 121),(R Z7761 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R Z4749 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1598,Z5411,Z1598,Z1598⟩,⟨Z2507,Z6886,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z325 71),Z3641,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1017 84),(R Z4946 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1914,(R (R Z5685 u36 36) u100 100),Z1914,Z1914⟩,⟨Z2671,Z7146,Z2671,Z2671⟩⟩,⟨⟨(R Z488 u78 78),Z3825,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1182,(R Z5046 u78 78),Z1182,Z1182⟩,⟨Z2140,Z6234,Z2140,Z2140⟩,⟨Z2855,Z7481,Z2855,Z2855⟩⟩,⟨⟨(R u93 Z641 93),Z4248,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1386,Z5300,Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),Z6757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3033 57),Z7848,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z888 u20 20),Z4798,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1659,(R (R Z5452 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2560,Z6919,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z341 7),Z3690,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1067 93),(R (R (R Z4979 u36 36) u78 78) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1986 7),(R (R Z5703 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2713 u100 100),(R Z7192 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u107 Z526 107),Z3862,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1220 84),Z5201,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2186,Z6530,Z2186,Z2186⟩,⟨Z2877,(R Z7589 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4424 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1431 84),Z5348,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),Z6786,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u125 125) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z765,(R (R Z4496 u36 36) u100 100),Z765,Z765⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5371 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u107 Z2438 107),(R Z6819 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3503,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z941 u20 20),Z4866,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1736 u36 36),Z5632,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2630,Z7029,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z415 65),Z3753,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1118,(R (R (R Z5001 u36 36) u78 78) u100 100),Z1118,Z1118⟩,⟨Z2044,Z5852,Z2044,Z2044⟩,⟨(R Z2771 u125 125),(R Z7359 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z574,(R (R Z4004 u36 36) u100 100),Z574,Z574⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5247 u36 36) u100 100) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2237 107),Z6713,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2930 u128 128),(R Z7739 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z801,Z4732,Z801,Z801⟩,⟨(R u93 Z1583 93),Z5396,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2485,Z6856,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z310 7),Z3575,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1005 84),(R Z4932 u78 78),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1791 u43 43),(R (R (R Z5660 u36 36) u100 100) u102 102),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2657,Z7091,Z2657,Z2657⟩⟩,⟨⟨Z459,Z3799,Z459,Z459⟩,⟨(R u7 Z1148 7),(R Z5020 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6026,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2834,(R Z7448 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z591,(R Z4105 u78 78),Z591,Z591⟩,⟨(R Z1365 u28 28),Z5275,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2272 107),(R Z6738 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u121 Z2963 121),(R Z7768 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),Z4774,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1614,(R (R Z5431 u36 36) u100 100),Z1614,Z1614⟩,⟨(R u57 Z2516 57),Z6890,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3647,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1021 84),(R Z4950 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1922 u102 102),(R (R Z5691 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7156,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R Z492 u78 78),Z3829,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1202,(R Z5050 u78 78),Z1202,Z1202⟩,⟨(R (R Z2159 u46 46) u58 58),Z6370,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2859,(R Z7491 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z654,(R (R Z4268 u36 36) u100 100),Z654,Z654⟩,⟨Z1391,Z5309,Z1391,Z1391⟩,⟨Z2326,Z6762,Z2326,Z2326⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3441,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z895,Z4837,Z895,Z895⟩,⟨(R u1 Z1674 1),Z5507,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6939,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3696,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1078 30),(R Z4984 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1993 7),(R (R Z5707 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7200,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z540,Z3868,Z540,Z540⟩,⟨(R u84 Z1225 84),Z5206,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2217 107),(R Z6550 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2888,(R Z7593 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z722 7),Z4464,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1437 84),(R (R (R Z5352 u36 36) u100 100) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2404,Z6791,Z2404,Z2404⟩,(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z774,(R (R Z4506 u36 36) u100 100),Z774,Z774⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨(R u107 Z2446 107),(R Z6829 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z268,Z3519,Z268,Z268⟩,⟨(R u84 Z948 84),Z4886,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1758,Z5644,Z1758,Z1758⟩,⟨Z2637,Z7051,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z424 65),Z3758,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u94 94),(R (R Z5007 u78 78) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2053 u36 36),Z5869,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2809 126),(R Z7413 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z578,(R Z4060 u78 78),Z578,Z578⟩,⟨Z1317,(R (R Z5252 u36 36) u100 100),Z1317,Z1317⟩,⟨(R u107 Z2241 107),Z6717,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z2946 57),(R Z7747 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z805 u78 78),(R (R Z4740 u78 78) u102 102),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1588,Z5401,Z1588,Z1588⟩,⟨Z2493,Z6869,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z316 7),Z3611,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1009 84),(R Z4936 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1814 u100 100),(R (R Z5666 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,Z7124,Z2661,Z2661⟩⟩,⟨⟨Z469,Z3805,Z469,Z469⟩,⟨(R u71 Z1163 71),(R Z5036 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2847,(R Z7452 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z595,Z4192,Z595,Z595⟩,⟨Z1373,Z5287,Z1373,Z1373⟩,⟨Z2280,Z6749,Z2280,Z2280⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7818,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z853 65),(R Z4788 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1638,Z5439,Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z6894,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3663,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1046,(R (R Z4955 u78 78) u102 102),Z1046,Z1046⟩,⟨Z1931,(R (R Z5695 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u84 Z2696 84),Z7163,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z514,Z3835,Z514,Z514⟩,⟨(R Z1207 u20 20),(R Z5054 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2166,Z6442,Z2166,Z2166⟩,⟨Z2864,Z7543,Z2864,Z2864⟩⟩,⟨⟨Z663,Z4296,Z663,Z663⟩,⟨(R u84 Z1422 84),Z5326,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,Z6768,Z2336,Z2336⟩,(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3449,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z903 84),(R (R Z4842 u36 36) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1695 65),(R (R Z5591 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,Z6960,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z365 71),Z3713,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 Z1084 30),(R Z4988 u78 78),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2007 71),Z5768,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2748,Z7244,Z2748,Z2748⟩⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,⟨Z1232,Z5214,Z1232,Z1232⟩,⟨(R u107 Z2222 107),Z6570,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7608,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4474 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1443,(R (R Z5357 u36 36) u100 100),Z1443,Z1443⟩,⟨(R Z2423 u43 43),Z6802,(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3232 u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R (R Z4487 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5362 u36 36) u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u107 Z2428 107),Z6810,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z194,Z3475,Z194,Z194⟩,⟨Z908,(R (R Z4847 u36 36) u100 100),Z908,Z908⟩,⟨(R u65 Z1704 65),(R (R Z5596 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6988,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z370 71),Z3733,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,(R (R (R Z4994 u36 36) u78 78) u100 100),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5773,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2758,(R Z7254 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z559,(R (R Z3927 u36 36) u100 100),Z559,Z559⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5236 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u107 Z2228 107),Z6626,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,Z7680,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z781,Z4563,Z781,Z781⟩,⟨Z1572,Z5381,Z1572,Z1572⟩,⟨Z2463,(R Z6840 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3546,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u84 Z998 84),(R Z4922 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1763 u102 102),Z5652,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2646,(R Z7072 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z436,Z3775,Z436,Z436⟩,⟨(R u7 Z1135 7),(R Z5013 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5978,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2826,(R Z7434 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z583,(R (R Z4077 u78 78) u102 102),Z583,Z583⟩,⟨Z1338,(R (R Z5257 u36 36) u100 100),Z1338,Z1338⟩,⟨Z2261,Z6724,Z2261,Z2261⟩,⟨(R u121 Z2952 121),(R Z7757 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u78 78),(R Z4746 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u93 Z1594 93),Z5407,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2504 u128 128),Z6883,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3633,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1014 84),(R Z4942 u78 78),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1894,(R (R Z5671 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2666,(R Z7133 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z482,Z3822,Z482,Z482⟩,⟨(R u71 Z1172 71),(R Z5042 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6154,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2852,Z7475,Z2852,Z2852⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4208 u36 36) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1379,Z5294,Z1379,Z1379⟩,⟨Z2295,(R Z6754 u28 28),Z2295,Z2295⟩,⟨(R u57 Z3022 57),Z7839,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4794,Z882,Z882⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5449 u36 36) u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z6899,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3674,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1054 93),(R Z4962 u78 78),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1977,(R (R Z5700 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u84 Z2705 84),(R Z7178 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z522,Z3859,Z522,Z522⟩,⟨(R u84 Z1215 84),(R Z5197 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2180,Z6502,Z2180,Z2180⟩,⟨Z2874,Z7583,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4421 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1428 84),Z5345,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2346 u125 125),Z6782,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3257,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,(R (R Z4492 u36 36) u100 100),Z758,Z758⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5368 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2432 107),Z6815,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3498,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,Z4862,Z935,Z935⟩,⟨Z1732,Z5616,Z1732,Z1732⟩,⟨Z2619,(R Z6997 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z392 1),Z3739,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1109,(R (R (R Z4998 u36 36) u78 78) u100 100),Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z5817,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2767 u125 125),(R Z7297 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z571 u28 28),Z3988,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u121 Z1276 121),Z5244,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2234 107),Z6666,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2926 u128 128),(R Z7695 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z790,Z4696,Z790,Z790⟩,⟨(R u93 Z1580 93),Z5393,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6844 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3551,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1002 84),(R Z4927 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1788 u36 36),(R (R (R Z5657 u36 36) u100 100) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z7079,Z2652,Z2652⟩⟩,⟨⟨Z453,Z3782,Z453,Z453⟩,⟨(R u7 Z1143 7),(R Z5017 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),Z6002,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2830,(R Z7445 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z588,(R Z4084 u78 78),Z588,Z588⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨(R Z2268 u36 36),Z6728,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u121 Z2957 121),(R Z7762 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z4750 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1604,Z5413,Z1604,Z1604⟩,⟨(R u57 Z2509 57),Z6887,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3642,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1018 84),(R Z4947 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1919 u102 102),(R (R Z5687 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2677,Z7147,Z2677,Z2677⟩⟩,⟨⟨(R Z489 u78 78),Z3826,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1184,(R Z5047 u78 78),Z1184,Z1184⟩,⟨Z2145,Z6318,Z2145,Z2145⟩,⟨Z2856,Z7482,Z2856,Z2856⟩⟩,⟨⟨(R u93 Z644 93),Z4264,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨Z2322,Z6758,Z2322,Z2322⟩,⟨(R u121 Z3045 121),Z7851,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3428,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),(R (R Z4826 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1663 1),(R (R Z5453 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6922 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z342 7),Z3691,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1072,(R (R Z4980 u78 78) u102 102),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R (R Z5704 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2719,Z7195,Z2719,Z2719⟩⟩,⟨⟨(R u107 Z529 107),Z3863,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1221 84),Z5202,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2187,(R Z6538 u28 28),Z2187,Z2187⟩,⟨Z2878,(R Z7590 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z716 7),Z4429,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1432,Z5349,Z1432,Z1432⟩,⟨(R u126 Z2386 126),Z6787,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3261 u125 125) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z768,(R (R Z4497 u36 36) u100 100),Z768,Z768⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5372 u102 102),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u107 Z2439 107),Z6822,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3505,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),Z4867,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1737,Z5635,Z1737,Z1737⟩,⟨Z2632,Z7036,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z3754,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1121,(R (R Z5002 u78 78) u102 102),Z1121,Z1121⟩,⟨Z2046,Z5864,Z2046,Z2046⟩,⟨(R u126 Z2800 126),(R Z7360 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z575,Z4012,Z575,Z575⟩,⟨Z1288,(R (R Z5248 u36 36) u100 100),Z1288,Z1288⟩,⟨(R u107 Z2238 107),Z6714,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u57 Z2939 57),(R Z7742 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z802,(R Z4734 u78 78),Z802,Z802⟩,⟨Z1584,Z5397,Z1584,Z1584⟩,⟨Z2487,Z6863,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z312 7),Z3579,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1006 84),(R Z4933 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u107 Z1802 107),(R (R (R Z5661 u36 36) u100 100) u102 102),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2658,(R Z7097 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z461,Z3800,Z461,Z461⟩,⟨(R u7 Z1149 7),(R Z5033 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z6030,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2836,(R Z7449 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z592,(R Z4116 u78 78),Z592,Z592⟩,⟨Z1369,Z5276,Z1369,Z1369⟩,⟨(R u107 Z2274 107),Z6744,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7783,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3386,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z4777,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u30 Z1620 30),(R Z5432 u102 102),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2518 57),(R Z6891 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z330 71),Z3649,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1022 84),(R Z4951 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1923,(R (R Z5692 u36 36) u100 100),Z1923,Z1923⟩,⟨(R (R Z2691 u20 20) u36 36),Z7158,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z493,Z3830,Z493,Z493⟩,⟨(R Z1203 u20 20),(R Z5051 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6410 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2860,Z7508,Z2860,Z2860⟩⟩,⟨⟨(R u30 Z655 30),(R Z4269 u102 102),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1392,Z5310,Z1392,Z1392⟩,⟨Z2330,Z6765,Z2330,Z2330⟩,(R u121 Z3055 121)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3443,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z897,(R (R (R Z4838 u36 36) u100 100) u102 102),Z897,Z897⟩,⟨(R u65 Z1689 65),(R (R (R Z5587 u36 36) u100 100) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6940,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z3707,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1079,(R Z4985 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5748 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7211,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,⟨(R u84 Z1226 84),Z5207,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2219 107),(R Z6554 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2897,(R Z7594 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4469 u36 36) u100 100) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1438 84),(R (R Z5353 u36 36) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2409,Z6794,Z2409,Z2409⟩,Z3121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,(R (R Z4508 u36 36) u100 100),Z776,Z776⟩,⟨Z1560,Z5377,Z1560,Z1560⟩,⟨Z2451,Z6832,Z2451,Z2451⟩⟩,⟨⟨Z269,Z3521,Z269,Z269⟩,⟨(R u84 Z950 84),Z4887,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5645,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2640,Z7053,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z427 65),Z3759,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u94 94),(R (R Z5008 u78 78) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2054,Z5871,Z2054,Z2054⟩,⟨(R u126 Z2813 126),Z7418,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z579,(R Z4072 u78 78),Z579,Z579⟩,⟨Z1322,(R (R Z5253 u36 36) u100 100),Z1322,Z1322⟩,⟨Z2242,Z6718,Z2242,Z2242⟩,⟨(R u57 Z2947 57),(R Z7750 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3355,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z806 u78 78),(R Z4741 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1589,Z5402,Z1589,Z1589⟩,⟨Z2495,Z6870,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z317 7),Z3613,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1010 84),(R Z4937 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,(R (R Z5667 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2662,(R Z7129 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z470,Z3806,Z470,Z470⟩,⟨(R u71 Z1165 71),(R Z5038 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6126,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2848,Z7463,Z2848,Z2848⟩⟩,⟨⟨Z596,Z4196,Z596,Z596⟩,⟨Z1375,Z5288,Z1375,Z1375⟩,⟨Z2281,Z6750,Z2281,Z2281⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7820,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),Z4789,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,Z5440,Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6895,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨(R Z1047 u29 29),(R Z4956 u78 78),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1937,(R (R Z5696 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2697,Z7165,Z2697,Z2697⟩⟩,⟨⟨(R Z515 u43 43),Z3837,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1208 u20 20),(R Z5055 u78 78),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2171,(R Z6454 u28 28),Z2171,Z2171⟩,⟨Z2865,(R Z7568 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u30 Z664 30),Z4308,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1423,(R (R Z5340 u36 36) u100 100),Z1423,Z1423⟩,⟨Z2339,Z6772,Z2339,Z2339⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3469,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z904 84),(R (R Z4843 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1698 65),(R (R Z5592 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z6961 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z366 71),Z3725,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1087 30),(R Z4989 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2010 71),Z5769,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2749,(R Z7249 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R u107 Z2223 107),Z6594,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2905,Z7639,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4476 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1484 93),(R (R Z5358 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2424 u43 43),Z6803,(R Z2424 u43 43),(R Z2424 u43 43)⟩,(R u126 Z3207 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42725 ok42725)
