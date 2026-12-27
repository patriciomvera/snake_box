import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s20998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035926877187604532) (lf 90117) (lf 90117)) (node (lf 102266259726498) (lf 7231799293808627335180) (lf 102266259726498) (lf 102266259726498)) (lf 186922681532436) (lf 3375445)) (node (node (lf 647215) (lf 9371900854828492554298) (lf 647215) (lf 647215)) (node (lf 101167217803412) (lf 8781587009179482718228) (lf 101167217803412) (lf 101167217803412)) (lf 6913040483) (lf 6442975239)) (node (node (lf 12215050386) (lf 9150539933640156676168) (lf 12215050386) (lf 12215050386)) (node (lf 96114251527134608856825886) (lf 7674755355251759988778) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 8121147447) (lf 1144024264971190296)) (node (node (lf 1319068) (lf 1117019159479009382) (lf 1319068) (lf 1319068)) (lf 1712329) (lf 3408153) (lf 1144016568389681196))) (node (node (node (lf 4630585349) (lf 954863182198341686) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 6272631652368769122316) (lf 4228243495) (lf 4228243495)) (lf 14967038163) (lf 3277151)) (node (node (lf 10805715085) (lf 109957874253888) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 828744801788035094) (lf 105015642742935) (lf 105015642742935)) (lf 131407143526567) (lf 85764859985944)) (node (node (lf 50031738724379) (lf 119853210615884) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362477601) (lf 8191291221909447508030) (lf 4362477601) (lf 4362477601)) (lf 8121032761) (lf 7114326040)) (node (node (lf 1351717) (lf 7453160220494521352200) (lf 1351717) (lf 1351717)) (lf 44535388872717) (lf 3326247) (lf 981902372551442476))) (node (node (node (lf 73735) (lf 963870382258569270) (lf 73735) (lf 73735)) (node (lf 1369121227842879504) (lf 8191210129628363997196) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1558297154224275530) (lf 3162479)) (node (node (lf 12013707411) (lf 1035944469373550656) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 765696606027989018) (lf 66524279119897) (lf 66524279119897)) (lf 69826438324327) (lf 837768490630152216)) (node (node (lf 15944730714125) (lf 116555346870356) (lf 15944730714125) (lf 15944730714125)) (lf 55530505183301) (lf 1040505) (lf 9371765730346996776988)) (node (node (lf 15503581351) (lf 7231952413996934955016) (lf 15503581351) (lf 15503581351)) (lf 1695947) (lf 3391797) (lf 9150404814656219037748))) (node (node (node (lf 1155085) (lf 9372062982216054931510) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 7674566191972782178324) (lf 12550824099) (lf 12550824099)) (lf 69825498701911) (lf 3473785)) (node (node (lf 99516339626117) (lf 6711672896) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911276699) (lf 855771897110446112) (lf 105015911276699) (lf 105015911276699)) (lf 974947) (lf 1116994970222805016)) (node (node (lf 2080595991) (lf 1144034160576036954) (lf 2080595991) (lf 2080595991)) (lf 15503843523) (lf 3227913) (lf 1116978477548699676)) (node (node (lf 96768164659336) (lf 5534689831825006821388) (lf 96768164659336) (lf 96768164659336)) (lf 6107603027) (lf 3244351) (lf 981883680853688372)))) (node (node (node (node (lf 286731) (lf 9150620987438333214772) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 5903651734897633214476) (lf 26941055082509) (lf 26941055082509)) (lf 117112082825364) (lf 3490133)) (node (node (lf 1695919) (lf 1035930175722487866) (lf 1695919) (lf 1695919)) (node (lf 31339772698647) (lf 7231844335302459260950) (lf 31339772698647) (lf 31339772698647)) (lf 15504007331) (lf 136347495432199)) (node (node (lf 18143619768341) (lf 109957874450504) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866543) (lf 8781505959779352690736) (lf 140200551866543) (lf 140200551866543)) (lf 7986667575) (lf 1035944469373550616)) (node (node (lf 2885984291) (lf 7231754255613330292744) (lf 2885984291) (lf 2885984291)) (lf 13490495625) (lf 3375389) (lf 117653516058668))) (node (node (node (lf 4630814725) (lf 100062269538358) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 7010528436916257636364) (lf 11879702695) (lf 11879702695)) (lf 14967038103) (lf 3375461)) (node (node (lf 11879456905) (lf 1144024264971190336) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 8781505945485701529622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 85768618082328)) (node (node (lf 102814874558611) (lf 126450683084876) (lf 102814874558611) (lf 102814874558611)) (node (lf 1614019) (lf 7674755369545411149892) (lf 1614019) (lf 1614019)) (lf 2089087) (lf 1117019159478976536)) (node (node (lf 12148056197) (lf 7231817306008113594376) (lf 12148056197) (lf 12148056197)) (lf 1495239061920055308) (lf 3309867) (lf 119853210615852))) (node (node (node (lf 9739988966106397196292) (lf 981884780768084022) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450129) (lf 909804097522712588) (lf 1450129) (lf 1450129)) (lf 122610245066955) (lf 3342703)) (node (node (lf 14161207443) (lf 981902372551442496) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 882790196339834906) (lf 12416639157) (lf 12416639157)) (lf 13503584176538449985582) (lf 98962489376792)) (node (node (lf 1279039888305586188) (lf 9150621005030519259220) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 117111478853827) (lf 991297) (lf 954848888547180572)) (node (node (lf 1035927981531652258) (lf 7231979435594699227144) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1958095) (lf 3522869) (lf 98961147297844))) (node (node (node (lf 85771571798148) (lf 963872580610555962) (lf 85771571798148) (lf 85771571798148)) (node (lf 1387139475112869924) (lf 7674584206371291693076) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 105785658223678075989245982) (lf 3383707)) (node (node (lf 810733704834072708) (lf 139646433230912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 104466155389082) (lf 765702103586127908) (lf 104466155389082) (lf 104466155389082)) (lf 811059) (lf 116553870213144)) (node (node (lf 6375596055) (lf 1117012562409242714) (lf 6375596055) (lf 6375596055)) (lf 126457663258818) (lf 3178765) (lf 9372062967922403770396)) (node (node (lf 1400875) (lf 6124985642184786214924) (lf 1400875) (lf 1400875)) (lf 14295916739) (lf 3408193) (lf 8043735278220454035508)))) (node (node (node (node (lf 1335429) (lf 7896044233139708969014) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 693631315408535564) (lf 1433647) (lf 1433647)) (lf 1540295949585891350) (lf 3424599)) (node (node (lf 5435957261) (lf 9150620990736868098106) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 720658410730946582) (lf 105015777091763) (lf 105015777091763)) (lf 1603338648727339044) (lf 116555346771979)) (node (node (lf 31338296188951) (lf 1144024264971386952) (lf 31338296188951) (lf 31338296188951)) (node (lf 139650796044462) (lf 7453367412465659838520) (lf 139650796044462) (lf 139650796044462)) (lf 16712130743) (lf 117654187327512)) (node (node (lf 12013838499) (lf 5903624711100845686792) (lf 12013838499) (lf 12013838499)) (lf 119860593516738) (lf 3244321) (lf 7114063916))) (node (node (node (lf 13221568645) (lf 1144014369366474806) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 765688909446594572) (lf 12819226795) (lf 12819226795)) (lf 16711852233) (lf 3506533)) (node (node (lf 14027202705) (lf 6443073600) (lf 14027202705) (lf 14027202705)) (node (lf 35737953558581) (lf 7674755344256643710998) (lf 35737953558581) (lf 35737953558581)) (lf 57731273498697) (lf 98959536521240)) (node (node (lf 102265051635858) (lf 136347495727180) (lf 102265051635858) (lf 102265051635858)) (node (lf 1663171) (lf 936859780147445834) (lf 1663171) (lf 1663171)) (lf 140204310388959) (lf 1116978477548273692)) (node (node (lf 10846928735012479320070) (lf 7010483398720960593928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7449747535) (lf 3506477) (lf 6711672876))) (node (node (node (lf 9731907717) (lf 100062672453686) (lf 9731907717) (lf 9731907717)) (node (lf 3959873587) (lf 7674521155976508391444) (lf 3959873587) (lf 3959873587)) (lf 122060489244874) (lf 3424627)) (node (node (lf 1220629) (lf 1117010363385823296) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 7010555469509138186272) (lf 136351858475188) (lf 136351858475188)) (lf 16040911023) (lf 837769590141796376)) (node (node (lf 87971467575444) (lf 117654858498134) (lf 87971467575444) (lf 87971467575444)) (lf 954873085387358340) (lf 3227907) (lf 1144000075715313692)) (node (node (lf 12416589991) (lf 8781505937789120135176) (lf 12416589991) (lf 12416589991)) (lf 53331750395977) (lf 3277113) (lf 98962489475124))) (node (node (node (lf 139275) (lf 1116994970222854202) (lf 139275) (lf 139275)) (node (lf 101716973740197) (lf 7674638249566820237332) (lf 101716973740197) (lf 101716973740197)) (lf 122610177982670) (lf 5100634123)) (node (node (lf 954862087519248516) (lf 1117019159478976576) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356244535) (lf 8191210143922015158310) (lf 35738356244535) (lf 35738356244535)) (lf 2023603) (lf 6711410712)) (node (node (lf 18143888220177) (lf 139646433263712) (lf 18143888220177) (lf 18143888220177)) (lf 1646665) (lf 3244303) (lf 100059853537324)) (node (node (lf 90067113590792198824411146) (lf 7010429357724455305228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430134419) (lf 3490121) (lf 9150539922645040398388)))) (node (node (node (node (lf 1597603) (lf 9150422830154240180278) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 7010483400919983849484) (lf 7449485359) (lf 7449485359)) (lf 14967038103) (lf 3440987)) (node (node (lf 3288604689) (lf 954873077803057216) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 7010591492808599076886) (lf 135802505339063) (lf 135802505339063)) (lf 61029942616103) (lf 7114326027)) (node (node (lf 31337759285257) (lf 1117009263874179148) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356228129) (lf 7674728344649111994430) (lf 35738356228129) (lf 35738356228129)) (lf 16577781975) (lf 1117012562409111576)) (node (node (lf 15235080355) (lf 5903633718300100444168) (lf 15235080355) (lf 15235080355)) (lf 119860593516738) (lf 3211559) (lf 1117002666804314156))) (node (node (node (lf 11074183301) (lf 100062001201206) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 7453313345080875483148) (lf 16040583343) (lf 16040583343)) (lf 16644735176) (lf 3359083)) (node (node (lf 1812127763) (lf 963886874261880896) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023607) (lf 6051252716781923729434) (lf 66524816023607) (lf 66524816023607)) (lf 1630363545429098570) (lf 6442811416)) (node (node (lf 119859250946194) (lf 963886874932985940) (lf 119859250946194) (lf 119859250946194)) (lf 15235375299) (lf 140204243271870) (lf 6863008536317934354460)) (node (node (lf 88859811120685952352403462) (lf 720650714149552136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14027448523) (lf 3244337) (lf 136347495727148))) (node (node (node (lf 106507) (lf 1144014369366769718) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 6051252713483388846100) (lf 12148170899) (lf 12148170899)) (lf 999919527894007962) (lf 3252619)) (node (node (lf 46732801187861) (lf 1035947767908483136) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 7674674284960909033504) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1958097) (lf 1116992771199516696)) (node (node (lf 2214846491) (lf 119853479100506) (lf 2214846491) (lf 2214846491)) (lf 14430052547) (lf 3449251) (lf 954848889621086236)) (node (node (lf 11879620745) (lf 7674755336560062316552) (lf 11879620745) (lf 11879620745)) (lf 14027399313) (lf 3473723) (lf 1116991671687970868))) (node (node (node (lf 385035) (lf 9371846811632964010042) (lf 385035) (lf 385035)) (node (lf 101167217918116) (lf 7674728321559367811092) (lf 101167217918116) (lf 101167217918116)) (lf 53332689952801) (lf 98960341893131)) (node (node (lf 84023517438318590189256710) (lf 1144050653250650176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148527) (lf 7453313361573549899818) (lf 34638576148527) (lf 34638576148527)) (lf 135255098540210) (lf 139646432968728)) (node (node (lf 53330676293657) (lf 136347495776352) (lf 53330676293657) (lf 53330676293657)) (lf 57729796874249) (lf 3162391) (lf 1144014369366392876)) (node (node (lf 102266259726498) (lf 8191020978444014092300) (lf 102266259726498) (lf 102266259726498)) (lf 1744981) (lf 3490125) (lf 981883681256456244))))) (node (node (node (node (node (lf 155653) (lf 98963160825908) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 7453160222693544607756) (lf 26941055131685) (lf 26941055131685)) (lf 14295916741) (lf 3391829)) (node (node (lf 81605370723245044590002182) (lf 963872581281824826) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 6272613643467817746454) (lf 1499191) (lf 1499191)) (lf 7181475939) (lf 6442975243)) (node (node (lf 14362534034) (lf 963880277863219272) (lf 14362534034) (lf 14362534034)) (node (lf 96114251527134608588390430) (lf 8191264189316566958122) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 8523800631) (lf 136347495530520)) (node (node (lf 1319056) (lf 1144050653250650218) (lf 1319056) (lf 1319056)) (lf 14027399305) (lf 3195163) (lf 109955995140140))) (node (node (node (lf 2483134469) (lf 963870381587300406) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 7453223273088327909388) (lf 7449468967) (lf 7449468967)) (lf 122609976631447) (lf 3318163)) (node (node (lf 11879456909) (lf 1035937872303685696) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 8781478923887937257494) (lf 135802505322663) (lf 135802505322663)) (lf 15504007335) (lf 810733698323546136)) (node (node (lf 50031738740763) (lf 1035947767908483148) (lf 50031738740763) (lf 50031738740763)) (node (lf 11806208975238511067168) (lf 936853183077679166) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1693419988264484920) (lf 136347495694360)) (node (node (lf 55528357404707) (lf 7674521149379438624776) (lf 55528357404707) (lf 55528357404707)) (lf 1495239061920104516) (lf 3162411) (lf 117654187327532))) (node (node (node (lf 188423) (lf 8486466144289054965814) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 8781505939988143390732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1558297154224275482) (lf 3244399)) (node (node (lf 14161191059) (lf 116555346772032) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 7674674281662374150170) (lf 66524816023577) (lf 66524816023577)) (lf 61030076833871) (lf 98960341893144)) (node (node (lf 18143888187405) (lf 1117009263874277460) (lf 18143888187405) (lf 18143888187405)) (lf 55531042054213) (lf 1040481) (lf 837755296893321244)) (node (node (lf 15503646887) (lf 7674674271766769500168) (lf 15503646887) (lf 15503646887)) (lf 14966972619) (lf 3424565) (lf 837768493180338228))) (node (node (node (lf 42334217805837) (lf 900822184887844922) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 720657311219318804) (lf 12550824083) (lf 12550824083)) (lf 69825498701855) (lf 3187075)) (node (node (lf 117108525670533) (lf 126450683084864) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 7453367399271520305184) (lf 105015911211163) (lf 105015911211163)) (lf 974931) (lf 1144016568389681176)) (node (node (lf 4228112411) (lf 1117012562409193562) (lf 4228112411) (lf 4228112411)) (lf 15503909059) (lf 3260681) (lf 1144000075715575836)) (node (node (lf 101166211170440) (lf 5682263784414951669772) (lf 101166211170440) (lf 101166211170440)) (lf 6107619411) (lf 3277119) (lf 98962489573428)))) (node (node (node (node (lf 286739) (lf 7379535399074901999670) (lf 286739) (lf 286739)) (node (lf 1351106279510458404) (lf 6051225687487578062860) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1761367) (lf 3539285)) (node (node (lf 13825851536) (lf 1116994970223116346) (lf 13825851536) (lf 13825851536)) (node (lf 34638307581975) (lf 7453205264187376533526) (lf 34638307581975) (lf 34638307581975)) (lf 126459072495778) (lf 109958276907019)) (node (node (lf 13745439023113) (lf 1035937872303882312) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 7674701319752812838968) (lf 140200551833775) (lf 140200551833775)) (lf 17114800375) (lf 1117009263874179096)) (node (node (lf 2886000675) (lf 7453115184498247565320) (lf 2886000675) (lf 2886000675)) (lf 14027399305) (lf 3440925) (lf 119852807749676))) (node (node (node (lf 9463472261) (lf 1035927976698970166) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 7231889365801174908940) (lf 12819243183) (lf 12819243183)) (lf 14430150857) (lf 3391845)) (node (node (lf 14026940553) (lf 116553870311488) (lf 14026940553) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 7453367393773962166294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781927) (lf 1035913683047514136)) (node (node (lf 120407060603027) (lf 7114326092) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 909834883848290372) (lf 13624713411) (lf 13624713411)) (lf 8523735135) (lf 136347495776280)) (node (node (lf 98967120789636) (lf 7674539163777948139528) (lf 98967120789636) (lf 98967120789636)) (lf 1695823) (lf 3375405) (lf 1035947767908483116))) (node (node (node (lf 79791760533807327459983364) (lf 8486484158687564480566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 8781559983183671934988) (lf 1466419) (lf 1466419)) (lf 122610245066907) (lf 3482023)) (node (node (lf 12013756563) (lf 117654187327552) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297269) (lf 936833391868379162) (lf 136901614297269) (lf 136901614297269)) (lf 13503584176538181550126) (lf 98962757812248)) (node (node (lf 88521223397525) (lf 9372062998708729348180) (lf 88521223397525) (lf 88521223397525)) (lf 117111478853765) (lf 794689) (lf 963856087936139292)) (node (node (lf 11879637157) (lf 7674701293364533772296) (lf 11879637157) (lf 11879637157)) (lf 16040845519) (lf 3359031) (lf 954862082686713908))) (node (node (node (lf 9664831620) (lf 102261024358458) (lf 9664831620) (lf 9664831620)) (node (lf 1387139475112869908) (lf 7674593213570546450452) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 140202699612375) (lf 6442647559)) (node (node (lf 954848892909928580) (lf 7114358848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816283967642) (lf 792723701350400036) (lf 102816283967642) (lf 102816283967642)) (lf 679987) (lf 117653516058648)) (node (node (lf 6375858207) (lf 9372063002007264231514) (lf 6375858207) (lf 6375858207)) (lf 126458200129730) (lf 3195149) (lf 954862082686615596)) (node (node (lf 58826892337187) (lf 6272559594774731063308) (lf 58826892337187) (lf 58826892337187)) (lf 14295916691) (lf 3547567) (lf 954862083492184116)))) (node (node (node (node (lf 1597573) (lf 837769592691966006) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 6051252709085342334988) (lf 3288719403) (lf 3288719403)) (lf 1540295950055694358) (lf 3490135)) (node (node (lf 2214731785) (lf 9371981919621785370682) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 6789140491931134230550) (lf 101717107957927) (lf 101717107957927)) (lf 1603336999258325028) (lf 1144034160575987719)) (node (node (lf 31337759301641) (lf 1117002666804543560) (lf 31337759301641) (lf 31337759301641)) (node (lf 139650796011694) (lf 7674728341350577111096) (lf 139650796011694) (lf 139650796011694)) (lf 17114783975) (lf 1117010363385823256)) (node (node (lf 15235063971) (lf 6789068426640514777096) (lf 15235063971) (lf 15235063971)) (lf 13826089154) (lf 3277089) (lf 136347495432236))) (node (node (node (lf 10000375941) (lf 900819987475267638) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 7453277316283856453644) (lf 16040452267) (lf 16040452267)) (lf 14363033800) (lf 3539301)) (node (node (lf 7674638256168252833928) (lf 6711509056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772813337) (lf 909809595080851478) (lf 31339772813337) (lf 31339772813337)) (lf 66527500738633) (lf 100059182366744)) (node (node (lf 119857237680274) (lf 1117019159478976588) (lf 119857237680274) (lf 119857237680274)) (node (lf 1728707) (lf 999913473465630800) (lf 1728707) (lf 1728707)) (lf 140204310257855) (lf 810733701276532764)) (node (node (lf 10847144907794593103878) (lf 7231844327605877866504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6375989323) (lf 3522861) (lf 7114326060))) (node (node (node (lf 13490004101) (lf 1116992771199860790) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 675621314945531924) (lf 12282405043) (lf 12282405043)) (lf 122060489244826) (lf 3473779)) (node (node (lf 29139004497941) (lf 1144031961552699456) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 8191147090228696973344) (lf 1531963) (lf 1531963)) (lf 17114718415) (lf 100059853537304)) (node (node (lf 87971467575436) (lf 1117010363385905238) (lf 87971467575436) (lf 87971467575436)) (lf 116561454579844) (lf 3252619) (lf 900805693824106524)) (node (node (lf 11879637129) (lf 7453367386077380771848) (lf 11879637129) (lf 11879637129)) (lf 12396576851988690042896) (lf 3359035) (lf 98962757910580))) (node (node (node (lf 253969) (lf 1144016568389730362) (lf 253969) (lf 253969)) (node (lf 101716973740181) (lf 7674674278363839266836) (lf 101716973740181) (lf 101716973740181)) (lf 139652943790294) (lf 6442811403)) (node (node (lf 30238650343447) (lf 1144040757645852736) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956091) (lf 8781505954281794551846) (lf 69823350956091) (lf 69823350956091)) (lf 1859795) (lf 126450682822680)) (node (node (lf 35736342732825) (lf 126450951569504) (lf 35736342732825) (lf 35736342732825)) (lf 57729796874309) (lf 3260687) (lf 981884780365135916)) (node (node (lf 90068884478223274941366282) (lf 7231790286609372577804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14698569923) (lf 3375437) (lf 8043744285419708792884)))) (node (node (node (node (lf 106663500726404) (lf 9371783759039157452854) (lf 106663500726404) (lf 106663500726404)) (node (lf 3154468903) (lf 7231844329804901122060) (lf 3154468903) (lf 3154468903)) (lf 2023639) (lf 3473755)) (node (node (lf 5436088337) (lf 963880277192015936) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 7231952421693516349462) (lf 101717107859607) (lf 101717107859607)) (lf 13208400242012188368994) (lf 7114358795)) (node (node (lf 31338296188937) (lf 117654187327564) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738356162593) (lf 882809987549134910) (lf 35738356162593) (lf 35738356162593)) (lf 16577781943) (lf 1144034160575987736)) (node (node (lf 12013887651) (lf 6789077433839769534472) (lf 12013887651) (lf 12013887651)) (lf 44535388921925) (lf 3227943) (lf 6443073580))) (node (node (node (lf 13221666949) (lf 1116992771199696950) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 7674674273965792755724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1794139) (lf 3441003)) (node (node (lf 5570256915) (lf 981901273039798336) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136281) (lf 7453205266386399789082) (lf 66524279136281) (lf 66524279136281)) (lf 1630363545429098538) (lf 136347495268376)) (node (node (lf 1286173) (lf 981901273442500692) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 140204243140798) (lf 819740898383806492)) (node (node (lf 12282290339) (lf 6789140484234552836104) (lf 12282290339) (lf 12282290339)) (lf 1712335) (lf 3260721) (lf 1117019159478976556))) (node (node (node (lf 221195) (lf 9150620988537844842550) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 6789122476433113088020) (lf 12550856883) (lf 12550856883)) (lf 1826911) (lf 3375481)) (node (node (lf 99516339626131) (lf 119853881704512) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414164371814629402) (lf 8191183119025716002848) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1958065) (lf 1144014369366392856)) (node (node (lf 2214846487) (lf 1035947767908532314) (lf 2214846487) (lf 2214846487)) (lf 15503794371) (lf 3514795) (lf 8486457122796149047324)) (node (node (lf 12416491657) (lf 909801898499457032) (lf 12416491657) (lf 12416491657)) (lf 114912791167120) (lf 3506491) (lf 1144013269854847028))) (node (node (node (lf 647179) (lf 102261024456762) (lf 647179) (lf 647179)) (node (lf 101167217918100) (lf 7674755343157132083220) (lf 101167217918100) (lf 101167217918100)) (lf 6510338081) (lf 98962489376779)) (node (node (lf 84023517546408279848181766) (lf 109957605851208) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705591) (lf 7453340383171314171946) (lf 69823216705591) (lf 69823216705591)) (lf 2023543) (lf 109956263641112)) (node (node (lf 87045020344130017658339344) (lf 139646433312864) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12101532530700077006856) (lf 3227927) (lf 102258876825644)) (node (node (lf 11678343330) (lf 666609717644263436) (lf 11678343330) (lf 11678343330)) (lf 186922681647172) (lf 3178833) (lf 8486484157588052852788))))) (node (node (node (node (node (lf 286725) (lf 1116991671688233012) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 7674521151578461880332) (lf 26941055131661) (lf 26941055131661)) (lf 14295916693) (lf 3424597)) (node (node (lf 1433745) (lf 9371909862027747311674) (lf 1433745) (lf 1433745)) (node (lf 34638441930791) (lf 6789122477532624715798) (lf 34638441930791) (lf 34638441930791)) (lf 7181492323) (lf 6711410699)) (node (node (lf 117659959222418) (lf 981894676372734024) (lf 117659959222418) (lf 117659959222418)) (node (lf 96114251522628260181950494) (lf 7674674293757002055728) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 7986798679) (lf 116554675683352)) (node (node (lf 1335331) (lf 5460866824533992112136) (lf 1335331) (lf 1335331)) (lf 1646729) (lf 3244315) (lf 5100797996))) (node (node (node (lf 4630618117) (lf 981884780365217846) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 738667311682322444) (lf 7449600047) (lf 7449600047)) (lf 14430134423) (lf 3490145)) (node (node (lf 14026940557) (lf 109958276907072) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 8191210135125922136086) (lf 135801968320663) (lf 135801968320663)) (lf 16577847527) (lf 819740897712504856)) (node (node (lf 85231410240267290920763402) (lf 1117012562409111628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 8781587032269226901566) (lf 1597507) (lf 1597507)) (lf 16712130745) (lf 139646433230872)) (node (node (lf 55528894341157) (lf 8191029983444245594120) (lf 55528894341157) (lf 55528894341157)) (lf 1495239061920104460) (lf 3195179) (lf 1117010363385823276))) (node (node (node (lf 319495) (lf 9150548930943806783542) (lf 319495) (lf 319495)) (node (lf 1369129474381430800) (lf 7453367388276404027404) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1558297154224209946) (lf 3285391)) (node (node (lf 10403111059) (lf 1117009263874179136) (lf 10403111059) (lf 10403111059)) (node (lf 11511056563710617616408) (lf 8191183115727181119514) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 61030076833839) (lf 900818886352863256)) (node (node (lf 1279039888305635348) (lf 1144030862041153620) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 55531042086981) (lf 1040449) (lf 9371783744745506291740)) (node (node (lf 127005875298467) (lf 8191183105831576469512) (lf 127005875298467) (lf 127005875298467)) (lf 16040714443) (lf 3473717) (lf 9150422829054728552500))) (node (node (node (lf 81000833945388945089052676) (lf 102259682181178) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 6272631656766815633428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 69825364451415) (lf 3219847)) (node (node (lf 117110136348821) (lf 7114326080) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466155454634) (lf 8191291205416773091360) (lf 104466155454634) (lf 104466155454634)) (lf 974899) (lf 109955995140120)) (node (node (lf 6375596059) (lf 1035947768177016922) (lf 6375596059) (lf 6375596059)) (lf 15503909071) (lf 3293449) (lf 1116978477548732444)) (node (node (lf 101166882275464) (lf 5903624713299868942348) (lf 101166882275464) (lf 101166882275464)) (lf 14430150867) (lf 3309887) (lf 1116991671688069172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769591349788726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351104630041640972) (lf 6272586616372495335436) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1540295950055694418) (lf 3359063)) (node (node (lf 1187857) (lf 1144016568389992506) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 7674566193072293806102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 57731139018789) (lf 6711509003)) (node (node (lf 31337759301653) (lf 109958277103688) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015844192430) (lf 8191210153817619808312) (lf 105015844192430) (lf 105015844192430)) (lf 16712130791) (lf 1144030862041055256)) (node (node (lf 11208532131) (lf 7674476113383164837896) (lf 11208532131) (lf 11208532131)) (lf 1663051) (lf 3490077) (lf 6442975276))) (node (node (node (lf 10000343173) (lf 100062672191542) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 7453250294686092181516) (lf 16040468655) (lf 16040468655)) (lf 16711868629) (lf 3424613)) (node (node (lf 11879587985) (lf 117653516156992) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 7674728322658879438870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108016365720846502) (lf 1116978477548142616)) (node (node (lf 120409073885339) (lf 136347495694412) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 8191291225207982391364) (lf 14161584323) (lf 14161584323)) (lf 8523604031) (lf 810733698323677212)) (node (node (lf 1368103) (lf 693629116385280008) (lf 1368103) (lf 1368103)) (lf 5436465227) (lf 3440941) (lf 119853881704492))) (node (node (node (lf 9740205138888510980100) (lf 9371927874227233570870) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 5903633724897170210836) (lf 3691421747) (lf 3691421747)) (lf 122610245001371) (lf 3359091)) (node (node (lf 14161240211) (lf 117654455763008) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 7010528447911373914144) (lf 16711622839) (lf 16711622839)) (lf 17114718439) (lf 1035926877187244056)) (node (node (lf 88521223397517) (lf 981902372954128470) (lf 88521223397517) (lf 88521223397517)) (lf 116561655931074) (lf 3187075) (lf 85768349941788)) (node (node (lf 12416508069) (lf 8191210127429340741640) (lf 12416508069) (lf 12416508069)) (lf 1712209) (lf 3408183) (lf 963869282075672628))) (node (node (node (lf 10470162573) (lf 102261292793914) (lf 10470162573) (lf 10470162573)) (node (lf 1387137825643986964) (lf 6494019607249497178132) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 140202699612367) (lf 4295327751)) (node (node (lf 954862087519248530) (lf 136347495727168) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 855786745484361882) (lf 7453313358275015016484) (lf 855786745484361882) (lf 855786745484361882)) (lf 1666396739890462770) (lf 119852807749656)) (node (node (lf 1318945) (lf 7114358880) (lf 1318945) (lf 1318945)) (lf 126458200178888) (lf 3162383) (lf 98962489376812)) (node (node (lf 58827831877675) (lf 6493920523659648335884) (lf 58827831877675) (lf 58827831877675)) (lf 14698602707) (lf 3178821) (lf 954862083760619572)))) (node (node (node (node (lf 1335443) (lf 837769592960401462) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 6272613637970259607564) (lf 3288719399) (lf 3288719399)) (lf 1761491) (lf 3359067)) (node (node (lf 3288473609) (lf 9372062984415078187066) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 6789149499130388987926) (lf 105015777091751) (lf 105015777091751)) (lf 1603338648727093284) (lf 6711672843)) (node (node (lf 18143619751945) (lf 1117002666804592712) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019321196298414) (lf 7674755362948341383224) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 17114783959) (lf 1144031961552699416)) (node (node (lf 11476983971) (lf 7674512142180183867400) (lf 11476983971) (lf 11476983971)) (lf 14631420107) (lf 3293473) (lf 139646432968748))) (node (node (node (lf 11074117765) (lf 9371846809433940754486) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 792710507210866700) (lf 12819226791) (lf 12819226791)) (lf 16644751572) (lf 3457383)) (node (node (lf 1204243) (lf 136347495530560) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 8191291199919214952470) (lf 66524279136309) (lf 66524279136309)) (lf 1621361843598311496) (lf 116553870049304)) (node (node (lf 119859250954395) (lf 1144040757645852748) (lf 119859250954395) (lf 119859250954395)) (lf 1859779) (lf 140203773386943) (lf 810733701544968220)) (node (node (lf 10847144912192639614982) (lf 7674566185375712411656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 7449731147) (lf 3178801) (lf 136347495694380))) (node (node (node (lf 13490069641) (lf 1144014369366736950) (lf 13490069641) (lf 13490069641)) (node (lf 12550840499) (lf 6051225691885624573972) (lf 12550840499) (lf 12550840499)) (lf 122060489179290) (lf 3506547)) (node (node (lf 46731190542357) (lf 119853210615872) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 7010591498306157215776) (lf 34638576050203) (lf 34638576050203)) (lf 17114718383) (lf 100060658843672)) (node (node (lf 86321998758028) (lf 1144031961552781398) (lf 86321998758028) (lf 86321998758028)) (lf 116561655931012) (lf 3318163) (lf 1116978477548535836)) (node (node (lf 12416508041) (lf 7674728314962298044424) (lf 12416508041) (lf 12416508041)) (lf 12396644407632502259728) (lf 3391803) (lf 1035926877187342388))) (node (node (node (lf 647185) (lf 900822186498523194) (lf 647185) (lf 647185)) (node (lf 99517816152213) (lf 7674701299961603538964) (lf 99517816152213) (lf 99517816152213)) (lf 139652943757518) (lf 7113900043)) (node (node (lf 47832447000599) (lf 136347495776320) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956087) (lf 7453277332776530870314) (lf 69823350956087) (lf 69823350956087)) (lf 1859763) (lf 7114063896)) (node (node (lf 53328528777241) (lf 1117019159478976608) (lf 53328528777241) (lf 53328528777241)) (lf 44535120437257) (lf 3293455) (lf 100062001020972)) (node (node (lf 90068884532267569981440010) (lf 7453151215494289850380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14698569875) (lf 3440973) (lf 963869282746941492)))) (node (node (node (node (lf 1089541) (lf 900819985864589366) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 7453205258689818394636) (lf 4228243499) (lf 4228243499)) (lf 1761431) (lf 3490139)) (node (node (lf 5436219409) (lf 981894675969933376) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 7674674279463350894614) (lf 135802102669479) (lf 135802102669479)) (lf 108203214782563847118798886) (lf 139646433263627)) (node (node (lf 10330428900450345598996) (lf 1117010363385823308) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592305) (lf 8781532989073698357310) (lf 4362592305) (lf 4362592305)) (lf 16577650871) (lf 6711672856)) (node (node (lf 15235113123) (lf 7010438362724686807048) (lf 15235113123) (lf 15235113123)) (lf 44535388921869) (lf 3260711) (lf 136347495530540))) (node (node (node (lf 13221798021) (lf 954863183003811894) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 8191183108030599725068) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3457387)) (node (node (lf 10134659219) (lf 116554675683392) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 6789140494130157486106) (lf 35737953542169) (lf 35737953542169)) (lf 1630361895557480490) (lf 139646432804888)) (node (node (lf 18143888236565) (lf 9150566961834990714964) (lf 18143888236565) (lf 18143888236565)) (lf 55530505150531) (lf 140203706269886) (lf 819740900531290140)) (node (node (lf 15503515811) (lf 7453250292487068925960) (lf 15503515811) (lf 15503515811)) (lf 14966989007) (lf 3309873) (lf 819754092523339828))) (node (node (node (lf 352267) (lf 9371981917422762115126) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 7231844334202947633172) (lf 12282388643) (lf 12282388643)) (lf 53332690034775) (lf 3408249)) (node (node (lf 117108525670547) (lf 1117012562409111616) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 828750299346173984) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16040730801) (lf 102258876825624)) (node (node (lf 4228128799) (lf 119853881753690) (lf 4228128799) (lf 4228128799)) (lf 15503843529) (lf 3547567) (lf 9150548916650155622428)) (node (node (lf 12416589961) (lf 8191291192222633558024) (lf 12416589961) (lf 12416589961)) (lf 1728595) (lf 3522875) (lf 900818887963639860))) (node (node (node (lf 385055) (lf 1116994970222952506) (lf 385055) (lf 385055)) (node (lf 828761849185206420) (lf 8191291198819703324692) (lf 828761849185206420) (lf 828761849185206420)) (lf 1585320401457250336) (lf 102261292744715)) (node (node (lf 84023517546408279781031942) (lf 1117002666804346952) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 8781505956480817807402) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8121147495) (lf 109957605818392)) (node (node (lf 87046200935750735069642768) (lf 1144050653250650208) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14027399365) (lf 3277079) (lf 102261024309292)) (node (node (lf 12483674283) (lf 8781316788803793485836) (lf 12483674283) (lf 12483674283)) (lf 186922681647124) (lf 3244369) (lf 9150566944242804670516))))) (node (node (node (node (node (lf 155659) (lf 1144013269855109172) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 675616916899020812) (lf 24741897609229) (lf 24741897609229)) (lf 14295802005) (lf 3473749)) (node (node (lf 1695889) (lf 102261293056058) (lf 1695889) (lf 1695889)) (node (lf 34638441930775) (lf 7010483406417541988374) (lf 34638441930775) (lf 34638441930775)) (lf 15504007363) (lf 126450682822667)) (node (node (lf 14362787991) (lf 9150566955237920948296) (lf 14362787991) (lf 14362787991)) (node (lf 140200551866551) (lf 8191210149419573297200) (lf 140200551866551) (lf 140200551866551)) (lf 7986798647) (lf 116554944118808)) (node (node (lf 2617548835) (lf 5903588682303826657288) (lf 2617548835) (lf 2617548835)) (lf 14027399365) (lf 3277083) (lf 116553870213164))) (node (node (node (lf 4630683653) (lf 100062001102902) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 7453232280287582666764) (lf 11879702699) (lf 11879702699)) (lf 16577716439) (lf 3514795)) (node (node (lf 10805715081) (lf 1117002666804314176) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 855766399552307222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135805726941351) (lf 963856087935844376)) (node (node (lf 85232590957989897410068490) (lf 6711672908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 999903577860980798) (lf 5570601027) (lf 5570601027)) (lf 16712122552) (lf 136347495727128)) (node (node (lf 12148056227) (lf 675614717875765256) (lf 12148056227) (lf 12148056227)) (lf 1495237412451287052) (lf 3260715) (lf 1144031961552699436))) (node (node (node (lf 1122313) (lf 9371909859828724056118) (lf 1122313) (lf 1122313)) (node (lf 1450159) (lf 8191264172823892541452) (lf 1450159) (lf 1450159)) (lf 1558295504352788506) (lf 3309935)) (node (node (lf 12013723795) (lf 1144030862041055296) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404376) (lf 7674728324857902694426) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 13503516619794991923246) (lf 98961147199512)) (node (node (lf 1279038238836817932) (lf 1117009263874310228) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 97926681079912863791333380) (lf 991329) (lf 900805692213428252)) (node (node (lf 127005875364007) (lf 828737105206640648) (lf 127005875364007) (lf 127005875364007)) (lf 1827023) (lf 3506485) (lf 900818886352961588))) (node (node (node (lf 81000834017446539126980612) (lf 954865381221597242) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 6493992585651732906004) (lf 31339638464533) (lf 31339638464533)) (lf 105784551419033653416149022) (lf 3416479)) (node (node (lf 117110136283269) (lf 136347495694400) (lf 117110136283269) (lf 117110136283269)) (node (lf 104466155454618) (lf 7453250307880231714852) (lf 104466155454618) (lf 104466155454618)) (lf 811091) (lf 5100797976)) (node (node (lf 4228112407) (lf 9150621008329054142554) (lf 4228112407) (lf 4228112407)) (lf 117661570236610) (lf 3326217) (lf 9150620974244193681436)) (node (node (lf 101166882259080) (lf 6051198665889813790732) (lf 101166882259080) (lf 101166882259080)) (lf 14698586323) (lf 3350935) (lf 1144013269854945332)))) (node (node (node (node (lf 1204357) (lf 7822257256844736544822) (lf 1204357) (lf 1204357)) (node (lf 1351106279510409228) (lf 7453178237092054122508) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 12618104422856248672278) (lf 3408215)) (node (node (lf 3288473613) (lf 1144016568390025274) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 8191075027137100775446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1603338648727339076) (lf 7114162187)) (node (node (lf 18143619768329) (lf 1117002666804510792) (lf 18143619768329) (lf 18143619768329)) (node (lf 139650796044470) (lf 8781505964177399201848) (lf 139650796044470) (lf 139650796044470)) (lf 16712130775) (lf 981902372551442456)) (node (node (lf 11476967587) (lf 5534689829625983565832) (lf 11476967587) (lf 11476967587)) (lf 58829979623499) (lf 3178785) (lf 126450682822700))) (node (node (node (lf 11074084997) (lf 1116992771199598646) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 8191120057635816423436) (lf 11745452199) (lf 11745452199)) (lf 16711868617) (lf 3457381)) (node (node (lf 14027071633) (lf 119852807848000) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 882787997316579350) (lf 1515577) (lf 1515577)) (lf 66527500755045) (lf 1144000075715018776)) (node (node (lf 120409073868947) (lf 139646433230924) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 999906876395864132) (lf 15235326147) (lf 15235326147)) (lf 69826438225983) (lf 954848888547016732)) (node (node (lf 56628540203047) (lf 6789122469836043321352) (lf 56628540203047) (lf 56628540203047)) (lf 6376005711) (lf 3457325) (lf 1117012562409111596))) (node (node (node (lf 9740205143287027277830) (lf 100062269800502) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3959857203) (lf 6789077440436839301140) (lf 3959857203) (lf 3959857203)) (lf 120410684874907) (lf 3391859)) (node (node (lf 7748434236364146507923) (lf 117654858416192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 7453250305681208459296) (lf 16711622837) (lf 16711622837)) (lf 16040911055) (lf 1116991671687872536)) (node (node (lf 86322065875085) (lf 117654455844950) (lf 86322065875085) (lf 86322065875085)) (lf 109964384813188) (lf 3195139) (lf 1116978477548437532)) (node (node (lf 11208532105) (lf 855758702970912776) (lf 11208532105) (lf 11208532105)) (lf 44535523156041) (lf 3522871) (lf 981883680853590068))) (node (node (node (lf 10470137988) (lf 1035930175722225722) (lf 10470137988) (lf 10470137988)) (node (lf 1387139475112755220) (lf 7453250299084138692628) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 140202699579599) (lf 4295327755)) (node (node (lf 954862087049461892) (lf 139646433263680) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 8191183122324250886182) (lf 1564735) (lf 1564735)) (lf 2023635) (lf 6442975256)) (node (node (lf 18144022470681) (lf 136347495727200) (lf 18144022470681) (lf 18144022470681)) (lf 126458200178882) (lf 3211535) (lf 837769590141796396)) (node (node (lf 58827831894059) (lf 6789068428839538032652) (lf 58827831894059) (lf 58827831894059)) (lf 14430134467) (lf 3195205) (lf 8486457135990288580660)))) (node (node (node (node (lf 1597587) (lf 8486340043499488362550) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 6789122472035066576908) (lf 4228259887) (lf 4228259887)) (lf 1827031) (lf 3391835)) (node (node (lf 5435957257) (lf 109956263641152) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 8191102048734865047574) (lf 105015777091735) (lf 105015777091735)) (lf 1892455) (lf 126450683084811)) (node (node (lf 31338296188949) (lf 116554675683404) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738356228145) (lf 8191291218610912624696) (lf 35738356228145) (lf 35738356228145)) (lf 17114783927) (lf 119853210615832)) (node (node (lf 12013854883) (lf 666607518621007880) (lf 12013854883) (lf 12013854883)) (lf 14631395522) (lf 3162407) (lf 109957605818412))) (node (node (node (lf 13221601413) (lf 981884780365316150) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 7231952416195958210572) (lf 16040452263) (lf 16040452263)) (lf 16644751560) (lf 3309929)) (node (node (lf 1543675923) (lf 139646433067072) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 936831192845123606) (lf 35737953558553) (lf 35737953558553)) (lf 61030076604459) (lf 119852807585816)) (node (node (lf 981886983818403986) (lf 136347495776332) (lf 981886983818403986) (lf 981886983818403986)) (lf 14161633475) (lf 140204243271902) (lf 8486313007608072929308)) (node (node (lf 10847144912193109417990) (lf 8191075019440519381000) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7449862223) (lf 3211569) (lf 139646433230892))) (node (node (node (lf 109960827576452) (lf 1116992771199893558) (lf 109960827576452) (lf 109960827576452)) (node (lf 12148170915) (lf 7674539170375017906196) (lf 12148170915) (lf 12148170915)) (lf 120410617757850) (lf 3539315)) (node (node (lf 46732801155093) (lf 119853479051328) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 7231952427191074488352) (lf 32439015923739) (lf 32439015923739)) (lf 1144045712428351662) (lf 100062001020952)) (node (node (lf 87971467526284) (lf 1117010363385938006) (lf 87971467526284) (lf 87971467526284)) (lf 13893181635) (lf 3416479) (lf 954848889352650780)) (node (node (lf 12416589989) (lf 8191237149027105013768) (lf 12416589989) (lf 12416589989)) (lf 14027448521) (lf 3440955) (lf 98963160563764))) (node (node (node (lf 253963) (lf 9150485882748046737466) (lf 253963) (lf 253963)) (node (lf 101716973625493) (lf 7453367392674450538516) (lf 101716973625493) (lf 101716973625493)) (lf 1144036915530088654) (lf 139646432804875)) (node (node (lf 84022336846697872777953286) (lf 139646433312832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956063) (lf 792726999885283370) (lf 69823350956063) (lf 69823350956063)) (lf 1728691) (lf 136347495432216)) (node (node (lf 53330676293661) (lf 1144040757645852768) (lf 53330676293661) (lf 53330676293661)) (lf 57729259970569) (lf 3326223) (lf 1116992771199516716)) (node (node (lf 102816082649251) (lf 7674512144379207122956) (lf 102816082649251) (lf 102816082649251)) (lf 8043744303020015894674) (lf 3457357) (lf 9150548929844295155764)))) (node (node (node (node (lf 2483101701) (lf 100060658925622) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 720652913172807692) (lf 7449468971) (lf 7449468971)) (lf 16577650839) (lf 3539291)) (node (node (lf 9731940489) (lf 109957605818432) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 8191183113528157863958) (lf 105015642841255) (lf 105015642841255)) (lf 16040911075) (lf 136347495776267)) (node (node (lf 1269787) (lf 1144031961552699468) (lf 1269787) (lf 1269787)) (node (lf 35737953509409) (lf 8781560010671462629438) (lf 35737953509409) (lf 35737953509409)) (lf 2039929) (lf 126450683084824)) (node (node (lf 8338730055520019054755) (lf 7231799291609604079624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 42336231399437) (lf 3309863) (lf 116554675683372))) (node (node (node (lf 7231862348606289805445) (lf 9371900852629469298742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11215908654132681342992) (lf 7453340366678639755276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 50033349713947) (lf 3539307)) (node (node (lf 10403094675) (lf 116554944118848) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 7453250302382673575962) (lf 66524816023605) (lf 66524816023605)) (lf 1957999) (lf 819754091852234776)) (node (node (lf 18143888236557) (lf 116554944217172) (lf 18143888236557) (lf 18143888236557)) (lf 46734412161093) (lf 1148553160883421374) (lf 9150404801462079504412)) (node (node (lf 12282355879) (lf 7010591485112017682440) (lf 12282355879) (lf 12282355879)) (lf 16040730831) (lf 3375413) (lf 819754094670823476))) (node (node (node (lf 614411) (lf 1116992771199942710) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 7453205263087864905748) (lf 12282388627) (lf 12282388627)) (lf 69825498701915) (lf 3449251)) (node (node (lf 117110136283283) (lf 1144034160575987776) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276715) (lf 8191210140623480274976) (lf 105015911276715) (lf 105015911276715)) (lf 15973613744) (lf 102261024309272)) (node (node (lf 6375612447) (lf 1117012562409160794) (lf 6375612447) (lf 6375612447)) (lf 15503909065) (lf 3178761) (lf 9150566931048665137180)) (node (node (lf 101166882275492) (lf 999873891047030792) (lf 101166882275492) (lf 101166882275492)) (lf 5839167571) (lf 3162431) (lf 9150485879449511854132))) (node (node (node (lf 647199) (lf 954865382027067450) (lf 647199) (lf 647199)) (node (lf 99517749035156) (lf 936830093333495828) (lf 99517749035156) (lf 99517749035156)) (lf 1859683) (lf 116553870213127)) (node (node (lf 118209782145171) (lf 954873078608461896) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251527134608856891422) (lf 7453367404769078444074) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 8121147479) (lf 1117002666804314136)) (node (node (lf 87046201075363972919787536) (lf 1117019159478976612) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1646789) (lf 3293463) (lf 1116994970222805036)) (node (node (lf 12483649698) (lf 5903633720499123699724) (lf 12483649698) (lf 12483649698)) (lf 1531270608053633044) (lf 3342673) (lf 98962758172724))))))
set_option maxRecDepth 524288 in
private def p20998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc325fecbfd061930be20c8106985b0ca41b74baf83622ebc0fa4c198816125c1b74c17832206aa606cbdb00992d261e48b48980b15442df4bfd847214da5fbc5150a6d2fd611c8c18979b14d411c83128c27184c3294baf85062eae169830c974f02940354ba18642297a0f9c05d040606240f9432f97520122196c32f065a13e25afc04917522e72334c5cb0b7d168e10982030312168a333c10f1739199620e83668cc701145af41f3842607ca32fc0450ccd19660228bae8caf056c5d34305808a0c1232ac3af1755194610b8bbe8c970edc606464984423012323c15b17f919160ad8bf6809b0104026404980820122025c0410095049602d8124836301140d8406780b2019a093c05b024d06d602281b4837301140dc41b7808a06da07ec04301f903e602180f881f7010c07d40f7808603da032c05900c907d602e81f48c83197c32846118cbe1842316c65f0c59003632c800c8c4f198c5d045eb8cc619022eec5eb0bb917262f585c88b6717ac2d946258c4e1892309c6270c25182631386088bf3189c2fc45f18c4e17c22c6c6270b1918f6325863c8c6b192c31a45f78c9617da317c64b0c5d154633485508c7319a431c45e78bce19222ffc5e70bfd188e31186468c6f188c31b46218c8a18822e8c6450ba1164e32285928bdf19942f744ed8cae13b2329c65509d9193632984ec8aa31934276400d8aa2003252fc0930082297a5dac045182d2e7605c804317692d561988b548b4701745e641f38b4607ca52fcbf50091179605e81008b5f192c2d745b78b6e04fc09e89f48b6f28740a08a5e8487085c04c82428b4b16dc2d242438636090a2cdc6230bc90c16110816305aa2e74182859b0cb217825afcb9d03da2d7a615c9610a8a2352614c0a7030515ce101857a836701140d940838ae6020a613c0b10ae930960588743877a022a39cc73905ea1d0a611c0ad03053086054808a983f09246044c1d848e022a60dc22d18330f240454baf975e020a60bc21b173930560588c13844e022a608c0ad0115303e20e81028adb0104041856d0cc6157c02680050ccd303629784689817021c0c14bb981062ee407c4c098452022a602c16300b63012603c28b0b3d301605c828b17ad15d61dd808a8ac3020c2ba86230c8e132a18ec5610cb216e418e82449807152c46f45778aee020a600c52f06092ffe041856d0cc6157c0264bfd8082043c07c4ba18ada020a333cba10365193e333864f09d92fe60208bf897f72f6c2dc404f8082013a5fcc01f00912fde0878093042a167a5dfc31b04892eae23c83d48b3f01045db86230b3e06c4005800517552ede02085650afe2efa5d7cbb7036d178e32285e28a9f00340418baf0a9d16a631185a88adf15bc0414bf597ba05ea5f9c3e308ba110a0f8c05d03e1175633385d497e3065411782008c2f199c30b4bef8a9625ea5f6c5750105180e333860297d7093c1354b5d849e0b6a2d1c5a316ba08fa5f4c24f04d12f9e0c781fe97cb02840c149838a92260a5f1c3bf01152f1604f8bc497a3093c5e84be18cc6168a5efc6590b352f762c88bdb8cb215825ecc10f02f52f5e0218083177203f22a6c0830ada15345eac5b504892f4e10c824497a309a45c982da8ba719a42e94bcf91ea150447b4bcd83e616942db824096b300b45ac4ba589da2e943144bcb8cca16925dbcbb70b352f0e0228bc29793020c032856d0cc615a25e3c08f041209025e2c02b00d115c62b880829787062c0d94bc1815e060a2bdc0830ada15342da82408aa7010c04a8113010615b42b8854d0aa6157c2bd8bbf8092000c07b456b8ad616de33285b6977b0ee404545bd8b7a020a5ddc6590af52ee62bd8bb78cb215c22dec57316ae03da2aac5550b7915e63318578974f010c00f8093021e2e6e02480831736157a2c3c6450b0d2d7e5af823e8b2f2e9c2cb4bb582c203da5d9c6630b2d160e33285829763020c2c18baf8cca15ba5d6c22b062115f62be86450b392eae07b8049175315e45d3c6630abd2e96334864c974715542cf4ba18b3e020c2aa8574973f08c40fe4b9d831606c25cdc6630ad9173e26685388abb15742e74b939726174a5ccc197033213e20a2c1210289170633385c0972f094c13d4b958322006a2e5c6690b952e4e33485be972303d414746518ca213b25c7c58b0c0b197c3024b8d8a1614e25c5c0cd019613e25c4c4430aaf185c2ab860f081d2e1e28584d30a71187628585268bb7187431385da970b180430ac6690c29156630884410ab218625c1c4ed0c32197c3284b818c021836334860c96ff0b9c174826103f5156e13585c70ab618241fe4b7d96f613e22e1c65f0b852dee00a801709152de60ce8b77846607ea5bac50916e703d42074b71846207e25b7c22f03f52db61ef83fa96d70b9c175818f16d308c40fd4b65878e2d925b3c4290842033a5b2c41708e12d8e1e0833107312d861208b5f8b2e2d7633185b48bbf198c2ef4b5b86d214641b34b59814e015a5abc6450af9064e12a8278832306440c984f896ab0f041b34b538796022a5a8c0c307ed2d3e1de8470969b02f40754b4b87760df45a4c32906d12d1e1dd838306cd2d1611981fc8c57199c3154b43871e111a5a0c4a916712cfe0668132967b0fa41f5801a9677094417882d89673065411781c8966f117459ac3e30881) (ReplayFast.packedGroup 6 0x27c0f04a3396de3634004807900be01646c78a271b2628cc6c8818f035607ec524802f007a08cc4c58a451496322424c8c729b270f1c6094d9183c2364426f83bd07060f6a6c8c3cb143b08cc045468580be016451f8a33143a19be18d86850cdd363e5b7806b002200ac01a81fb044e07826c6c3c30d1f0cc41c94321809a15942aa832104891a361e38417191d1a160d286848ce30694106463f825a35fa2d5c5ab0d1916ce64c81a50b6618fa2d5c05900ba19c40d2868f041a16ac64c467b84b60a9a33cc67b0a9619e26c5c2ef1a91362612a82e69b0f029403642438406090a3acc18b0eb132de2358cb68d830b0c15f86c09b0b0d1467146c58d8a1f1c16086e48d8b0afc16186c49b07147421482aa9a8f03346a34d818f620d143cf4d7f87ce114a6bec489003535ee1948c3e96df06545b74d7984420a1432c434780520dcc246834698cf05746334d77831a07226bac3e107f535ce28c843699db04ec6764d71887611c26b7c44d026535b61418cc0944f016402f8a269ad70a2c32240678412019a59dc1ed167535a630585c904dd359e04a82150c4e2ee42af8003009135960c5865e988f12646064bc384362f0a4c6c9d9073e2632603cc4717f12b5e1108c0695372a6c0878ad69ac715e407b4d61830e353a679c16119e5357e0d2849499730b3465c4a858902123a52dcbf90abe06bc3134a4f980a09a24c7c111131d266e084899a949b293408d810f022a293a526ca8514b6044c5264a85821604645424d5d837215f407e4d5b934604244ca4d59821e2b6a6abc12d02a135562e0826a9aa7043c08a8a508abb15741474d019a022faa6a8c0d71975322e0ae8c8a9a9f085432f419f89e613dc0cf4c0d830e088c0d945fd981a17f26a6c02b013e015a6a5c3c906d1352628b85389a8f112c09c4d45887a049a600c16b044a30026a1c04302d22fb26a0c0a1029a01a269fc3ef1a7b0ce427c47ed889a2d8a3acc21b03711096064842502091cd60b380fc8e0f18f430d46cb8c7216fa359c10305591aa635986cb0d52035c3ac46cb81a6036438346b38d961cd406a87ec8d4b1acc03186a49a77133469cc5130a6d34de28e84f89a6b0d0c2adc483091d138e27184e50ab534ce1f6835508a134c61a084b3091d34be2588481091e0e8c696c5f90c6134ae12c80df04fd34a624186290c7212e2693c03700dd32c62418491196218ca692cc730099173e28985ce955b0bbc29c4a058a1e149a500caad140a0e6c5004aad873a0e7c5564b0d8a1a149a578cb0d154a0a245784d23868a34863298d1f8c120fea68ec6090ca5346e2488d198c5e171268bc24d01a609aa68ac24d04d515861da856097ab32445ea4d1394b204fc4f34d1189061242687c38f0971343624181ed0975342e1c78440970314245c8440f8a1203d406a840f17020ff2684c48303da0e3c25e4d0787c2341606b855a9a0709ac680c5c90c15176631e85d8958307b40908ac099ff0fb423584588bab17542e64cfd84d633ee334828e99f32ea407b440d89c2139c206419b8336067427c4cf789f206741754cf580ba084c5f64cf381722ee2678c05f0766189a677c22102d615c2676c2e3026133ae1e4836c99d3089c0c781f899cf00bc02b4ce587da32a2671c483092533861ce839b13e5337e05780a113ed337620b83350a6e127c1b44cd58506060c66a825505a2098c611826105c230a404280a119ba0c4c27881c9082e12a429b4cdd885a06040f0815519b700e40774cd9871e283a66bc4a9039133561868cd3810a060a092c16101720492668cbcd09bd333e25b84c8999b08c404540b7816e02e44f14bb980862ee2665c03d00353326243851b09f11696109823f0b4a07c2663c0c50209331620b8cc3878e0db21aac3c106a93306171823106192dc61718b70997f028c0354cbd8902124265dc3df07f932e62888526996f0fb422940f1817e04c2076c0f1001e03b265ac23106250d561988368869b0d34009835499670934658c5c904d1180e301862b091e139c1fd4caf87ce1022656c25304f916ae31c85aa99572e4c5f54ca9825a114a653c6190c0a0ff2652c3e708a1328e072827e8b6716cc1064ca18ba6162264fc5f70c35327612782dc9937063c0fd4c9980be017434bc48309791a1e34b854b0d0d325e1f08446992b08c417183149927145429f4c9180be0ed43134c8f86520dfc1b34c8d878e108422584708e8702bc3a14c8b842e0c6c17e4c8980420254643c3770099321610b831b17da166c17e4c83818a0402640c3ed08a131fe2258b3e98fb0a1c07b4c7b8636057452f4c798832041263bc4990cbd31d624f84a509f10cce19a833309f131ce2cb81b298e30e041b64c6f87020d9a636c64118d718642204c6989a614da633c31914bd31962fc85c698c7061c5fc859703613186129827898bf0e1402b4c5d878e0dba62dc22b0619316629a8474975f086c0c5805d008a2eba62bc08907b531561158c2498a703ac07880c104f1314605e8104989f1074081801706cd31361448b9c9897085424c84c696a708e45a94c49878e10a41b64c4797ba05f2622c41718870f1c1b34c41849e0b6261fc3bb06cd30f61dd83da987713540454c39882e0d9a61bc019069d30d610a849916c206ca619c0db034e006a5d7cbed174616a45d74c318506)) (q (ReplayFast.packedGroup 6 0x3796195839294970f742758a4b0811378e15a82bf104d37862568ddf87920d9a359c51104b60b941738b6f02521aca6eec25b060e0b9a6edc1e91bb3096c18382e49baf18643088b749bab184430c4dd381ea27fa6d0cda111cd25fe242897e9ba3257c2a588dc9b9f005c00980e89b9b122427c4dcb96de0b926e4c2eb16d20b9a6e1c25b106109b62e1862d04da370c2494dc78a961d826e2c8b700c61e526d2cda519c5370e19d80d1081137061f3803d1b7f00e42044dbd8a96250a6ddc25b05d9293e1268a4e9a3f156c68f86309b7325bc6d5c54b11d9366e2a3854911c1300e1a28a32974b17dc31e8d851b360e9a3d8cc0312c11e9e5d28ce28c07034413645b1868a180a295c5430f521dd43d883e1049a140c241864d0c8218f430c852b0971113e6d58794874b1de43d380f50d79083e2d785f70c7a083c1d284b9047a0f3425f84de814b16c422783c5014936de2a485470f1936d60f486969b6715244774db18a9622da6d7c0d919a2338a6d6c0d718f936ae2a587b698fb31f43184da9849a141c2a84da7849a09a26d2cd1904dd368e28d82aa9b43214c6c987b49b3f150c4134d9d99722be2681cd031aa130761248c1c9b37081c34b4d9982ee05cc3644d978a1614da6cac24d056209a26c9c24d056206941344d91874e34b42494d8f849227b26c6c2af0c39351629b84bf097135061d38d3d9a5a156a01ac03500dd34be19b8d3c99df22dc2a5892e99bb09ac63e85c698cf319c66bc5470a921d323b4c769145f15245174cd18c6218cc2e4860904da13ac1ff4c7d8c121002639c33909152bd657a869b8a8e1a6a633c7610a961d3a619c8b5180f152c49647698ed2150c3b04bef8656006a5e7c3d10cdd2e8618385170a752e161a28b6c8bf30cc42fc4b0391be2cdc469494b8a2a13e22edc5db05b91a464a585450d21252e463854912952c0634a869e93072f3c2a2898295f32be457dc5470a9215044744af995f215142a5897c95f323e42a188e68a5714ac2204af591ea152c4bc4acf959e2b9e2a385490fa12b3e402854b0fb12afe00b8a6f802603ba525c0d104d5292618385170a7d291e3048630948b006c13183f109f128fe2858c6894670f8464b8b8507f528be2a08750945b28b42a2854b12e128b6477854311c121ce439854310d528ae64e8b9317d128a651485450a962512514c8bd144f150c4634a2391a6150c4654a218d1e287640385450fa11a8e3518a0f8a8a2fba351c6a311c928363eb854b100526f61588d148d47150c47b469f9286152445e469d921e152444f469b8a92239234ccd6908011a562a5854711891a462a088c48d1f152c2a187da8d1705e435146858a1614ea33ec41b19b919e60d48c328cef0f141c946758236319a337c3411a5d019e0228cee8047008c033465582ca3512328c22b1821103e1ef840e8c97059c63e45ab8136195223dc0990ca108360b5864a82fb08dc66b414f84aa0b92038c26708f601aa02cc07100b6016402f817d141e0174516814f148e19e4106808903f607f40c782e3144628fc1e48a4b0a7a14bc34e81a50ced0836038817d00b2017402f8a2d16de289c0a78a470cf208342d586750cde0f3426c83a5149629242f984990c721a1c64c852b1a761a7233ac05900e2017402f817d145a2dbc02d8a0f0cf202140fd81fd031e0b8c51182490d0919ce0fd8233044e137a337c05900ba017c516866f1826137a337c05900be017450e8a2c86430e541c983e7065610220bec68b078201c402e80590cf216ac0a7817d0cde28bc02f8395072616c400c80130656022c0d58a2b144219cc1e683a5146217cc24685d3064219f2339c24700b2017451884df091a08e426a869d0a5a28a2337c3c1089f0e541c98019066e32a40ff417d82fa19bc03883c1089d16ce0ee84de889f016402e805b141a0e541c9844f0032005c19581ab1456288451880e9091a27ac20486a888f7004400981fb01120e4a0bec17d01121a3a0bec1fb003217e2052c5370a7a13bc171845280e319e40a7867500e2029405080a3041a017c02c805d02fa2c0c5808acf08f219cc2d9869482fb02145b781fb03fa063c639407180d600cc015806d027601c4000807700b6017c02e8d8f16062afc4de8a6f029a2b3c08a80490ac6164c23d817c8ceb19d4345c0870d1d19d6035866f802617e61e083928b6304b422984f705d508362d5805f00b2017433a869b034a08342d885f9074e0d141a086910d161a6421885470d3d0c8602d805d1939099e042808703f600641c9414f8cf2000403b805b00be016402e8d8d14662afc5168267006a01ac65f806f1a82027c57a813b029e2e82133c05f00ba016451682670146091c1e3808a84cf017402f8ae700b228b4038800100f22bd45228c07014a028404f8b01159e26f433782671a4e2bfc1ba832084cf017c02e805b157e0164516814f14de099c57c829519a119be02e805f159e2bd43378afa980f016402e805f145a016c55f800100ee01b4035813b029a053c0158ba1959e29bc4de81151741291602f805d00b228b4522805d00be2b9c02c8a2d00b62afc038800100ee01b4035813b029a053c0158acf14de26f408a8c070a96297a519cd8d0cf22dbc519808503f607f40c7824918e7016c02f8059148a283c51182e30d0b1a1405381e0948b) (q (ReplayFast.packedGroup 6 0x9541ee87d50fbe36d450747df8faa151412a82cb00e236d44a247d7868623ea3eac25507ba0b2c472825500e239523c8c24d09060f7c28484ed0b92363237aca4719c50f760728e3a8597150c2a587df0dea1b3c46f88b70d460e3c165842d0a86152c3ca87db034a1a8c2418a23160618641ee8cb910610b2e46f842d05951bd62a587df084610c46da842d1b86387c1e28cc70d0a0bbc3ea8791105a1bd43eb88cf1bfa069412680f50a1233ec13447d58a96120c602838f0faa18741578c65103a208c1e88341166e327c1d14c658a9609347118789113606941e8834118c9388e2848b8387c62e0a3eac6c30f7a1f343e387d501ea0f4469d8b4f1561301640f88ad0f9214241f1824d180a38e270fc8af104a1e2c46d87cf113a0694241824d0682124c31985c904d20acc3764dc38fbe33f6211812d07ce18fc22b846d1bf60e4c1848bcd0026022c5d38e488fab1f1c5e787d48fbf397472d8cfd0a96150c3ef88df0fb61be47218d071b851f7e72e8e5b19fa152c21187df105a1bd43eb8d0711b51f7e2118e5d1cb633f42a58e23085e1f7c70f8e3507f61b94683881c8fbf209437687cf05661f7a711ccfd1cb639742118e310d0a152c30e82af1c460ba653782e105d1388e71187c89c63152c45788250f161bb43e783451c61397672d854b0a8609546da8e429cb71b3c35980718d9e142c287807099fb152c51488c311561e1c211882119fa1f2c0d2824d1cb622ec72e8d8d9b1a09a272ec38f0b8a16fc317861519c62cdc1a088b9085e226272dccfd0d6628a267ecdb514512e4617780d101ea33f2390c72105de2e4272cc8e50f66200c0d286cf084621446ca85c70c1224ac2878951170a2502367c50f0d9d38fe1c78e3e9caf338c1a088fe9b971f8c4588d9310712dde5bb87ea98d7096c6e5867a92c3391c635494592c224bc53789449277258449d87b69c070054701493b890621544aa893b100d395672588bc9ca7034408f8be4970f24841a089049277069412683e30a1230146ca46858d0a2e1c238493992761fac49c883d16ee39461f18e4f8a1239361268c049c97235453788b08abb1fe43e887bf0fea1b241f1850901ea0adc2ae84ec9c27142c67b840517c9336e0728be496ef1e7c45e8d9310790ba62858e2b16ee0ba4184826304c209542118be502a2392c66d80ad014e021c2388d97099a07240f0450f87da04b42878cf704c6096c12a86ff1c2602142168e4b83060542724c24909bd0f761268e4707ba09b2723c24d0a121902663ccc7020a0054722c2631b912e0e5c18b3696eb039413d42cb84aa22dc46988f70df2390c1c783e308ba0394581827b0c320b2c3088b751061390e45b88df11ee29bc463460385d6055412586029c830cec249470f88be11843874df7890612ea367cca909ee0f9c3674cf799ee3722654c12d195237dc22b46cf825a2dac3678193059632d2658cd951a3234425f9c1a519612dde13082df16ed16062e085808d9f1b3c6e4455787c611742ab8bf29c7f325c71ec707097138ee167827a9a0f09341598d068be70e3c27385f3074532f62588cbc9c731b9c3c2881f0566369e0d28da69c6f22cc45083fb11d538d644b86e70f0a207c1a18e3181ae0acc71845f1917e38d446b437b8c6217c41bd4e3581ca38ce0968be49b6b0b3c30e4a6f871e0d146ba8a330c0e047c31e8db505d51ace09686b30d9e32a422b8dc908da098c1c98a6f17c938c60d286989baf0f8c6eb4e2b9b920bac00a8e2a80e309540968d891b920bac0ce8b6f00e211b429a84ad1c59375e22e8dd717e538be30a86289c5b0ccc1b74e2b80320fdc0cd44e78c2a18e42734b7796ee2e32714c8b10a8a24ba713cc330a9222c20a8c15102a600cc0774e2581ae1a62632c3a318ca09a2711c6e7103e093468347df904a1f3c37687df049a388606b8cdc9c3f1f1c1fd87c89c3b14141ef8d209bf30f640454ba7974e1d0c0a9407188aa01c41338df8814b04b405284549c3712fc22d8d969c330fbc4a54dd59baa2cda70bc61508853856293850f08651ace09686b29bb3116c1778684806f028401b81549a070f8c22e8b7489cf0e3c5a1844509ce116c25c84bf1b2d32d61758cb505cd1b3e00880150d9d2de606b8d028d6713dc1fa8dc900221b3a211c25b060e37b46ec8ba1171a1acc5bc84231295384e1898b7e9c230f0c1c94d4588b63512707c4bf0a6d38366e88e0b8a8e152446a4e09849a0a3a2fbc65d0a450fee1f0833f07a20e3c1fd83a30bee181a050c15102aa02840354ce595f237b46ec8517060e096c5d08d4909a62de4238842309f11f7e44e833f115d1bfe2358ce48d9f03bc5f246c592be0f844a143ff87fe250a35fc6c50fbe1bfc15e88a6857337d435f86c305721b3a6fbc3c308e9378e6f18df29beb0ad46fb8df4878b0e541e183c51b2d381e6ff82e69c0b0f944a54e0382523722700cddd0252040c6f64dff84c2098c00d4dfd905a0acc37a4dfb96fe0ba404280711bf3060c0a94df7857e0ac415e86d89beb37d44174be582a22f940aa4df585661bda15ac2b505820afc3694def9bde1b5c15e88269be7214c15888e69be3089c0fd4def85620acc377484189fe14044204ded84b60c1c28b8dcb055937ae23883cb0a7137a604484709493096c52483070a2e379e1728b7909f1) (ReplayFast.packedGroup 6 0x30cc0d2811f071e111613786190c763514222452b88b6383a137c62d0b8609bc13480d109d2390420443d985ce10ec03083d906470c8c57c43d980c2113c17383d915e9143e0d283f887b3139c03084830a960f6446844e780c22b3a173c0a500c22be46e8812d196e0b9a271c12d05cf0b9c1f3863f195214cc67b444f814a108e03080e504fe380c2118af8883337b470083e508322922211c1a9034e0f3c59e8409065a0d241f7c515086d0f3e0d381a90035029603080a515f10e8e1a28c7d1b090a3e1f78cc8814b02946cd80a503d301846dc40a583d20a3c1ff828f014a0e8c0f483cf0dfe018457a8549159e120c46a81a507c210346f68419174110364138de30a02293a1ffc5490f190e8e14780610d3d07a61e786ff051e1454030894312be1b140f4806112f2120c1d188050a7214ec25f84d508b62dfc08f84430c32186c2e1863d1b42376c25d43a39b12047c29c84bf1c7e389a0f4c28f00c225e44a187b5060e07a440281a51b4217143178d85125907a6147806112f2120c4a183cf0dfe257c3da8e27071e0d140f4811f192e186430d862d174907a612a86c512f20bac5b581e904fe12f4068863b0c0a0ffa147c547051e0f3c1d1854b00c21bfc28a88f50a7213545bf811f08190a3e03083cf0dfe0e8c1478dd10a960c1c3ec882f1a0e1bda147c547051d103624188dd0a7222d425f8e3e87f3152c3c9428f84aa1bfc030828e879f018405283cf15ea1a7c56784831c02378c1fc854910821e344658827034a0f7c52743f992a60f7c1eec8531c9e36821e7c0a500c20e8c57a85470a962b3c24188d1079e237419183d9905e0934711838f18650f3e1ef812d1bba22d44178345049a142469043a784920f6426f43a380c21a52191c3070a2e0ba66f58ba08597134c23840a580c2095405282cb15ea389c34f82e90a9229bc4af42e99c962392165c0a504aa018434a8547051f152c46e88f514de22d2052c12d1bba09545b581931b9200441758b6f1b120c24052846d174e2f3466685b304920782146ce170b7d09ae284824d0ca5083e1c78e2282a309341598b7880e3291c6c24061841e10b4030807111c2083c2878959145a108c427893f07c205443ff82b1049a341438e420f80c201c44938a2d0846213c4a781510ffe083c4ac868505de0f8c12688e1056214244b6871d01ea0a3c2e685c10c2e09ac7298b42841f0184516842300e2213c0a887ff049a2384158820f129e142409683e708ae37ec38e8b9117c9083e0308071129e23845168423109e24fc0a887ff056209345bc871c82a301846da8a2c80e301842a5815100c228b4211854b105201c43e9824d116623ac466820f11ae0e3c22e8b371c461864308840c841f083c09683e70bf2115a107c54b00c201c43e98a2d084620a445f820f11ae341c378420f80c201c43598a2c80e301842a5807102a3143c216842f11ae38dc45f407180c2152c3788a2d084620a4466850901ea01c41fc8cdb0be2047c2ab407180c228b4211854b10521bc446680f50a12095428588bf07be01c446b8e2b08ba047c5c4406199720b2c0a88e290d4601842878c2b071e0f74510842d1452083c0d2852b089d0546030850f07ba0b2c21183c5085a05443d988e50fae25020a8c42d09060a3417481510eda1ea46c0879f0eea0f84158824d0d72035c2718d2082a310b4174828d02a206942178323074618cc2e4820f16ed0e8e6c28e56864724844244151885a0ba43fc87eb0f7e0e3c1a2842f069a1f7430e8b2b096229bc519880104c6047c2e78cd502a10ba63cd8dcb122e1f8c21781a50b8a1f543178ce2851b1e3445887d1117a23540d2820f868a36143c8863080c30f7416580610d9e1a8c7148c2b071e32e461587df11be15141f188ca80c30ba41ee82cb084610c403087b311ca24ac4a8880310a2243428482b1034a09341a08d950b8a16fc31785cb1abe12c44b987210b9d0186174843108460f7402c82cb090624e43d3883900c21db43d487a30eea1e5c158824d071e1a1428483e30682190432782ef0aa217d430c863b0b9a18a41d383a31686110425e84b9051a338c2ad8091079e059410d818918ed018616583dd0846120c49c883905d210c410788490f7e20cc1c781a50682338c6c886290c66018431c84e70b9212f408f81e90c05083e16583dd0846120c49c883905d210c43d3861d055e1a141778921071e15740d28d950b8a16fc2e0863d041e139c2f484bd00c2047c102815302da0c8a2aec2cb07ba108c241893910720e3c174868505de331c1e2850b08621fd43ee86c90aba0d0407a824b15562acc709832d069e047c01885f306f22682490c7f9170e06946ca891b9a32338a41cc79b1b96246c41c89211ca21f8a3d3c4830f1a22c43e888cb104e227c70f81a50a120f8c12683410f4d24e667e82e987ba0b2c17486cf0d4628a47148c2b07c20e3c46f825b14dd237e2418a2118561f7c2a288cb104e11944b047df927623a2174c3dd0596108c17487b311ca250472c87d79256200c428895d068a06946ca85c70f2318246ba42e985961f5c3c887a905d21e6a3c8c2cb07ba108c24187d712721f7c174879110910ba63eb83dd0596108c241868505d224e23c8c94d0f221fe23efc91b10721e443f147d787ba1aca3eac3450fad1e460d2879087bb)))) (q (q (ReplayFast.packedGroup 6 0x15b23adc8a10a92244a39bc21f199d0a16157828515e11aae355875b01ae1cda368c6d10da5234e2a58854910b0bcc17a88129103032c098469d85ea1a72423c83f11020bc44634721910a211c17888d2822f29343908117132204344cc47018e02150c37e4911960e22a42a58910960f15142a1889e960712146874aed8386079256ac38f1c7a1102533c207040a299a55cc2cf16192a6656a810f153129566898a5494b3284c55c814114b12b4e1f68458957b006400b826495670f8c1c78e470c7612e2556c5131b992a5e2358bf694df151c4654a5b8a8e209a527c7230a961bda524ca4712a506d60c381b4948f152c4684495875234b424a44e989d209a2519c187042a06ca511c8ff01b21d4a507c18f11ed27162378c689377152c4ba49af8a9620ba2f4c247037e07922c2c5e90b0a1c922a6c09d0a990b760f682dc8893105c5aa4337866e11241cc49a1833607ea4cdc4bf1559264e0088c36806700cc03747a78a921bba1e5c3cb0f4d08fe11f8bf8813f365c62a8b8c805700ac04f498f8412023c5b0497985923182437c221036d20ae479886f05f620aa4b9c3bb06d925b61a0848e89d713ac2084961817203e24afc19b03f10ee621d8132847f2fec11f434f8772379216dc00f069d05b612882da822f045c0b68a4d131e1c822a6c2190a9916960c482030b4907ce4f689e703e627aa1a7c017069d254600c801704ca0cb24a7c109022227ba4a2c213048924ee0628102927300b4077474b87820cc41b746a78e9605e40bb86a68e971bac0ba874a8d5f1abc47486f902ea1d42357c6af0ec605cc39246af82f205dc357492b81ae3552493c0d91a290f4e1d683d28f3700f40d547858f36152c3c249218706079248dc0e5172d0e4628a853708d60f0c1c848f7807a2fba2f9c46b1901140e28185f291d701045ff48df87360d1a459cb39192a12ac29b4895845e022a1c5c38b10c302ac320484f812a013224ec563009506be0d7849c90932a7c6ac89c49083024c0bd8bdd00950a161438285152d20e608581091371154612785508047023c0114811817a040a405c04514b5158602f85608b7b010c2de466382ba32120f7c1ef0cc5200e1ba802100951f7e2ce8563009200140d947d780b633ca017c02f17291f4e24383668f8300b402b47bd89a630ea3d9c3e101aa0ff45c781448f4f08b460847a3848e134426f409f813e01aa206c40d1bea0ae23c8c8f3090a23da253c4a709f11b4617986d08d9f1b3c47c4775803604a4703476f8fd635d43fc420b83da082a390ca4d135e266c4c946cb8d9612ea38ec3e908111c5617a82f30edd139e27383668e1f07b416c470784aa09ea37ac10305551bc61f08d208dc708e426b46cf912a0bc443046b384a634da34fce1108ad17ce6ca86690be518be28d825d09f114ce299862e8d3b0bcc40546958556032427c40db81b6006a329c25704b2006a12ec25d0ca51a16042808709ad194e12f801a8c830ef41ed463f808a359a317c87105f620ba30ccd2b04fe095c00d4617905a1304415461181ca0a02301c51d07e2097c27c45f585e60bd440845f385ea0ac470445f185e21b8a2f4c70f0e2e119438845858e36157622e87148ab3156418b831f15bd1566583831915a5155e43382fb104114ce17a82f31031030606080c309f1143e127824d1025139e28c84ac864714241f1838f08ca15641914445890634c215cc51f05720b0c15d87bc88870214189442386520daa206cdf50819106624184b883bf079467381de881b0ae43ec82b70f810c8e232832287ff08ac18943dd849a2fca1ecc3cf04f10c9e1f083df11910c8e1f18b7285cf1bd46ba420f87c2329c22141eb83420e8a05dc30909aa14e2030c5091c9a364a006c00d017601846cd896e83d31c1c5a1412d86be10e205dc54703d200360308af500c2003457c40a5923609a2006c12d0a920f6400680a5090602ec173825b049601846f1878d034a389c13483230b8a18bc698842b0d39003609680a501760b9c12d86ff10820f6400683fe825b018457c80bb00c204b44af82e704aa20143da81a5014a096c13084f71be636842e2862f125a2d8c1688ce3071e2bb419d8dbf035504b603080bb05ce095440287b504b6214c05286ff12a6142400640bb8176018457a40bb8a8e029405d82e704b6092c03083d91bea143c13485c50c5e338c215854b114e04961a08c328177029424182e704b6092c03083d90a9623443c9882f0a1230cc006820f1ba1003617384f70496120c0d2826d0c76096c12a826304c20184169812d08ae0e34082869703d637d4241826d0c76326409d82690b8a16fc317855119c60c9c19d840901c610dc16881ab157a2a4c05d8043024a16140068021070a26ea1ecc2e704aa139a173c06115ea02941ec842305ce018424183dd0a922be43c688d5034a389c1c7832307ca145420c8cf71bc61112191c54911aa0c8c46583e308190f7624180a507b2108c17380610f6a06944af8af9125a0e3c1ee83e50a2a106467b8df3088b047c22243dd92be120c4a9832307c60f72271c51909f2113e2438d7c87b318fc271846b07ce04b42718cf70a3a0f62211c0a500c2108c56742e78a8e0b9a1ecc12d19690b9e173843b00c2339405283d907ca0b9c030844f159e37d457a8af90a96120c28a879319ee) (ReplayFast.packedGroup 6 0x2e6427348df892e237c0de89e891bf237c04b81850446297c02e805f13d627d4113818f0782279c610808b130a02b44f281b3021e2ecc2af8bf894bf088c1d88097030a197a46fc16902b6059c4fc89e513e20f1c32846758762309c4fb42fd8a5227940ad8283011a27b4023810f01660bf44f7829513e230ec18d83030bc22f6c0e68c6485fb043c0ad8283063e2edc2cd82fd0ba203dc5ab8563009e31dc4fd45d1821e056c05a8003016e2e4452f42ff8792307a163c9e513de056c32580f713e20a0c18684430e0e187420640b982ce2f6c0218097171227ac2af8007000602e43138221042e27a44f681d3130a12a459c81d113de0f241418c09058a02b44f242c58ac617442af85df02ce043c18c8675058e0bfc162404b97fe012a2f7c01f0b1117b61d882250ae10d1e1e4822d18410c9610a8c2913ca02641e4815b008a0e14233849706d20d546628325065227d44fc89f319e233842f6834713f5119e10a809902b6061c0d985990b3a2e8c2f7862111be27e41d78d4308f2017c4fa8b5516c6102c21d846691bf0f2420b84490d1a0d9c4fa89f3064a237c4fd4be3845a2f8a622c9eb0ae701742b946fb93f63114198832913e60e2c4fb899906e61bea5ffc37913f5026e0098056812f025c04d8bfe9053088c4144c8187020d5263bc37713e612a45a54c6b86f231aa04ac099012a2ffa635c3af11d51b4e1db83b1076a27e44fb89f50702112211fc98513e20c6c10b80930da6279c11f8203168227aa632cbf913cd318e1438bbe989701744f54bbf83a227ba489cbbf13d91b4e4f881cb039a27b44f7831b050e1b4a226c08b199a084411a822b13d627a44f6818b089a06cc2d085e71226312a231c22307560f1c1dd83c1099627e44fb89f506f2025c317846307a931862548c5987920dba62ac21f13fa084c4f684a9032d30ee10b822513da27f405883bf181116260e589e685ff051c2c485d3193a150417f4c3783aa27ba5fac37106ee0da419489f2898f105c23a444d89322fd44fe409d845e27ac02e822913da08dc4fe80430422022404e83b10aee15bc2f38583098e132c25b85290a5e27d44fc8477087611344f180b705aa049a332c9fd0762027424b82110112102c1af866513c2010c0b381b913d208bc4f58cf50c46132c29784208373059c021828b182a15c45eb8bdf001606e260ac00700123572332c3630cc92ea602e818b1a9d26464fe83b70843105c4fc4241980a05fa10ec15b02ba278415089f08333084c12041978152261400f80ad13ca02c44fb808d010a056c0878c1513d2065c1d6842113ea07243a58283081601245d48990832f02340548985016227dc05689e5182a27a4087815b003e01740438085032e072414180490cae157c10e857913e203ec14f82a3081638b20cbc08d0152261405889f7015a279460a89e9032e066400c80870e5a0dba210c3ad075e27d44fc84210e95305602e810f02b6086c631865715ae0a0c1d783b113e227e45e689fc980b043c5d5c10113c107c61098203175607c25ffc9e5185226125fdc57916820a0c150829513c227bc5fbc11301f52fce1c089f697bb0ec44fb4bd985c6351c118830d078e0a7c15184f90946105c7164ba783b627ba5d2c00b036521061418295054227844a78b9c85fb14a414182d3060e27c418c82fe80f3016c03c800113c60bf44208b9585a62e4609d8130971f057410b86269713017410e8570970f01d403f83ad075e0ec44fa89f913fa1d2c1e580a713d92dfe10a821b13da30544f54b7780ea01fc66f80ad075a0ebc1d889ed13ea27e44fe80a70e952dce1968cca96d32fe402489e7003a0634010801b065a27ca415c9ef053627820afc57102b3057c0ad815913f2278441589e296c3025c0264b43842e27c2120c20304810c5e18b894485bf0b7c5b54b0780ba359254dc9eb151333044f14913896e223e2fc89f490df1264436805d00b627ac4f182e3173d21b610a865f10bb06140c58b6913d520a624c859712251d0e1c18ce686b727dc24b82150b2e011c11e856d07620ebc4fe89f9014e27940598b5313e235ac4f0842906b62d522cbc00100123492053c497078e12a44f489fb042a13443a1808b13ee029c4c283790c5e27d42cb84488c5f017c1d6856c8b2f27ec4fb80a7130a0de425489e9092e21744f8835b13c21a3414589f310de165c644435b86b60d7c24f849710520a0c4378bb30abe013400e8103019218ba42ec35f078e316242cc16713c220ae214893a9053041421280c718e9205e2948474902b32ac5ae47e58a2e0c1c63547c984f22e5c01c80ea8d8f1b1c3e482c1057a22d23e4c7c905861f923d3c5470f4d1e066cd8db887f30fe43da477b8a961ed23bcc82b11260bc442e477190b223bc178888e8ed71dac41482fb10d91dae17a82f310291cbe41582f505e6205a396c41b082a13e238ac7150ee21dec17d87948e2b1c543bc82f10f0110862108427173117c636785f10df11b466bb81e68d9f1b4436d45338a661b3a35ac82705f621aa358c09317b11a8635086b10e5e035c39646b181a603543b546a18d6a1a8406c86b094f70f8c56a46e79536046c0898a888d8f1c0c36382bf0dcd29366708a789333266453d839f13ed26661d0839b13e917f604b85fd07a5264608780fa87a70e6c1e949138446)) (q (ReplayFast.packedGroup 6 0xf1c4fc808313c20eac0b483bb13ee025c05a821f078227d402f8bd7008615dc2ff8bed0c460f244fe8087001e125c1ae8057130a27ec1bc83d508c2132a025c00f019206dc4fb804b130a02ac02b404b809627b40db89f7002e03241b383f108160da404189e1016a105c4fc816901fa2d5c2b6810f0e3515b604a84970106278410f87df13d215d425480cb13fa278c1db87d6809706dc4fb801701920d9c02580b117c626420dbc01701920d9c2108097002e03241b4849706ce0fc4205808313c2087c05a8169075e2f5c02d8c1513c627a40658574819306dc5ab8563070a26142b689e9183e27b41bf80c913e50cde041801507620ebc4fe89f902fa097c3f68337019d15b61c28985036e2d5c2b1857f17460dc410f857d0ada27b403a804a8adb0dc410f856d009915f6427856d800a06c20dbc08313c215f403f816902c227e44f180cb019a15b44f48417043e005c1b7849718ea06dc4fe85a10bce205c265457d8b0e27c41b8808313c2087c05a801701fa03dc205838506de261424b810f070227944fb8651012e2e1c2be458786e2020c4f0821f016a005c0b3873501ee102c1b78497070a2614087838113ca27dc5c38097009615f61cc89e90952137a1ccc5970cb1012e04189e10086087c05a8017009608a4115822713d227c44f5816700ba0e642b8809713ee0e041b383690816125c39a857d0eb1012e04189e1043e02d40458c271842023405689f7130a2794087815b01ee16f45ab80010ac6012a2b6c08313c2005c0b4816113f2278c64680cb0aea105c1b744698106318c4f043bf815a2794087859e87332eec5ef80fd18321d62176c3c7078227e421e89f4819332244fd40c5851606c2041c21f016a005c06289e300b6020c1df82ed13fa08b411c8233046e27b44f889eb13d2025416a8045019216ec4fc867713ea19541d98bb081930bb406489fc85db020c23489ed044e08a44f589e907321664176849717850bb6041846913da08a44f480c513c608ac4f8822713d60b5406382ed097e022400b836f16ce324c4fc89fb0a5e12644494399818a278c041846913da08ac4f8822713d60b5411489e903160efc044821f016a005c5e5858303ea049c25b843b073227d2234c46913d2020c0448017038210741b74469812a0efc04180c513c6016c10f846913f20edc2b6898508b202546b08b0713ce27ac11889f11af22e9a2b6c3bf0106022429f8371189d14fe41489fa88d31b4c0228095077e03144f1805b043e2fb42aa846913e214fc4c28c2908f6279229fc3bf018a278c02d821f0106022400b842906de0d9c24b83710ad911a604a886f13f50efe0418089010a03144f1807f02ca058c4fc89f106072d4c0fd89fc84032f044fb41fb889a27ea041c88f0a7e14a410089fd076a0efc0fd89f1060627a410f801701060dbc24b84cb0c862f7c42e81b2810714fc294820113fa0ed41df808b011a0c0c4f48045018a278c02d80c7043e102c5b389f902ca10f4041862108d114fe10089fd076a0efc045808d03f627c418189e9008a03144f1805b018e087c05a853f01fe2d9c18a89f905a605945d886548a7f08044fe83b5077e022c04681fb13e20c0c4f480c513c6087c05a801706de125c29f847513f1032606380c918e9080610083bf03f627c406480c718ea1b8a29fc04500b6059432c80830506161c18a82d30ca908061df808b011a07ec4f8830313d2011406289e300b6087c05a8017002a14d44fc8165072627d41d9808317da161c5d1865505a608044f58c3117690efe18189e90a7e0efc4f583ab03f627c406289e3078e0f041e489f913ea27f40b284b7175d1c6e5e089e48a7f025c29f43bf818a278c38d8165077d1c6e1e080c513c6016c10f83ab060627a402280830b0e02d400a89f504020b4c32a83bf878e27e20fdc1fb079207ec06480c718ea005c0fd85bb018a278c00b83bf0b0e02d400a89f9072627d432a82d516fd16ee2148c58877f07ec1df80c513c6058c18189e9008a016c06480c7043e005c041871b13f216ec1d689f5085231d43a545bb802e031c06481fb018a278c0b1805b043e0c0c4f48045077e020c1d5808b0e3627e42dd89f719be309448989e48e370ebc63a8bf31a950efe046809701160efc4fb41fb83f61a4e04680970b4f022c29fc3bb13ed07ee4fe830313d207ec22cc49913f507ee06289e302c60c0c4f48045043e00540fd89eb03160b5422c81f5096e27d4583801707560e4a22cc05b043e02d42d38bcb0b0e15bc09383b508762d8c4fa4303818a278c5a182a113e2058c14d89ef018e032415284f901fe0a0c02d821f002e128c62c874b06de27f44fa83ab07760f1c4fb89f908b214fc04b843d0a5e1a4c38d8bed1972166c4b582c306052d0e06480c7002a07242bac4a3095613e2197c01f065e03da250c0ab0ae9087e5c484a113fa087c5b789ea894f27e432a89f489430f2410880150116128410089eb0426363a250c21101162e2400b800f002a37fc5c884a10392135c1248307168627b2250c4a1094d2e465c48211002a03342548b9098772dbc1764b918392135c18381fb1b752e26108801513d2086c5bfc1fb13d5297e2058c8e91bf088c4fe83bf16fd118e24c8223036616842ff85e708c5139e24484bf0032005446f89e1020a10941b2851906be) (q (ReplayFast.packedGroup 6 0x7544f7831f040227840ad894f012a30a44f2807302fe16442ca8bbb0aaa251423d8bd313d627c44fe819516822dc442089e280e730a44f28479041a27e2017c04b005e303c4f0402f985227940ad8215008a27ec04a802f070a01cc5f68555048a11ec18f89f113de21bc0ed89fd064a279a039c3ad075e27d422489f8805f017c4fa83c10662016c4f1805d13d601ec61489e502b6085404a804b070a11245aa835516b6102c20a8497005e30540dc89e7050627c42338072841b0e1437d4159985205644f242018096303a0fcc3cd0792137a0cbc3290035049e0bd89f9012e072c4f3801f024e0f044fa89fb06f201342fe855f13e615e4194837f06d6102c20e8415083627845cc81d102d207244f7828317ed05ee3468bff082e27cc3a580210bfa27d2093c079181104064f58101043a0a0c4f680950096065c4f8831b0402049c14d829d052627845b485d119f1049e4f6819713e20c6c080821d012a012c4f786dd05aa278c098813b02f616542aa8126832f0a540cb41bf93da06ec0df819713e207e4100c101043a0a0c04a804b05a6096c64585e10b362f6c5db8b69054a27820cbc9ef063e040410e8283012a012c15082a3053e27845db8555024e27ac5b4855f0ac615e42c98b9d0d6233b44f14127863e02544a24101821e046c4154079815a279403c811b177d01e60e589e7003e02b44f280b113ee02340258079167227ac02489fb032e159c1bc89e10bfe16ac63c89f880f327ec05889f7015a27940e889ef043a0a0c020808d00960de4027855f17b6177c08089e1054227c418c80790bda0bfc4fe4101811a02c44fb83790396279c027855f0af202b44f281d113de0a0c00f8197173a27ac4f182c5032a2dc44f840fd879a085404a84970c5e0d6c4fa40cd8096040c080840b08520a0c4fc852f1802083418282d30876033207cc9850126279404b8200819b04e44f140c9912a27ac2b285550abe17ac020808b181208dc11a89ed13fa27c404a83b519222f4c17b873681072b5c4f4407580ea08b4612407593ca26144f680750756022c04189e9019203e417e80cc81f32614087823e819b0eac26340c9875614d426340838c8a35ac14183d480eb08dc11c89e91ad627c2039cd391929012e04189e10086087c02580c9092e01d403989e9095227f406689e300b6058407e8bed0aaa188c07c89f108d227b45e982f5099503e604189e1008601d4064807313d203344f18161043e016c07e8bed0c4615bc2c184a913fa070425584a3092e012c14180b5002e003c00a80f905a637fc522857507ea049c26582ed16c614a423b84a681fb032403989e903821a4a07cc3150a5214dc26583c70bce022c0468576819b032c066857480e703e44c280c9092e012c141808313c2005c14580fd13e201cc0b4816101e627e44f183c7198227ac5e18bb30abe013c1b88c3881fb020c4f0804b051627c410f80c9092e01d407e8283093a27b41868c2713ee025c58389eb1982278c02d865f030e0b7c4f3449d843e025403a80c9092e2c1c4f5808313c2012c14589f1050621b402d8a8881fb08ac11889ed13d6025458340f98096020c4f0849d0106278461489e502b601d4064804b0506010c10f80f901fa12844fb8097094a27a425481d5039e074c4fe89ef129e279c4f6831f0df615cc2a689eb00b622cc4f144a5819201d404189e1185227940ad80fd094227dc04b849700960a244f781dd03b627b44f389fb1ac221bc02d89fd13c6129424f8b8a81fb125c11581c1046227b44f489eb012a2ea207cc08313c230a44f2815b00ea03241ae838300aa27dc4fd808b012e08e4115823513fa27b443789e880eb01d44c2804b0106278407c80fd093b27c41458287186e27a207ec075130a0eac00b80fd011608e44c889fd168e2f7207ec05501561bec4fb83af13f103e603a8985185227940648497010627840078385129e015c0ee81d503b602ac36989ed13d2279c4fb846713f901d61d580c900960a0c04189e1002e003c00a8075021e1b4c4f289fd02fa129424f89e9051627c411c808b061a29145bb407581fa01d403f83ab0192125c04189e1043e02d400b804f06e20d9c20580f916ae1f7c4f484a9066f1b4c4fe40fd8756012c141808313c203f44fb83ad07620ebc4fa89fd13f20cdc4f4828b07ab2f344f840fd802e0eac05a807f010627842af857901f2102c63740c9802e03241b48bf3002e03241b780fd084106de01085fd0fda27d207ec097002e03241b4808313c205a41d780fd070a261207ec01701920da41b8836f0816020c4f0821f016a03f407c8bb916ae000424e40fd802e03241b4837106de0fc402582830106278410f8113021e0dfc4f789e513e600840db89e9051603f44f889fd11d6335411c805d061a033c17189ea836f087c59c89eb00ba23aa064c04b0506020c4f0821f016a003c00a8089010e0eac1e383c107760f240e489f913ea27dc4fe89e902d2017c04b80c9177203f402b8183130a043c4f240fd86e20e1429f898481930eec4fb80970106278402183ab078e27e40b4821f078227d402f86270abe012c00b840b01ea0dac1bf838513e6200c4c2404b81062784021821f016a005c02583ab078e0f041dd89f913ea27dc0b4805f012e15dc5eb85ff081603241b5837106fe0f4c4f940c98096) (ReplayFast.packedGroup 6 0x23dc4f980970abe15e45d980c513d207344f781130c95025e033808d005e261402580f90092337c04b407980ce27c4039807913ca337c0178985000202344fd8379063a013203cc02f130a016c4f1805f13ea001c000820113c2059c033808d0096043c18d8c7b17f204ec2af8563026235bc2ef85790b260b4c4fc864704821184180407393e201e403989e8812b00bc4c28067011a2ffc026407380e6017c4fa805d13d6099c0334073850608044f0816700ce023401789850082189c2b8855f0b1e2eec04a807301f227ca04ac20113c2059c033808d005e2614020804b13ee337c05889e513da199c18d866313c62e543584073840227840b3802f130a019c0468283009601cc4f6855313de0a4c14e809513ce007c5ff88ea812b06345b9407380e6019a03cc20113c227c40b38067011a00bc4c28ad7050608044f089f102ce019c0468087005e261408789e519be01e404a8c8f13e5025601080f906ea23ac2af8009176606c203cc02f130a019c10089e1035a27c40b3808d010a012c205851d0c9206e415689e3092e13dc12d8139082e1144699833106e2097400e88eb12be312a039c02f130a070c03c40678096019c04a83c713f205a44f0807302050256033820113c2059c4f880a702d20c0c4fc407b86520d9a039c067083a27840b4842080cf03244fb80a700ce01cc4f48215005e261404a804b024e27ac06689f300420dd407c88eb0abe017c0048bb313ea06c41e08283199a01ec4f840cd824e27ac06489f7014e019c03989e9042a00bc4c2809500820ca4066857100be27d41e08ccd011627c411989fd01fa125c332859706e22d5207ec07313d2116434340cd824e27ac06489f700ce03f40668369199a022c1b389f104661992066c0fd014e019c03989e9012a0f044fa805f02b20dac24b80cd10da27c20acc089024e27ac20a841b1341049e06489f7014e019c03989e9042a00bc4c28095008201740c58b0719ea15c424b85a90c462f6c07c89f3065203f41aa8d4b06d227d44fe8089096e15340fa84c905e62ebc4f840fd805e261406489f717b603e41bf89f281f300841ba8b608193029c033807313d208540178985012a01041dd80c913f6022c11989eb00ba03e42b88b0717b6125c6448b4b13e503e606483bb011608e44f8816b02c627e442c89e2819303244fd40f382b62792066c0a700ce01cc4f48215012a012c0bf865881930e0406489f500be27f41dd80a700ce01cc4f48215005e261404a8041093211344f880cd0ac2324432c82f50b6a2f4a066c9f10776059c0b589e113f2312421485cf08e903266408497070201cc03389fd019227c405389e9042a02545aa840b03720332064c3bb03f6029e36989fd014e27e41d783b313ee27d41c08bbd09a20d52053c6d313fa08044f0807f00ce0254017868d082e27cc06489f7070201d40538cea819300bc4c2807f00ce01cc4f483ad06ea27d407e874a813b0a0c02580f3175501ce03980f900ce049c4fb822f13d60254017898513f60de40ac81c113ce0d54064407381f208dc4fe8067024e27dc1d8822f13d6017411a89f104220254017898500960dc40ac89e7031a27ec03989f902f6125c1af81c7020a27840b3809c80e700bc4c28041009605ac6358627003a17ec039415f82f627e2093c0f900ce049c11789eb046a27c40178985012a0dc40ac89e706fa27ec4f98c890aca155418b81cd13dd056600f804d0aca15540cc412781f208bc4f5823713fa019c04a802f130a27ec09389e70b46066425b85b913ea2f6c1a78c8913e5049e07c89fb019207041aa40c9831a019c017898501f20844044804b13ea032464489f3007a065a07cc5a700ce08f40fc808a80cf27b403389fa819b10744f04097980a2792033c02f130a019c24b812700ce126460d89fc80cf306c4fe802f130a05644f48223012e304c04589eb01f208ac02e8bc313e216745ef85e30c42019c06689e102ce0a2c369839880cf00bc4c2837713e61a34369806713f105660ac8c1b13fa3024114804b184e0d841b2835d13ee057c00e801b038a139a0afc02f130a08a461389f706f22d842b28637096a057628f843682b300bc4c28159024f27a41148c27024e27da0accc1b13fa00bc04b8c1313d603e45e18bb30abe00bc4c28bf5005e2614026802113e60ca41bf8368812f088c01789850112025c61383c7078227dc4fc89f506f218bc231816502d6062c4f189f113d60b8c674818713cd025e01780f880e7006c022c329066227cc4fa837307a500be01789ed008a025c4fb8247184d011601789ed03a627a4022822300e5011601789ed008a01ce1a389fc808b27ec01789ed00e630841d581d313d201140ec89e71852279424c8c0d17be057c02f83c113e901ce01789ed03a627a44fd8c2913ca0844116822b044e27f44f889eb093205743698b06805f00bc4fb80ab0706339c03989fd005e27dc05583bb0116084404a8c2913ca279c0f789e903aa22540e089ef13d60c7c0ac805d0406168c336857b09861e3a0f7c9fb0422025461489e50932061c0d98c3517be080c2dc89eb08f608c44f84073805e27dc05583bb0116025411e8c2913ca012c11b8233047227a44f589f1063601cc4f381f30b4a07bc0bfc28300f70a2c5d54073805e27dc0558742805f30a44f2802f13d2))))) (q (q (q (ReplayFast.packedGroup 6 0x27840178985000a27940878067011a06545b889e30bde2d7a004c067016227dc00389e9040227840178985000a27940878001010201f404682250bde27f4024855f0172358a003c00100ce0214110821b13e227ac00389e305c607f2003c20113c2001c4f7800100ce237c4fb802f130a00144f2810f011a31345ab856317fe013a003c001044227c411189fd00ce237c4fb820113c200bc4c2800513ca043c046800713ce2fe42b385ff13f60de40048bcd0b5627e2004c001040227840178985000a27940878067011a001c4f38bf90abe2ecc2bc822113e201f4043828305320a4407d81b50816125c7164007800208540eb89ec800b019c056800393da000410b89f1042627ac10c89fd042a27a403e820113c2019c0468087005e261402584a916820a5414f82a313de38b4089840b16d22fec2af400180ce00040018cdf170e0ebc2104003800200bc0058067016600144fa89e5040227844c2800913d2000c2af857917660e045aa83550816125c5d28646800b08044f0802f076a0ecc002400393ca00244f4820113c200bc4c2810f0016019c0598007011a012404b8381000627cc5a58d7b092e102c3ef8b570c8d002600380010012279c0c6817d066d002610089e1005e2614087800b13da001c033808d010a2fe42af856517c215545b789eb048600244f8400b800e000403f820113c2019c0468085005e261405880ad0cea27dc4f289fd075e002c08789f913d22f3456b89f0800f000403f820113c2019c046802f130a0a0c00389e9077e0004141800713d200f41d789f9079a019c01780b3082e2e1a01ec20113c2019c017898513ee337c05889e50c8a27b2003c28300fe08044f08067011a00bc4c2800713ce002c4fb8cdf016227940878bf9065e2edc080855f016e15542bc80fb081600f44fe84a9070233aa01ec067001627dc05889ed19be27941db847b13f22f644f8400b805e26141d783b113f227f4254817a800f019c01789850396070c0e6800713ca337c1d7815e800f00bc4c281bf020100164fe807513f1000600289e9001608044f08067010a00bc4c28001022627bc14a81cd061a001c00ec25504fd001e00e800b000a27a4000800700ce08044f0802f130a043c4f280ad13da044c4f78295088607344f3808d00820b446cb8b4118890076005800513d20004033820113c200bc4c2810f13ca044c4f78295010a0c340c08e3316c9001e01789850402278408989ef052a019c042810f13ca0c340b089e305c20072000c20113c2001c0798007001600144f48001053e00760338cdf040227840b489f902c2278c017898502f632342ba400180ce337c00380c90aca18dc2af8be1040227840b089e3001600144f4800100e627b4042802f130a33044f5800913ce07346bb89ef092e27ec1bc8521096900260c481f0800f002c00289e90002019c046802f130a01045cd801d0042007c05389f2800308044f08067011a0214017898500ba016c03b8001000e27ac4f1804905c6157c2bc8c3101ed00160178985000a279c0c38067011a0214005803d0abe2ecc0d8828300122f8403c89ed03e227ac0d9820113c2020c660880b02c2278a004c00513ce061c01e855f176606c40058067011a00bc4c28041013a0024313403d800a279c0178985003e08044f08067011a0124026810f13ca2ffc66f400584022784033802f130a012c002810f13ca337c04a855f01f227cc01e8ba3008a017402f89eb141e27d2022c02f130a019c10089e1021e279466f80f913e602346a1868d13f100f6033820113c200bc4c28005021e279466f80950abe03e44f9803d019a17ec05689ed001602340d981b1092e02744fd886f008a0dfc6a589fc819b00bc4c280f913e6012c0c28196812b002c0178985040227840028067011a01045d980090c4e02740b081b1176a278c0c28b7113d5002602e805b001227ac4f18d6d036100160058083000a03242af8bb300ce08044f0815b13ca337c0b489f902c2278c043802f130a012c6468095019a06dc4f940cd807a0ca400d8185032206cc213849718590256033820113c2056c4f28cdf02d227e4017898506ea0252064c067040227840ad89e519be05a44fc808d005e261440180958d1a27ca002c07913da08044f08067011a021c01789850082189c2b88b9b0c7e157c5ef80050816013c0d98371092e0db2041c20113c2019c046802f130a017402d807713d6278c6b6859e80f3002c10089e100ce02340178985015a27940ad859f050601cc02e805b153501ce10089e100ce02b44f2815b011a021c017898500822e6c00180211772297c4f9400b84022784033808d005e26144f88167001627b405689e5021e020c10089e1005e2614033800b13da02b44f2810f13e202340e589e7003e195c02480070abe15e43258bbe8017019c046802f130a010410089e113e2059c03c857117be2eec313855f00e6021c04b89f3012a27a41458659018a125c0058735081630b204ac073040227844f88167005e26140208067011a01e4313855f012e27cc04a801d003e029e4f3818d0096065a04ac073040227844f88167005e26140208067011a01e4313855f00962e6c60289e5012a337a04bc02f130a008404b407980e627c410089e1005e2614025805d00be0004003800913d627d403c89e7031e) (ReplayFast.packedGroup 6 0x2bec0e1851b099a34ec2e7830b054b12b424383c706ce0e9c045419b87ce066a14cc4cd0b9e0c2c1d3829186ba022a146c0bf026d09be1468bea84bb037c00d40cf8256033a0cdcdc1182d05960b286f483332dac38380d9817e03aa03ac0d9103a036403a886281b30664178869d1069032612881ed05ed029e0cd81fe81070a1c65c829901b2020c143800d085a029c2a5890310661bf43a980c90fb901760b9805c814f207417f874681070364143850b197236d430e842d055e097414880a707ce047460e826f054a13340ac81f1010509be3e38897114a1e0c12781a503da029413785ad0c7619c41cf8696854b0a4415284bf171a137c186808507b50a962a58797121620cc10e890d09020a7e178829e814f32e46da842d052218741578301054a226c44e87c7114620743c183e3049e029c6d342a5885a152c3cb890b120a240c24083e305490c0669d82d50b9d0bfe44d87c7113e0334372410d871a043217ec6391a1107a609083e303d10bde1c783e30242176c22341e983d23422176c51508d614ea171c1211bad0a36090828c85bf0f9427142d983da1a5a16acde906190b4e237808a858f0b1c169839d073628da169cb11074228e204ec09d131a0e6c1d0898a858f28ec58a839f16250b1609c8154858337ac29d42b981ca07d2054c0a900ad0aa66418be484032af404141c5810209fa06cc0d90401028e051806c819305cc06440d9838a0aa4450828705321f1c44b834505721d1c06c860b0b9232e440e861d055e249a15cc2b908650aa614c8287038a152c48487dd0faa10cc15486ff08d61d4c5118ba101b220cc30585c913790aa648482a911f50ae637f88a5048a227215acd51057a35a2154c90d048a2412151c93b055107160e282a308650ab65c98d92854b32e46da883300c21f72151c46b1a7634ca14fc1ed00e50a7614b8106853716c42fb42999b6a0a1a053c5c9014d0a46431854b10e90a1e1338287114d099e2a48547113d07160e288970a9623ea0e2c1c50401097e20b8d3a840322642a588fe838b080412e825f038a227212fc245114a152c486425d9142152c48442018402225c2a488fc8403080448385491139080612e875b04be0f841008d3b08b6099c452838f0882186c31e8d090f05099e69d845b07c2099c1c785490882186c31e8d090f3108061f083450522229c452820111450a462a482878a96243a133c5491229097e48085491131097643b854910c509161c7834507c235d430386010c7a185420c8e1b0881090e5978b2b087a2b22120c26304aa03a211fc3451131036e07080da813b02744c44239934e046c5484233822604444dc42318c5a162a117c0e5081108ae072840909ee09ea113c6e71381088e373899f022226ca110c3e7167d087e1a0806307a2125210ec251049e1efa10dcdd90825086600b81f50cf225e20a1c5411b6504f652a8a59028604f4505413f95b628f409f8ac4842f0e3c6014213967a1022108c3e31175083627c83f507e6006a04bca01012e280c1d08ab0840f2fc45cf82a6840704bc067c3f5019d06561708880831f06540c78744840312bc68f41fd8bf232920fdca67000107e629c83cb0a7507d61648b9683e713dc1f483eb079e328a022c34518fa01120f8c4f109ea12b20f7c4b1090225b20e9c5071a41071e2a58722838b152c48241bf8a9625620dcc54b0e2d06de16086ee836b145419489c506d106ce2a488e2836315244354023804615ac5e341998d3a21e20c8c6c103220af437041958e72063e0c781950ea1065e5cc8575038609920cac2fb0e7501361b8804c83231b043e2418f85e60bc43a0418b90e615142a5888c8313298c41c8a9082f705ec0c2c6f902ff150c377417b8a961514392416d85b610220b5c76b0ee105a60988456818b088406241678a2a27120b2c25f0d29058615a82b882bf0ca438e415b82c22582071c0e301ba113a0acc07f0b9d040615b82f1020105162358d32824f0bbc5c0411d88da31a208cc96d06820dea086c11f08ad04061288b8081fb02dc59c82e481b3036420040fb953226fa07cc5170de903de29384f104f50256203809481e72af419940cd82ea032607a805c817314442e784cd0c3a0a5425640b7846a0722058c12102e60bc40a28ca102d902b60d2862b0b8213a424840a789021414276409d93aa0e744e9409794022aaa04ac03b157e0d42041c33306cd0206008801501d501fe11a830c80fb1aac03e80d501b21b3203ec70901a61fba03cc0d90d3101de5fe853a80eb0bc417d88a880e712ec2ec82d880cf0d042588d3d0751017e05f813280bb034c159811d0b02345202dc33306d5013e65c8854809717d44114045868a123a020c0d501ae1cca001c003146a28941018a30807b00f45288a9d0232268a01ec03d132a044c539403d821a042c4e1402f909200bc5478113136d00be08d81111349002e68084008013039c6e0801c800f1b3c2f882f505f61b72002c02d18bd000e0018af7040e2baa001c209040a2ba2000c20113c2000400389e90012000c4f88217050e2efc4f64003800e27a410089e1005e261400289e5021e0004033808d010a000c0e589e7003e315402489eb0abe06542bc8b7103a202dc16340098006001c4f4800104022784033800913d631542c44009801227c400389e90402)) (q (ReplayFast.packedGroup 6 0x1411640fb911a23a4178885481b304fc51686a3145210641d1863b123e181465d404b8e42012c17d85f510d1030e06180d9128d03de423855705e60bd440740eb83ce05740f140d9867e0d0c49840c386820d0c48c402f805e05ea03ac54b0e4901a62a2817e805f07140d48287005e09540cc402f86262be403a81c5050e03dc0d381ff061e10bc0d481a10302034407583af18a2036406183ab00d200bc07d81d9027e1abc5688a8714322b3410283a4827f28b43518a290a8a150c1d188b0805f10bc38a816b0782120462e8453031e0c3c2178181066200bc09f81d9039e156414281af104a20b4418881f0c2e2b52198c1810d46062c29681ed0d5e1c841f980f515050c4e55c8af8845305d40b988e6838b0a1c03a8279038a0e8402981e703c608a40e4835f09e2149c21a41778e4605dc37b428780ea08e62188af8822310a43aa40fd8052106a03ac42700ea09541898193010a0d6c12381a7050e03f40f2407580ea110413d4075888a06a40378075088e10dc293850d12e501d62228275034e06a412e8017167a01d41fa81d909be1a14088838280eb09d400b81a7061e0604224807506620cd418c84f90e5a11cc088836d0112072421080fb0b0a290411c83988843001c210823288930414223c42d15f1111613c844189e2149c57c442990fa20ec49280b111690a1e14381118a1a35ca03ac30f030201d438080fb81f610a408d8111133910a654381131361109e2198a05087110861e084b102d5106e39586ad0e261c6437087270e0607a435d44139be22dbc0f2440f883225fc25c42338466271c56e810f15410fd66738057005a0a021f9c81b0e82213436d87b3107d0f5e21e89da8313062408a810f14a50a7614e89a687ab26645268a7680cf018c03342e39072269a14ecab706ea2aba145c6bb0f5e1ddc3bf87b50f4a0b8c398425d8ca60972081c29d020508e61428af1153e0a2c5774233846608e21d7c017002603aa1d0cc530501083612a820c862f094c28d831687070ccc00d437b9a5234421b0c3c700f50d6e673805701ce0a02143c2550e0e0a1c1a8c4f5090e122412ec25d04f50cf66618ceb1b2d0cbe07a8856865b0d0c63e8d34864f1c8c15dc0f510a50a6e13c827b00722d32143c40509f1068e1f381a30656115a134c5170386099e69d84cd05fd08fe37f822e846f08dc29c422f8a2a0eba108c341047d06be193821083470f9c34f8d7e82e309a42728522805300a41bd416196f6252a014c0290d3502d619780ea8053366c01482870a92140405a829b02c105be2a481618a8e22c2014c3610a9202d4014842b1b360a1c28085230cba18ac2a38267088a22c20aec229039100a61a8851f15ea151c2a48029104e02d615d87a68053151c2a48827050e05840ae835b0a46198431a865d0c56151c2a4835b1b361bbc46586830d02238c68884830ab603d41c181af00520cec458833d045e335c0c0878d0346018c17b8a1f140e05bc0b88105016a153a117c1f3065a1f420f9c1f3045d0aae6cc82aa87071214261849a835f121426281ae865b19742e0865b149636a218ec1670cf906d60da8422862b0acc68b431184a61f2204cc099171d05860e0851f05a2058414385470a921e9c465882701ea041c55042ab8d161cca078c319072603c418e403b865a00ec1a942a58a260c520e0c3a104a602f628d82c903860a9c15582a5017a0c445d687a30bd20e0c0e042a58a36070c2668d3b0616360c15243a18742147c1ea800d07ae2be428f8d3b08b6151c2a48cd716021e9c465840f104d0f5e28f83a115f2146428f83d5099a02ec0b3808b074e10e21eac51f15f60f4c21a43a18a3e0f5457c82870a3e13340838159001a151c2a48cd70f4e1e3446588b1104e03d40318a07086e0e9c03641598b9e34ec28984cd02b20c341d082fe87ab147c57c83e50a32133454b83d304aa003467b842b00be05b409943d38b9e0c3404287a306be30f218ac44f06290f2e2438e18817b064c05e82530a360b240e182ab01fe0a3c1e743c381ea13ac5c04211842222e216ec25105b9084e227830481d303a400d834904250f063978778877f1b440f243b787ae134c26f43b180c6048466c43af88d601da143c2870a92151c6cd84af11c50d6e27e835a875b0f8468543ab8d0a0e9a1d4c12f1c89080e1318202832b0654078827a8457039411581bd84f603861a583490ca5036e07081a9034e036a0cfc1bd033d038613c828101c2194a06dc0db0ca609ea148c5430df10a1e1438afb075213341d3851301760a421d4c1b3050e173c18683a187021e8a1cdc3df1a390e6635286d486270c4c1bec2550326326c17241c584ae07121bdc54914b50d8628f8b0086bb0d1445b435b89fe140442141df80c6035400041c1810a07040ef43518a3e10d21a7cc5918ba14da116c22d03c90c2e18584d51a910d1e2a48dc5145d0cde10585af0c0d0cbe5bd80c085ef01b403783a7002631620d9cd9b095e0bdc2a381b2864b2dec301431f983a078218ecd7f07860c6218dc38708110c661f3816982d202fc22b4317817a0aaa18acb3d09f10c161f384f8852f0f5c6fc41039276362205ec253052e040c05e827a84bb039c12e4303953a043c4e142a384b619ec1518c3a85ff12b41e387d285ef0bdc143c51f050e12cc6cd42f786be) (q (ReplayFast.packedGroup 6 0x1b4164809d019e08fc164809d019e145406a827101c204ae19983ce81c30fc40b040d585920b3c09880b104fe092c06a88ed105e23c445a88c511ba0d1428384810de103566e88b0115ea1e042a5823107c2120c4ba81d310a502c603680cf05920274167803781ca07cc215803705b604ac09c406d859202740678515059e04c403680b102ce08bc06a8277010202d405b802d063d035607081c701aa03860ef86f681ab2c042a580d50ec102c6164806d059e04c404e80cf0a2a0f940e580a701c2034413b814708561e0404181cb02ce293c60e800309622244478876712ce02c442d40e18592027406782cf026210ac0e58781026a059c036808301c223c4258820681c3293c0e58395026a06040e28c331ba22bd42a5838f0ec216dc55d40cf827a003409e80cf01ca034416482cf026236e407b8189105e23c446888c510e20384128850709020e6a07bc0f70db106266038dbd068a1004300854b0b96070207bc6e104a20622070c8d119762312067c13d01c20b2415482cf03ea09c406781c881c304f400681f502620b3c0eb81a11b72038407b823198660d1458040f79ba22c041738af481c304c416482cf1b7204f40f980e106760b6c1c384df097e08b431485d30c7203dc6e88af5071e103a116c49319c612044c041f5859e04f413f82590393038421a41898db21c0c39487130e1605a6283848107be348a070c2cf01c210da0a2cd531ab502de0e480b7046d04f61678435027a04c416782c900da293c09882c9059e31440908277028904860c087930e9e20bc09088b4828b06046e38c33038a31440a2877b00c605a4509848d143d05163b287b9045a0512088c18102221e4c3a7882f024323440c480631ba504466e381c50ef6018c50f8a1b091a284a07ec0fd0192051c08881811b8e07140318a091ba2152c090888a82d305cc0318407143504f6164806d059e04f421a810384aa00745b581db02060b3c09881f502d2293a0fac103059e32bc1018349086d05a608f82cf059204c40998017072e07d40c081c502d208f411880630e7e1d743b08dd70ebd08f6496883b123a375c49241698eee1e943d78dd70f6904f6167813d0869035606a8001028e018c214413d82620b3c52782c9020e04c416482cf1b7201b404e813d034e06a40ed81d704e22cf411e8169086e0edc18d832109be14c4652423d830203240e28c07047a371a09ec2cf027a32bc21b834b0692186209ec13105920b3c0648dc7180e07140c0827b026a0a2c09e8063143e123450d427b82620b2416780c91b8e301c0e28181086e0e2411ec28b00c608c60008987021627fa064c7930e9e20bc45a88d110e2237406488f483bf1e4c3a788b503be2312116c32f12ad080e00e8203079d08a64dd88f080db00d40518bc500da01bc0f0808500220722103c7930e9e22d446e88710242018c50841f58f261d3c41788f5116a234446e806301ea0e3c50141e9905e03d446841e3968a2e7c29c41c19116214c0808952828f1e4c3bf86bb0eee1cc405887ae828b018c0b989fe82870c3429c413783f62992098c1c1028a00a409887e504a6064c3838b6b023e03440d081b3026e246c28f8769028615044c183471a2208c40a34137805204c40a2870701a21f94114413195f6051401481f5026e246c0e583250262059c1ca851f03d200d40f141e9828a00a40fa8137064a246c09881cb02ce0e5428f8cad0066078e2a3854919ae2bd4458886b0f1a0ec446a41378052051412982050376145c10381f5123606cc0f181a902d22cf427c8b7b026e15242a3851f19ae2bd4435878d158223520f1c1450052094c0fa8cad1236037c0f1851f0a8e335c2a48af50f0222c443588cb0f1a07a446a42298366147c0a185410a921a443c88045116d07d601481b303ea034428f85470a922bd458087811162120c022411386b2044a102c51701f22dec0b241ff95ea2c04196878082d30f9c18281ff18e605a20ffc305195e2dec5b941e38a2e072c182831901f206ec63941d987ce03940b44145859200a2095c12b01c2051421b40e183e603941a480e1079e09fa0e5c42b028907160bc81730ec103ee07d88850d690676114818902f21d820c7c18f033a06be02f8dc8831f017c17541898dee08a43a7409d800a0b3c57c409787aa0274085809682ff043c553417782ee1ab20bdc18905c6265a0b5c27d04ae03aa09fcca50b09015e09f817a806300c402b415d990630bc6bf413f827e0bec17a8864827f2034179881e8227122c39640f782d621f2035c08b183a01540f3402f997e01ac015813e800b00bc006800481b3015412483be800b00bc06d815d005e001411583a70026005c00c830f03fe03dc57c8527085e01ac278850d020a09e413d80d102fe2c3c57e8a4315520364089832b070e2c7c1ce8b2482ff0684514817f145a0e8c351417f82fe1a8c2608cee82ff24a42a1893481b306841878b0f163a2bf45218aa902260e7c06c41138f0a081458481d903962744579811305121b520b5c8b510761e7459d893681ef00bc002815d005208ac299871501ee149c21784f1009609e413d81a101a205aa0bdcdb101f505ae1ef86a30702137c11e83fd066e062a0aec02f15f2149c21384f116e904fe04283be800b00bc06d83c9003205f457c852709e2143413d868509ae) (ReplayFast.packedGroup 6 0xc1c06c86f708b611ac61d80d701b6047c10740b5855e037c57c40ab814e001403580e5015603c407582af15f202d40738acf0a960c2c0b386f7183a022c06b80d50d7e015436381eb03cd035625881fe816b029c00280f900d6039405580f1090203ac07b850507be2b3c2a585510dee18046a8406b81560abc035825b15f20c1c06c800d1876037c0e580d480d7029c00280ab01e201ac05a842b0d7d02d600280eb0a961bdc25884810d8e07bc5e783d1023218c41c6811b0c4a02d422d8ca5006d03e60c8887080d7029c00280ab01e2120407582af01ee2be42828517061610dc0028acf0a9621c4127806b1ba200dc5c1406b823a00140cd806a81ef1fdc38982bd11a103c639488f1057a202206dc7fd0e320af446e40ab855e036c57c83651a7613341858c1d05a6137c0558aec81d7239c39182bd1009036e06d829915f1039e506872b057a23d2072c70b118a0af43f840e199722c0206cc51701b100e601c81aa81bf145c18382a281b709a457c40a7800a029a06cc3070cf5029e2a380a7036e1f4206ac3070b9e0c9409940cf81ea1fd2064c0d7056900be0178196818714241e140bd9a32357a053c2bf05861b2204ec3df0aa102063f587e30fba0cfc3b7403b81661ef201bc8b511ea0e3c46e401d8a120072019c063071e364200ec6131a0500262a48826800b00140178255017a02746da802f0012003400e4009800a00bc12a809d00120f2c235803315a619dc1c84033813a00240178255000a144c641812f007600dc096401d813a0024019801c80db250c1a2892c806700bc12a8160803b001404e8009025a00bc002801d04aa0f2c09e83ce801300cc00480e508690026002809d0a2600cc0368435005e0954002800901be084a036c033005e09540a38005005e095404e803301ce037c1528405155900ce002809d0a2600bc12a801d16d600cc094812a807700bc00e81a9034e00141068487040500ce21a802f003a1c1c01a8102805f00cc017800504a60b240e18da3051e03fc1ec403781ce0b7a019c005005e0f4c04e402f800a2ae4002802f018600bc0198253000a070c2898080806710d4017803b005e01b40028033195e068c0ca85ce806701b41f380050a26029c0988db901be039c62881d9006e095c13a8bef186600cc0888a4e80db00bc002806d01870274129851b0386020618b82a680db00bc002808100da094c0e18da301f2086414d4081800a144c017806d04a6070c1a8816480db0c04002403b845610da01bc005089e144c15284f9034e067a017c0050592056404e4005800a0034040400580da00bc0028cb915f200be6da808100da00bc15c8037086a0d6406d4037810200bc15c8438805f01b406181a9026200dc0648081047e00bc0b383950a2a2f9c09a80db002e0b1413a803b01a900de06480370101032606181a1026202040368db9086e08ac07040c3810201b409882810c22034406180db06b203c2061c13100da0204308827904960a040688db901ee062441788f1116a23440b488c4816b0f4423e408180da02d4061806d010209540c981a90331030e061806d0102064c0d481a704aa09746da80c90a2a34fc2f940c980da02040c981a90fca069c12e843701920c2406c8357011503260c981a7029e0324339838b082503261be84d50a79030e040806d0326069c12a81af0e0d02060368081016b367400240b1997210da040c0b10a2a01b40b3808108d60fb429d819515a60e4c19c86b300ed0206058806d019e020419283108103030c06780b10a2a01b405a8081035200b407540c380da2e5c06780b1026236d403680c3010603240d480fd06b2194a07ec1a70225032613e816b04ae096402983590035030e3c080c301fa032425889811292259c49983fb12e9033e05880cf0241049602a80b2819f04c46da80b10f0203f40b380cf0302293c1ca8407038a30cc6e88af506820e3c57141218856020a067c0b1026236d421580830f02033c0d08120819f033c3c9874f11e222d447384b1043d0486036828081fb30cc6e88af511e2239c1e8838f0cdd03c6041878103fe12c411440e1846208b43188b010c122db452440cf824a032411684b10c5222444c0896712660bf43dd40c99866374457a854b071e35043da80630ec102c66da80c90162033c1298517086a03c46978318819f36d4064818102623144036843705ee293c090877b1b8e301c0e28063142e27fc15b854b064e2112064cdb5016210d40368caf037a10da058c0c90162145c12980cf01020ebc5a8848b09f1033e05880c90a2e01b412980df01ce03e40dd8382819301b405882530a2e06040988cad040a073c30e841b022e0a846a482cb0a7502c60588db502620a34068803301f902c66da806d030204c4064877b0836371c0e28c0700c60a0401a8be7142e285415b885f03da2062036c2c9013a033c058806d04aa033c164809d01c200340b0c18f1c0a051e04081ae81c301b412a82c9013a033c00e800d16d60384099413d87ca10ac0b6406d85920274067806d016317e42f9406d85920274067851500da09cc058803b059e04c40b381e3072a035409ac8ed105e23c445a88c510e223741a284810a0e094437840d581aa152c36240d5986637445808af50f02152c118838f042e120c4ba885311162bfc16b81d280db)))) (q (q (ReplayFast.packedGroup 6 0x22c19e8b0d03a2035669d841702b1022e00281630a5201c406a84b102c232e404581a501920482045c52900e20354258861d055e32e40b2808b0f5a32c43b9408b8a5201c406a84b10c3a0abc65c81650902057441b854b0115059646d878b07ba209206ac161000a1fec06a81611972212a06ac24d01aa058669d84cd09be2d3c064c42d0191035630e82af0a5201c44b287ab034a035405241218d6e1dcc09087a082bb069468d8d94819314a406441598a16099a0a1c3db0c8228fa06ac341124503260a1807106e21ec421980c904be256c2a588d8819300140b18071096205641a180d4818718342e5850901ea086c06140718f62382c041816100e225642a588d680e310bc218815d000a01c406481638082152c3e740c9834a03243c54071886210bc00281630fe61fa403887e082c710c421780c9119222ec03888ae82c3258c00287fd0f5e06944928969006e24f41a28d8519a2035c527407180e22e12064c54b12b2253438b80c9034a1ea20aec95d0a96236a0acc1b90dd9051620f8106804300846434143826e22ea0a0c54b008104b606b812e80b3001402c40ad8052151c0028041034a01ac0d980ad0cba06cc035852302e2138468d4127817e0acc0a182af0a4e142c347814681cf0514073410b828603e40c08add0052042a088cbd1019d042e0ce8176819b03340a8812e817b02f46d340a7814e0d9a076c65103f100766eb8127087e0072069c6a702ea04b2055c0ab044d022e1a0808b10a202946d2850f01a6003439e40098012214a069c0d30dad033e36e80af8a960112051c60904d5022e0358dee810305bc6194063815e1902017c4ab005d010650680411002018c0228ae7100a1db465c87bf0fa204f408087f504be2882031c7ff0082200450e800d15ce201428680bb0b9e1334183808a808301043ff4035806a028c0f04041810201140858a21001a033c2698ae7100a1db43f1873300c6125c3e8813d03020aac020842d006e0db2020c12f01da0d1402080011a4e2972067cae7100a142c05d800d01171f4457388051b2e1efc285876d0fc61ccc031813d03020aac61780cf152e04743fa808b01ea39246c389fe819f1f8c50687f9078a09141c7812f151610b40674081941a121457388050eda32e43df821d0222201c3e8813d16760a7c08085d7097e1fd4302842f152e10b4040410b95ce32e44024105860e096c6f38c7f1bb9009e0d28483049e07b45f48a2b014a17142df80270b5e18f42e98671041612ec25e8c41011e05041cf8225076a058c5e440d983da01ac5f5810b01b216fa03fcd0d13361c3a022c07f1026057400287c30a1e01140d8888b02c21b7a03fc1b102b101160d8888b197206c4445887b000a1f0c44388750dbe01fc4448105090212c409780d70089041636f8887111210b421888750962220c409810510e90586218842f025e2de4441415d800a1f0c158886a80ff05741b886df0a1a204c216800511061f0c07a81611a76173c266807f05fd05864358813111a140c0d2877c82bb04bc1a181470dbe00143e1850f1c410326064812e82b332e44454153852e137a01bc431006e374411c8005085605640a9851703360c2c28b811d0116307402a83a703c2079c26682931c59054e2188143000a0f9c0a9842b02ba0b440b08a931542066c09a80db0a2606341148a9509323164551416183d2152c15d895282b310c40028acf0f0206941fc41279baa340a01bc43115ea054c2158431006e24b44a9838f07c605640938853000a201457c8161097e133453d84b912ea116c31e850517421934127888a82c3145c6a4853705de0c1c22d888b166a093c30f85dd0e1e1ed2093c32312fa0014093880482b310c4241896e824f0934159850907c60e3c5598c6d0c9e12fc22d85cd024e14f201bc42b0862152c468854b086200dc00287d8806f152c0ac843b086200dc3a78b37001a186c3c988ed10e218f416c415988ba0f8c2a1854b0876054c215843101a603340a188f9105e09bc28b8871060e0ba20a9c7a70862293a0a7c6e90a8a1c320a4c0150751051e0358def000a02fc36482b70fa102fe03580bf1bde00143df40bf8a960abc0a1861d00d6150c418402b805602fa0a1c005020504f6361854b0d9104de2a5812e826b006400981aa8263273c0bf8ae0825f1e7c09788bc822312142608110825f038441e8131026a21fc49f89411676175c2e18da7025d04d600287eb01c220f400687050eae0c5406981730b8e16340a48063122d04c6158812f800a1faa080c1010baa2cea088c1ed04a2044202fc43b00bd031e0638c0e825b03d439d412b883a2042094c50b02850486141810581ea0dc404d842306d625cc00b81050539046e0028ace816b02d409b411982fa00646304113887611ca088c2fb00e5042e0f686cb17d502fe0ab8153017e24e2071c0e30811040e035840c81ff215415888e881fb08041b340f9800a0b4207bc333069d03c64aa8545119503ae03f8b8c810b021462b40e794c226d40858a8c81370db41b5808701350396053836a813f137404f40df802a003c0d5406b997201ac3c040db83561e6c6df40d98ba612fc6c58c4081ab36b454240b5800207ec1048a6c81570abc11140a79b9e057a035ccb9000a029c15780eb00d60394055825b016a2b3c57c854b1742) (q (ReplayFast.packedGroup 6 0x1be0378b1480fb02440478a70806b00d40b2407793be0f5c4d64071953a042456c406f962e10f4561406d86e205ba035c37500d9019e1bc806c80c70dcc036405986ee01b202ac43b07ed014621d813880771154038403988ae01c201ac3ed00e100ce09380a280530eec638401b80d603fa00cc00315f100261a0806c8007000c0048cb90006002428b806b15ea1e0408d80af00660562001c003005200dc001850b07dd000e03380190072020427b8063001a0604001803500de00ec26f400380ce01dc29385b303b607740068bc500320984339826300721ef402880550036090403680050bf206d40af800300b101de0338039010202ec006806f09be1ef403b803901f101be1248c1d078e02e200cc019007200346e4807d0bf217cc07b401980320044033800d0072021426f84d300de1ef4044805506d101de03b81768113060405940778f02015403b4085817600e412480b905a603da040c00d0a2e0c1c5d081051a91019e01c80670102145c185830704b630ec006807d052e0bb4058408180ce00e459c8081016e018c130800d007213641758537089601f2040c067001a00e459c84f105ca0c242858781007205dc14b807780da12c40854067800a019c04484d501760c242778515005214f4238800d010a0c6c123823b00ee05240fb802d01d101de05d802909de13541848005047607dc06d81e080cf128414b8067013e050c0438039000a01da03ec133167e032c5be407783c204d41b44067801a0a5c03683cd007205dc57a878102b2319c033808080571f04204843280130024015807d00ed01fe2a580a480b31a8402c407d8012142c01c8005085e059c03f4003816a000c03e84b10d5101fe079836880ef142c16082d500ed016605a83d50f0900ae002800900b210c403f809d185200aa04ec0390012142c02c842f023a307404e81e1023203aa04ec005026a0d3a03fc0090a160164217811d007231c4004805900fe137c3de842f0072060417b812480ff002426d8c5b1719016601c80090a16016419e4063973202da02cc005152e03cc6a5400980122bd2019c1a517d217142df863d0ba6093c03f4009801202bc08d803902ee0564002878100b205cc0318033013a0582031c781090a018c03880d50b86040c6d340d580b206940f6824f0b5a175c31d867104160b743878df705b2023c09182f917a9018e0d2824f07ce09b42eb863b05ba043416c4059855a2cea004c16d001100e60b884cd09be0e0426685131a7600e417f80d5024100e6266817109be34ec2e7808500720ef40028295061a003420b80a7086500e6266817109be173c69d8005161a05d4031886115da079c0f280df031a00e463c805882eb137c0a98235124105c60398c1c824300cc3c04073878e34ea019c005159e05fc0b8812100e201cc0368af509060564006808118ce0d04019416d8a9605b20b8caf5015e2be40028acf02ea05dc2e782ef0312175c2e181708313001456780af049e1c3c0ac417595f20014567824f0a2a01cc0368cbd0c52174c31c807f02b1048657c8005159e01cc0368a9708d60bb457a84bf099a04841778177015e32f4258862906f6174c1c68b5d023e33fa039c18915f20014567835f02ee12040ba8071152e11ac1768af5097e0bbc09080af049e01cc0f6815882432bd40028acf001a07f40908c6682eb00dc580835f02ee120457c8515031202040ba84930c5218e457a818f0a562c0a0c7cd851c5e0eb20c4c005159e05fe0d2815882e3040c5f4409d89020694580809d0c5205d424940af815e05c20bec3d100d904860ba8daf1601016602c812082ef0164114417580b208c20b9c0590d1105c602c887082df016425a416d80b220ba01bc059006d05ae258806c82d30f9c03840e381c613e20b2c45100e1058e6ab8070821f0f2407e40c3935210f44e940a5814a043c37540a58f12058c0b088cd115a05a446781a502ca030c0524169868a0d04056843100d9059665c816082c700143e6416194de2342087c005024d03865528adf021e273205fc3bb014d028e09e82b1017d022e1ef80a31aa1020e1a1806c80e3020c0df80711c19020e70688d700e301c4045406d81062442014c5170052142c28b806d10a6142c28b89ae80db142c0b0896f0a16058428a8953025e03841268513045212040368e1c82c305842858b0082c305840b1850b0a2608a4240823107be038412684fb1a41058e2858daa82c3142c28a8a4681c300142858ace81b304bc2a580ac819b152c4aa40c3849a208a05cc7bd0a6d0276282809c815b22fc05680050f9606943c340ad825e038401488c5015a0abc30e8a26815b038401488c5015a2304410812f017212c444c842f000a22e437487cb0f0e369c2df85430186231a05cc0e1104202b44608481092200143198cb30f9502b600287cb145222fc06680b9118a02b43c340b98b9e0c1c433806b117e19fc05c88c308fe1e1c01380d8819b28a441088c3025e152c37480050f960acc12682830052231428588ab0f0e22fc6d381a50b8a16fc052863d0ba6084403f842f10ce22e400680cd0e91002e0978041008a035c00541599b6e0fe207cc0f9077d01662a4854711c202b43c6402780b2009a04cc0590131048608b8a4e819323bc1ae88c681171ec42a18c2a80e30324294807106e2) (ReplayFast.packedGroup 6 0x1400983bb01f900260228a2d006e00140048041043a151441386ef0f1a008c3348020806b032c6cf401f803e02f2013c01f004d00ce00f8cdc8047007c5c04021803e369a00ec01f00f1006600f892a802f007c34c401583aa0072009c023003900460e8801c8017002c0c0400f801e0044031806b139d00464e580591645003e58c89c900ce2c6a005c00f00160044042834c8023003c20b8bc1001e002c60583630022308c1c98035001a00840288b8b093e137a008c0050022302c1c9803500ee35340aa4011810a302c55f8393006a02d45ac8076801f002c006801d181600cc002802101f9002e60580050042004400780df001630a407681e109460172005c01d002e003c00a8037005a00cc02487750015004601b802d0022003400c800b801628a400e801f006600140098a208033007427a84f319a600cc63a80188027150c2a580c30df22de4052400b803a001401b803300720104287801f008a010451686a31c520d140058cdd0d7219ac013401186fe0194029802d006e008400e801f002600440198107000a302c006839304ca000c27c847500aa00ec08f80b5029a2f04023803e80cb007400f8005006600b4083803719a6008407780a1023e05346118c291782000c0a9800d00ca02e42fc81e1008f0684023813d000e0442023c01d003e00cc0028047012e015c0448bd10315019600e8033000a25441a9405d81822e2c050404d803e3892023c01f008203ec5e88044807300dc097401f855e0076065801d028a007a014c0770075009659380671399007605f8025003a02dc0028029008e00e405280ad0a86010447188e10902022a023c01d1b3e00e62a2801c805301a400e40258102009401b801d016e00a40b585450de500a60028025027a007405b85430dde1c7c36b848102ba1ae2012c037010a02dc0128c0b06d9009601b8085016e026c0028037022e02540558029004a018c1194029810a02dc014401d8006011c00e80050282007401c8075003a00e401680cd003a00e44698037003a054409b40478036007600e80bf0149007600e80030df1007602680b70006001420588f311d21f6c477824d0902007404580ad006e05a4023404d800620c2024c4430305011e5aa8cc302c9006609480188073187400c4033859a0062016c42f0031008e29280188043143400c401f8a4e0062000c025003e29c453f802d03aa076c5358a69042a061c0108d4d000201f4104898f186a28cc540849706aa2d241ea8022804300642178020805b0064010842f132a008453f808500b20d3453c402194fe00b41c28020805b006401282cd132a00b402c843314f2013c194868d00f6377c53e8d97181600e4058402d805a007c5388995004a0dfc53c8c890aca18dc036803314d60734040848d14d100ce00f8005035a12640f08a81026a3162016c01f14e2265424b837f14f232242b2863700d9008601281d514d6076c5348187003e29c410a8a7f1a9a000403e8209186a2a044c78a33092e33aa00fc019004a29fc0e88a6b03ae29a40c381dd059a0014157801f0abe15e45d98c471502008420583c9083a29440628a750ca2039c09e815b14ae205406783ff085e0b8418e84151295008600c8025059a041c5288003003200940e88a6b03ae29a40c3801f0abe2ecc0628a75059a0ffa00fc019006600940ee899503ae29a400f8a7f059a01340108049005a29e4042807b181600e608380e6806700940ee89950126308c530402d804a075c53481dd132a007c02680490866107461180e6804b00b401280050006051c0198290805b0064016842f0c3a00e429384ef0a1a1d2c0b28019005a18742178043878e11d2016c427016e00b201ec07f0e2100e601280b1014500b600c808516aa0094662833d027e2c5a012c02d008e2d540238005024e010c56c802d00ba009401e84330302302c202809d029635c401c4047803202140168e1480870014093802513860454181812b14e500b600c8005004a10bc0168c0b008600f42188abf161a0dba021c01919a6302c0838c110a222bb40638e2c805b00640028127004a270c56c8cb9008d00961c28019000a049c6a68a3b185201740388a73017e10cc2038b13004a101401680a9160a1f040468087153a010c56c861d08ea2c5c1b3836d014e2d5400b850d01c604ec04f82c7162a01bc028806507660b842b480991615017600c8a05003232e40834047808e045418185e514e5013e0428361015d006e2a58009803223a44b8800902d625dc5868cb9000a0abc4bd885500821c94126801b010a255407a805d0ec6003402281010f6d006e0978083017500264b8801b001224ba00dc019000a0104027801b12e202f43db40bb825e02ec02040d580062882065ccb9003102ee05d8cdc8187093c126881a817f281400c40bb825a010205cc019085e32e408c408f810a02fa03bc077012202e405d8059011e26aa05dcb29087a2b1a05cc06700c6030a048c09100ce018c4eb409193ba0164596407780ee090c0358090816302c42ae87248163119405840b7961a006205ac14b030102ce1dc8dc88163117c38840af96aa027a051c113162d027e0b48164805f102407180dd005e07c204ec405029601bc0b2409195962ccc21e8b30811f276421e89dc8113150c3f34085885a0062040c0031459))) (q (ReplayFast.packedGroup 4 0x3d400c860f08210036006800f8006032c4698830801b151401a4009810600ca003c0d90003004c003800f001a021401b80050012102416d89930002005426f4001801a00dc007800109b600440f880b3009d005626780a6802700dc002800f011d001e0038085006e00140078dcf16aa310c02f809e800f003c01b8085000a029c0428037000a003c6e780870f8230fc042800d006e00140078dcf080e2d540398c4300ee001a006c03700020034042800501c900260008009001a0602004c037000a003c047800f001202140b48003022600dc1f5840316aa0ee4014400f801a0002004c0371a9a10140ab8221000613dc00080cb1969000600180cb0001001e0428b550086027a000c00100160214605803706d9000601b8085004202140098001000a03cc6214001810a004c004830f000213cc27b8403080a10940b483e9001e012c003845d002a02440bd400f801e005600a8de100b500060098085000a00241878b55013e03f404381070002008c2038031004a039c0588b20804b00ac0588024805704c4070806708f226c2011c0850056003a000c085002600145aa8107021e027c01180090096001c22e800102fa015a000c013010a2b9455a81790212034c0008407005d008e0098085000a03cc1b5400981f6021400480f08043) (q (ReplayFast.packedGroup 3 0x1c2a28009000a0354001802d00161c94000895502a2003a005c0050a96001a004c005000e000c0044001800204ba004c5450035001e0008081000602b400383450192150c458400780120004472800711c6002c34080ad01aa1e340d28017003a0b9c06880270e9a058c0224009800202b406a85430f2a1be40d2804c800f001c0408011001a03540048069010200440b580d5001a020c00f80030d7a0204008800d01aa002606b824d001100460008081001a000c06a8011029e000c0c28013090215141ef800300c21af2009c02d00790046016800d01aa001c00880a50a8a00b4052800301990046283824d07be) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20998 : (runProg 6 (evenMask 217) (s20998,get4 s20998 0) p20998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h79 h84 h96 h99 h108 h112 h116 h118 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s20998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5398 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6909,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3707⟩,⟨⟨(R u7 Z316 7),Z5550,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7166,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u57 Z2509 57),(R (R Z4441 u96 96) u112 112)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5670,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1577,Z7673,Z1577,Z1577⟩,(R u57 Z3022 57),(R Z4848 u76 76)⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z5864 u117 117),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,(R u108 (R u99 Z1849 99) 108),Z3433,(R Z5234 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5433 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z6947,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u99 Z2226 99),Z3754⟩,⟨⟨(R u71 Z362 71),(R (R Z5592 u96 96) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,(R Z7255 u116 116),Z1384,Z1384⟩,Z2652,(R (R Z4734 u76 76) u86 86)⟩,⟨⟨Z609,(R (R Z5725 u102 102) u112 112),Z609,Z609⟩,⟨(R u64 Z1626 64),Z7788,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u64 Z3089 64),(R (R (R Z4885 u76 76) u112 112) u117 117)⟩,⟨⟨Z864,Z6758,Z864,Z864⟩,Z1937,Z3506,(R Z5277 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5474 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z7006,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R Z2316 u46 46) u61 61),Z3818⟩,⟨⟨(R u65 Z421 65),(R Z5612 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1410,(R Z7341 u116 116),Z1410,Z1410⟩,Z2836,(R Z4785 u76 76)⟩,⟨⟨Z657,(R (R Z5770 u112 112) u117 117),Z657,Z657⟩,Z1724,(R u64 (R u62 Z3265 62) 64),Z4965⟩,⟨⟨(R u84 Z950 84),Z6840,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u99 (R u71 Z2016 71) 99),Z3564,Z5325⟩⟩,⟨⟨⟨Z247,Z5508,Z247,Z247⟩,⟨(R u121 Z1279 121),Z7077,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2407,Z3862⟩,⟨⟨Z483,(R (R (R Z5632 u96 96) u112 112) u114 114),Z483,Z483⟩,⟨Z1485,(R Z7459 u116 116),Z1485,Z1485⟩,(R u57 Z2939 57),(R Z4824 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5822 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u99 Z1803 99),Z3353,(R Z5040 u112 112)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6884,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u57 Z2089 57),Z3609,(R Z5365 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5410,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,Z6917,Z1088,Z1088⟩,(R (R Z2187 u110 110) u122 122),Z3713⟩,⟨⟨(R u71 Z332 71),(R Z5567 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1349,Z7194,Z1349,Z1349⟩,(R u121 Z2548 121),(R Z4461 u96 96)⟩,⟨⟨Z547,(R (R Z5687 u112 112) u114 114),Z547,Z547⟩,⟨Z1594,Z7704,Z1594,Z1594⟩,(R u57 Z3034 57),(R Z4863 u76 76)⟩,⟨⟨(R u1 Z817 1),Z6723,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u108 Z1859 108),Z3451,(R (R Z5238 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5437 u96 96) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),Z6973,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u99 Z2233 99),Z3775⟩,⟨⟨(R u71 Z366 71),(R Z5597 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,Z7264,Z1390,Z1390⟩,(R u99 Z2658 99),(R (R Z4745 u76 76) u114 114)⟩,⟨⟨Z631,(R (R Z5733 u102 102) u112 112),Z631,Z631⟩,⟨(R u99 (R u65 Z1689 65) 99),Z7803,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z3211,(R Z4896 u76 76)⟩,⟨⟨(R u84 Z904 84),Z6771,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1950 u46 46) u54 54),Z3524,(R (R Z5285 u86 86) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5481 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z7025 u116 116),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,Z2332,Z3825⟩,⟨⟨(R u65 Z428 65),(R Z5617 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1422 84),(R Z7375 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2849 u56 56),(R (R Z4792 u76 76) u112 112)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5781,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1740,(R u64 (R u62 Z3277 62) 64),(R Z4981 u96 96)⟩,⟨⟨(R Z969 u67 67),Z6848,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u99 (R u71 Z2022 71) 99),Z3570,(R (R Z5341 u96 96) u102 102)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R Z5512 u96 96),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7090,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2427,Z3881⟩,⟨⟨(R Z487 u76 76),(R (R Z5637 u96 96) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7510 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2946 57),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u7 Z723 7),(R Z5833 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u99 (R Z1814 u67 67) 99),Z3372,Z5056⟩,⟨⟨Z1023,Z6888,Z1023,Z1023⟩,(R u121 Z2117 121),Z3615,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z6930 u116 116),Z1129,Z1129⟩,(R (R Z2213 u35 35) u44 44),Z3719⟩,⟨⟨(R u7 Z338 7),Z5579,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,(R Z7200 u116 116),Z1368,Z1368⟩,(R (R Z2582 u54 54) u58 58),(R Z4575 u117 117)⟩,⟨⟨Z552,(R Z5692 u112 112),Z552,Z552⟩,⟨(R (R Z1603 u79 79) u96 96),Z7742,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u121 Z3048 121),(R (R Z4869 u76 76) u112 112)⟩,⟨⟨(R u65 Z845 65),Z6733,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1919 u69 69) u102 102),Z3471,(R (R (R Z5243 u86 86) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5442 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R Z6980 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 Z2282 108),Z3782⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5601 u96 96) u102 102) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1395,Z7278,Z1395,Z1395⟩,Z2669,(R (R Z4768 u76 76) u86 86)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5741 u102 102) u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z7835 u116 116),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z3254,(R Z4935 u86 86)⟩,⟨⟨(R Z938 u20 20),Z6784,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1987 7),Z3533,(R (R (R Z5292 u86 86) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5490 u112 112) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 Z1248 57),Z7048,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2342 u110 110) u125 125),Z3837⟩,⟨⟨Z440,(R Z5623 u96 96),Z440,Z440⟩,⟨(R (R Z1443 u76 76) u96 96),Z7435,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u120 Z2858 120),(R Z4799 u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5798 u112 112) u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R Z1762 u114 114),Z3321,(R Z4990 u96 96)⟩,⟨⟨(R u84 Z1001 84),Z6855,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2041,Z3585,(R (R Z5345 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5519 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1316,Z7123,Z1316,Z1316⟩,(R (R Z2449 u79 79) u112 112),(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R Z492 u76 76),(R Z5645 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1554,Z7602,Z1554,Z1554⟩,(R u121 Z2957 121),(R (R (R Z4832 u76 76) u96 96) u114 114)⟩,⟨⟨Z769,(R (R Z5842 u112 112) u114 114),Z769,Z769⟩,Z1818,Z3385,(R (R Z5209 u86 86) u96 96)⟩,⟨⟨Z1044,Z6892,Z1044,Z1044⟩,(R u121 Z2125 121),Z3658,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5429,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z6937,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2222 108),Z3737⟩,⟨⟨(R u7 Z342 7),(R Z5588 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,Z7248,Z1374,Z1374⟩,Z2620,(R (R Z4659 u112 112) u117 117)⟩,⟨⟨Z560,(R Z5715 u102 102),Z560,Z560⟩,⟨Z1612,Z7771,Z1612,Z1612⟩,(R u121 Z3058 121),(R Z4881 u76 76)⟩,⟨⟨(R u65 Z853 65),Z6749,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1923 u69 69) u117 117),Z3500,(R Z5256 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5457 u102 102) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),Z6995,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R u108 (R Z2294 u76 76) 108) u112 112),Z3801⟩,⟨⟨(R u1 Z398 1),(R Z5608 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1401,Z7293,Z1401,Z1401⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4777 u76 76) u86 86) u112 112)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5754 u112 112),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u65 Z1704 65),(R (R Z3259 u125 125) u128 128),Z4952⟩,⟨⟨Z943,(R Z6791 u116 116),Z943,Z943⟩,(R u71 Z2007 71),Z3547,(R (R Z5301 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5498 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),Z7068,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2347 u125 125),Z3854⟩,⟨⟨Z459,(R Z5627 u96 96),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),Z7448,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u120 (R u118 Z2907 118) 120),(R Z4811 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z5817 u112 112) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u99 Z1793 99),Z3333,(R Z5015 u114 114)⟩,⟨⟨(R u84 Z1008 84),Z6869,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u120 Z2075 120),Z3594,(R Z5350 u96 96)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5531,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7147,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2463,(R Z4263 u96 96)⟩,⟨⟨Z515,(R Z5652 u96 96),Z515,Z515⟩,⟨Z1564,Z7646,Z1564,Z1564⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4837 u76 76) u96 96)⟩,⟨⟨Z777,(R (R Z5848 u112 112) u117 117),Z777,Z777⟩,Z1837,Z3422,(R Z5221 u86 86)⟩,⟨⟨(R (R Z1070 u69 69) u86 86),Z6898,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,Z2136,Z3677,(R Z5390 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5399 u112 112) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,Z6911,Z1077,Z1077⟩,(R u108 Z2164 108),Z3708⟩,⟨⟨(R u7 Z317 7),(R Z5552 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z7190,Z1341,Z1341⟩,(R u57 Z2512 57),(R (R Z4443 u96 96) u112 112)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5673 u112 112),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1578,Z7675,Z1578,Z1578⟩,(R u57 Z3031 57),(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5871 u117 117),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,(R u99 Z1851 99),Z3443,(R (R Z5235 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5434 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),Z6953,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2228,Z3756⟩,⟨⟨(R u71 Z363 71),(R Z5593 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,Z7256,Z1385,Z1385⟩,(R u99 Z2655 99),(R Z4735 u76 76)⟩,⟨⟨Z615,(R Z5727 u102 102),Z615,Z615⟩,⟨(R Z1627 u30 30),(R Z7789 u116 116),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R (R Z3095 u44 44) u58 58),(R (R Z4887 u76 76) u112 112)⟩,⟨⟨Z871,Z6759,Z871,Z871⟩,(R (R Z1945 u46 46) u54 54),Z3517,(R (R Z5278 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5476,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1206 u56 56),Z7008,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R Z2318 u46 46) u61 61),Z3821⟩,⟨⟨(R u65 Z422 65),(R (R Z5613 u96 96) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1413,Z7357,Z1413,Z1413⟩,Z2837,(R (R Z4786 u76 76) u96 96)⟩,⟨⟨Z663,(R Z5772 u112 112),Z663,Z663⟩,Z1726,(R u64 (R u62 Z3267 62) 64),(R Z4966 u96 96)⟩,⟨⟨(R u84 Z952 84),Z6843,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2018 71),Z3566,(R Z5333 u112 112)⟩⟩,⟨⟨⟨Z267,(R Z5509 u96 96),Z267,Z267⟩,⟨(R u121 Z1280 121),(R Z7080 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2411,Z3866⟩,⟨⟨Z484,(R (R Z5633 u96 96) u112 112),Z484,Z484⟩,⟨Z1487,Z7462,Z1487,Z1487⟩,(R u57 Z2940 57),(R Z4825 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5826 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u99 Z1805 99),Z3355,(R Z5041 u112 112)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6885,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u57 Z2095 57),Z3610,(R (R Z5366 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5419,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6918,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2189,Z3715⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z5570 u112 112),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1358,Z7196,Z1358,Z1358⟩,(R (R Z2556 u114 114) u117 117),(R Z4499 u117 117)⟩,⟨⟨Z548,(R Z5688 u112 112),Z548,Z548⟩,⟨Z1597,Z7736,Z1597,Z1597⟩,(R u121 Z3045 121),(R Z4866 u76 76)⟩,⟨⟨(R u1 Z823 1),Z6725,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u108 Z1862 108),Z3454,(R (R Z5239 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5438 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),Z6974,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u108 Z2270 108),Z3776⟩,⟨⟨(R u71 Z367 71),(R (R Z5598 u96 96) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1391,Z7266,Z1391,Z1391⟩,(R u99 Z2659 99),(R Z4746 u76 76)⟩,⟨⟨Z632,(R (R (R Z5734 u102 102) u112 112) u117 117),Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z7806 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u64 Z3219 64),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z6774,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,Z1977,Z3527,(R Z5287 u86 86)⟩⟩,⟨⟨⟨Z163,Z5483,Z163,Z163⟩,⟨Z1235,Z7026,Z1235,Z1235⟩,Z2334,Z3830⟩,⟨⟨(R u65 Z430 65),(R (R Z5618 u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1424,(R Z7390 u116 116),Z1424,Z1424⟩,(R Z2850 u56 56),(R (R Z4793 u76 76) u114 114)⟩,⟨⟨Z679,Z5788,Z679,Z679⟩,Z1753,(R u64 (R u62 Z3280 62) 64),(R Z4982 u96 96)⟩,⟨⟨(R u84 Z997 84),Z6851,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2023 71),Z3572,(R Z5342 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R (R Z5514 u96 96) u112 112),(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7102,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2439,(R (R Z4021 u76 76) u112 112)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5639 u96 96) u114 114) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7520 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2947 57),(R (R Z4829 u76 76) u96 96)⟩,⟨⟨(R u7 Z725 7),Z5837,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u99 (R Z1815 u67 67) 99),Z3373,(R Z5198 u86 86)⟩,⟨⟨Z1030,Z6889,Z1030,Z1030⟩,(R u121 Z2119 121),Z3620,(R Z5375 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5424 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),Z6932,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2214 u35 35) u44 44),Z3722⟩,⟨⟨(R u7 Z339 7),Z5580,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z7205,Z1369,Z1369⟩,(R (R Z2585 u54 54) u58 58),Z4645⟩,⟨⟨Z554,(R Z5696 u114 114),Z554,Z554⟩,⟨(R (R Z1604 u79 79) u96 96),Z7743,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u121 Z3055 121),(R Z4874 u76 76)⟩,⟨⟨(R u65 Z847 65),Z6738,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),Z3472,(R (R Z5245 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5447 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z6986,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u108 (R Z2290 u76 76) 108) u112 112),Z3783⟩,⟨⟨Z386,(R (R (R Z5602 u96 96) u102 102) u114 114),Z386,Z386⟩,⟨Z1397,(R Z7281 u116 116),Z1397,Z1397⟩,Z2680,(R (R Z4769 u76 76) u86 86)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5745 u102 102),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z7846 u116 116),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z3256,(R Z4945 u112 112)⟩,⟨⟨(R Z940 u20 20),Z6785,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1992 7),Z3534,(R (R (R Z5294 u86 86) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5492 u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1265 121),(R Z7051 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2344 u110 110) u125 125),Z3839⟩,⟨⟨Z452,(R Z5624 u96 96),Z452,Z452⟩,⟨Z1447,Z7441,Z1447,Z1447⟩,(R u120 Z2859 120),(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5800 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R Z1763 u102 102) u114 114),Z3322,(R Z4995 u112 112)⟩,⟨⟨(R u84 Z1002 84),Z6857,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z2053 u56 56),Z3589,(R (R Z5346 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5520 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1317,Z7132,Z1317,Z1317⟩,(R (R Z2450 u79 79) u112 112),(R (R Z4227 u86 86) u112 112)⟩,⟨⟨Z499,(R Z5646 u96 96),Z499,Z499⟩,⟨Z1557,Z7604,Z1557,Z1557⟩,(R u121 Z2961 121),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨Z770,(R (R Z5843 u112 112) u117 117),Z770,Z770⟩,Z1830,Z3386,(R Z5214 u86 86)⟩,⟨⟨Z1046,Z6893,Z1046,Z1046⟩,(R u121 Z2126 121),Z3671,Z5382⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5430,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1141 7),Z6938,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 (R u99 Z2223 99) 108),Z3738⟩,⟨⟨(R u7 Z343 7),(R Z5589 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z7249,Z1375,Z1375⟩,(R Z2634 u35 35),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨Z563,(R (R Z5718 u102 102) u112 112),Z563,Z563⟩,⟨Z1614,(R Z7774 u116 116),Z1614,Z1614⟩,(R u121 Z3059 121),(R Z4882 u76 76)⟩,⟨⟨(R u65 Z854 65),Z6754,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1925,Z3501,(R (R (R Z5261 u86 86) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5462 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,Z6996,Z1177,Z1177⟩,Z2295,Z3805⟩,⟨⟨(R u1 Z405 1),(R Z5609 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1404,Z7301,Z1404,Z1404⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4782 u76 76) u86 86)⟩,⟨⟨Z652,(R Z5761 u112 112),Z652,Z652⟩,Z1712,(R (R Z3260 u125 125) u128 128),(R Z4953 u96 96)⟩,⟨⟨(R u84 Z945 84),Z6796,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u99 (R u71 Z2010 71) 99),Z3548,(R Z5305 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5501,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),Z7072,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2401,Z3858⟩,⟨⟨Z472,(R (R Z5628 u96 96) u117 117),Z472,Z472⟩,⟨(R (R Z1470 u30 30) u61 61),Z7450,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u120 (R u118 Z2908 118) 120),(R Z4812 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5818 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u99 Z1794 99),Z3337,Z5016⟩,⟨⟨(R u84 Z1010 84),(R Z6872 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R Z2078 u102 102) u112 112),Z3595,(R Z5351 u96 96)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z5535 u102 102) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z7158,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u64 Z2464 64),(R Z4287 u112 112)⟩,⟨⟨Z518,(R (R Z5656 u102 102) u112 112),Z518,Z518⟩,⟨Z1566,Z7654,Z1566,Z1566⟩,Z3018,(R (R Z4838 u76 76) u102 102)⟩,⟨⟨Z779,(R (R Z5849 u112 112) u117 117),Z779,Z779⟩,(R Z1844 u44 44),Z3425,(R (R Z5222 u86 86) u96 96)⟩,⟨⟨(R (R (R Z1072 u69 69) u86 86) u117 117),(R Z6899 u116 116),(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3689,Z5392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5401 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,Z6912,Z1079,Z1079⟩,(R u108 Z2166 108),Z3710⟩,⟨⟨(R u71 Z321 71),Z5558,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1346,Z7192,Z1346,Z1346⟩,(R u57 Z2518 57),(R (R Z4447 u96 96) u114 114)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5680 u112 112),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1579,Z7692,Z1579,Z1579⟩,(R u57 Z3032 57),(R (R Z4861 u76 76) u112 112)⟩,⟨⟨Z811,Z6713,Z811,Z811⟩,(R u108 (R u99 Z1853 99) 108),Z3445,(R (R (R Z5236 u86 86) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5435 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R Z6957 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u99 Z2230 99),Z3762⟩,⟨⟨(R u71 Z364 71),(R (R Z5594 u96 96) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,Z7262,Z1387,Z1387⟩,(R u99 Z2656 99),(R Z4736 u76 76)⟩,⟨⟨Z620,(R Z5730 u102 102),Z620,Z620⟩,⟨Z1659,Z7790,Z1659,Z1659⟩,(R u108 Z3107 108),(R (R Z4888 u76 76) u112 112)⟩,⟨⟨Z882,Z6761,Z882,Z882⟩,(R (R Z1948 u46 46) u54 54),Z3519,(R Z5283 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5479,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z7010,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R (R Z2319 u46 46) u61 61),Z3823⟩,⟨⟨(R u65 Z424 65),(R Z5615 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1415 u20 20),Z7359,(R Z1415 u20 20),(R Z1415 u20 20)⟩,Z2838,(R Z4787 u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5773 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1729,(R u64 (R u62 Z3268 62) 64),Z4978⟩,⟨⟨Z958,Z6845,Z958,Z958⟩,(R u71 Z2019 71),Z3568,Z5338⟩⟩,⟨⟨⟨Z269,(R (R Z5510 u96 96) u102 102),Z269,Z269⟩,⟨Z1282,Z7083,Z1282,Z1282⟩,Z2413,Z3868⟩,⟨⟨Z485,(R (R (R Z5634 u96 96) u112 112) u117 117),Z485,Z485⟩,⟨(R (R Z1495 u94 94) u125 125),Z7480,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2941 57),(R (R Z4826 u76 76) u96 96)⟩,⟨⟨(R u7 Z720 7),(R Z5828 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u99 Z1808 99),Z3357,(R Z5045 u114 114)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6886,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u121 Z2112 121),Z3611,(R Z5371 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5420 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6920,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2210 u35 35) u44 44),Z3716⟩,⟨⟨Z334,(R Z5571 u112 112),Z334,Z334⟩,⟨Z1363,Z7197,Z1363,Z1363⟩,Z2576,(R (R Z4531 u102 102) u114 114)⟩,⟨⟨Z549,(R (R Z5689 u112 112) u117 117),Z549,Z549⟩,⟨(R (R Z1600 u79 79) u96 96),Z7738,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u121 Z3046 121),(R Z4867 u76 76)⟩,⟨⟨(R u65 Z840 65),Z6726,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1871,Z3456,(R (R (R Z5240 u86 86) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5439 u96 96) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),Z6976,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 Z2271 108),Z3778⟩,⟨⟨(R u71 Z368 71),(R (R Z5599 u96 96) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1393,Z7267,Z1393,Z1393⟩,(R Z2661 u116 116),(R Z4749 u76 76)⟩,⟨⟨Z635,(R (R Z5736 u102 102) u112 112),Z635,Z635⟩,⟨(R u65 Z1694 65),Z7809,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u64 Z3221 64),(R Z4921 u86 86)⟩,⟨⟨Z917,(R Z6777 u116 116),Z917,Z917⟩,(R u7 Z1981 7),Z3530,(R (R Z5288 u86 86) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5487,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1239 57),Z7038,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2336,Z3833⟩,⟨⟨(R u65 Z431 65),(R (R Z5619 u96 96) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1429 84),Z7425,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u120 Z2856 120),(R Z4794 u76 76)⟩,⟨⟨Z680,(R Z5789 u112 112),Z680,Z680⟩,(R (R Z1759 u102 102) u114 114),Z3318,(R (R Z4984 u96 96) u112 112)⟩,⟨⟨(R u84 Z998 84),Z6853,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2030,Z3574,(R Z5343 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R (R Z5515 u96 96) u114 114),(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7107,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2441,(R (R Z4201 u86 86) u96 96)⟩,⟨⟨(R Z489 u76 76),(R (R Z5641 u96 96) u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1499 u125 125),Z7525,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4830 u76 76) u96 96)⟩,⟨⟨Z758,(R (R (R Z5839 u112 112) u114 114) u117 117),Z758,Z758⟩,(R u99 (R Z1816 u67 67) 99),Z3382,(R (R Z5201 u86 86) u112 112)⟩,⟨⟨Z1032,Z6890,Z1032,Z1032⟩,(R u121 Z2121 121),Z3632,(R Z5376 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5425 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z6934,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 (R u99 Z2217 99) 108),Z3733⟩,⟨⟨(R u7 Z340 7),Z5586,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z7217,Z1372,Z1372⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4651 u112 112) u114 114)⟩,⟨⟨Z557,(R Z5703 u117 117),Z557,Z557⟩,⟨(R Z1605 u79 79),Z7754,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R u121 Z3056 121),(R Z4875 u76 76)⟩,⟨⟨(R u65 Z849 65),Z6743,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),Z3473,(R (R Z5246 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5453,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),(R Z6990 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u108 (R Z2291 u76 76) 108) u112 112),Z3789⟩,⟨⟨Z387,(R (R Z5606 u96 96) u102 102),Z387,Z387⟩,⟨Z1398,Z7284,Z1398,Z1398⟩,(R (R Z2691 u20 20) u56 56),(R (R Z4774 u76 76) u86 86)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5746 u102 102),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R u99 (R u65 Z1701 65) 99),Z3257,(R Z4946 u114 114)⟩,⟨⟨(R Z941 u20 20),Z6788,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u7 Z1993 7),Z3545,(R (R Z5296 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5493 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u121 Z1268 121),Z7054,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2345 u110 110) u125 125),Z3840⟩,⟨⟨Z453,(R (R Z5625 u96 96) u112 112),Z453,Z453⟩,⟨Z1461,Z7444,Z1461,Z1461⟩,(R u120 Z2860 120),(R (R Z4802 u76 76) u102 102)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5801 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R Z1764 u102 102) u114 114),Z3326,(R Z5010 u102 102)⟩,⟨⟨(R u84 Z1004 84),Z6858,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z2055 u56 56),Z3591,(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5525 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1322,Z7140,Z1322,Z1322⟩,(R (R Z2452 u79 79) u112 112),(R (R Z4239 u86 86) u117 117)⟩,⟨⟨Z503,(R (R Z5648 u96 96) u117 117),Z503,Z503⟩,⟨Z1560,Z7637,Z1560,Z1560⟩,(R u121 Z2962 121),(R (R (R Z4834 u76 76) u96 96) u117 117)⟩,⟨⟨Z771,(R Z5845 u112 112),Z771,Z771⟩,Z1831,Z3388,(R (R Z5215 u86 86) u112 112)⟩,⟨⟨Z1049,Z6895,Z1049,Z1049⟩,(R u121 Z2128 121),Z3674,(R Z5383 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5431 u96 96),Z35,Z35⟩,⟨(R u7 Z1143 7),Z6940,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 (R u99 Z2224 99) 108),Z3739⟩,⟨⟨(R u7 Z344 7),(R Z5590 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,Z7252,Z1376,Z1376⟩,Z2635,(R Z4691 u114 114)⟩,⟨⟨(R Z569 u44 44),(R Z5723 u102 102),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u64 Z1615 64),Z7775,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u121 Z3060 121),(R (R (R Z4883 u76 76) u112 112) u114 114)⟩,⟨⟨(R u65 Z856 65),Z6755,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1928,Z3503,(R (R Z5266 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5466 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z6998,Z1182,Z1182⟩,Z2310,Z3806⟩,⟨⟨(R u65 Z415 65),(R (R Z5610 u96 96) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1406,Z7310,Z1406,Z1406⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4783 u76 76) u86 86)⟩,⟨⟨Z653,Z5766,Z653,Z653⟩,Z1718,(R (R Z3261 u125 125) u128 128),(R Z4959 u112 112)⟩,⟨⟨(R u84 Z947 84),Z6823,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2012 71),Z3550,(R Z5314 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5502,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z7074,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2402,Z3859⟩,⟨⟨Z473,(R Z5630 u96 96),Z473,Z473⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7451 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u120 Z2914 120),(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R Z5819 u112 112) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u99 Z1797 99),Z3339,Z5027⟩,⟨⟨(R u84 Z1013 84),Z6875,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2083,Z3596,(R Z5356 u112 112)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5540 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1338 u122 122),Z7164,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2476 u44 44) u46 46),(R Z4399 u114 114)⟩,⟨⟨Z519,(R Z5661 u102 102),Z519,Z519⟩,⟨Z1574,Z7659,Z1574,Z1574⟩,(R u57 Z3020 57),(R (R Z4842 u76 76) u112 112)⟩,⟨⟨Z780,(R Z5852 u112 112),Z780,Z780⟩,(R u99 Z1845 99),Z3427,(R (R Z5228 u86 86) u112 112)⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u117 117),Z6900,(R (R (R Z1073 u69 69) u86 86) u117 117),(R (R (R Z1073 u69 69) u86 86) u117 117)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3691,Z5395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5402 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R Z6915 u116 116),Z1082,Z1082⟩,(R u108 Z2177 108),Z3712⟩,⟨⟨(R u71 Z322 71),(R (R Z5566 u112 112) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1347,Z7193,Z1347,Z1347⟩,(R u121 Z2547 121),(R Z4451 u96 96)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5685,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1592,Z7702,Z1592,Z1592⟩,(R u57 Z3033 57),(R (R Z4862 u76 76) u114 114)⟩,⟨⟨(R u1 Z814 1),Z6716,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u108 Z1855 108),Z3446,(R (R Z5237 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5436 u96 96) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),Z6965,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u99 Z2232 99),Z3763⟩,⟨⟨(R u71 Z365 71),(R Z5596 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,(R Z7263 u116 116),Z1389,Z1389⟩,Z2657,(R Z4742 u76 76)⟩,⟨⟨Z625,(R (R (R Z5732 u102 102) u112 112) u114 114),Z625,Z625⟩,⟨(R u1 Z1668 1),(R Z7794 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4892 u76 76) u114 114)⟩,⟨⟨(R u84 Z892 84),(R Z6762 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1949 u46 46) u54 54),Z3522,(R Z5284 u86 86)⟩⟩,⟨⟨⟨Z141,Z5480,Z141,Z141⟩,⟨(R u120 (R u84 Z1215 84) 120),Z7024,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,(R (R Z2320 u46 46) u61 61),Z3824⟩,⟨⟨(R u65 Z427 65),(R Z5616 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1419 u20 20),Z7372,(R Z1419 u20 20),(R Z1419 u20 20)⟩,(R Z2848 u56 56),(R (R Z4788 u76 76) u102 102)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5777 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1735,(R u64 (R u62 Z3276 62) 64),(R Z4979 u96 96)⟩,⟨⟨Z961,(R Z6846 u116 116),Z961,Z961⟩,(R u99 (R u71 Z2021 71) 99),Z3569,(R Z5340 u96 96)⟩⟩,⟨⟨⟨Z270,(R Z5511 u96 96),Z270,Z270⟩,⟨Z1302,Z7084,Z1302,Z1302⟩,Z2423,Z3875⟩,⟨⟨Z486,(R (R Z5636 u96 96) u112 112),Z486,Z486⟩,⟨(R (R Z1496 u94 94) u125 125),Z7506,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2945 57),(R (R (R Z4827 u76 76) u96 96) u102 102)⟩,⟨⟨(R u7 Z722 7),Z5830,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u99 (R Z1813 u67 67) 99),Z3359,Z5049⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6887,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u121 Z2115 121),Z3613,(R Z5372 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5421,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6926,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z2212 u44 44),Z3718⟩,⟨⟨(R u7 Z337 7),(R Z5576 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1364,Z7199,Z1364,Z1364⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4539 u102 102) u117 117)⟩,⟨⟨Z551,(R Z5691 u112 112),Z551,Z551⟩,⟨(R (R Z1602 u79 79) u96 96),Z7740,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u121 Z3047 121),(R Z4868 u76 76)⟩,⟨⟨(R u65 Z843 65),Z6731,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1879,Z3469,(R (R Z5242 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5441 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),Z6979,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 Z2276 108),Z3780⟩,⟨⟨(R u71 Z369 71),(R (R Z5600 u96 96) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1394,(R Z7270 u116 116),Z1394,Z1394⟩,Z2668,(R Z4750 u76 76)⟩,⟨⟨Z644,(R (R Z5737 u102 102) u112 112),Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z7815 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3231,(R Z4927 u86 86)⟩,⟨⟨Z935,Z6783,Z935,Z935⟩,(R u7 Z1986 7),Z3531,(R Z5290 u86 86)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5488 u112 112) u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1242 57),Z7043,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2339,Z3835⟩,⟨⟨Z436,(R (R Z5621 u96 96) u117 117),Z436,Z436⟩,⟨(R u84 Z1435 84),Z7428,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u120 Z2857 120),(R Z4797 u76 76)⟩,⟨⟨Z683,(R (R Z5796 u112 112) u114 114),Z683,Z683⟩,(R (R Z1761 u102 102) u114 114),Z3319,(R Z4989 u96 96)⟩,⟨⟨(R u84 Z999 84),(R Z6854 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2031,Z3579,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z5516 u96 96),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7112,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2444,(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R Z490 u76 76),(R (R Z5642 u96 96) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1553,Z7594,Z1553,Z1553⟩,(R u121 Z2956 121),(R (R (R Z4831 u76 76) u96 96) u112 112)⟩,⟨⟨Z759,(R (R Z5841 u112 112) u114 114),Z759,Z759⟩,(R u99 (R Z1817 u67 67) 99),Z3384,(R Z5208 u86 86)⟩,⟨⟨Z1038,Z6891,Z1038,Z1038⟩,(R u121 Z2123 121),Z3633,Z5377⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5426,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z6936,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u99 Z2220 99) 108),Z3735⟩,⟨⟨(R u7 Z341 7),(R (R Z5587 u96 96) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,Z7224,Z1373,Z1373⟩,Z2613,(R Z4655 u112 112)⟩,⟨⟨Z558,(R (R Z5710 u102 102) u112 112),Z558,Z558⟩,⟨Z1611,Z7760,Z1611,Z1611⟩,(R u121 Z3057 121),(R (R Z4876 u76 76) u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z6746 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3498,(R (R Z5251 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5456 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z6993,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u108 (R Z2293 u76 76) 108) u112 112),Z3799⟩,⟨⟨(R u1 Z389 1),(R (R Z5607 u96 96) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1400,(R Z7285 u116 116),Z1400,Z1400⟩,Z2735,(R (R Z4776 u76 76) u86 86)⟩,⟨⟨(R Z650 u69 69),(R (R Z5748 u102 102) u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1703 65),(R (R Z3258 u125 125) u128 128),Z4947⟩,⟨⟨(R Z942 u20 20),Z6790,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1997 7),Z3546,(R (R Z5297 u86 86) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z5497 u114 114),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u121 Z1270 121),Z7063,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2346 u110 110) u125 125),Z3841⟩,⟨⟨Z456,(R (R Z5626 u96 96) u114 114),Z456,Z456⟩,⟨Z1464,Z7445,Z1464,Z1464⟩,(R Z2877 u117 117),(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5805 u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u99 Z1792 99),Z3331,(R Z5014 u112 112)⟩,⟨⟨(R u84 Z1007 84),Z6860,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u120 Z2062 120),Z3593,(R (R Z5348 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5530,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1328,Z7146,Z1328,Z1328⟩,(R Z2453 u79 79),(R Z4251 u86 86)⟩,⟨⟨Z514,(R (R Z5649 u96 96) u117 117),Z514,Z514⟩,⟨Z1563,(R Z7641 u116 116),Z1563,Z1563⟩,(R u121 Z2963 121),(R (R Z4836 u76 76) u96 96)⟩,⟨⟨Z774,(R Z5846 u112 112),Z774,Z774⟩,Z1834,Z3390,(R Z5220 u86 86)⟩,⟨⟨Z1060,Z6896,Z1060,Z1060⟩,Z2131,Z3675,Z5388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5432 u96 96) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),(R Z6944 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 Z2225 108),Z3741⟩,⟨⟨(R u71 Z361 71),(R (R Z5591 u96 96) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,Z7254,Z1378,Z1378⟩,(R u99 Z2651 99),(R Z4715 u117 117)⟩,⟨⟨Z599,(R Z5724 u102 102),Z599,Z599⟩,⟨Z1623,Z7786,Z1623,Z1623⟩,Z3071,(R (R Z4884 u76 76) u112 112)⟩,⟨⟨Z859,Z6756,Z859,Z859⟩,Z1931,Z3505,(R (R Z5270 u86 86) u112 112)⟩⟩,⟨⟨⟨Z87,Z5472,Z87,Z87⟩,⟨(R Z1203 u20 20),Z7003,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2313,Z3809⟩,⟨⟨(R u65 Z418 65),(R (R Z5611 u96 96) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1407,Z7337,Z1407,Z1407⟩,Z2825,(R Z4784 u76 76)⟩,⟨⟨Z654,(R (R Z5768 u112 112) u114 114),Z654,Z654⟩,Z1723,(R Z3263 u125 125),Z4964⟩,⟨⟨(R u84 Z948 84),Z6839,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2013 71),Z3563,(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5504 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z7076,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2404,Z3861⟩,⟨⟨Z476,(R Z5631 u96 96),Z476,Z476⟩,⟨Z1484,Z7458,Z1484,Z1484⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z4819 u76 76) u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z5821 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u99 Z1799 99),Z3351,Z5034⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6881 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u57 Z2086 57),Z3606,Z5361⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5544 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7165 u116 116),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2507,(R Z4429 u96 96)⟩,⟨⟨Z535,(R Z5665 u112 112),Z535,Z535⟩,⟨Z1576,Z7661,Z1576,Z1576⟩,(R u57 Z3021 57),(R Z4847 u76 76)⟩,⟨⟨Z783,(R Z5855 u114 114),Z783,Z783⟩,(R u108 (R u99 Z1846 99) 108),Z3428,(R Z5233 u86 86)⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u117 117),Z6902,(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,(R (R Z2161 u46 46) u58 58),Z3696,(R (R Z5397 u112 112) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20998 ok20998)
