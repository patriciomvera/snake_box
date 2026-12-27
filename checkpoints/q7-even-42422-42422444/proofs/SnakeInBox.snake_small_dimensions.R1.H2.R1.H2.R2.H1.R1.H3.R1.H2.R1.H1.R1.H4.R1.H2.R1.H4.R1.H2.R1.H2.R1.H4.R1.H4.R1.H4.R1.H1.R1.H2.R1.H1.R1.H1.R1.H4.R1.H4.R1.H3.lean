import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s34698 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1117004866834595916) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 1080966172667084858) (lf 57729796874311) (lf 57729796874311)) (node (lf 1843297) (lf 7453376395475658784780) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 3391821) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 9150422813661565763608) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 8855419052257054507084) (lf 5436465227) (lf 5436465227)) (node (lf 135805189808295) (lf 7305766419586253045782) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 8633995046589074866204) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 936831193717538838) (lf 121510330785989) (lf 121510330785989)) (node (lf 13503521126143398363182) (lf 8191246172719034187814) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50031738724379) (lf 94567060275244) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432179320012783646) (lf 8634085127377715462188) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 136903762043093) (lf 7453367386077380771848) (lf 136903762043093) (lf 136903762043093)) (lf 16712130791))) (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 1117010364392734806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99135754527527676485861384) (lf 9150566947541339553850) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7181492323) (lf 7969687075554907602964) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046280383705464964) (lf 3408215) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307602444) (lf 8265105198911463276568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 9150566961834990714964) (lf 16040714443) (lf 16040714443)) (node (lf 16175145191) (lf 8560199059796312801302) (lf 16175145191) (lf 16175145191))) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 909831586588475454) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129856913489) (lf 8781559999676346351658) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8043618171440365453450) (lf 98965375221812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13356277955) (lf 9150422829054728552500) (lf 13356277955) (lf 13356277955)) (node (lf 50033349713947) (lf 6051198665889813790732) (lf 50033349713947) (lf 50033349713947)) (lf 1007675))) (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 1117019160754192486) (lf 15503515811) (lf 15503515811)) (node (lf 8634058123378647646346) (lf 1053958868151468104) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906709669) (lf 7674728321559367811092) (lf 15906709669) (lf 15906709669))) (node (node (lf 1695889) (lf 3473761) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 7895981168451274506268) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 9150639020528540401750) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407546245291) (lf 7305766421785276301338) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7822230220957683957892) (lf 963853892201398296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 974871) (lf 8855247897879028072492) (lf 974871) (lf 974871)) (node (lf 135804653068487) (lf 7674476113383164837896) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919390896) (lf 8781560010671462629438) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121506572181645) (lf 1116991672695062580) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 8043735278220454035508) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832853205) (lf 6272568601973985820684) (lf 14832853205) (lf 14832853205)) (lf 3187075))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 127554490237064) (lf 7822194189957278826520) (lf 127554490237064) (lf 127554490237064)) (node (lf 121509793849485) (lf 1117015860944044104) (lf 121509793849485) (lf 121509793849485)) (node (lf 108203214782563847118798918) (lf 6493992586751244533782) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957257) (lf 3162479) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 837755297430192156) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 675614719150833672) (lf 14698586323) (lf 14698586323)) (node (lf 16175177963) (lf 7674755351953225105444) (lf 16175177963) (lf 16175177963))) (node (node (lf 5972893719) (lf 954848891969896476) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276715) (lf 7896125292435443646508) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348761) (lf 8191029983444245594120) (lf 53332287348761) (lf 53332287348761)) (lf 2023603)) (node (node (lf 12819095703) (lf 1116994971498381370) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 8486511179185817124916) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12913153249393488019486) (lf 7453223273088327909388) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3293453)))) (node (node (node (node (lf 548875) (lf 3490077) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 981901276328181844) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 8265060181606887161914) (lf 57729259986953) (lf 57729259986953)) (node (lf 193520556818520) (lf 8560226075896518934540) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1008889885857742872) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 9076843046387410583718) (lf 8560145016600784257046) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 8043735265026314502172) (lf 16174686353) (lf 16174686353)) (node (lf 119311307415701) (lf 909818392046288934) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194343) (lf 8560199068592405823526) (lf 16175194343) (lf 16175194343))) (node (node (lf 85232590831888008332066826) (lf 954857688331354156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564847) (lf 8855473077860397006892) (lf 1564847) (lf 1564847)) (node (lf 136904298930389) (lf 7453376393276635529224) (lf 136904298930389) (lf 136904298930389)) (lf 16577781975))) (node (node (node (lf 1597587) (lf 3375405) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 1053962168901124186) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385855918090) (lf 8855491099955487916090) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859779) (lf 7453232284685629177876) (lf 1859779) (lf 1859779))) (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 8634085116382599184408) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 8855473099850629562452) (lf 1712209) (lf 1712209)) (node (lf 16175145191) (lf 7453223280784909303834) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516339658901) (lf 702645113813434392) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025196665124454420) (lf 9150620974244193681436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 936857581996605510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 7674728336952530599984) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537051025429) (lf 954862086377865268) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624729795) (lf 981883680853655604) (lf 13624729795) (lf 13624729795)) (node (lf 122610379350219) (lf 7010429357724455305228) (lf 122610379350219) (lf 122610379350219)) (lf 1941725))) (node (node (node (lf 13221568645) (lf 3277113) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 1117024658043895920) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 1008923970718318664) (lf 44535388921869) (lf 44535388921869)) (node (lf 129757943185572) (lf 8560181044298291658772) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1302663) (lf 3408231) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 8633850931400998748188) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 8634112174264247173210) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1071986469458690250) (lf 7674755346455666966554) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5838675991) (lf 1008889888743620632) (lf 5838675991) (lf 5838675991)) (node (lf 434201) (lf 8264979109117012951084) (lf 434201) (lf 434201)) (node (lf 8191327264458147414166) (lf 7305577260705321746440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958563) (lf 8560226106682844512324) (lf 958563) (lf 958563))) (node (node (lf 4228112411) (lf 918836587893719098) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8855392017465150701620) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305037) (lf 7305586270103599759372) (lf 15101305037) (lf 15101305037)) (lf 3293443))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 810731500642664472) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1080992560946430024) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608643271) (lf 7453232285785140805654) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456909) (lf 3309935) (lf 11879456909) (lf 11879456909)) (node (lf 1369155862660497452) (lf 8855274910680699322396) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14430134467) (lf 666609718919331852) (lf 14430134467) (lf 14430134467)) (node (lf 1974509) (lf 7453277330577507614758) (lf 1974509) (lf 1974509))) (node (node (lf 5972893705) (lf 981870490002604060) (lf 5972893705) (lf 5972893705)) (node (lf 104466155454618) (lf 8855355984270085161004) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332425) (lf 7453178234893030866952) (lf 53332287332425) (lf 53332287332425)) (lf 135255098540210)) (node (node (lf 1302681) (lf 119856096297032) (lf 1302681) (lf 1302681)) (node (lf 127008023044291) (lf 8634112153373526245428) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321435) (lf 7453232280287582666764) (lf 15101321435) (lf 15101321435)) (lf 3260687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1080980467862077524) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 8265096210403906191418) (lf 57730333745221) (lf 57730333745221)) (node (lf 123710025179345) (lf 6493929535256949604372) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 80999653353768227677749252) (lf 3342673) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1116976278525247512) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 9150639015030982262860) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642343) (lf 7969876227838769135638) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8855392004271011168284) (lf 3959857203) (lf 3959857203)) (node (lf 972894631594852500) (lf 972868787232243750) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 131407411994831) (lf 7453340383171314171946) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 102814874558611) (lf 1008900883591462956) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564849) (lf 9150666019036560490540) (lf 1564849) (lf 1564849)) (node (lf 1117015867454570708) (lf 7674755336560062316552) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 13872496543863466164312))) (node (node (node (lf 872488965) (lf 3506477) (lf 872488965) (lf 872488965)) (node (lf 1417381) (lf 1035951068658057312) (lf 1417381) (lf 1417381)) (node (lf 120410282221763) (lf 981896874993221704) (lf 120410282221763) (lf 120410282221763)) (node (lf 15772442819) (lf 7674611227969055965204) (lf 15772442819) (lf 15772442819))) (node (node (lf 385055) (lf 3490139) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 8855491081263790243864) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 9150666041026793046100) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040041) (lf 7969741122048971030554) (lf 2040041) (lf 2040041))) (node (node (lf 99516339626117) (lf 810731504870522904) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517749035156) (lf 810742495758942252) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110881991) (lf 972891876573773904) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312604388730732592) (lf 8191264192615101841456) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10478020865789331144716) (lf 981883684142137396) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15235375299) (lf 1080962874132201524) (lf 15235375299) (lf 15235375299)) (node (lf 122610245066907) (lf 7674512144379207122956) (lf 122610245066907) (lf 122610245066907)) (lf 16577716415))) (node (node (node (lf 11074183301) (lf 3440955) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 6862891440528599253016) (lf 15637733513) (lf 15637733513)) (node (lf 12249124497688531386436) (lf 1008926169741606984) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1892455) (lf 6051225692985136201750) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 3309929) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 810733699665920028) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898653840) (lf 9150666044325327929434) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1071985919098699946) (lf 7674593222366639472676) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7895918115861830975622) (lf 1116976279800709144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 954857684640268332) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 6124994647185017716744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007699) (lf 8560226107782356140102) (lf 1007699) (lf 1007699))) (node (node (lf 6375858207) (lf 981886982677020730) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 8634040095779488186420) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 8191029985643268849676) (lf 14832738461) (lf 14832738461)) (lf 3178761))) (node (node (node (lf 9740205143287027277830) (lf 3408201) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 8043591147639215128600) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805324288199) (lf 8781397859094644441110) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940553) (lf 3441009) (lf 14026940553) (lf 14026940553)) (node (lf 1369155862660481040) (lf 981870486714122268) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1744981) (lf 909804098395127820) (lf 1744981) (lf 1744981)) (node (lf 1941677) (lf 7453340380972290916390) (lf 1941677) (lf 1941677))) (node (node (lf 119307280507017) (lf 1053928084040663068) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124077) (lf 8634031084182186917932) (lf 4094124077) (lf 4094124077)) (node (lf 48933972287513) (lf 7453223270889304653832) (lf 48933972287513) (lf 48933972287513)) (lf 2023543)) (node (node (lf 15100780697) (lf 131950455947336) (lf 15100780697) (lf 15100780697)) (node (lf 1035945575395639430) (lf 9150639001836842729524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101321375) (lf 7231889365801174908940) (lf 15101321375) (lf 15101321375)) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1008923973335646294) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 9150548933142830039098) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101305041) (lf 7674521155976508391444) (lf 15101305041) (lf 15101305041))) (node (node (lf 95118293082253) (lf 3473749) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403915789) (lf 8265096191712208519192) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966989007) (lf 8634040113371674230868) (lf 14966989007) (lf 14966989007)) (node (lf 1621357445551800392) (lf 8191246163922941165590) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 9150548916650155622428) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 1044928579890905130) (lf 48934106587159) (lf 48934106587159)) (node (lf 16040911055) (lf 7453376411968333201450) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 1116987274648551468) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 8264979113515059462196) (lf 5033730115) (lf 5033730115)) (node (lf 1117015867454570648) (lf 8560226073697495678984) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136905708339416))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 1117015861950873696) (lf 11611185285) (lf 11611185285)) (node (lf 129207314768067) (lf 963886874261880904) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638225061) (lf 7674638249566820237332) (lf 15638225061) (lf 15638225061))) (node (node (lf 1187979) (lf 3342687) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 6862963500321660567580) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 8855446079352376918102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 109412288176133265261609034) (lf 7305676349792728727578) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 6641530511650192507012) (lf 83571943997464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516135) (lf 8043591158634331406380) (lf 516135) (lf 516135)) (node (lf 135804250415255) (lf 1044953869060997208) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 7674755366246876266558) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86322065875085) (lf 1053941277911760948) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128323) (lf 8633995059783214399540) (lf 46734412128323) (lf 46734412128323)) (node (lf 999920078253801626) (lf 8781316788803793485836) (lf 999920078253801626) (lf 999920078253801626)) (lf 16510599358))) (node (node (node (lf 188423) (lf 3277119) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 8633778871607937433624) (lf 15637815433) (lf 15637815433)) (node (lf 114912724082885) (lf 1117012562409111624) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273252903) (lf 7674539171474529533974) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 3441003) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8486313007608072929308) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 8855491124144743727206) (lf 5704933443) (lf 5704933443)) (node (lf 7315742765) (lf 7453340379872779288612) (lf 7315742765) (lf 7315742765))) (node (node (lf 1253401) (lf 837755301926486044) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 1053936877918814252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 7305586267904576503816) (lf 66526426882133) (lf 66526426882133)) (node (lf 679987) (lf 8560226109981379395658) (lf 679987) (lf 679987))) (node (node (lf 1826975) (lf 1053944576715079738) (lf 1826975) (lf 1826975)) (node (lf 56630687948871) (lf 8486484157588052852788) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690034767) (lf 7453178237092054122508) (lf 53332690034767) (lf 53332690034767)) (lf 3293449))) (node (node (node (lf 106507) (lf 3195211) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 8855247886883911794712) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132620) (lf 8265105227498765598796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407143526567) (lf 7969759134248457289750) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 1116978477548503068) (lf 16174686383) (lf 16174686383)) (node (lf 12544308434414017740820) (lf 972854493581082636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856929871) (lf 7674728331454972461094) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 972861642219094152) (lf 1116978478823964700) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 9150548925446248644652) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769369) (lf 7453250292487068925960) (lf 66526963769369) (lf 66526963769369)) (lf 7986798679)) (node (node (lf 1843353) (lf 963882479772155980) (lf 1843353) (lf 1843353)) (node (lf 48933166964805) (lf 963872580610621498) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070879) (lf 8560054939110678544396) (lf 14967070879) (lf 14967070879)) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1117004867103031372) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 1116994970222919738) (lf 44535120453641) (lf 44535120453641)) (node (lf 53332690018385) (lf 7674737324360576057356) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1269899) (lf 3440973) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 954846689523990552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 9150566957436944203852) (lf 5436465223) (lf 5436465223)) (node (lf 9076870068535266394310) (lf 7453340372176197894166) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 8855355975473992138780) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 972859991139221526) (lf 117112149942421) (lf 117112149942421)) (node (lf 13503516619794991923246) (lf 7674755353052736733222) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673615379) (lf 94567328710700) (lf 32437673615379) (lf 32437673615379)) (node (lf 12819325103) (lf 8855446056262632734764) (lf 12819325103) (lf 12819325103)) (node (lf 119311441764505) (lf 7674728314962298044424) (lf 119311441764505) (lf 119311441764505)) (lf 16712130775))) (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 1315075282931302404) (lf 1117010364661170262) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1663051) (lf 9150593969139103825978) (lf 1663051) (lf 1663051)) (node (lf 6913024067) (lf 7231862348601457147924) (lf 6913024067) (lf 6913024067))) (node (node (lf 7527046286980976582794) (lf 3424599) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 9150548914451132366872) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 8634085149367948017748) (lf 14966972615) (lf 14966972615)) (node (lf 16712016103) (lf 8781559988681230073878) (lf 16712016103) (lf 16712016103))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187605) (lf 8855446047466539712540) (lf 3557187605) (lf 3557187605)) (node (lf 52232641470487) (lf 972881981371777086) (lf 52232641470487) (lf 52232641470487)) (node (lf 62129856913457) (lf 8560262121186212380714) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8043618172539877081226) (lf 918833289090400308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 918833285130944564) (lf 13624713411) (lf 13624713411)) (node (lf 12765696389844703002698) (lf 6124985642184786214924) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1007725))) (node (node (node (lf 9463472261) (lf 3522869) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1080992562758418538) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478159274122) (lf 1080980466318344264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15637979301) (lf 7453376399873705295892) (lf 15637979301) (lf 15637979301))) (node (node (lf 1302667) (lf 3490145) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 8043555121041219354652) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 9150666042126304673878) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407411962059) (lf 7453340374375221149722) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7822230220957885309060) (lf 963853892469833752) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3422871575) (lf 9150395803058917769260) (lf 3422871575) (lf 3422871575)) (node (lf 122609976533143) (lf 7969624018563054534664) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367650955440) (lf 7674737355146901635140) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 990878240020267148) (lf 1116991672963498036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931139) (lf 8265096207105371308084) (lf 13758931139) (lf 13758931139)) (node (lf 14832853197) (lf 6493929530858903093260) (lf 14832853197) (lf 14832853197)) (lf 3195139))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 127555161342088) (lf 7895981166252251250712) (lf 127555161342088) (lf 127555161342088)) (node (lf 130305886871693) (lf 1053968763756265544) (lf 130305886871693) (lf 130305886871693)) (node (lf 108203214782563847118798886) (lf 7453223278585886048278) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 3244399) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688749) (lf 7822257242551085383708) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 936823497538797576) (lf 14295916739) (lf 14295916739)) (node (lf 1941739) (lf 7453250308979743342630) (lf 1941739) (lf 1941739))) (node (node (lf 1677893641) (lf 954848892238331932) (lf 1677893641) (lf 1677893641)) (node (lf 105015911276699) (lf 8043699245025388494892) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 6272586614173472079880) (lf 66526426882121) (lf 66526426882121)) (lf 1859795)) (node (node (lf 14966579351) (lf 116557561364552) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 8634085131775761973300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12913148743045081579550) (lf 7674584201973245181964) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3522845) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1008922873824018516) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 8633995063081749282874) (lf 48933703852101) (lf 48933703852101)) (node (lf 193520556818512) (lf 5682272796012252938260) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 24740957921293) (lf 3211601) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350187) (lf 1035911484024619032) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 8855473095452583051340) (lf 6375989323) (lf 6375989323)) (node (lf 9076870068535266164902) (lf 8781505945485701529622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 8265096193911231774748) (lf 16174686353) (lf 16174686353)) (node (lf 121510330671253) (lf 909818392448942118) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194319) (lf 8781559997477323096102) (lf 16175194319) (lf 16175194319))) (node (node (lf 85232590957989897410068490) (lf 963864887317676076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564831) (lf 9150620983040286703660) (lf 1564831) (lf 1564831)) (node (lf 123709622493337) (lf 7674737322161552801800) (lf 123709622493337) (lf 123709622493337)) (lf 2039929))) (node (node (node (lf 1597603) (lf 3391789) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 1080983766665396314) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 9150639005135377612858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859747) (lf 7674593213570546450452) (lf 1859747) (lf 1859747))) (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 9150593950447406153752) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 9150621005030519259220) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712016103) (lf 6272640667264605274138) (lf 16712016103) (lf 16712016103))) (node (node (lf 117108525703317) (lf 702645114081869848) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 9150638988642703196188) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 936857582399258694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992464) (lf 7453376415266868084784) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 33537050976269) (lf 963869285364187188) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161600707) (lf 1008905279020531764) (lf 14161600707) (lf 14161600707)) (node (lf 122610379350171) (lf 7231790286609372577804) (lf 122610379350171) (lf 122610379350171)) (lf 1933532))) (node (node (node (lf 10000375941) (lf 3309881) (lf 10000375941) (lf 10000375941)) (node (lf 15637733541) (lf 1117024658312331376) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 1053959967663112264) (lf 42336231399437) (lf 42336231399437)) (node (lf 127558517031076) (lf 7674755343157132083220) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1433735) (lf 3424615) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 8855211860285916020764) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360118928) (lf 9150621008329054142554) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1071986469458690218) (lf 7969903251635556663322) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 84023517438318590189256710) (lf 1053925885017407512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991285) (lf 8486340038001930223660) (lf 991285) (lf 991285)) (node (lf 9076798002144061571222) (lf 7453151213295266594824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 8560262135479863541828) (lf 958547) (lf 958547))) (node (node (lf 6375596059) (lf 954865384644313146) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 9150539922645040398388) (lf 13758931077) (lf 13758931077)) (node (lf 15101304989) (lf 7453160222693544607756) (lf 15101304989) (lf 15101304989)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 7527082313574408159256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 1117021358502264904) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608643239) (lf 7674593214670058078230) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940557) (lf 3342703) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 9150422815860589019164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 675616917771436044) (lf 14430134419) (lf 14430134419)) (node (lf 16175177933) (lf 7674638259462424887334) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893333) (lf 1008892087498440732) (lf 10268893333) (lf 10268893333)) (node (lf 104466155389082) (lf 9150503889449974857772) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769429) (lf 7969687068957837836296) (lf 66526963769429) (lf 66526963769429)) (lf 991349)) (node (node (lf 15100797081) (lf 123154362794056) (lf 15100797081) (lf 15100797081)) (node (lf 127008023109831) (lf 8855473082258443518004) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101321431) (lf 7674593209172499939340) (lf 15101321431) (lf 15101321431)) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1117009264881107028) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 8634031091878768312378) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101321433) (lf 7010438369321756573716) (lf 15101321433) (lf 15101321433))) (node (node (lf 81000833945388945089052676) (lf 3375445) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124898317) (lf 9150503878454858579992) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 9150666036628746534988) (lf 7449862223) (lf 7449862223)) (node (lf 62129454243913) (lf 8191237156723686408214) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 9150539909450900865052) (lf 483379) (lf 483379)) (node (lf 990909030104334484) (lf 792727000757698602) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 131407411994799) (lf 7453367404769078444074) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407060603027) (lf 1008900883859898412) (lf 120407060603027) (lf 120407060603027)) (node (lf 1556656) (lf 837768491569725492) (lf 1556656) (lf 1556656)) (node (lf 1008925627905638552) (lf 7969903241739952013320) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 136905708339416))) (node (node (node (lf 1409359877) (lf 3522861) (lf 1409359877) (lf 1409359877)) (node (lf 1482917) (lf 1035951068926492768) (lf 1482917) (lf 1482917)) (node (lf 129206375243971) (lf 1035940071326974024) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772442787) (lf 7969759133148945661972) (lf 15772442787) (lf 15772442787))) (node (node (lf 647199) (lf 3539291) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 9150638986443679940632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 8634058128869695373398) (lf 62127843418185) (lf 62127843418185)) (node (lf 1925227) (lf 8191102050933888303130) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670533) (lf 810731505138958360) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148048020) (lf 7527082324569524437036) (lf 12148048020) (lf 12148048020)) (node (lf 122610110881943) (lf 972891876976427088) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 8781560002974881234992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1279055281468375052) (lf 1008905281637974068) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8338874188302428700867) (lf 1116991671688036404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245001371) (lf 7969660049559096819724) (lf 122610245001371) (lf 122610245001371)) (lf 16040845503))) (node (node (node (lf 13221666949) (lf 3473723) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 702645109585575960) (lf 11879620745) (lf 11879620745)) (node (lf 12249124497688531386380) (lf 1035947767908483144) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 57731273482279) (lf 6125012669280108625942) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1695919) (lf 3342697) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 7527082315773431414812) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 9150621011627589025888) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 8191102056431446442020) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 774704907143184412) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064422427) (lf 963864884029227052) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 6272568599774962565128) (lf 1777753) (lf 1777753)) (node (lf 1007667) (lf 8191327255104513048646) (lf 1007667) (lf 1007667))) (node (node (lf 1302683) (lf 1008908580172857402) (lf 1302683) (lf 1302683)) (node (lf 56629748359235) (lf 8855401024664405458996) (lf 56629748359235) (lf 56629748359235)) (node (lf 8265136760400524181660) (lf 6125012663782550487052) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211529))) (node (node (node (lf 10268844169) (lf 3424585) (lf 10268844169) (lf 10268844169)) (node (lf 102816082665643) (lf 8264952076524132401176) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132676) (lf 8634031101774372962380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805324288167) (lf 6494019608349008805910) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1450129) (lf 3457393) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 1008892084880998428) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 909804098797781004) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906480301) (lf 7969849215037097885734) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268876937) (lf 1080949681536499740) (lf 10268876937) (lf 10268876937)) (node (lf 4094124061) (lf 8855392013067104190508) (lf 4094124061) (lf 4094124061)) (node (lf 66526426865689) (lf 7674584199774221926408) (lf 66526426865689) (lf 66526426865689)) (lf 8121147495)) (node (node (lf 1286289) (lf 136348502523976) (lf 1286289) (lf 1286289)) (node (lf 1035945575865442438) (lf 9150666023434607001652) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 14967070935) (lf 7453250294686092181516) (lf 14967070935) (lf 14967070935)) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1008923973604081750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 8265123232001670463546) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101272273) (lf 7969669061156398088212) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552966797) (lf 3490133) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 8634031073187070640152) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730831) (lf 8855401042256591503444) (lf 16040730831) (lf 16040730831)) (node (lf 1621361843598311496) (lf 8560181045397803286550) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 8265123215508996046876) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 936845487368699952) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040911023) (lf 7674755355251759988778) (lf 16040911023) (lf 16040911023))) (node (node (lf 6862900449933387776138) (lf 1116987274916986924) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 8486340042399976734772) (lf 5033746499) (lf 5033746499)) (node (lf 1117015867454554264) (lf 8560262102494514708488) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 16712007896))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1117015862219309152) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 981901273039798344) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906660549) (lf 7453340371076686266388) (lf 15906660549) (lf 15906660549))) (node (node (lf 1187975) (lf 3375457) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 774704902646890524) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 9150593984532266614870) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 109412288176133265261609002) (lf 7453250302382673575962) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7822122132367603810436) (lf 918817896196046872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516119) (lf 8264952087519248678956) (lf 516119) (lf 516119)) (node (lf 122609976631495) (lf 5460866824533992112136) (lf 122609976631495) (lf 122609976631495)) (node (lf 132506789224625) (lf 7969903271426765963326) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10537312397) (lf 1053941278180196404) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 8855355988668131672116) (lf 46734412161093) (lf 46734412161093)) (node (lf 990912328639266970) (lf 5682272791614206427148) (lf 990912328639266970) (lf 990912328639266970)) (lf 15973728446))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 9150287705672744402968) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793849541) (lf 1035951066443415624) (lf 121509793849541) (lf 121509793849541)) (node (lf 56631493189671) (lf 7969687076654419230742) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473613) (lf 3457387) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 8633886960198017777692) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 9150639029324633423974) (lf 6107619411) (lf 6107619411)) (node (lf 7584194637) (lf 7305793448880598712356) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 85770967253020) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 1080958476085690412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603545) (lf 7453160220494521352200) (lf 48934106603545) (lf 48934106603545)) (node (lf 111830139851395718072385586) (lf 8560262142076933308496) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671579287) (lf 1080966174210916410) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 8634058110177997701172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690034719) (lf 7674539165976971395084) (lf 53332690034719) (lf 53332690034719)) (lf 3326217))) (node (node (node (lf 221195) (lf 3244363) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 9150395792063801491480) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 127008828350631) (lf 8191120063133374562326) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 7896125283639350624284) (lf 1450157) (lf 1450157)) (node (lf 12544308436063486509076) (lf 972858891627593748) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13503521126143666995246) (lf 7453376409769309945894) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269787) (lf 810742499986800684) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8486484153190006341676) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 7453277314084833198088) (lf 66526426767385) (lf 66526426767385)) (lf 974951)) (node (node (lf 1843345) (lf 981896878281670732) (lf 1843345) (lf 1843345)) (node (lf 57729259987013) (lf 981886979388538938) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038159) (lf 7453277316283856453644) (lf 14967038159) (lf 14967038159)) (lf 3277079))))) (node (node (node (node (node (lf 548869) (lf 3293467) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 963886877550231636) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 7896125300132025040954) (lf 57730333745223) (lf 57730333745223)) (node (lf 1585320401457315920) (lf 8560181039900245147660) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1400971) (lf 3457357) (lf 1400971) (lf 1400971)) (node (lf 8633913991695749628042) (lf 963853888912949272) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 8634085144969901506636) (lf 6376005711) (lf 6376005711)) (node (lf 9076870068535266394278) (lf 7969849206241004863510) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 1450129) (lf 9150503880653881835548) (lf 1450129) (lf 1450129)) (node (lf 121510599237829) (lf 765696606900404250) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192090855) (lf 7969903258232626429990) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50031738740763) (lf 918828891312324652) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 9150593961442522431532) (lf 12819325087) (lf 12819325087)) (node (lf 136904298930391) (lf 7969876220142187741192) (lf 136904298930391) (lf 136904298930391)) (lf 2023655))) (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 1315079680977813508) (lf 1008926172358901850) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 58829979623499) (lf 8634112156672061128762) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892579) (lf 7453223277486374420500) (lf 1892579) (lf 1892579))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 8634058094784834912280) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 8855446078252865290324) (lf 16040714439) (lf 16040714439)) (node (lf 1908967) (lf 7969930271034297679894) (lf 1908967) (lf 1908967))) (node (node (lf 117108257235091) (lf 102263909990407) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074901) (lf 9150593952646429409308) (lf 4094074901) (lf 4094074901)) (node (lf 47834326425623) (lf 1071961173174108222) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856716849) (lf 7453340386469849055280) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1286173) (lf 918833289358835764) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 954862082686779444) (lf 14161584323) (lf 14161584323)) (node (lf 12765696389844703002650) (lf 6272559594774731063308) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 892989))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1117021359509012586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1117009263874179144) (lf 1679437) (lf 1679437)) (node (lf 15906414757) (lf 7674737328758622568468) (lf 15906414757) (lf 15906414757))) (node (node (lf 1433739) (lf 3514795) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8264916049926136627228) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 8634085152666482901082) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411962027) (lf 7969849208440028119066) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 981868290979348504) (lf 1237015) (lf 1237015)) (node (lf 4228177943) (lf 837764093523214380) (lf 4228177943) (lf 4228177943)) (node (lf 135804653068439) (lf 5534689829625983565832) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085497268139327664) (lf 7969885260326791331908) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302559) (lf 102263641669690) (lf 1302559) (lf 1302559)) (node (lf 14295802051) (lf 8486457135990288580660) (lf 14295802051) (lf 14295802051)) (node (lf 14832853149) (lf 7010438364923710062604) (lf 14832853149) (lf 14832853149)) (lf 3227907))) (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (node (lf 127555161325704) (lf 9150359763266782461976) (lf 127555161325704) (lf 127555161325704)) (node (lf 121510062301381) (lf 1080990361923141704) (lf 121510062301381) (lf 121510062301381)) (node (lf 108203214755541699262988326) (lf 8191093041535610290198) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9731940489) (lf 3260783) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 7896044218846057807900) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 972852294557827080) (lf 14295916691) (lf 14295916691)) (node (lf 15906726093) (lf 7674611237864660615206) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945329673) (lf 963856091224653852) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911211163) (lf 8265060173910305767468) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106505241) (lf 6493947543058389352456) (lf 48934106505241) (lf 48934106505241)) (lf 1859763)) (node (node (lf 14966841503) (lf 117656804573256) (lf 14966841503) (lf 14966841503)) (node (lf 118211393151171) (lf 8855446060660679245876) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025195735) (lf 6272640659568023879692) (lf 123710025195735) (lf 123710025195735)) (lf 3211535)))) (node (node (node (node (lf 548883) (lf 3195173) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1008922874092453972) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 8855355991966666555450) (lf 57729796874309) (lf 57729796874309)) (node (lf 193520556769360) (lf 6124994653782087483412) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 24740957888517) (lf 3244369) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055131661) (lf 1053925882802536472) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9150621000632472748108) (lf 7449731147) (lf 7449731147)) (node (lf 9076870067985174806694) (lf 7305793441184017317910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8486457122796149047324) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 936839989810561062) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16175194287) (lf 7969930279830390702118) (lf 16175194287) (lf 16175194287))) (node (node (lf 102815008792731) (lf 963864887586111532) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 8855491092258906521644) (lf 12819325103) (lf 12819325103)) (node (lf 136903762026649) (lf 7969885227341442498568) (lf 136903762026649) (lf 136903762026649)) (lf 8121147497))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1117012563415990362) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 9150666026733141884986) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772475619) (lf 7231889370199221420052) (lf 15772475619) (lf 15772475619))) (node (node (lf 385035) (lf 3440987) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 8855473066865280729112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434573) (lf 8855491114249139077204) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712081641) (lf 7453232287984164061210) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108257235077) (lf 774702707851493400) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148162724) (lf 9150666010240467468316) (lf 12148162724) (lf 12148162724)) (node (lf 103367511405016791359471638) (lf 972886379418288198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510992432) (lf 7674755358550294872112) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1279055281468424212) (lf 963869285632622644) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15235342531) (lf 1035926877187407924) (lf 15235342531) (lf 15235342531)) (node (lf 121510733373595) (lf 7305577262904345001996) (lf 121510733373595) (lf 121510733373595)) (lf 16577847519))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 6346382606463792283672) (lf 11879637129) (lf 11879637129)) (node (lf 59928551710733) (lf 1080981565829988424) (lf 59928551710733) (lf 59928551710733)) (node (lf 129757540286628) (lf 7969903248337021779988) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1695879) (lf 3457383) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 9150359765465805717532) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 8855491117547673960538) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1071986469458493610) (lf 8781623041275036631066) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118207768879251) (lf 1080947482513244184) (lf 118207768879251) (lf 118207768879251)) (node (lf 991257) (lf 8855274919476792344620) (lf 991257) (lf 991257)) (node (lf 9076770979996205891734) (lf 7674512142180183867400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007735) (lf 7674755370644922777670) (lf 1007735) (lf 1007735))) (node (node (lf 4228112407) (lf 954865384912748602) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 8265105214304626065460) (lf 14295801989) (lf 14295801989)) (node (lf 14832804045) (lf 7674521151578461880332) (lf 14832804045) (lf 14832804045)) (lf 3482023))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 7822230218754297856024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 1117024657037197384) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407277777095) (lf 7969741119849947774998) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187977) (lf 3375473) (lf 1187977) (lf 1187977)) (node (lf 11216124826914795126800) (lf 918820090991411228) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 675616918174089228) (lf 14698569923) (lf 14698569923)) (node (lf 16175177901) (lf 8191147093527231856678) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268893321) (lf 1008892087766876188) (lf 10268893321) (lf 10268893321)) (node (lf 102816283967642) (lf 8265096202707324796972) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332377) (lf 7231862342004387381256) (lf 53332287332377) (lf 53332287332377)) (lf 958549)) (node (node (lf 1843359) (lf 123154631229512) (lf 1843359) (lf 1843359)) (node (lf 963883583311200390) (lf 9150620987438333214772) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123710025162911) (lf 8191102043237306908684) (lf 123710025162911) (lf 123710025162911)) (lf 3326223)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1117009265149542484) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 9150539925943575281722) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101321425) (lf 7305586274501646270484) (lf 15101321425) (lf 15101321425))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 7896161310237346398232) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8043744303011894837332) (lf 14027448523) (lf 14027448523)) (node (lf 66527500755017) (lf 7674737329858134196246) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190509587) (lf 3375485) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550840499) (lf 8265105201110486532124) (lf 12550840499) (lf 12550840499)) (node (lf 990910679573102740) (lf 909820591069544490) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16040943823) (lf 7674728333653995716650) (lf 16040943823) (lf 16040943823))) (node (node (lf 120409073885339) (lf 1053936880133685292) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 7527109350565335220276) (lf 1597507) (lf 1597507)) (node (lf 9150593986187843240088) (lf 8191264170624869285896) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 16712122600))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 1351813) (lf 1053965467436007520) (lf 1351813) (lf 1351813)) (node (lf 129207314784459) (lf 1080976068271767624) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906709731) (lf 7231916391796985692180) (lf 15906709731) (lf 15906709731))) (node (node (lf 647215) (lf 3277151) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 9150666008041444212760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 9150566962934502342742) (lf 62128917192781) (lf 62128917192781)) (node (lf 59930564976683) (lf 8560036932408750424090) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 117110136348821) (lf 837753102634795032) (lf 117110136348821) (lf 117110136348821)) (node (lf 417831) (lf 7822230229749414133804) (lf 417831) (lf 417831)) (node (lf 135804250415303) (lf 1044949471014486096) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074449) (lf 7453367415764194721854) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537361557) (lf 1008905281906409524) (lf 10537361557) (lf 10537361557)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 999920078253867210) (lf 8191020978444014092300) (lf 999920078253867210) (lf 999920078253867210)) (lf 16510730462))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 7895909108658213191704) (lf 15637815461) (lf 15637815461)) (node (lf 12249124496039062568972) (lf 1053962166686400584) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61029942616135) (lf 6272586621870053474326) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7600842271574581133446) (lf 3359083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 8043591149838238384156) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 9150639026026098540640) (lf 5839167571) (lf 5839167571)) (node (lf 7584194667) (lf 7453250307880231714852) (lf 7584194667) (lf 7584194667))) (node (node (lf 963857191877664902) (lf 810733703893778460) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638576050203) (lf 1008900880974020652) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 7010438362724686807048) (lf 53332287348821) (lf 53332287348821)) (node (lf 811091) (lf 8560262136579375169606) (lf 811091) (lf 811091))) (node (node (lf 1302679) (lf 1008908580441292858) (lf 1302679) (lf 1302679)) (node (lf 56630687899719) (lf 9150548929844295155764) (lf 56630687899719) (lf 56630687899719)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (lf 3227913))) (node (node (node (lf 684626317392527492) (lf 3457353) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204227498147) (lf 8486313005409049673752) (lf 129204227498147) (lf 129204227498147)) (node (lf 8117504253868195217548) (lf 8855392030659290234956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108608413863) (lf 7453250300183650320406) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 1450159) (lf 1035913683047874588) (lf 1450159) (lf 1450159)) (node (lf 12544308436063486623812) (lf 936825696159399948) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1957999) (lf 8560145025396877279270) (lf 1957999) (lf 1957999))) (node (node (lf 14563877013) (lf 1080949681804935196) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 9150539918246993887276) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769417) (lf 7010510420318724866056) (lf 66526963769417) (lf 66526963769417)) (lf 8121147479)) (node (node (lf 1843357) (lf 136348770959432) (lf 1843357) (lf 1843357)) (node (lf 8486466157489704943750) (lf 918836583665827898) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 122610245099679) (lf 7674611223571009454092) (lf 122610245099679) (lf 122610245099679)) (lf 3293461)))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1053959969877868630) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 8634058113476532584506) (lf 57730333745161) (lf 57730333745161)) (node (lf 1013431976714764496) (lf 7010456383720266088468) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6346382602072256233604) (lf 3539285) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307651596) (lf 8855392002071987912728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 9150548947436481200212) (lf 13893198023) (lf 13893198023)) (node (lf 13282196226605860044872) (lf 7674755344256643710998) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46731190509573) (lf 3473789) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824083) (lf 8486484144393913319452) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 936845487771353136) (lf 52232775720983) (lf 52232775720983)) (node (lf 8855513644349823500462) (lf 7969903260431649685546) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043492070650799079562) (lf 837768496066019380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644359235) (lf 8633913994989921583156) (lf 6644359235) (lf 6644359235)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (lf 1007723))) (node (node (node (lf 4630618117) (lf 3375413) (lf 4630618117) (lf 4630618117)) (node (lf 6912532515) (lf 1117019159478976519) (lf 6912532515) (lf 6912532515)) (node (lf 8634004080183119200394) (lf 1008922871206674504) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15235326117) (lf 7305793440084505690132) (lf 15235326117) (lf 15235326117))) (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 7527046286976412385308) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 9150621006130030886998) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 109412288176133265261412394) (lf 7969759136447480545306) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7822230220957885309074) (lf 954846692946640920) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 319511) (lf 8486313016404165951532) (lf 319511) (lf 319511)) (node (lf 122609976631447) (lf 5534653800828964536328) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 8191264200311683235902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832345237) (lf 1080962875676033076) (lf 14832345237) (lf 14832345237)) (node (lf 42336097181701) (lf 9150503893848021368884) (lf 42336097181701) (lf 42336097181701)) (node (lf 999919527894007962) (lf 6051207673089068548108) (lf 999919527894007962) (lf 999919527894007962)) (lf 135255903944894))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 127555161342116) (lf 6641602569237720039448) (lf 127555161342116) (lf 127555161342116)) (node (lf 130305886871749) (lf 1053965465221333064) (lf 130305886871749) (lf 130305886871749)) (node (lf 61029808136231) (lf 8191048005539336503318) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3506539) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8855247889082935050268) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 9150666050922397696102) (lf 6107586627) (lf 6107586627)) (node (lf 7584194605) (lf 7674728330355460833316) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910025) (lf 85771235688476) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550600218) (lf 1116987273641525292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 7674521149379438624776) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023651) (lf 8781623070961850581072) (lf 2023651) (lf 2023651))) (node (node (lf 12819095707) (lf 1080966174479351866) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 8855419039062914973748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690001951) (lf 7969687071156861091852) (lf 53332690001951) (lf 53332690001951)) (lf 3195149))) (node (node (node (lf 352267) (lf 3342667) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 837753098406936600) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 9150548943038434689100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805726941351) (lf 7453277321781414592534) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8043699236229295472668) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 747680009770287126) (lf 119311307530437) (lf 119311307530437)) (node (lf 110620845065368920025317422) (lf 7674737338654227218470) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 32437673631771) (lf 810742500255236140) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 8855419034664868462636) (lf 4228341807) (lf 4228341807)) (node (lf 103972048106303450790821912) (lf 7453340364479616499720) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 974935)) (node (node (lf 1008893188419813520) (lf 1008918476045942860) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 40136939708425) (lf 1008908577555415098) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 7453340366678639755276) (lf 14967038111) (lf 14967038111)) (lf 3162395))))) (node (node (node (node (node (lf 286731) (lf 3375389) (lf 286731) (lf 286731)) (node (lf 6644129827) (lf 963886877818667092) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964745) (lf 8043699252721969889338) (lf 48933166964745) (lf 48933166964745)) (node (lf 1585320401457315920) (lf 7674755338759085572108) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1663115) (lf 3490125) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 981868287690866712) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8855446073854818779212) (lf 7449747535) (lf 7449747535)) (node (lf 8781695141208057757862) (lf 8191210135125922136086) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 1974449) (lf 7896161312436369653788) (lf 1974449) (lf 1974449)) (node (lf 121510599237781) (lf 855775196920397862) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194347) (lf 8191264187117543702566) (lf 16175194347) (lf 16175194347))) (node (node (lf 85231410240267290920763402) (lf 954857688062918700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564859) (lf 8634112148975479734316) (lf 1564859) (lf 1564859)) (node (lf 136903762043033) (lf 8560172030501967134728) (lf 136903762043033) (lf 136903762043033)) (lf 2023639))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 1008926172627337306) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 9150620990736868098106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925347) (lf 7674584206371291693076) (lf 1925347) (lf 1925347))) (node (node (lf 253969) (lf 3277145) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 9150566928849641881624) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9150593983432754987092) (lf 16040845519) (lf 16040845519)) (node (lf 136905372803303) (lf 8781650060673777647638) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117110136283283) (lf 9060286475) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 8855473069064303984668) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 972885279906660420) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129722695761) (lf 7453367408067613327408) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944730714125) (lf 954862086109429812) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 963869282075738164) (lf 15235326147) (lf 15235326147)) (node (lf 12765696388194831515674) (lf 6493920523659648335884) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1711434936395595836))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 1117021359777448042) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 981902372551442504) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757943185604) (lf 7969885233938512265236) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 1695883) (lf 3359079) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 8486276978811053899804) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670284) (lf 9150593986731289870426) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131407411765419) (lf 7969885237237047148570) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2080579607) (lf 1008889888475185176) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544167936022) (lf 7527109346167288709164) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 9076798002144061571270) (lf 7231790284410349322248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974965) (lf 7969930296323065118788) (lf 974965) (lf 974965))) (node (node (lf 2080595991) (lf 102263910105146) (lf 2080595991) (lf 2080595991)) (node (lf 14295867589) (lf 8634031088580233429044) (lf 14295867589) (lf 14295867589)) (node (lf 15101305045) (lf 7231799293808627335180) (lf 15101305045) (lf 15101305045)) (lf 3252619))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 6862999526919656341528) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1117019159478976584) (lf 130306155323589) (lf 130306155323589)) (node (lf 108203214782563847118569510) (lf 7305658333195195957270) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1187981) (lf 3285391) (lf 1187981) (lf 1187981)) (node (lf 1369121227842879504) (lf 8633913981795782049820) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 666609718516678668) (lf 14698602707) (lf 14698602707)) (node (lf 15906726061) (lf 8191120071929467584550) (lf 15906726061) (lf 15906726061))) (node (node (lf 5972893717) (lf 963856091493089308) (lf 5972893717) (lf 5972893717)) (node (lf 104466155454634) (lf 8633995055385167888428) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426882073) (lf 7010456377123196321800) (lf 66526426882073) (lf 66526426882073)) (lf 1728691)) (node (node (lf 1302685) (lf 117657073008712) (lf 1302685) (lf 1302685)) (node (lf 127007486173379) (lf 9150593965840568942644) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025195727) (lf 7231871351402665394188) (lf 123710025195727) (lf 123710025195727)) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1053958870366240852) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 9150503897146556252218) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101321437) (lf 6272568606372032331796) (lf 15101321437) (lf 15101321437))) (node (node (lf 42334217805837) (lf 3293521) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 1080947480969412632) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989319) (lf 8855491109851092566092) (lf 6375989319) (lf 6375989319)) (node (lf 1908841) (lf 7674728322658879438870) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 8634031075386093895708) (lf 434227) (lf 434227)) (node (lf 990910679573217428) (lf 936839990213214246) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16040943847) (lf 7453277332776530870314) (lf 16040943847) (lf 16040943847))) (node (node (lf 120407194837147) (lf 981879286095626284) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 9150638997438796218412) (lf 12819325087) (lf 12819325087)) (node (lf 136904298930329) (lf 8560181037701221892104) (lf 136904298930329) (lf 136904298930329)) (lf 8121032793))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 1117012563684425818) (lf 11611185285) (lf 11611185285)) (node (lf 129206509478091) (lf 954875276826345544) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504007331) (lf 7453250299084138692628) (lf 15504007331) (lf 15504007331))) (node (node (lf 385031) (lf 3473755) (lf 385031) (lf 385031)) (node (lf 1062946280693907620) (lf 9150620972045170425880) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434569) (lf 9150639019429028773972) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974505) (lf 7674593216869081333786) (lf 1974505) (lf 1974505))) (node (node (lf 117110136316053) (lf 774702708119928856) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148162708) (lf 6862999537914772619308) (lf 12148162708) (lf 12148162708)) (node (lf 119311441748167) (lf 972888578441543754) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510795824) (lf 7969903263730184568880) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1279055281468424204) (lf 981883683873701940) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14161633475) (lf 1053941275965325364) (lf 14161633475) (lf 14161633475)) (node (lf 122610245066955) (lf 7453151215494289850380) (lf 122610245066955) (lf 122610245066955)) (lf 16577847487))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 15637815463) (lf 6641530511643681980440) (lf 15637815463) (lf 15637815463)) (node (lf 44535388872717) (lf 1117010363385823304) (lf 44535388872717) (lf 44535388872717)) (node (lf 129757942939812) (lf 8560262109091584475156) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1433759) (lf 3228009) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 6862999529118679597084) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 9150639022727563657306) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1062978719843958954) (lf 7453232293481722200100) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 711652314142883974) (lf 1116976279532273688) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 171531867422744) (lf 9150422824656682041388) (lf 171531867422744) (lf 171531867422744)) (node (lf 9076798002144061472918) (lf 7969660047360073564168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974931) (lf 7969930297422576746566) (lf 974931) (lf 974931))) (node (node (lf 6375596055) (lf 963872584167505978) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 8486466143189543338036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832803997) (lf 7969669056758351577100) (lf 14832803997) (lf 14832803997)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 3342663) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532267570048622602) (lf 7896017195049270280216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 7896161338824648720460) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407277777063) (lf 8560036930209727168534) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456905) (lf 3408241) (lf 11879456905) (lf 11879456905)) (node (lf 1369155862660497424) (lf 954848888547246108) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14698569875) (lf 765688910319009804) (lf 14698569875) (lf 14698569875)) (node (lf 1941709) (lf 7305766428382346068006) (lf 1941709) (lf 1941709))) (node (node (lf 14563877015) (lf 1035913685531148316) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 8486457131592242069548) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865737) (lf 7305649318299359805448) (lf 66526426865737) (lf 66526426865737)) (lf 958517)) (node (node (lf 1286297) (lf 128652189450312) (lf 1286297) (lf 1286297)) (node (lf 1035941177349128326) (lf 8855491096656953032756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15101321423) (lf 7010528436916257636364) (lf 15101321423) (lf 15101321423)) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 981902375839809622) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 8634040099078023069754) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101305049) (lf 7453160227091591118868) (lf 15101305049) (lf 15101305049))) (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538393350157) (lf 8043735262827291246616) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448519) (lf 8265105231896812109908) (lf 14027448519) (lf 14027448519)) (node (lf 66528037642313) (lf 7969885235038023893014) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 8855401011470265925660) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 936842188833816618) (lf 1761367) (lf 1761367)) (node (lf 16040943791) (lf 8560172049193664806954) (lf 16040943791) (lf 16040943791))) (node (node (lf 120409073901723) (lf 1080958477897957420) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 7822257255745224917044) (lf 4765294659) (lf 4765294659)) (node (lf 1117012018962530456) (lf 7969930263337716285448) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 16712122584))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 1080987064931844192) (lf 12148121765) (lf 12148121765)) (node (lf 129207314800843) (lf 1117004865827602504) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638225093) (lf 7453277320681902964756) (lf 15638225093) (lf 15638225093))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 6641602571436743295004) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 8634085150467459645526) (lf 62128917192777) (lf 62128917192777)) (node (lf 61030076604459) (lf 7010528444612839030810) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136283269) (lf 837753102903230488) (lf 117110136283269) (lf 117110136283269)) (node (lf 417815) (lf 7896017206044386557996) (lf 417815) (lf 417815)) (node (lf 119311441649815) (lf 1071971068778758224) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507191877809) (lf 7453376422963449479230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832345243) (lf 1035926879402246196) (lf 14832345243) (lf 14832345243)) (node (lf 42336097181763) (lf 8265060178308352278580) (lf 42336097181763) (lf 42336097181763)) (node (lf 999920078253867162) (lf 8559955859918876213260) (lf 999920078253867162) (lf 999920078253867162)) (lf 16510730430))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 8043483061248158040088) (lf 15637717129) (lf 15637717129)) (node (lf 12249124497688531337228) (lf 1080983764853276744) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61029942616103) (lf 7453178242589612261398) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 8264952078723155656732) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 9150666047623862812768) (lf 6107603027) (lf 6107603027)) (node (lf 7315742797) (lf 7453277329477995986980) (lf 7315742797) (lf 7315742797))) (node (node (lf 963857191810515078) (lf 810733704162213916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 32439015923739) (lf 1035922479140896812) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603593) (lf 7231799291609604079624) (lf 48934106603593) (lf 48934106603593)) (node (lf 811059) (lf 7969930299621600002122) (lf 811059) (lf 811059))) (node (node (lf 1564831) (lf 1035930178205564986) (lf 1564831) (lf 1564831)) (node (lf 56630151012419) (lf 8265123228703135580212) (lf 56630151012419) (lf 56630151012419)) (node (lf 53332690034775) (lf 7010456379322219577356) (lf 53332690034775) (lf 53332690034775)) (lf 3260681))) (node (node (node (lf 1138699) (lf 3162443) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 8633886957998994522136) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707800064226900869260) (lf 9150539935839179931724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407143526599) (lf 7674611229068567592982) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 3506545) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 1080949679992668188) (lf 16174686383) (lf 16174686383)) (node (lf 12544308436063486623764) (lf 936825696562053132) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129856929895) (lf 7453367402570055188518) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563877001) (lf 1116978478555529244) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 8855401020266358947884) (lf 4094074909) (lf 4094074909)) (node (lf 53332287234073) (lf 7453232278088559411208) (lf 53332287234073) (lf 53332287234073)) (lf 991351)) (node (node (lf 1253521) (lf 954875280517398604) (lf 1253521) (lf 1253521)) (node (lf 44535120453701) (lf 954865381221662778) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070927) (lf 7969759128750899150860) (lf 14967070927) (lf 14967070927)) (lf 3162391)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 1080981567373705302) (lf 29140078338083) (lf 29140078338083)) (node (lf 99135754527527676485877828) (lf 8855419042361449857082) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1859683) (lf 7453178241490100633620) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 3359063) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238057828838834188) (lf 9150539907251877609496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972619) (lf 8634058127770183745620) (lf 14966972619) (lf 14966972619)) (node (lf 1621361844068098120) (lf 7969903249436533407766) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (node (lf 837768498751226002) (lf 8634058096983858167836) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 909831586185822270) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974385) (lf 8191264189316566958122) (lf 1974385) (lf 1974385))) (node (node (lf 8043618172539944263818) (lf 98965106786356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97322144410151951708749891) (lf 8855274923874838855732) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (lf 1007707))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1117019160485757030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478226456714) (lf 1035944469373550664) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906709701) (lf 7453367392674450538516) (lf 15906709701) (lf 15906709701))) (node (node (lf 1433745) (lf 3440993) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 7822194192156302082076) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 8855491115348650704982) (lf 132505178595533) (lf 132505178595533)) (node (lf 109412288167125515646877738) (lf 7453277323980437848090) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7822230218758660702340) (lf 954846693215076376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 974887) (lf 8633886968994110799916) (lf 974887) (lf 974887)) (node (lf 118211661586583) (lf 7453115184498247565320) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 8560199081786545356862) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832345229) (lf 1080962875944468532) (lf 14832345229) (lf 14832345229)) (node (lf 11953832472922519257092) (lf 7896161325630509187124) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101305051) (lf 6124994649384040972300) (lf 15101305051) (lf 15101305051)) (lf 3162371))) (node (node (node (lf 1122439) (lf 3457347) (lf 1122439) (lf 1122439)) (node (lf 1044931881714614408) (lf 774702703623634968) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 112713566560397) (lf 1080987063388209224) (lf 112713566560397) (lf 112713566560397)) (node (lf 65427854647335) (lf 6272631657866327261206) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288473609) (lf 3539307) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 9150395794262824747036) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 9150666053121420951658) (lf 14430150867) (lf 14430150867)) (node (lf 7315497005) (lf 7674737337554715590692) (lf 7315497005) (lf 7315497005))) (node (node (lf 48929945346057) (lf 918820095219302428) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178115550791936065562) (lf 7822338316140471222316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 7969669054559328321544) (lf 66526963769431) (lf 66526963769431)) (lf 2023635)) (node (node (lf 14966579355) (lf 1116994971229945914) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 9150566944242804670516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 52232909938767) (lf 8559982881516640485388) (lf 52232909938767) (lf 52232909938767)) (lf 3244301))) (node (node (node (lf 614411) (lf 3375437) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 7822257240352062128152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 8634058123372137234508) (lf 1695823) (lf 1695823)) (node (lf 131407143297191) (lf 8191147084731138834454) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 8265060165114212745244) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530389) (lf 891795197846405142) (lf 119311307530389) (lf 119311307530389)) (node (lf 13503521126143666798638) (lf 7969885243834116915238) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 32437539397651) (lf 837764098019508268) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341791) (lf 9150566939844758159404) (lf 4228341791) (lf 4228341791)) (node (lf 123709622509781) (lf 7305793433487435923464) (lf 123709622509781) (lf 123709622509781)) (lf 2040055)) (node (node (lf 1335331) (lf 1053954472319729740) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 1053944574500208698) (lf 48933703852103) (lf 48933703852103)) (node (lf 8265145767599913156766) (lf 7674728317161321299980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p34698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7540b6814e80eb01d48644fc99f9209b282bc07d03920d5486681869043415c410407580c207540b6814f002e01840b680ed00e9434e7e08e28a0d301f4040827104de080c14390691d9d434630d84cea19f076430981fc87eb01941fa50cd900609c2412c7070f75200e4128802a19703d426550c9a18a3bc4863c33d1d05431619c833b1cd121f642d887ca18724443fe50c18106077c85950bf820200b285ec1d501a941de83b82709ef702147bd50bb80923e2a85cc4a30d1942de07690428fd31fa405b50b581ee125c06a50b381ee42c624c80d4a06b018481a50af8e4a12ea856c6130a9942ae43287d0a15340fc43350a7850e0b9a849c39b212542964338879922621e2851c085059a035221fc087087d428602b80b70fc624443e8806d000640c284fc0f303f9414605b90510295110e0438442a13b018c16780d4a13741cc411508f81be122484750978902015c1cd9096a133015c84bc40307b91f9e3f380b6a12b222425d47e78fce41cc03647ed8fda02da849c6b7085542461d18646a11f10243e3c0570f8d42361478f7ca1171f8c05b5031a06208fa47dc91911f61d6a844c057006a01a2843d073107121664738858a07b004405b903d0f85209e45b8826a10b01840f1853302a1218e481886290df216c43750838fca02da7ccc0b7097a3e643f1508189b6175c2d2426b80fa09aa427c919109d20964738824a0ff09b40488b0f904e22dc3f04a9b810203a4153906894b3296453b8bc702322b6a52cca59022e046c5874a599536047c52c507d8f4e241c48c89168f9f1f3c44d48ab923222aa484c90b12111fae3f580b6912b246444a4fc9903e3f24173505d8086039402f905ca053039c8144915922a1e9a83dc49b01a941e607287caa0ef02dc81e8820a0eb244440f48179206205a839c9030fa941be02d906e909b248c42650719042415c175506f806601a2836c9130fb93df63ad87a71efa23e2835c7e3103e02dc0c282709237246c3d35069809a0272833c07d00b6081482f826d102a41964898820a0c7016c82f504b8d5e1cfa40dc231055d1f2e040804301391f06409881b0f821f2c3e8886d209521a63f380b68f8f02dc3f187e70f821f1c3e888692097412c0365061920621a282fc205047d41760ac8074a0b70e6c29383e29f8301147e0504f81c6121c82742ed85da02da82cc09105ce1f7482bc913106d4156043849501a9414e48187f8a0a31fe448187e6a09f02dc39282ed8fd60bb4826c7cb1075412e00283dca05302040dd9028a09324443fb504780d240ae05b902b0fa141164738802a087017c03a50419222204a81fc9130ffd21964888864a07b244c3f2419f8106067a81dc0ff029d1fee3fd88e7103140e648987f0a05f02148175037808640d60b68074a0671f2c40d48d79232235a818c81b016e1f2c3f5502f85ae0a02816c2e7016e20d4815c9110fc540a6025809ca04f1ac43ca48f38e5a1f363e688f2a04b12a4239502384660cb20d1c0830345408638487b6a03f15d425b86971fbd40762e6850ca03716043cb5019842608543b447cf8f9e243a80bc1f701a9405625b8604a0271dcc34a8790a02306040d6500f8da61eaa806c77907aa14a2802c7a70c16401448b500b841e00b22c3c7830b0e1e5a804c1350a1d21164918844a00f0c541975005923222f2801c4df0b063ee62e7812b0a1d20fe3d38fb9107d4006097832e9fff170c3d548fd91fa1d6a7fec4c30e81225e48588969ff71dfc3db4ff98f021e52454c8b1118a21523c9c92311511a9e35387929fef1d6c456890b11f93fd62948ff39126227e491889e9fe30da41b5831b04fd3fbe485883e9fdb0c2c17c80d49fd7086416c827e9fd31df42b081490a553f9e16b827c9fcb0b5413f4fe38b9a1bbc1e384729fc31b942e1843508e53f7e3c8860509a3242448588be898f131c06084d09fbb191c3d4850c9fb71db42ab84d509e93f6600b8029079d3f5e106820b06d93f561b4836d010a082c16b827e9fa70e1c1b44fd18656040c09c454f8752153a7e7c087093a0ea42214fcd9f9a365c2008d8c9f9b3f146cc84051b153f2e17588131f93244441a4fc7818203440fe4fc5882e0ffc6c74fc380ca0fbc3c483ec9f83017c076817300e93efe47387fa8ce30fbc334c6690ce21da27dec31506593eee06380cd00593ee6485891a841f083410787689f6f019424e83ec9f4f017c07a8fa69f6b129c06a4fb38b9211e27d8c75d0ec6152a7d7c1d90bfd3eb63c38cba9f5703b40ea816d03f93ea6076805f1f4f05dc03a4fa582ea166a7d1c16b01fe04ea7d0c6f30f553e7e3bf87969f3b18547cdc499099d3e6648888888a9f021c24e843a8a93153c3af85488c3318643d54f978466193a7cac1d903fa183c3d54f938a9615243c48f91892e3e3e03283a107dd3e3602f849707dd3e2e02f80f100e93e2624b83ec9f0f1bcc7c2c5d10f553e0e3cf84250dae3e062d18f7f8f4e22a47bec92312293dee16c82809ef3084413e4f778f3e1b5c21286bc85370a6c7bac7a7105e23d448e4f738de63dc62e487aa9edf1e7c21285a69edb19fc7b34f6b821e067264dcc9b194a156465c4c9b8abe15ac64d4f6989c613940164f6784220b541224f658f3e175c26d85a29ec71b6c22847918ed61e427b0c4b3096e32227afc3d5083d) (ReplayFast.packedGroup 6 0x13cc3cd8a9e9ef30ae4144803f044105960eb804301ce41e486b809f050e05b43798e6902ca038c7818f6d88d61eaa110c203064e09b4110880f10453dae0d389209ecf240446186049ec703d42644f37910e2402792c04720851ffe26787ff0995248e02589229e17037c86d80691c5e00bc491c1bb21ad248607d8912923f0ae47e4407980f2416248ec05b206119c6032867092330114821491780fe423a3e0c05d0f81244e1619056922301fc849490b8916416a481c68f1f9923fe03290b491fb120c84c48f58582419a475c4191f8901b602b806c80d3015c034406f80ae01ba035c05700d501c602b80708d7b1e7435e46bf8f3a1afa35dc79d0d751ae63ce86b88b471e7c2d1418780f6061a04ac079012909b603e826c831301ec0c4418b80f6062a1efc05d07bd0f7602e83dc812301e4048442780fe109a1edc05d07b50f8e02e83e287c301741f0423f80b608fa0a5c059029510a603f8428812701e404948e9896a3d8a194c76f065113ee3b684fa89f31db427c44f78eda13da138c07d04e110ae03f842a86b31e841ac45a78f3e169a2d2c79f0b490d7e3d0835e86bb1e841ae435b8f420d6a27ac76d09e909be03e826e91cf242c47e48cb9216232a451c90b114521ce4858872908f242c42348e1923223fa440c919110120ae48c882a8f8b240c3e248cf9206233a407c903101d1fce48187f2918b244484547bf92221efa43bc91111c12176488887690af217442b484390ba210a419c85d1065202e42e880a9187231446148b1918a22c2452c8c51149226e462889a910f23144434809918a20221cfc8f5073d236e47a88da919b23d4466488591ea221243ac8f510e91f2649187c891ab248c46a48c79246231a42dc85b11d5234e42d88d29173216c45c489190b6224245bc8b711d1234645b88d0909722dc4254811916e204245ac8e71169229e47388a69093239c42447c392261f0a430c91310c12036489880c8f4f24843d34901923e1e9a47fc9170f4d23e648e87a68eb724043ad485f91fe1d6a3e4c8f90eb50e7e42f839e80231f2400847c58f8a00423e1c7c300211efe3df8010954b1e7c840483b8f06406a40fc0851fd5204e0428fe4900b02147f3480380a23f423fec0651f111fe607a8f9c8877021c21d40a581020292050c08101411fde0318f6c887b021c21e4441810e1102122c06304890a16042828484fb021413e427f810a09fa140c08505011fc60428f788507021414143ef80ca0fba0a7c061029d0556030815482af01840ab409f8102027a04ec0810139028e04080a282a701840a9415180c205423c0c0831ed50676041819c8337020c0cd41a1810606821f8c06507e10fce03283f287db01941f646a78f021a9a3f2c3a91f6d1f8e0248fa88f97018c7b3451d808606ec0b990d680eb01d475687d501ca02047748ee302ca0a1c14487cb1d9e06fc0f8851c8fbb11b43d5451d82ee3c140ac81d700be3ab407e81c700b23b8c15c851d02961fdc48888350fba0bba28ec5170a3a147c7838efb09463ebc2dd84ed07d91f762a282571e1105960bb8f0502b2075c072805f010203f40e380591dd20ae403e8fc905ce40b40b28203107211fc0d28ecf120603543e582570ff20b7c155814b1e1614748278f071e061cfc7ce47d58086039482145458e461ca47858f03095f0b7c83d416583ae03f40e3805905ce40b441c883b08fe240c45b80d50ff2201416f814b03123c2c28b85df0b3a413c7838f030c2a3eba03ad0c900ea3bc478882051d8601ec79282bb207638ec0b28dfd01b60a3401c81a720fd0596761903b1c7603ec788820500f63c9415d805b1a42347c04080e7016e35f406f803302ca056483787d10fa6244448987bf1026207c3f8801120be09b4311877b066a0a1c144828b051e3b64026809d034a0f4e09184d91ef9059681d8e3b1d8602dc6be8f2501be0754788820500f60aec02d8061029e055400b810b0212435c0d281bf0b760f4c05981cb1e7a14cc2a28f3b0ed2059483787d1122241ac3138aa487a700cc06f80fb040a01ec15d805b095e059479d85370a663cdc1e98f3c895f00cc06f80fb040a01ec15d805b1a42347c83787d112221efc3fe8813103e00440c3818920be09b431184dd06ae0d4c3bd908c895b1bbc3d540b781ce018481b4075a19201d425790d510063aec6f98d79207638bc0b181a71dc635e406f805b039201ec01982bd20de1f443e987d51222244c48187e30fba20e405b809305de111423f871f095a432c78d43d3891e02dc81887e30fca244448987d10f8601b41e9801090070af403e88031d5a35a46ec820501be438e1468fc8900740ec15e81c906aa0ce440150dd9a96069c69f480380fa37a4714828d01f6069c1378803030d40ee0ea806102d640ea257d0d5095e4372870c6310059437e37287aaa1bb0ce4771482f91ea20ba257c339095d436e06f906ea1b3189c36747ff88da1862257c0e700fa0af403a90c91aee3ab402b80df03920d54257815902d638a401980fb00d21f4448887fd103e061c0d29068895f0754030814f01fe38a401980f9002e0d540e480df00ae039c03e82bd21ae06940c388010ffe240c48987d50fca20dc034806d016e0bbc0b2847f0e3e12bc78290d11e05435e0738081013e02747b981fca1ab0ce477450cd80c2)) (q (ReplayFast.packedGroup 6 0x27405081bf05d220da7b6c7250dfd3a8e491816b067a395a750c33d016e395a74fc54307e500ee148803a9c870c441ac4e018dde3eca03acead00ea3b8a6f0c54307d935c624b84c88fff039c3ff4d0b9162168a0e0c0eb038211ac04f4cf3909a2452678c3a10a620fb2236c8c50fda1f44437846c923f1bbc239479b883201c2236c06d000a0f6a1e9c2bb0cae1c8c7e5823e867f035416f8f32851f231484a40fd88da03f403a828f040a342c81d8fb6851f11b407e80df00ea081402d82b900fa247c0ac833d0f360a2c147828d19e233cc6d780fb0066436c3e887d320e6410483a87bf2072418c1388623067e0cd41e98651072a11fc1eb83ef1c010f4e434817d07a534262a183f48f37056410282b911ea09b4328882320e61e6a48fc075040a03f4685846d1a12247a685c0df057201f48714d0982c636ba48fc39300ea075c06f8067040a01f448f8ea1051a3edc0a78109065e12ac131834b0c8218e43678a768957098c35886410c721b3c559446d81fa037c03a820500fa0e4c2558d0902c6056406f80951c4a075c02690d7037e039c06f8067040a01f448f87ab050e02842368836961f41cc0364aa9894a3e3a3cdd0db0f3605bc70b479b81be436c0388b0f1c9a10642038e4b1f22390a255c79b009a039c2558287013a06fc05087dd15512c3e06f90db00d200dc71f4aa980ce20de37784730fc3190c13144ab81be12aa3cdc06704b514e606f82b905120d02155c5cb0f5503f603a80fd0556056429c80d701b634fc7928de11ef23f046d74539840a01f43cd85391a7d1e6e0ac80ed1e4a3a8a29cc28d123d0aae07e81590726075c07382ab01c641746c889231a963de46b8804d1d3e435a155c0e70726075c07e815900ea41744918d4b1ef235c402690d7037e2c3c14380a102b6059c6ad8d930fba075c15543258e4a0bba155c14f02aa042c08485390dde1da431e847281fb01d407e80d701b60aac69f8325008e40d47db432581b637847db8f79207636ba155c0fd01c6035c03a83251b221e6c02682ab050e027405082e9837e1f72155c39300ea0c943cd8205057209b4832883705d2038c6c880d703de013404e809f05563db2174c04d03ae435c0df82e90f560aac554479b8fc2352c81d879a8fc33de46b843259f82010c07180d700ea1f84192816d1b12342c74fc1bf0f560aac74ec46d0141342e0b68d890086027c235833d1a15362619e8e9c9b031e1c3da47e1864a05b419e8e631ef2385a192c04301ae410a07ec075064a03f21ecc0ff029d03f6102805b057201f47d18d3f051a23d413686511046209c82987e11d3e40ec6ad81c701fa052c3f5851707b211fc6c483f5072a0e84008803d1b013a7e69f90dd1d3e352a7d1cfc101da3a8c023904302da3edc1468fa29f6f0cf46e54fa3840a0ae413688270fc20cf470b8dcb0072069c0484f9d85be3e2625280d49d470814750c07d012a247c1468de09d3f00e4048432580ea0c94102807d1a1340a4143891e8f370cf46ad4471857241c4136432580ea039c3cd8d4b067a3de46ad8d71009a2c3c143809d014206fc684832502de1eac6c98d4b08e21b943758d810a2a13cc656432581ce0c943d54d099a963de46b88b0f050e2aa602680e7013a06fc05081ef03ea1eac23686e51b222aa425b8a8c8f37039c1c981d7010201d40218d09050e0a2483c80a1037e1f540b68177067a398c75182571d3e3a843c787ab0dca1bac3cd8cde9d47017c75182571d413a8e39487231d3a12bc7514d0b8fba3a72684c075161f08142efc07d123d151602190428a3322943ad44ab857201f4173891f1072000c83980688683080c01a826d213601a219bc6e7056100ee01d820301222c3c136426f850e069483c409580fa0a242a24075872601d46f480db051a0ae404a8e29034e00e403c4207808e42da04acde901b60a346858d0905723f046bb8031095605640b5817500d239a478287d10fa61f640e380fd209241d4836904d066e0d040a5826f04da0254175851906a6081c36d8f7c8957177c767805103ae00c402b80db051a0ae403e82e700f220e441b8835034a41cc836906500d201b404a826f02d205740be8f051cd2231407f8fa302a212ac2bf8f03156303d40fe45df81b60a3403e85458406247a28ec7d9209a14721d2c3a7074a1da2238c04d055611c4050451d81ce07bc7c44325809a0aac05086eb0dca2ac203ac0751aee037c073839303ae1474767804d064a38a40dd8923013e3e740ac817500d201c4782803708323bdc2348f02864b3b3c02680df01ce02040eb80fb0066058c03487d30fb240e482685df1f3a06940df8123064a39a4030816f1e0a13cc77b8545050e028423887aa8a8b3bdc76782b905d615143218f089f3b1f64826804d01ce0ae47c4d0a70139177e01980df02c601a43ec904d009a075c15c90d7034a06fc1928e6900c2039c04081d705de1eac2a286411e110c96019816301be01a43e9903901f6048419281230fb241343e890c32092015c6858d09057201f40e3814b118a062426a85df05de0b9c2d186dd1efd147606f82b9006a0a241018f7904da38a4411892320e6056403441658f0e17ac3da40758726075c28e8e29008605940df8f791d9e02dc734815b00ea038c7818fa704ae07bc7848f050f1e38a485d8ef70a2a) (ReplayFast.packedGroup 6 0x13760df87aa866b00f403a8539066a061a1ebc6e50d9d0cd6160820500fa016c41383391a3e34846fe803100d21f443e990c320822314836903920c61dec19a903b1c7603ec0d387bf0312024c091862307ae13741dc8922904f075403082c1040a016c4134dfb8dca3e12413c08100fa0bec17a902901aa11fc3f58869104e41cc138806906aa00cc71d41878582081419e8e8306aa061c13881a5104641cc84480691cc600c454d8dca86830a1c15383411db114e601e83910a7135ee38a87b49ab7189c3234d0b8dc2310638386cc8a7300f407980750a72216619c8ec28a7301d401e8539040a204442c8d7d1ed60d146a5903b1ab52166160803b10b2081448980f9219a4312408c089034e1fbc6be87ff21b91fbe19c8e3b02e60cf474181d507b114e66208075040a14e46be891301f61ffc6a54539988201d410285391bfa244c1a280f9219a372a29cc05f188201d4160820500fa016c01e8081008614e468581bb067238ec69f882304da0a1c050833d1d0607540b680d504a611fc1998ed910d20c9c0e58a771e7a1b9425386cc8a7300f4620807505820b4c40881bb06723d0471d80fb04a6096476c8f3f01fa195c29c87ee9a7f03ec3f980fd10b3094c76c438190b20e02620cc41034a01d4160820500fa016c6858d7d1a7e0d540e4808104e24194841834508fe356c6bcc0612179342e03a82c1040a01f402d803d00be34246fe8355039209c48329083068a11fc6e581d502da03541b589369a130bec83c4c41834a01d4408c03d05e6204441bc3391bf9204683c8703867235f203ac03d072201d46bb87031bd203647718ead1de2061c75687031bd2069c7148ef10fff40ec86247f58b9a1eaa0c3c1870fa201a400080031225061e1aa82c3218641d40c3800b04e11c0e01e80751dc63ab43fa87e101d235dc38181bb1c5203ec0198913030e080c4008ecf20e60134153806900de02840708f0308d2095477b84151e11061e1aa81c9030d1fd601e80751dc63ab40d287030fc30e4477847039aee2a6c767803501d20b0c1aa9069104641cc03480e11e061c0c0e0ce292052012c0e082a90f551c0e8348823101e00d41018d0a8bbf0b440f290b28a8b03f43fa8811044913ce0f285de84df04ec0a18103065901d601e839100e908f601c823c816f03bc2a240759dc63ab401e8ef100ea37a405b82531d9d02de1018f6b21a501d67718ead1de200f41298ecf008a38a417d9028808b080c16180fb007e244c1378220807b01d475f80b7007a35ec0ae81631cfa40ec71b403d9dd2011406b81591e1e0b0482e803c808b3c3c82e8dfb1dd20b040228159216d0cfe42d881c816f01d475f8ee9072602dc6bd8f0f067a39f4160833f01ae02ac07080d91e5a37ec04084af1e6613cc795865d20c6207442d87028f871f3442f44f3810212bc7998f0f0582125c279865120c6207442d86fd0e3e1ffa279c4971f220fbc1f98f27075a0eac29b86d11e5e104c81d8e370a2213cc620433f840a01ec160805b067e37ec01880690fa21f4c83a906d207209b4148903b1dae38dc07d81a70f7e048c049839509e211141dc8f2700aa0f3a19fc1e100c20814160805b0102039c3e18651067e3cc42ef851d1e661974795433f81ce020403d81cb0fc211fc249833e8fc3420c46290650fa209b40348287006640a471b47c3858223d48318287206640a43ec8e37006601a229cd04120c512be0f08061095d12ae32883ee8243054401483ec816f03b403a8f0f1dd20b0419e8e7d02da048405b803d9bf6037479690bb1e4e00f47e090431c6e011c76b823d85220882090c0751e1e3ba475f833d1cfa05b407682c1016e37ec8218045808a011c71b8ed7034e00ea05bc0751dd20cf405b8e7c81fb00fc193812080eb03f403a823d064735e40ae81631cea40ec717423d847a39d40768159219a0ba600b9042847b056c0b5cfc11c5d0246679835880eb01d407e809101b6037c6f985391af102461c981d700ea03f475d80911af20cf473a823d1be600c403487d320720ba40b7816b1e3a38bc07d81a70242048c19384f31daa1f8478942e9867a39d46bc803100d21f4c81c814f207603e471781a7095508f607e80751d7602446bc833d1cea01841c981d70102039c19182e90166072c78f85df1e4220dc0b58e2f0066436c3e887d310ee3aec07d807b05761c0c02d8651047a19743e18f19072a128c6844e9f8576195c39186fc9a170c9c1124923873e217a41bc1d71af20c8c785892321ae1f4c71781a5207203ec01984ab82420c9c2558ed48bbf0b7c7da451d89463a7a255c34b09550c8e017804b009a01a47178ed50fa60804193880d04490ba615d833d1cea0ba40b58e2f0a3a436a174c0e701020aec19e8e7500c2075c03d805b06f63c2c49190d70fa21f4c71781a52186231481c80fb006606240c3847f0242048c26b836f01aa0c8c16f83591e4221542498d0a812303f475d85df1be60ba40178045008e38bc76a80fb034e0a54193809102421fcc3ef42e981fa0ba403a45df80ea03f429cc04305d303b419e90351ce903f603a820501fa0a3406d85de81fb0e4c07e8dd905d205640eb80e71246387c0b185451ad10ba603a80fd1bb20e4c0eb8ea301fa376403a8ea11ad214e4754804d01ce081415d8e1f21b61f4483a826d050e))) (q (q (ReplayFast.packedGroup 6 0x3cae37286ca90430164828426b85720b9c410826a84db0ae4101828904d93c9e248865507b93c860ed810702ad3c7e2988f1d89460fca778c49d1de13c661b288049e27172c7744f11867639b2787c4d50aaa13da785c5c70f553c262e3850c9e0f139c2db41438202066a09ec143002e04f2782c7630c8d3bee270850c9def171454d4ef187520fba774c6f10f553b863b688f89db31ba43a24ed791f21f343984ed587460f3a767c7650c993b2644d89009d871e0c3cb4ebf8b8213842874ead886a03ba754c31506d93a8e27085129d4306540e14e9d878e144a741c881117939f6183873e9cd3137c2884e6384660cca72bc89709e938ee7ba829e9c5323e446d86be9c3f137c2874dfd878e19326f4c6270d9137662e184350b6936462e28d909b2b20244804d93917a18126c8c1950b6d35f6315802c9aef225c27b488b90c2222a6b4c5c30959352e25a86db08a505ae315816a9a7f235448a4d2189c216d268fc5bf0f55342638680d495371ba43d549238d5a1e52490c2770d95247e48a8311109a0d7a489d07d0f2120de44288ae904f0c441af4811841609fa407c90911b11ffe17d83928fdf1ec41b447e18dce1eaa3efc4d70b4d1f7602d886d20c240cc4348007047d1efe03f848d11891cee04080e701a91cde2e185ba8e07233442f4623809e027a2a2c39b081213761ee90ab00d913660ec80f5216111ae01b80df082a01b2191c62d0d910b0e021809e85530b4c39b849b0e390a9e08390cc847b139c2da422183b6041c0cd41c18b621e020dfc5ff03771e1c3db416b8c5200b2077c4e70b7e17942da40dd8202074c0da819a816f105c049c78f0d3900fe37190d8807b066c0cf810f0b6900ee144820308e100ce01e803300763b8c191815901263c6c01f80dd016e37ca049cfc11c5e059c0ad8f1d1cea3e9c00b90cc807f094c76a82011d763c6c0b5815904a63b540b3803f064e3c743f18f13016e37cc0d3844f01261f7c4078224807700cc01e80ef007606fc06c8159038206ec23541bf854e00ec06b80ef058200cc01e82a91ad2387c12981671d523b2c01f87e3044208f41438dd920f206fc0218fa709b90aa60778033007a0aa41c882c305821c0c1298827040a34240d2862285870e44160870304a63e9c0218826855300f41c8803d01de0b043818253104e00f407787031a1206940df82c2854f03bc01e83910fdd09be31990e0807700f401d80ef006607041c887ff02ba40ec74141bb81e640a40dd804b05520a9c04f87f504dd07061c8833902c638ea022c5cf0f5500ee0778033007a011426c803b07221c0a01dc2c104a6070470f8ea90a8a069401d8dd900863e9c0b38eca8a8b056c0b38e571d96186c7d541c184a615140d28391040a07040218fa70c47347c07d891302ce3cea2a2c253072234240e04045807a011426ccfc107221ffc6be40758bd61872022c03d01de081402d803302b2011403a8d691a96059c6c984d9034a0e4440844d981e6433c6ca83910396121426c8d7c89bb247c0504075807a00cc03a80ee858700f4019804304a603cc07782c1040a347c07d89131db200fc0b386231e7602843f1891e80eb094c03a839103830b044134045858236447648e4b04a63b8411e8e07008a0e4479c40fd875a0eac3b440ef81de35dc019803d01fa038406c8f031bd2058c0e040fd807a03cc0778d77006605640b18e2902d205747828e6901fe07540a885371df603f420183fd08123c0c77b8f090c361cec0fe84c7037a119c3d540fd806605640778d7702d23c140ae8e69007a058c71480ff210a3c1c0ea81510a6e3bec2478ead0396145c02b87e100fa0b0c26c87ed001e21bc1ed40ef807a00cc0ac80ef123203f226cc07d05860d5483b40fd807a00cc1298ecf1c523ab410180751bd23dac3f0407582b202da019c03d0722136403a803d124203f43df80d900ea00f4019846b86720e446fe4033807a0e440198075207643148634033807a0e4407e87bf01c202a406b8075007a248c68f80fb067200cc10284dd009a3b641938221050e1514051846b0fb91376019820509ba095476c832704420a1c04e8545834a151226ec83700ce098426e8a9a9a3f0ce471d492386723ce23dfc075007a1efc490c33907223b0a3dfc03d07221efa42cc4df0a1920de1548e9c9047239c45685a28f7f1efc03a87ef82261fbc38147bf80ea081401e80fd01ae02a43df88111046094c413c3391c7637f411e8ed89047081402183391c7634fc411826d050e41e405081bf067a3a0c0b682531db20ccc19390df14ed20466be89211a951efe38181a51022342441b4623850e0ce41108ed88a731c2c3da40fd807a0e4407e84d980ea0ce478843b9894a0fba1cfc5d1095903f601e839101f90d0603081e101a903f607e885900e90cd63c385eb0f7103f601e80f301f9061e3ed88910979060e0f1814e81fb14e403a82c1040a01f402d803d030e0cd40e48d1f1a4203f46fe803100d21f443e9904120ea41b481c906304e209b43bd835702fa060c148903b01261efc76c8e3b0c46048c26c83b910be3cd41cf86590c863cfa07ec1c91a42347c160820500fa016c1708089068240a471d80fb006601a43e887d3208241d43df903920c609c413686230ef60d5c1a9817d024613643e4882901fa3b641508a9b0da6) (ReplayFast.packedGroup 6 0x9a44794479810e020426084789acb021c04185e90b71358e7658970927f0d3449f48a7810e021436c8d6a909310942d1484789ae13da046c08701061704046457d89aa156c27b453d8efa05242ad81190a563fcc27b422d884a1afa0d7c8431139023627085ba81173fac29e902d011a030c0108157029e161c4bc8373062638cc517818106b6215440481af1fd60234061802102ae053c2c383130a7a40b44bc83730afa38cc517818106b621544048081010a06b4089808b023e285426f85830a1e1ea42e68a03011e40ac4cd408b8072044c061802102ae053c2c3815913860ccc1a7822d1092266c3eb808b00d20e440108085010643346b2828d1ac515f601080c3029e055c2c3897906e60c4c6ee835b10a2215442388b1207615f23a7c5d50f7115f604180210186053c0ac81570a2e051470e816f219a3b146b3857d068e1d3c3b88e330f7228bc2ea85a48afb02040418dd701b200e40428eb7018e0094160820500d21f443eb90411092229c11f834f0ca2047c2be840707de3b026eec0210186055c0c08e33145d376e1348d3f807e291a682c8f90f9a1caa1beca4b1476031c05c80810106280c266837c91e71e84042808306be3414679482f8dda0ac22edc6d904d20d7c35d85a191b6214a29ec37b07260c1c061802102ae1e1c1bd87b70f7214f481d8087018e03140428023007e398c69f444d91e623e2046d02d1fd61e8401080c302ae1dac22685a106f625bc1b98ec720ce02341aa81811bb61e1c71983350f7228ac299903b07261b742ed82e111f240c441785cd053a023c4fd4ddb9c66263a046c0c30042055c046896e86fb12d40478dda811b030c01081570f0e0dec3db87b90a66150c19a814f02b240ec1c982e1219a1bd41b987a1010e020403b808501060df41bf8ddd1d7a416c75d8dd51ac63ae4046808b00ae3ac4034505b8dea0dcc3d08087010a416c834803f148541a63b586dd11f21f343c7872c9d7b1dac4cb89930ad626242e68ebd096a261282dc26920b5419e2d0837b20bf0c1c1c9505b9326415e2ba89829d8f020422687a9010a0ac417f80c30042055c22685a106f61e1c3dc87b70a7a3b1a2a2c4890a893b1e3d4808501020acc06380c5010e0084011803f046e34fe38e831f0c4a1da24b7c37b0f5202040428787066a1ee43db896d0baa415c37a877706f61dac4b78975203e25724b7c3710f424084620896f12e2188436c8269136334fc35d45a1889a40b47f580210186055c4d8877706261ea43b58081010a3b1c2d0905792a640ae17d82b08b4325d418987a1018a021c042802301060dc436e80910f4e25c442b86cf0c5a0d6c30f82451efa00cc71985a112d13b1e04380851d8e254c0488ecd807e25c2763c7a90102021418182b081231e841b88090936340ec4d84ebd9d7a23e43e6872e9d7b021c04286d50db635ae01f89fe9363030c01081571fd6113471987a91ad60c4c75e8ec706e61dac3d08087010a1e9c04889b110ae1d941ad86cf1d9706045144ec7862638cc1b9876b0f421e9c42b835b03020bec4c74ebd8042030c18981571c661ea404380851d7a1b3c3b289b186e61dac3d087a710ae0d6c0c0834b065e26c275ec0810f52021415883730ed61e841898ebd20ae263a75ec3730ed61e8482b876b0f4202445144e33810e020c3934d6b889a1ea404080851ad6310471982b11cc60d2c75ac97d0db226ea719c3071ad531060438085188135ae22687a9010e021471982fb1c421b3c3b2832f069635aa719c7a9010e020404282b1007e38867108a430dba2652710c6d50db2265a6b5c9bf0dba25f24d4c22d05651c9e27385f30b79113601080c3029e05bc061802102ae40dc81d844d0696398c4d845db810202141aa8df7034e38ca226c0c30042053c0fc844c8bb31b6c480444da07640b47f5905d089a398c82d444d8eee0c4c0c083730042433406181571c3e1dac3d0814500ee02140418e2106b6214442a88571212211c44b88091162230c3d38347035e0d2c02d89a909ae15ac3ef85a51d7a35ac3c884f50c1a11342ed85d90582036420a8727051d26a673189a89c43008486680c302ae387c0a7815906fa0dfc6ee856b1c413ac6244902a9c430dec041834b06721e3c4d48333072609541238eb49bbb0314043808100ee008c0418e211d9637746b583390072015c06c80691d621f4412287bf118a3b34244867f1d8d41761a58e6312ad416e1a589b4a0b3215c1ad50578302414e679835aa0a31a3c827c23304c140e62678478a06f021c041903589ce16ea818ca090ad6289a816c021018607bc0a750298f9e13da6bbcd771235406e76484f4a0131c1c3a04feb818600840ab814f0b0e27841a5899d2076398a7f3c54b0a9a128c7c740918db209a40484217842e08643b44fe580fa0ae43f54fd189120e6c1f190a508553f3621e84430b863c1a7e5c07f091623127e4c2c703a221a27e2c6030bc13ede0ee836503353ed60798fb383ae03527d5c0f31f47076406a4f79894a0fca7bac2cd05463dae105827c9e83172c2bf84df20113cfe22484471b553cf63e6890c82bf36cc0af8d9c9e771b44372843a9e7312943da467781ea039c6d843ad8a620eb43da867707dd3cd635b803a9d2310642078e909e6719fc1224f3191862402797c6b70dfd3cb604282d701a9)) (q (ReplayFast.packedGroup 6 0x2343d08081010a27bc4b1808f1ac633bc728c2691d75358e2a989011186181425889e293df170c81b87970aa60084011876d09aa3df4480861f11361da4787831f0226170c81b808701060cbc3b385bd134b17544b4495f8f420dc43b685c3206e2404461895f023e3b2c4d2497d89aa155478784f502260cbc4be811f12be0eec4ae497d934a0eec4d049699e6218224abc58703f911e62c28ec288cb172423c41bd811625f40de846512ae02344b48d6313de3c2c51349ef86260dc43b587a10102020c0c089ef010e020436f88a70b9a0f1c23d4d6392fa06f4045846512ae358c4b44dd389be17ac6b5c7870a95358e046876b069a358c51381f91289358e369831306e21e840408083030227be3d388f310ae35ac1ad829106f60ce419d83931ca6091c728496992da0d340fc892a92af25f40de808b08ca255c4b489ef1ac6283413486d906260dc447981811aca28226b1c2690db20c4c1b8876b0102008400a8085012223cc6b1833b1b82069c7078dbb83f204ea6b1c37106261b6413488f303021dac06180b9010202145138e331436156467949ef837a27bc043808520b927be04380851d7625f40de808b08ca255c4b483710ed61e8404080831d7a27bc4ff86df011e1e9c42b8d6b1aca358a4f7c7770ed611e471088e1120e27bc3c8834b0d1e1bbc75c49ef8ade27ba6b5c3131b760cec1ad4969810e02144b689631d9a415c18983710ed61e84480809111360dec6b2833512d2259c26b855920b531063708c4092af0c4c045897d037a11943b58087010a255c2df85c91ba609a46b5896912be10944a48e749ad70c4c3b582690db20dc43d080910f4e23cc1bd8833205635aa6e9c97d037a022c23289570b9216fc3d483130eee0dc43b587a10102020c6e98ebd13fe358c0478dbb06761b7c8294dd3810e021482b896312d225c426b86cf0c3e3df24b7cdbb067a374a4abc087010a25b44ab85c3144e06044b7905d807e28d24b7c31306e21b646b3495792da0c4c3b5808b010202144fe808f1d7a28d41348dc112930cec048446583de07d4232493f8eb6226c27a4465869a25220dec97d08ca06f449f81ef12fa11940de808d12d20dc43b587a120ae24543c9893f0626021c042803f12e202444ab85cd12de257c4b384251ec9255e1a58957200204bc3d58767066619142895057810e021482b493f927e0d3449550578db23b3249fc0810106173c0e18135069a0d2c49941bda0ae07bc49f856b03793aee01f8a0e837b3aec44d88c30c121754043808101060d341a58933037a070c2dc811320b906f60de8e62a0bb13dc26b8944a0af258c2b58ebb1136230c82b856b010e020c30485d50b7225a426b905b89ee044c82e505792c615ac75d88c311361ddc1b8876b0f421ea482b85c312be1b7c47089070f221a3c30684a9096a25d41838744a0af1ea44b18601010e02044b485d309ae13d41da84770952183281bc6df114d40c606180b903f93b1e2e690de88cb11944be808b1d8d40b60df87baa0570e4c04782e105393b1e300876b018602e404080851d7a3b1c5078cf30aea278a763c34d0696023476389bb12963fce0978e629d8f0c4c30083710ed6030c05c8081010a1b641348cf311e615d40c089e89d7b021c042803e88cb25f4045846499e70dc43d086d919e63af2760c7050e7d11961a584649cb71bd41bd87b688cb021c042803f0ad60dc43b587a108ca1a3c3bb8791120e23843578e2088cb15ac1b8876b0f4211943d38857010e021401f81a50c020dc43b580c301720204041834d1d7a26ec4a58eb904661ea41968e5b0ece16ec6b14ebd862606941b8826901220d7c19d8dc11cf2069c707817503f93ae60438085007e26ec75c82331d6b1d941964465810e021401f86d30dbe388475a88a7060e3e5c3d584650e893aee1b8876b0f42021c0428083121e240436986df0db21ddc18988a70f220d2c3478eb90ec6187c39b875b09ae00fc5144eb9810e02143678ff3137525f63b587a10eee0c4c75d89891d7a254c1b9834b12fa3b1c4c9856b1d7226147608e63022613dc449889b0f92243c480861f0f221b4c3478ff38466192275cc76b132a2404470889b120e1e443478eb91fd7044c7314eb989ee13ec75c83b50f523e5a765c0870106044c19786090ece17542de4e5b8626020c1ad837b1cb60ce419d839302ea394c12383329d8f0d340fc892e9d8b16fc6b24ec1810e020c26984d70e6e263a75ec34d03de24ba75dc08b1d760d344974ebb9d7602040418ebd12a604ac0e14ebd811a263c0c08ebb1d7a22cc76081f913253b06046898f154a26341a584df0b0625f4097850e9d7b02344c7818106e60c4c06380c30106215c1ad837b1d7a396c2c58583132626342ff85d70676397272dc0830676396a75ed05713260cd44c6856313053aee046898f06261dac3d085cf0b8e17344a98993130a0dcc0c089950f4e245448088570f26230c1ad834d154a0dec497898d0f0e0e4c26f85830a961edc17083070baa1bd475e86089d73021c04184d309ae16ec4c744798dd611e24cac087010a1b5c01f8994855b08c4156482f81020214181882e9d6f020404185c5038640dc0898f0f139d3ac604380850db200fc4ec4e1d8b8e15fc70f4ddd891a1c0445b87ea9baf1e9c40581b09ad7257c0c089fa9acf) (q (ReplayFast.packedGroup 6 0x25f423c808b037a06047cf8083010225bc04780850b1e186c75e837d13fe27e449d8269029239521bec087010238020dec37106fa06f41348ebd08f2021c0418a29143a02342df85b90b76283c2ea84d30ebe14f43cb858f129506f60de877f0c2e1e5a1bec37b0efe1e5c30987b8837b11e4189835910a2225c3bf8d650f2e285c2c4858f1412251408c857c8067008c0fa81bd133625e401985c906fa3594517437d9336119452586dd06e207d44bc831303023af46b38a468067021c0428a03011e376c0408085010637540c08ec5145d008e18981bd0116021c0428023133600cc0468a2f0e66280c1be8a4704d2109473a8d1512910df60de802300661ccc0468a2f13360204041837d12f2173c0e1812b026a2544453c34913850df60c08c4106f91cce2e684ac806706f4011899b06e20c4c3d0808b142a1db401988f3114e292c36e8957148e292c51d80c70172133c0428733096e27d24aec77b0c423df24abc087010a1b94367861f0c5a3df43bd8a40914f06f40118033147628544cd89f50d5e229a4a1c7852041229e2b486eb010e021473e89431132236c69f86f504d21b6445386ba928723cc043808109ea13dc1da811308f6398c2e889c3023e25e2479c0870106134c26b8737145d00ce0de80231336022c01948a78c421c245204733862609a4048833b1ced00ce5018a151476031c05c8081004a005404289f5079e132425883bb13263c546ff828d05223ca41238edc8047022c06380b90102009400a897d004600cc479894312da1e0c7618e330f2a154c4f784c9079e229c50689ed144e27f426b83bb09ea1ccc44987930b46112431a833d1df1229e4b6808b12fa008c4798943004a00543c1879513de0f3c06380b90992229c1b889891306264c4c248a792da022c4be8023006623cc4a18025002a3b0c3c1879513de0f3c06380b90992154c3d0897512ba264c4c288a712ad25764c1895d12ad264e25883bb1df20cf474749759312278c4fb895d0962181445e88e11a020cf4686496d804600cc47989430f42263450d8a0706e225744ab89638aa63e7a4aec6d31f0a40da4abc76d12d1250e04080830b9e20ec0e181ef026a250c1a489ac91e700cc011897d011623cc046883b1326259a479c03300461e84479895312da259c1b887831d861e542a989630eda254c82b8f6712ba12dc356897491e700cc011897d0116030c05c88f312ae264e06380c30106285c2ff89e891e725f40458081004a0054719877f131a281c3ca89e711e627e404783bb079e1cca479c5c319e51cce6e3833d1bcd00ce01180c70172021c0408025002a020c2ea8033011a38cc2dc88b3131a286c4b38a070b860f3c26489f913ce023c1dd84b11bfd00ce011808b00661ccc06180b912ae021c042803f14391cce39980c3017223cc4ab898c91e725f4042808304d240c42c3896703023aac19e8e548e67030c05c8957142d00ce4be808b018e02e404287330ba23af467784cd1c4200cc479898f144e28ac4fd8269096a39dc19e8ee491e7031c05c84cd010e23cc4c98997130a12d42128d891e0523ce1898087010a09a44798e75067a3b8a479c26906e2167c4794033818e02e42668087010a020c51a8a290066290c4ff859f096a396419e8eae99df1dfc49147338efe1e542ea8087010a1eac399803f19dd3736259872a8e671ccc3da4cef818e0314351871d0f6922ce04380830b8a16e231ac6351b9a111c6e346358892112c747402391661dfc3ca8797004607bc28b85928047020401080230106173c0e187ab09fe04d418f86350ed127be2e88cf292fb0314011824512fa3fe2459c77f018602e43cb88b312bf16340fe48b38f2a25f428b80c70186257c2ff808b010622cc4b18a0d1412175c4f4c181132b397419e8eb29167022c4af88b306e21e544be87970aa6145c06380c30bfe0c4c043808109aa26544f4896d144e060467787b90f6a33cc1bd89ef0f520d6c23b8851076a395a4f4c76d06e21a3c28b80c7018617fc3d085d713d21ed437a86ad14561b746b1c4b71a0927be06380b90e6a133a4cac08b010202144ca89ef067a3b9c14682911dda095476949ef810a39ec14682911cfe095473249959ba20cf46f6497d818a008c35582449167145c06380c30bfe0c4c041899312a626244c783730302135c2eb85a51cba0cec82c88b292bf1e840438083011a1dfc3ca87970aa6257c2dc85bb0baa134c3b38cf312fa264c4a98989130a27bc1b9876d132a28ce25a8f6692fb1e543cb8cf3018e02e40438081010a13244be8963141a27dc4f1808f096239446fa497d99e640dc1b887a112fa28ca679c0c70172021c04086ef0d5a40e2519c76d0aa61df418987a1010e02144f686a31466403445088fb0c424172677c9ed0eda0dc43d0903713fa0eec80d495f811a02040128015010a170c1e7895f13da264c4b68a0d13fa0eec0478ebd1be209a451a49ef8d5a265a4afc5c30efe1e5c2a9808d0f42257c4a98989130a0dcc3b684d5132a240444d84f50776260a4afc5c30f521dfc3cb8553011a1df418987a10116030c05c8087010202141b8903712be27bc3b187670d9e25f44b18a0f011e09a46778cf292fb1db4764897c92bf170c81b8371011a1e844fb876d1202226c4af8f0e93df020c04385bd0baa170c81b83710f2e) (ReplayFast.packedGroup 6 0x47c71ec34b1425247e1b787a1123d375e3b68377023e375a719c7a10f3a2e72710c56b0aaa2f5270bc5690ad62eca1d6cb9d06e62b6a06dc535075901e606d80788bb70dc42ed432581c60c92709c05b1f9138462428fc4961f0dcc80840fb8dce2c3a01cc0fb0071062e0e5818a88cb170c23244798b8e11e2707c2d11f6914f626a853c92231224488490b80ba242a6eac5c11ba9286e0ef8a1a822b1b5408a4e0d85ba3cca6f4c6e31bd125160ef89448383077c0e0481f8d8a207a3f8c2d50fe1382e21f843d09c20e8c2894e018cba13726ffc5b70ece0db26f8c02b087933c62518cf09bdb12d43024deb89421ed26f3c76f0f420dbc47c4ddb8ec20d9a441c7911212220a6eac1951a91374e3b08fd28afb046c2be46a38d4626726e8c3870f6d1a263b286889b97189c37186489b8f3cec3654d89862a0da26b3c0eb01451f0625082d90d8e1c7226ec4dd0f8135963c384e70be6151a6b0c5f31e0d354e02881409a9f0ddc1bc8b429a8b171c2874a8b82ce35124f4ca910d222a2a481c9e9120527fe1b682a31fa923ae4f48d9911d6366a4f4c9ff13d125160878944858703941614d4989c216da6a3c1df028534fe33683b8902708444094d15808210341df4d0d8dca18c421986c899e708241224b0f84ee0aba521c2bd01c61ca47cc4a3b9a9e057470d4a358ab615842b38ca6940b28d4505855f140928d62b585591431257e32e895e941b018450683fd08063a3a515c5cd0a2528a626b84f4931308044b6445d819a007c22e8988944f3cc43064a1d8b3a17fa50dc5b30339069e4d583d5136d048e0e78527029500e601c81a702451fce3f9880093f3007c00985c713f1285e3238a0f8ec6144a506c06100be355c1fb8d5c94133cf439547cf8f9e1e42503c7670ec215424ffc407080610247ad49fd840a24724fdc2c120c5119e06680bb08ce1ba426549f98b920f3a4fbc6ed0f5527be3bf879893db007c00986ef079d27a64f4841908363d524f4cf4f083a3d424f3c6250c91278e3b1875d0a991a2e00e80131f0a04ea343c68b0eba1a1a4eec5cd1c3d276623787aa93af137c2e68e9c93ab1e244b849d1886a1b22479c78511e5273e066801f139d26363c3898c939f1bac370843c89bb003c00184dc939301944e489cd8806103c71e49c980ca017c4d6cd4907ee351a4d4c6eb0fe926763bf8794932f1e0c3ca4995928e12dc4a6499389aa13d24c7c98f132628642bb89e4932715842b289ea931f251c49c855d12812636032806109be15324c4c6e30879261606680bb099e1bac264498380ca018c0308e99067a3c02479c06500c61c24345484b909623ca4bfc5c50f5525f6767832c92eb1dfc813497180ca018c312868892df1de428c900c917713548068605113e22ea112c20110ce21b440688d1044a0d2c34d496d857624723e0c7c1047d259e100895f859208fa4accb0f1119218e431887a92af3eec1f749538c5a1b424a5c45f12930e8c21d418981f6069c0c449458b62068a0c5c59f031524f61d887689277042c29f8156926f0f34028864c925f128436183b1087924ae2bf8e1d2076374a492c8db115d23ce494893d023e24c2425c84b12aa046c4b0484b8232045c4d3479780c2054401080d48d571c2431ac7850f69181e3b987908b1f1b7c228458989ce16d4778855088f3138430a861b0b6e037475f434f86f20d3a232c43508f50df6324864700aa3b521a7c6df011e06f647c888508ad047679b88e8822b1bdc31086b8818f05a430640c38b163afa03bc04f0149008e0088081010a1bc44d44011804625fc00889e10eee0d2c1a6899d00ee24da045c8e10ea213da03bc76b1d62021c042803f0466398c4ec832d022604a4097879d0ece1d944ac89cd06f2238448d8907112e01dc34787910ade271a03bc0870106192c32483b50f5213e42dd84d713a10046011897d037a00443bf87950d5a25fc4ee89d5018e02e40408085138e133c25b833d1dca37ac14682911dd6095476840119f3e008c0de89d512fa022c06380b9004a005400889cf0f0620ec2c38795139a40c44e389ef13920f3c26489928023154c01181bd13aa022c06380c30172020401280150106145c3be801103de045403b89cd011a173c2ff89c707da410c0e18e991ac214241fe8e92822b17542eb88b313a101de26a8081010614ac45088a3112a22ac45f8eb709ee13d430389d102260ed42548f65038618d42e889c88023008c0de80c30172257c01181bd13aa25643be85170aa625f43c5897f0116031c01289cd09aa40c44e383ed0022044c7878893113e14b43bf83d50f2a1aac4eb401182b2020404280111c1a36747078339051a384c1c88e108023145c4ea8925018e030c043808100ee0214041811d023e04544ce832f0ece004404781a713921cdc4e885ff0bae2652008cdc11b7e37246e5820507360044425834e837b022c0438021002a020c0fa847912b2273c7cf85890b1e273409d893709aa04640a4853d1c16385c2ea859f0c2e16e44e840339d160ce473840238116008c0fa803308f206f44c68f9f12a6021c0108015010616242c7813b131224bc26a8119029214f47058e170baa167c30b85b9131d06f623c81f5011606f44b38ebd12e209a47cf80b90042005404285890b1e04ec49590430292383c0b18d52837b))))) (q (q (q (ReplayFast.packedGroup 6 0x325e64b8e1720f9325e5d5856f1785263e5558a910ad22a7a441c98f1ca63aec4414c49a2020d9a51ac98f1ca6444c54f8a351939263e64b8c49131d325e64b8ca70ac630f2624c5590ade312287cc3ed0d0d3d5e030805f02f1263e63085571975220e64e855d188906d602f806304c506462e78191222a43e20c8d11921f20f341e285cf131e43e41e385cf036a2a6c2638b67078a11041da8191110607bc2cc87ab0c7e44a4892912d1eae3d6c87d8bf1177a10945ef50fba1f64492441cbd7179a2edc5f18be717ca2eac31d84250eea158c259888308a106d62e781b4a25f15d453450fba1da1a5c87d512d896a12dc5d1512b8af62eaa894d1290aea15745ea51299766449e2af8ba6a24b2f4c5dd8bdd17de2ec421284b116d1364e55285d71b2544860bd9120a247188437b86baa23f1e7c3ce8bdaa19714348658512a2371a5c3498beca2330c5409a832ea21344245348561174d44262bb855d14dd43ee5d18ba722122ea287ac697175943b65f78697175d18ee5d5869717c913f636f8bb88323173c87c8191036b13846ea81950bee43c42dd4191a1f20f341e285cf153606d43bf87ab0c7e18ec4f784fd0ed214242c08f37063a43ec7dd81911f5e446c83841b5a1f20f341e285cf036a263e26f87871e6e263c0c88083070e447a4c7c787153603341c381bb0f5618fc88d41b5a1da07bc87c83c5078e11042e78a9b079a16641c3911921ea263c0da911f86d20dac0429100a1eb1664263834b220a2d9c3b790f5223e0dd447088bd036a1824890c5d52215447e5bf8b6b1722109425a8f56a1db07bc876511d810602141b5511b819625c438e5119870e173c287875f21ee445e3db84a71f5d44563d5863f1339444e2bc855f0aea2a12888c4df1fa90646880802d0322431a550caa10ace15ec6244aa19512158c550510f818217fa2c7c58f198d443625981bca1eb441487a8ccf0bae3302880c31b063a00b287dc0830102070a87cc5cf220243e42e78513070e06d47f8c36b06d202147f850f9a1f643e4885cdd321ed43e62e790f9036a144a884c4b52205441e00c80a0a20b1e7c3ce8ccea20710945b44f3b9e7611ea880c4e1011a37540ca85f70b760e7c21e802b218e3fc63b08ff0a1ff0b3413f50fb870e137c87d4ff1870e3fc41b590fd85b21eda87dc7670ebe0da40ef85ff094e1eda40fc367103e1da287cc75f21ef0e1c3dc50f5991e1dbc66f8c91171e12d41ba8f66a1e70d244a750f1878e43be1d1843ca1db0d2c1a48aaa9e6f0c6c31587688b1f1dbc66b8c89170a3184212837509663cdc2c74b698bae364c7b24b6796ce1b5c36c86d516d143ae25a84b118ad43a625885750c09323e64786d90daa2e42873d0e70dae1b645b550e7971e1b7c64844fd8ebe13f43cc50e58936133a871c4df0b02143284ac79f2129438625a808f08a5323e66f86dd171d2e3667b834e96cf2d9c64786df17192d9e36d86dd16cd3bb626f8eeca11714a445188ac9cb3396484550dd836a067286dc04b013943660a78550a1af0dd456450d58abe15d46254eed8b023bb2869c3751599432e0958598a193173c54d50c786da0da416b827ea18b12c430250bf8aa6244e3b58912a17b1d941b350b78d5e193a85ac62b04521922858c6e90c4a1a8432350ab8aea2e8a853c7890ed1232e2a9850e8cc70ce446c88cb0cc542962e084e100aa014428950598dd24162755ceab04fd426e26b909989aa32d27e4cfc90f213aae3158eaaa12b135c80d50938ad63142848c19d211f009c13f508d8a4e36d2845c3871bb54216468886c871f065c1c785b70ebe1ee2841c90d119a1982840c30f0ef61f2283fc56b17c135f63278649079635f283ec575174941de3578744932f1ab44cb501b8eda406a3acc759065141c63bf87b4a0df1bd43a0506d809a0292835c4d509ed24f61d7893ca0d31b6436b8b32a0cf023c22a50638942035282ec08f1c75416e0478901110e115282cc3b10746415e3578646a0a70f3c3265039809a027a81bc2ff103540c631286a10c9140ae27781990b6d409e24a843ca0430dec1c94ec99d9213ea808c3a9093a10f26edcddb0f712c562ac8b14996f156465b4ff98ac61e427eac7870ed13f2648388ab1ec93f1606084429f6b125430e4f99822a203c7714f518d1e1e4279dc443092a11f2268c60909a21e42799c0870a1a143c1d190be9e63040409c4f298ed61dbc4e048a991520d7a6c9c8ab1b253c5601381a29e070bec15a4ef98462193273bc3b108850eb673b83ac9ddb1e0c2a34eeb87624242773c45b0f553b9610c820b0c913b8e348860698bf15ac2b78c5e9dab1d8c3ae85469da71a5c3c84ecf8c4a3b3a3acc75909ed3b4607a84ce9d9f1a943414e59870e3962766c4b7144d3b2e46b88ef0e553ace17d8eb29d171dec7454ec3896e2eba75dc55f0aea30e2481c02d063a13ac3b448eb920623aa75cc0e3051d3ade7f788ac9d6708c415a446188c21eaa413c36f104d3ac61ea86609d5f239c46c86be9d57082c3264e9d87963a6611c864c9d272cb408f8cb09d17239c46c4e7f8ed61db45e54e7b83a60352714c79d1c5139de1b7837715cd39d656e8373173d39c62b4856b18d5399618183929cbb084416a82849cb31eec3dc87850f81395e3bf87b89cab04040a04e538ad215ac2aa8c4e9ca3) (ReplayFast.packedGroup 6 0x402e023900a85e70c0417980d4a3df172480747998b0a1e628f6c7850e361eda8f5c6ab0e12250c35085df0e7d47a602983cea3cf03d483d51e583f6476a87ec7b705b243f41b5810d0339478e0fd91d4a3c31ba43578648a3bf162c6a251dd8f420dcc4704d098e1634228c1c691230510b621685b4a3b747543db87b923b30e4c8ebc2d31f5547561c5838901a9474e24d87b4a3a3474466f86db1921474636a86d71925473e36587f10d194736040808708f5472e2a691a70a9547263af87610221446637483cb2231039607280a0a38f18a41e28646a38b193c3248629079d470e03991948cfb19f43b451c189ae13e200fc013003e0f3a8dfc1d30345414e3159052a37b0f1c23e51bb878a138c28947058e0a1b2a829c6e920a53c5678a827c9823021c60851878326461a8bfc2cd050143e68bf90f8a0b3416422151b9a0b210f28dbc2cd04f946d61348358862b02f418a41db83b605428d9c20b050546c65488f93152528ee51d816302b6357a8d7c1db020e053a8bbccb522ee3302608c3a300592fde5fb8bfd0ade30425fbc56b17ed2d261ba836f1691414e00c802b20a546b61dd8c609c870dbc72151ab85ae0a128d4d19f16850ebe1d7843a9cff1dbc73f51a789460fba8d2cf830b7542668b690991941063e0c785b6a32b1d148ca873e85431b7c15051a38742466a889c31101212a868898aa097ef15d45fb51a182161da28cfcba104d22fc275aceb50c9146765aa856b16a1466e18b8319005946665ae8b850ad22dd28cbc4e72315465624d84c8a32712642644a8995122a0c2bc8c3c951315cc2b58a88a28f12c43064ebb8baa462a4c7cebb131e451c6534f938dae3e4a094c1290665247e3b7891ea32312cc7af518f863e1da28c6c103020a1da2045c76d0115462e2e285b4a31304242a64d1b9a363b5a8c3c4ef0b6d460e36d89129bff189c37382770d96460c0ca85c51bfe1ecc1b55183873e460a8c2c4b721d630c28c1c6270dce09dc36586cf094210ec1d18ef89d1f13b421e4e8d97a6158c5d845719d1e3a342b8855b189d2d4e536857b17492a562b7857b1529298e8c18b530af6298a8c1c5630ace297a64acc950ade15646234c95992a158c61d51818aae15c4537517f8f121a12747cc9d153e15946224e8d9522155c5514d579d1e355c2018e8c830715340c18546a2fb06542dd517b87420fc28bcc2631e4a09728bbc42518f945d61a58bdaa2e707d40c84eb18dee3ac28b8c387066920ae415829ea27744ec48a516f8bde1eea8b6c4d709b6327287ec38d21fa0d9a7b7c5cf0a1d24964928f6ea2d7188435d5169869a29a28b3cbcd0ac62eaa8b2c3c10a25458e1a68a78970317545c0516182263c3a8afc7090d561cfc2ef873ca2bb17ec3da475b8efa0c3c3ad515b861e1df447350e38b9e438a8acc4b5144d455e26d88e6a2ab04ac2c6850ea2a70dd44704ccd8f3e1e7466651519ff6129c72b4f8980ca3e22741ce8308a1453e2128450a29b0b6413f514b896611428a4c77d0a55451e2bb8c44862b03442644191862a06428a2c5711755450e06982d920592a761a68a9ca283042c0a94315862a408a274c4e91fa940962119024a27f0ed489ec2330c953dfe7bf9132a2771e4c2d251398f3e1e7463f48f7918623da89bc4b50962310a898d131009e070a89ac4db0bae3fa2890c3b5145140c6212811491db0ed480d419192ea0642463c8c711d906460c881951fe30e1c7f8408b8c0a22f444a808a9f07127c21e4e1787763f6a5c0c6f50f692dc6312864a8b1f1ba481842938dd2193a0c8c39f0b1e13f40c88c9705262dc45de8bb317962f7c5f884d71f052dc62c7839f03220a4c64b8b7117020d340f78a70970313f45c08e17069a07bc5344e1789ae385c212834d20df07bc53b45a38b4644842d34b81869a07bc5354b718b1e06441a681ef14d90a4e27e8c97176e2eac5f38bc317ae2cec5f183bb0eee109484a8a291132226c44288db121e114422a879109520a4c31d8f77060e1ba4837458f873e06445b8858f17021e941ba834b16fe2e3c5b58b5d1f27135c21285691c2f0eec2588e169f070eec25884251c2f13d42288c9f910a22625c0c19116e2163c3b7834b21ce44144708901117a226c5c08c59190615a41dd84b11fb6181465a85d518e71e1c87b4b81a1ce1dbc48088b10322135c6398b81110639c43c391371f052e0626b876f212a0eec5c08c6a98e7135c873876f11c222f46488c370ad20c3c84a895d076a3234858878519263d8489c4b819ede44847c1458fa26a33145c0876f069632246308e17198e33547c983bb1f06163c2ea86aa96e30644639819120d22dc41a58c4518ee12c464f857703de2a7a64fcca10ede327c48088b118ee32bc2128f65193a1e1c46191398c0a44de2ea90f6a26b0dd41a58b8498e70dd41a58b7496e331cc36f86d716e131ce63986d916bd41a61a58ca689fb41a427e8b3ea267135c2d251318386039c050512989ae3dba892c01900560f3a662c79f0f3a33125c0cb810dae1b645b24b81990a1b7c5c051198d5e08d43274ebb9d76263a88ac56b0ade15cc5444c9f8f3e1e7464f50fb8dba244a83ec62b045219327c9d1050ede2e146698e1719aa0c3c1ba895c9d7715b42b88c609ca740ec7c94e17998e135c6534c97992e2ecc5f385691795)) (q (ReplayFast.packedGroup 6 0x8fa6dfc3391b7d386e19e8e1a83b7041c0ed520582aa054c05e82e8a40712741d483f492cf195c4b3881d11a61a62112c659044a0f72900c009001e24721d8c3b10b7616dc32591ff87463e0a743c6e91d0d165637185949cd7189473551fd8faa096a8fdc4350e6d47e62df85e90b6d458607f81529f6b07840aa45e78bce3ed42da50fb8b823582857c12f0665412e2eb86089fd7120425d4f5184661ba475a43b18ec616dc2dd83b11f053c0624f843a9ddf1d9c3b0854a9d971d841964703888e1caa330c7030cc13a9e1bd91f09d0f0c1c8254e6b8d4a19226a4c36b03a6479a69ac6a30d6234963e5825c954b3b2c35c4a458be6465a51fc7a106e6289a512c1d3033526de07190ae8fcf015c3f3497b8cea3e3a4b8c4471a2925ae04282d501a917fe244839b07b50866140827d04321b222cac6270d95148e383873e89e326140198947019a0324278897512f625ac4db81ef12ee0ddc29185950dc21c1c3d587b50b8217fa2cac4f112ea25ec4db806300be25c41318a49128e033405d806500c6018435289f3099e28fc25b859492e3251c4ba89b7149200cc4c284f112f625ac0f7897706ee148c3b780cd0176019417082fb13321b743718627144a25c43238a3f076a0f1c4f984cf140212dc1ea8d2b069d28965248947019a02ec03286a51a4a27cc2678a3f096e0f5469545238ede29143ce8a2513321b642918a4911c222f45524d258d1e3b5c25b89f2954b27cc2ae8a31896e1832291c06300be148a512c06300be0bec118825a936f0d2c27849ab8e0e1b2a4d1c5c11a9125ee1a58a2092d725d44c2806100be0074009896a8b2b0f5474a833d1df913c64c284f1134e16542c6c58d1f3d16564d58947133e157427889a70efa261401980cd0176018c02f89c103de25542ca826305f60c1c4bd89bd099e1b741bc8697096e34d448945958aba1a3c3c8890f11861574064801d03de18248a385d50bae268c87b89af0b9a066c27085948f9f0e443a7860889e313c44c2806100be007400987cf133a25ae2c8896a8f9f26ac3be868f12ea251c4d5855509e227043e789b6939f225443845958baa175c2ca49b7935626144a3806100be16444d3916102f126164c28931069a25d44e0498586960d244ba894e9307037c036411d8db604723f7c7610ebe06543f78d908f63108c364452d8d8e10f2095c181154900ce019834b02551496188836f06b5148e18386af04c50d0e359871c8067251c09587870ebe033405d806500c226ac2af8785136e00cc2ea85d7135e0d0c26a85230a42269c2e085b50f56108c4e789bd1f3226e421a89a3099a12d474a43438f0e26ac4a380330bae26bc3c289b70256157c3c5877100ca018c4cf869520260f544868905119a227c296833d1dfe19942c886210b8226e40d3c6e30f5500ce09589470f0e019403180610066069c7808e6b1ccd069e3c38785034e267a019c785136e26ac2af876b0ee201844c1865d0cb21e444828033067a3a9c3d783391d0d00ce3c289b70cb619743b887ad0f6200cc2928345068634943e440338f621eb43c289b70cba018c03080329307019403089830f620cf419c8e808b2b16dc4d7412b82561dfc4e0412b944a1e1c095877f0b2a28843cc8a130ee2251c4c28a309cd71ec470dc33b1ddd165651087991426018400e8013129e04fc2ca81490236386a4c2c4d5130a3c3c449889f14730cf42964a31944a04ac3bf878714421e6403280630b223bfa512c77f0f0e28843c28a3f07aa27ca4c2c11f08bb07bc4bb412b8f0e28943b78947019a03243bf8785144227cc51f90f30aba0f5409589830bfe1ec42e081ef12ee0ddc3d589f3128e01944c28393060e292425b8d2b12d104ae3bf875f019200742ea85d7145a17042da85b70f56273c22e8e590a2604ac0cd4a25928e1b4c3bf8785144227cc51f83d5144a260c2eb8a191459289636980cd019217fc50cc5c10f55282e00e801312d526ce08f84fa928f25d451c89471cd525ae8fe8178928f25d451c89b314621dcc4b58a1900ca01841a68947146e408c3b3854d0aa6160c8fd8a0b120e22544f58a2509ae3fac27b4a378ec2408a4f5c78700ca01844eac4e70be615424e9c23304b526ce352896b13aa28624b5c96b00c6017c8fc8975069628e24c8c7a106221f224b5cf5113d605244a3868f12ea28e43ba851700c6017c12d834b136604a41998fbd060e0bec4b5812f13a628dc4c88379140a1e8487d4f5192ea28e41a58233136527ae4ba8a391ea225d451c8e6b13d605d473151fb92ea28e4031805f20a21e424f5c975147227ac7a8c34d128d27ae4f5897514721dd428b806300c2017c0bc811323f6282c50284d509ee226c48783391d0a0e447a88262a3fb07bc0a051fb80c2017c0bc8975147204bc735c34b136527ae030806500c6399c02f8d51019a02ec4f5840908060f547378e6b14621aa426751f9a09e26ca814d0290f2147de3838de8a3eb1bb4181873ea3e7027c15a51f185c20e4a8c3c92104ee42f2490c6e712411e6628b8a051426155451c4325857e0c923c1c7830f311c163708704a2fb17148be51558b9e455274ec6f31d3937f63778dfc88cb1b942324efb8b8a461a6eec5c11df525763ce895c88ef01fc6ee447588ee1ea423a4819881e00dc03547d790321f5c0348003047d) (q (ReplayFast.packedGroup 6 0x1bf435986b71b5e12ee2d98fce87a7029c32b89fb103a216c1e986b7097636ba2a7c065094607940768f2c87a71c8c32b82bb0df5001e3918657057607fc03e807b000e36946cf83d3047e0d9416b8287103a0a0442d86b30df907fe15d805b123a1fac17681ff040a22dc1438da50dfa3c6440286b306c2431a25dc1c5016612ec25486770a7f0ea424e80650e46195c37a82bb1e5a36944fd881d2082216c3e886fd0d66404422c8dab08d634ec29f86be89771c8c32b80b3038a0aec6d88f8d1b5a019424e83a90976153c6d488891e5a36944fd881d1122216c4db86fd088a1acc21e454f83a207246da85b31b3d12ee1d4849d0e46153c22184450d6612ec74f88b7111d2226170823b01da1a3c131487f80fe120485046bf867a36721cec0e30ff236c219fc3451b390a3e241833f11c621dc830888907ba26dc1ca800f072e11141478daa867f0afc39284830e010a3e24f8087057e1c94241921b1f0616cc3598d9f0392071c6d48d9d051e368c32e86fd067e08fa147c061038a3e346db82db01aa03b44728d3a8517002415f872501c6120c02e87ed051e216c37f839b072e0e7400480e3090601746738ce90dae115443f888511aa23e435f828b05d949561ee90ad92ce21b2805c8b70e013e3639282bf0caa120c7c68fcd91c61c027c6c7250caa100446786989cc3369c39280e3080623946db8e611f1721b43ec8f27000a01b2730c65512cf234434c48e5857e038c2018e011b461c94241824b1b4200d403687d10fb221dc82682eb050e0a246d288130d661bfa0f0c1e111ca05540a78533002e36cc1ff84071b623e2c69d48e591ca05b469d48e5880e1a9e0b78db288e30814238895f1b5911c610282c904ae3684144823f0ca23bc46d786b708e236c47c68029219911c639284708bc30b2c24383ed07de145c2a185370ca236d46d981d10e02384445a88e48a7f36e407887fd092e3e3428b85430a6e19446da8db3092614fc6d482cb03a21c0447288b50bc2180426784c90d4e27740b6898e8a7f1ff429f849712ce19c408490cc92cf36e40f080f1092e01847968da5058a1ff42a18db5092614dc6d98f8d0ca214fc7e18db7055a035416d8da321f20814316823f103a216c37e86b71b5e3f34808810708b2402c6d58da10822259a71ac2ad0e421c8c6d88da705a223fa0c3c48701c21c940c38070983b42b42a84a99953236142018f4695330fdc1fe8d9695131e7460e498f931e2a2488a857b0aea2a62716c4df24a9388e7118e2d051238d26e1c5350a5e1da22a0c53b0a824062238c0e308e136f66de82910512370a6decdbd051a398294eccf304c92986530929d157e046c55b529d822e046459a4a6194c2293408f8a5c831f17140c74c1d8f3e1e8460e4e4b9e7e3902227c44f1c96112c6d8444f889e111c6d7495981c225647f5529b80a605027f5c4471fd53cbe1628f2e86db0db40ee8366a533077c2d5819ea52f04340cd52958ede0d3a949c45b0b52486a853c4df214d097e2c7824504bd4a4625a860ca51f0dd4047811f0365473637791cca51b135c08c84f6a39b17341e391cc9b2b365458740818102021419b528b8b8e2a6a4a9c087010a254a754c7610eca1a0a011cea90045490617d9240a07b1b5475e8a4682ff023c22b417d82fa05fc81e42ad855a4a269449284855b0ab4945838700210ab60408085223a0ab4008528b810202141565289870e0bec00846898ec21a22943c4df0afe1532942d11d0ffe0042941c84d0a493aa604280831d5142a648590a9031549163c2862d24894a0627385bc9afb1bbc6be527f805600a418f527d8dde191a8adc6d70f3a1dbc26d842522b6236435c4a0f8b9a0f1c5078dfca4f71e7436b88e0a4f300a42768737241e16d293bc627005209dc18e8921007e0db4250819908753a6637883cd1d3103ee13b80fb056603a404f52758c5608ac6fe52738be63602938c76b0d221132937c37911c149b655584b5152510be21786c8a4d720bc0085269894216d2933c5b31f5d20de41b85a4a4cb026c54952638ade15cc534446988d2188a930c5fb0a71497e592811f194d28165028a20a4bb2c4c08d8adea4b7053c92cc0270489495e386873ea4ab0ee42a8525384d20d7a8ecc1d903a6442a8a8c38722a2395c8ec8ffa8e071bdc3818114a4a312cc76b524f8a621f92926c5a90f55492e1c38392a4931cdc6a385b4a48f085c13f52458e1e1a0a921c04b0149490611886f1056948fe11886f10c9148f607681fca3d717341e3850c8d431c2435086e923d61cf28ebc4a723ad48ee3c385fd0f7148e6253849f06453ac63498eb0a413037c3949208a46f421c8444fdf8eea175c7ef48638b7e172c0ce43bf8f520ac2072c399084e218c1df40438086039291ac0530a193fd64c984d51fe948ce26d8848a4631b9c13b836b06ce1d940868a1b0d9d48be3b6876f14d91c163168704a45b173c2894e0189223802915c71d094e1ee2914c2d90509489e24b83f2a44b1abc6e55223a3aa1ee2910c0f50c39487e3b688e080d700d4035521d842e09f290dc49f129148662ce819ca42f41341735215842e2012843d08705cd43be24a90eea427023c532521186260d6a907c1df0335078e0f18154a41b0f14016426b84060a24135520b9b4e368404a8da4a4130ae417752078402) (ReplayFast.packedGroup 6 0x23441128db90e42195434c422581a200d420d81c50fa2219416784a1094e36bc6da90970bfe146c2938651044905b616e8251049e092c3378d3b1b4e368401a816d1b5a100c0e287d120ea0e5c06881da872f369c16e871d0d6609b43e58da482db00d433784a9094a3e3c0b68dab0d66103c0e287d120ea21741368da50f8236bc22784810732109a174c24f1b4d05b616e84a50e39038e12682511b4e3e346db400985d200246d480ed067605b2049c33b1b51011e6d182df00830ce46d440158672368a004c01505b6075c076805f049209341288da11b4e36dc15680e301aa36b4023849b1b62010400488f4808f0ab402f8db9012619543918db109b23e9c24a8db51b6636bc3c784050a3617fc842869c802b0b6c0eb805f002a011c0248da11b5609341288da71b6e038c6d68397008236c48f38db90e460fea071c05f01da075c15682db01aa125c6d884a51b721c8424e8daf094636d423f868f049a369c3a180e30d3e36cc3f18dab08ea3cfc2068c348d3f1e3c20b8603097a2234467869e901b3bc46d747d3882a18561f783a11b55178615686590cae36b47ce8db885d303b46d1833d02db3674866816d05d10fa66dc8725090e038c32882b701a60fa46ce8059039a0d146d182d51b4a402c7f243e987d217822f2c07d040a25b225dc2cf05a2368c1a28da8873b1c9475c42239b72034c05f84870922124c2468db11b5a36d46d783e9044618b43828dc70bca133a111c5f31f9d032e6ce81cf1b6a071c6cf80b30ca236cc1a28da905a2369c16f8db90f12034c06580c50a9a0fa411184bb1b5e1adc30a8da1041e00b408686711b6e0e741e9841d1a75088e13387130b2901ae3288db3056e012402a8d3b1b42057c070841900d61f4482082231b4a0b549038da2844736843288d150486368a101c20301da34ea101c2030cfe36b43378db701ae00d4204806d0fa603cc4068da70512088a846c5271fd71ecc6da4fcd82ae04248d04d1584060b0411f4a43829e36724b8c2b9051248da05bc5170a4e02da153c1cf039636746cf82a71117076c69d486190ca1fdc3e58dad0ca219bc1f084091b6d1fee2a18db48f2f1acc142400d801a003c0a587fb047d002e435886d1f7e40cc0a5800b047d184620184071b6218446d942eb867a368a145c7250f6636e2058c2bb01c6129c2508db5016236ba0b8c1711b6502c603f848300ba1b1c058906110d2073c0e58d9d054e367a058c39b01620f7432c8db683b71b1c02e8da701c600d403687d110ca076c6d182bb111236e425384a11b6a36bc7e585ff039e072c28b8d9d1e42367a0edc6c71b4e038c01a806d0fb622443e8886503b619447308db9094e12846da8daf0bfe149c28d82259b3a36cc0b7925a83b711fc07190971b5e12846dc8725051612f20bbc0350a8902de0ab8d9c81630e6c24485ff07ba02c46dc865d04a2368a058c517016205dc6ce81d5016d05de28b80ed0a3e149c6d98db502ee1f8c30990cf1f5e164c2e78ea2816f05b40aa40b18a2e03442538db50a36149c6d98d9d02ee054400b8fa880830e5c3638483055a024c0588da701c61ca492a86591b460b7402083db016e12846d78feb111625c205bc0ed00be35e406a8d9d03b24232020c041072e219c43089711a2a36bc222886f0fb621b446886c7038a34ec04980b10942369c39480b70d310716070806c816f19546dc86591b460b74031886f0fb64184156848300ba038c23582eb1a7603b406a81c503ae21a415e8da8816300246d987e31b560e5c363848304a636840208225049a368a049c0091b661f8c6d583971b721c841fd4009855a03b4363805f090601740498009001e0e6c6d780b7016212840ed86591b460b7406a81c503b2075c6da8da90c06290c8778da683b703b4363805f09060f8428b851f0a3636746da81d502da076c3cb91d709e6367c16e8da71b5207246d180e312d902de36384831b72195405b83e10a2e147c28d8d9d1b6a05b40f140b78e42195443688d1016d024e3638fcd1b721954793872110da23440494fcd81da1b1c24180b107ba0f6c32c85170a3e146c6d18d9d1b6a0b740ea816d094e1e5a058c2ad01da1b1c02f848310da4184819888d016243bc6d38fcd1fa143be076805f05a6383c6bc8da9215b0cec6ce40b1a0c22234436903310d622d43638483094e36d428d86031fa2369c1298da1049a368c32c8201047e02c47084fd181c61ca425e4fcd8c0636d40ec80d5056e0b6416e8da51b46081432c823e8d8f100c1ff83f711ea34ea2eec2d909421b1c3e0843d087e00ac2d689f704fd0bae328807b1b3e01fc6d7807d1b4a3e3432c8db91b46128436387c1087e204c2d689f6851f0a24175428b8806124447e909707c20a2c6d785dd051e36d21fdc6551b560fec8568f269f0719541cd86b712223f4443d85270a3641846ce8db31e4e0fec2048dab1a7605c485d49fd80fa27f2472c2571b6e23941fd840511eb36ac3f18db291cb095c6db87230592124432e8fcd0cba1244830881707ba238e007895e911f3e346db888904ae34ea444c0e30592100c70046fb88b243ba30ac28911e9153e22c8daa873b1bd434782e10946153c00380e31b6218541ce8f630dd61cfa2a7c4a303ca1c8c32b82bb0a9e367c0e38d9d0a8605b4090454f8a9e36944fd881d10b6)))) (q (q (ReplayFast.packedGroup 6 0x3a7c06980bf05ae001c6d28db7040a11c44af8d3b01be36b20b8c0af01a602fc0838d9f021604240568029003a008405380b3039607246da8da909e6002416d8db91a76368c06f8dad1c02101c6d9853302de078a06fc5e107a6150c6db866907e902be0838d9f0052037c0c58dad015e072c6f08db4815f008400e85e101be035433b81711b720e5c6d38725090e035c17e8da9015e368c0838d9f00f607840ff42c58a861ff20f0c18b1b5a037c01484aa831705c46dc8021003a178406f80d5015e368c05680d7001219dc3638e011a7505c6010801d0bc2037c06a80d705fa36a40578da300b6041c6cf807b0216042405680f90052009c3d787b30ed236d40e581711b5e122c7e5859f0fd21fb441a9045116a21f40c585e306a2145c0f082851b4a27f4328871d0e3e3fb41778da683c31acc316842b0d3a0e6c6d641718d8619ea06fc0af1b46037c0f08da5040a11fc0838d9f00f6042c05681711b5a128c24e84a51b6a16f46d78db90396167c35b891d1bd2195c6db8e630d622f6c1a58cce82e30b146d880af1b46037c0f08da5040a11fc02d81071b3e01ec05680f919ce33a40b88db9094e12846da8daf0396167c363839b0fd221a43f6891d208a418443e865b0cbe062c2ff842b06a60d5c29086b51ef905c6102847f020e367c056801712be197440e89fd10de072c0b88db50736127c6d742c581be07846d2847f01820bf46d480af1b46041c6cf80ad0042125c25784991b5a36e46da865d039627f206fc2fd1b52002469d80df0722369a0f0c47f015e368c0838d9f015a07840e58db5094e128c24c80091b7236b46d88d3b0cba1b1c26e41e188fe02bc6d1805b020e367c03d80ad002e1fa43f588690fda4114819906110fa0b146dc81e1093a12546d68db10cba238c0b8c47f01820f7447e83ff1a7605c482141e1820e367c03d80ad08fe02bc6d1805b0fd241143f6887d058a36e4434906105fa36a407c80271b5e37a41428351031636d42518dad0cba0e6c0f083dc858b11fc07c8027094a129c2508dad1b6a36bc2cf818b07360b1233dc443087a170c2db46798d8610163d687688613007401085e101ae038406a849b1b610bf60578014842b12440718d3b1cc2100c12787c70caa36da057c10b0212009c12280af1b5a05de33d86810ed102be0858109004e09141608db90ca2041c6cf80ad07a208540048d3b05fa02bc0e58db5093e12646d78db102ee398217ec49101f2009c07080df1b62369c24a8499049e36bc6da8db70736167c20483dd1f06219c6d2903f10f2062c162c42b06a21e5a057c2c1001234ec6dc849100ba194403d80af05890b2e826853e842b042c0848027048a0b046dc801d0042178406a82151a76038c0788db0842b008400e85e101aa035c0858109004e09141608db90922017432881071b3e01ec05680af042a0b163e39047081200d48d042a38496368210ac021003a178406a81cb1b6a19dc7d58e60815f0b046dc84910ca201ec2f0815902aa1e243b4866b1b6e10243e381cb1b6a14cc10a40ad856e02bc1518db9004e02b4387824482ef36b412282470ca242141278da11a7605dc6db42a3857e369c15180af015a0adc0138245049e4912151c0ad058a0a8c6dc42c5804e3832151c021056e00742f082a31b5e127406a82bf060a369a151c0ad084600a41518db90cfe0ee2151c0af04071bd46f440af815a0adc07c801d004217840578db905960b1415f8da91b4a369c72e881306ca0d441518d9f1b42093c17e824d1b6e035469d8405006a36c420d8225038a36b43e884a3093a430c6da818b1b5d02be05682b7004e091438c80ad056e007401080270bc2035405782851b4a0ae46d3830904060fea184c3090e3902be01082b7003a02b40148017004e440405782c7848a0b0633c867c815f00a4010801d002e44041a880ad056e03e4013810b09de043c6ce84431b3e36bc12286510cfe36b41b490a91fd502b600e80211b460b1c15d8da91b4e383c6d182c91b7212846d784a51b5a0e6c2538db50582369415d8da7058e36a405780ad056e03e4013871504fe0a14151835106ca36846cf8201031620043e280351b8d1a7e3d786c50ed109463da875d0d9108560b48db284271a7c2a08db5042608546e18db3042200ac1f78db91b4a12746d786d10d6e24ec1288d3a9277180c20c816518b91a7e01583f0847f195c164823f103a216c34f462f8c5e194437a802b004e178407092371b3a055c0a7893b07d61e240ac8217041e406487c8da51b42368c12c8d3b240e345291bc33d0482368a903d0410fa242228d0cda1049636da877c3052139433624382cb10d141ee169907aa10b09641268686a01736dc1128da09f9f145c1f640e181c2371a7d3c01b20853e7610b82849d73034405e84ce9d3f037c6e3c0091a7514fe15f853e8bc307542f08d9c92db36ac7c88dac91eb171c28948cf82ba36723e0c491092612346d68db5249e36ba1f0c52707c117860eb80928a7f1c8c17743d380ca0ab406a8f2d056e0b6c1688da51b46369c03e82050bc208fc06f896d103a0f4c42d841b1d3e36c435b853f1b5d1a7e164847f0e011a7625283f4880b0ab405482b701ee427447f849b092a36b46dc8daf0caa093469d824702ee36821fdc2471b410e5e0798d78844b00d420d81c50fb2) (ReplayFast.packedGroup 6 0x21bc3ed8071058b05640a740b185c2034c2f080b111150a9e1708db9094236bc2538db50d8e0e6c03f805d01c211fc00385e1041208446d08da505720a9c160c86920c202dc1ed42a781a6178415342a99b4e1ca474f84a5093a36e46d78245041208446d08f351b4906fe20d805700fe0afc23f839d0fce3cfc01783a11f75057e02d8db5090a03841238da1006a057c252849d1b7236bc1278db708361c8403689590fb636ac44883a1097a180c6d983f10a5e14d480c824480b7128c02d815f855a0a2a02dcf1f1b66106425180571b4e06fc1fa85430a8236740af805b20e6091407082db05aa0b746d48da51b72073403e90cc837f0e846d58037075236bc78f8db30832128c070806d12b21c946dc82dd037d0a2e2f090ee84db3a7c00385e120e601c40ac814f02bd09ae1d08e9f1fa212f46db87251a7e36e20f0cdab006e10641458959101906fe3ed88910fa221742408f8f1b563cfc01b8959073226dc213871f068636e2091c407082625b207ccf911b55003e313864c801b00346db84a90cee003a055c64304b5003e6d3873509361784055800f014e03540428da501f2368c3378ebd0e3903e66d9800f0e6a126c07c89fb0ca20ce419e871d1b52367475e834081f30aec74f8817208220e43e882e70512368412b8d3b02d201c420984071b5636b41d08d3e81571cd424d90d0801b36dc006866f1b46178419e8d9d00c20ab402340a989961724267400d801a029e030806300cf0bac6ce400d8552178475e80468017001c2f085170a361a9c0a84001855a3a7c6d380e11b621784033810b11fe36b46ce80010a4e36d4859806305d500064678d9d055a3a7c6d380e11b621784033810b11fe36b420480ab014e02a40008db52166018c6d18659001a002c1ee4001919e36741568e9f1b4e03846d885e100ce042c47f8dad081202ac00080f907c2018c32c8da280031024435886f1f7e1f6c091800100dd043e1568e9f1b4e03846d885e100ce042c06b83911b520ce46d1806320f642cc3dd410b9a763a7c6d382cf1b460b4c6dc8657059a36944fd881d11a6043c0c9816f0215064e00385e1029d043e6ce8e9f0976369a085cdb30f1e107434d40f98bc2035c0708db1055a3a7c6d3907b1b7223fc06a8dad092a024c1cd8dae81c7259c3ec40afa0ea038c0578da481c7123404287cb05b6018c43285e10ca219d433586731b5a0e6c1f183dd0a2e3f346ce890b1b6a1b1c08540af8d6e0ba413682a2815b068c6cf409388123c9a02cc5e100c625ac6d287d110ee0ab406a909d05ba369c6dc8723091a3cba023c0f720f5001e01480af1b5a024c6cf810d021e001c23f8491091e12246dc8db51b5e16cc33c8442800f001c6ce82eb01c60b546d2807d015a0b3c6d38e9f000e367402c82db1b5207343f6887d05ba36e406980471b6a024c6cf80af1b5a03e428b851f1b66184c10a8faf1b5e167448840f9801234ec07182cf1b4e3a7c0038d9d05b636a40e682d51b4a01f416e80d3017e011c6da80931b3e02b407c85e1104205640af90cf0c26064c0df40e38126367c087810d004e038c1638db881c7078402380e31b6909260ae807081c7038c69d80af1b5a00740108e61048e093c8058faa81c702bc0718dac842b127c93341e1808e36d400e8021021713646d840478126367c2ea8047004e042c6d182db048a043c08682c10c6905de1278db682970e446d441218cba041e3ee920107c5024e0038d9d05d6001c6ce810705b6024a083d25902f6011c16d814b000e36740e3807b015e36b402c80ad024236e408380090922092c69d88c51b421f440ae9088824305dc6d8804705b6007401085e1093604820bbc17b008e0b6c0a58651000e36740e3807b015e36b402c80ad090608543f68db910de19bc6db840107c23faa0a5c0af000e3a7c1848da7049e041a090c67701a9041e8e48ea90d061d8c08840af815e011e0238da8815f001c6ce8059020e02bc0858da30242367c0e380ad00f619d46db867f1b72090c3408651003a00842f08e35029505c624b8db082971ed438084a310b6035406b87ec8243043408781768217001c35f41079b8e001c6ce815d020e02ac059847f015e19440038d9d015a03e4014807107da145c0a58fbf0fae368c33f86751b7236dc3e081e0820f00a423f80f90166001c6ce87d120923f3c0a540df9b523cb46d240af80520fbc0038d9d004e034c12282ea80b73a7c0384047a15a001e05780071b72003e16e8046800f02bc0038da7059e368c1688040800f003c6d680071b4602bc069802904860fba007c1071b3e02bc0038da305b636a416a8da506aa05c474f807b015a003c69d805709220e043f4400f820e367c05780071b460b6c6d482d51b4a0d5474f826b04923682003ce9f02e202bc06981071b3e01ec0568029000e36d4249800f1a76016c6d684ab1d3e27f46d282d70081016e74f865d131223946d0400f82e2016c0838d9f00f602b443490610fd640cc2f080df1b5a19744af800f00060f8c823851702b2055206fc171020e367c03d80ad015e034c08581090052178406f81c90ce204846db853703c310746d941c9a1421f9c328818b806e185206fc029029a0fb2003c029000e121c2488db1058a36b2003c05b1d3e05c405781071b3e01ec0858109015a00a43f590330082)) (q (ReplayFast.packedGroup 6 0x36bc04384f280df17840028dad00ca01646dc848d1b5e415423f803b1b46002c19f8da91e5a088c3f24059802a36d401d8da300160cfc6d480051b5a019415684f2802b00ec6d1800b067e36a40028dad00ca17842428493091636c46dc8daf05be4152005c0051b5a00ec6d180070bc2055c2a18db5090a124c6d88db9055a12bc0204005800e178400580b3002a001428b8156801700ec6d1800b1b62016400082bb001234ec74f80070bc213742038db301c600ec175406d800e17840ac81471485019e0b7815080b3197402c4005802a01840338489091e36bc0028db480cf002c6d880010076368c15d8e9f020e048402cc659001a36e2002c00b1b6212640048d3b0bc2415400283fd0c22153c2644005801636c4000803b1b460aec0048d3b1d3e38046dc800d05b219646d289fb103a410443787d107be00144c140158076019a005c3d1000200ec6d182bb001234ec74f85e11112002c20184831b7200546d2808505b203540308d9d00b2249c02b88c508da1f440a4807080b307340368da8802b00ec6d180091a7600044448db907a2002c00a8da905be01640368d9d0682020c6cf81cb1fd501b60e78fea80b300ec6d1807d0906002469d840300020aec74f8057000e1784462846d0fa2145c0388159029205446ce4015802a00ee0048d3b00023a7c05782b705ba36e416a8da5007636c402c8dad080601b46d08f8d1b6e190c6d580370012024c69d4059807636c405782d51b4a0b746dc80d3001234ec02c897b0cea36ac778806f1b5d01660578001007636c416a8da5056e3a7c0048d3b1b6e106c03682431b423bc402c409381261f64826832480db00d4144908700d900ee05782d51b4a0b746dc80011d3e002469d80951b6e1c8c0588da10076039435986b7107236bc83986fb08d636aa058c001015e02546db8059001234ec16e8db91d3e090c7788dad0a7e10248268f8a80b3082400080091a7602bc16a8da505ba36e406980c500c6001c6d786b700b211ac6d58055005a0e841d38dad0da2102432a824318c5025605782d51b4a0b746dc8001016236b433a8ef11b5e1adc1258da51d3e02546d040b1815e0b5416e80b1016e36bc2ca86fa816f02bc16a8da505ba36e435b80b100023a7c1708643241502c605782d51b4a0adc00080091a7636ac01b83fd1d3e002469d824b00da36843ec8289242d029e05387050df502be03185e1016236c482a8daf016e02bc6d640b7816236c403185e1092e02da057c0b11b62018c2f080af1b6a126405bc2ad01a902be0588db10002002469d80070bc202bc2048407001a36cc6dc80b7039e038e6ce816f029d02de15f839b091201fc74f80091a76015c00385e110d2418407180b707c5038e15f8e9f00fe002469d80570fda21f43df883501c30afc30d82ef0e3e1bdc2638445084d02be244807f016236c403180011d3e002469d80e11b6e00346dc82bf015e1f9c01a82a2815f002469d80070bc207440e78da91b3a02bc0a787d102b201c2070c0011d3e002469d85e1055a035424d8db905963e2a058c06300020b842f080e11b6e0ab406a80b1055236b47c682a7048902c60048d3b1b6e000474f80070bc2038c6d6867f094612741f58db91b6a36bc1208157016206fa071c651001234ec00087291d3e3e346dc84a10e2236bc84b886d209a48241788da5050e204a070c0e11b5a0004170824b1b42002469d803501261f648268e611b723a7c0b6871f01ca038c6d240e585720a3a071c06300020b840048d3b0bc2076c4b540e18cea0384109824481c319d42f084a5008d02c60e78d9c800300046d340a788b2132a049c403038900060008da30672052a037c6b70952123401b840f089e0392023c06501aa00941f7400182ee002469d85e1055a0004328806f1b46018c14582471b42024c6d686551b72011c1124093859e002469d815f02e101be00082ad0bc2195c32c8db91b5a0b4c7c44001814e02c46dc82ad0d1e002469d85e1021e00046d186870402428c06a8da502160b4403e89fb1b52205c82087d100de01c40ac8193067d01be0048d3b082a10746d58db319e21f047098db48003043c0588db9055a002469d80070bc242740718dad081203846d884951b5e0e6c049886f0fb6091c6d08035047e01bc162800081c3038411f83fa81c70b3c15680070bc223fc1f38db101c600bc3178fba81c7002469d82cf055a178447f8db108361c8407181c4821f0ab40048d3b0bc2062c6d1828b059e091c6d0810f047e36b447f815f1b6108fe0048d3b006a15146d78495044b08946d8418b816236e415680091a7617841648201214603546d2810b13f641043e8818b1b5a1244160418b801234ec3e980091a76062c036420185920ab40048d3b0bc2034c23f810f058236b447f84a3093a36c46da8daf0e42106c43f823f039607441028d9f1b5236941b28f7504023682160c40909b9043e004810f1a7502c615680091a76178402382d31b620354070847f094a12842538dad1b5e36d484b807f10da41848198545006a36841238da31c2627ec6d48da50e2a3dd41b2836113fd01763fd8d9c801736b46d1800b1b4208040588db912be205c41c832480170aec02e80e108fe001c2f0888f1b7212842538daf1b6a01fc1cd86c70582001c2f081cf1b3a00240058d3b0bfe) (q (ReplayFast.packedGroup 6 0x39ca07ec0fd07d9061607380a282ef11f42e1844308e905c63c287b882db125421d415f80a201340e1415b84d201720abc56307aa420c80941518d7616841ac414b86e636520a3c1010339048e025809e82431c1c0dd410fa30a43ac640410b8d9e0acc250894a820f12c4741914681f31b944e840f3805609f414182d91a1903962b5891281c71b9c13b82b281c312d439540df90c61eaa06bc7070f6d032e17b9256818b1bb418187448173192c3b28330816f099c1ac40b58ed61132059c6f3056902c6014801b027102be0568b09022e2f02056c11902362b52053c08700c60b748314095810e127c7d14093965a045c5f9407f80fe38640b18d5c80ff056c0ae8d4c80fb023c70140719532103c6c6406f97d21a445f7406d89be47aa035c5831c3d01a61bc86df20b5019e1bc86df20b9017636a912280b71bdc349872a80b31bc432640579b960ec2020c6dd0f4d00ee2e790ca806f0dc45cc40358dce09dc367402f886a0f5a00ac09d017e03ac7f0827e801b03ac04e400b83a63c54803810121b900263cf876d1efd001e37882311cd5001651d816102d22a2a001c2df1f650006001800101e6369c15e8da90572369415f8db90576368c05a80051b3a002469d80071b5a002c3e8908d10c1002e0008677001234ec0798da7000e36b420180051b3a035c124400780060ae46d282bf1b720aec3fb8da2800700146ce8001000619dc17580071b5a002469d8485090e36d46dc867f00b5001e00084830ced000e0028d9d001234ec0ae80010cee003400a87d911a200146ce81c71b3e002c01d8da30006369c06b80bf001234ec003802f1b4a25c46d08cf3049619446db872908361a62017c1f31f6d0036005803b1b4601040018da70002035c0048d3b00ae411c0178037006a00346d54041800e178403e807f00f636946d78d9f04220d9478c8e5d03461b9c2d687aa8077001435f4015800200146ce8677039e36d406b80091a7620640388dab0d8e10646d68cf11b6500366d08209000202fc05d80b9001234ec00382450ca200b460883a11b5e092c6d689171b6d002e6d490ad000b000400385e103ee053a001c0f30003002469d80070bc200040028dad001a36c40018015094612946da8db9039e367401d800b00ce36cc20c8603030d002e00180051b5a00542518db5039e36741f5800a8077000c0028dad002a128c6da81cf1b3a002469d80070bc205640b481510a6e36ca00ac03b1b461afc00a80070bc2055a00ac00d1b6200146d68065001234ec000803b1b463a7c2f080411b523cb46d280590ca227ec82087d1002a14dc6d981690f3500560048d3b0076368c0068db10bc200146d68065008236a47968da500b219444fd90410fa200546d580031b3a071c0e78d9f1b6a020c29d853101aa01ac0654059808236a4001800d1b6200146d680091a7600040058d9d039e36d42988db31f1e0782005c00d1b62002c0028dad00023a7c0048d3b0a6e150c6d98db50832180c778826d1b5e223425c826b1e7d010600180051b5a07340e8805c800700346d8800b000a36b403280010076368c15d80091a763a7c2f080591b4a000c6d58037081e1f9c03f8daf093a3cb40204003800a36b41d080591b4a02140068db1000a36b403280010bc2000c1f78f2d01aa0fb46d482d907d1000e0068db1001600146d680010076368c74f84a5093a36e46d7872500fe01a41f88651000607fc6d440698a2e000401d8da305763a7c0048d3b00ae002c0028dad093a36bc03f87ed10b622e40068db1094a36e439282ed050e128c6da80d300b2369470886ff1b661acc2978535248d01660068db1001600146d680010076368c15d80091a763a7c02b807d13fa3f944348651116e41cc00a8dab07423bc41dc8daf1b721adc7b64015806e103c0e2400d801600146d68065000200ec6d182bb001234ec74f80570bc2125c00a800d055a035416c8da500fa016443489fd20e6194423580f880b300540028dad00ca125c2f082ad01aa0b7c02c4015800a36b40048d3b00023a7c04980950ca23e446d58037002a21ec839806d00d100560028dad092e025432883ef072a00546d78db90bc2019404980591e5a369435b806f1b6e002c2138445099635c439c8618812b00546d78db9000a36b424b85e100ca024c02c8f2d1b4a1adc01d8da3040a002c00082bb000e27ec40a881d20ca21e442d82710dfa0d4438f84cb088a10a42ce81850159024e00a8daf00fe00146d6849700160194000803b1b460aec74f85e1012627f400180de8127000401d8da305763a7c00a8daf00fe002469d805700161fb443e8db90f7e20d40028dad092e072432883ef02460e540708db28007002c000803b1b460aec0048d3b1d3e015c00385e1123a000c1a29047058a3672037c0151b5e36e40028dad092e002c000803b1b460aec0048d3b1d3e015c2f087230cae0f4c23b80599b5207340e88d9d1b6a14744a187f8802b00ec0028dad002a36a41d484971b461f947e183451b3a150c3de4015800a36b41d48497001601940048d3b000200ec6d18e9f0bc23cb46d287fd1de2194405389fb0bca36ac82080370fa2260c2098db30a6e493c6ce81cf1b69002e0028dad001636c402c806f1b721234406400b802a36d401d8da300160cfc6d480051b5a019424384811b72) (ReplayFast.packedGroup 6 0x1c60388a99080e0ffc1fc8d8280e301c415984130816362a159cf43083235fa038c0711e890aa62e28ee8854b1bc402242019f0e06420abc5c31ac101be4dc89bb05522fc403791511c6501be5d782d5177208042ea806f17a20aec53b814905522fc472b8fb50efe43dc5ce82b317c6175c5ed815717de12d436d82c7054a131c56d8d01147d0aee1598be300de2f4416a8bb90402175c5ed82a917e21dfc2ea90f71cae055c5f786db05a60eb41528bae84030acc5f1815717de12d416382a917e201bc5e88605117a22541008a770b1a0aec5e3420182ae2fbc1548bf105a20acc5f1815717de12d4163860511821f3445f88a3117a1b6c1548bf10efe01bc5e880e10dea1edc1c38fe9173a1d2c26d91dd17b6080456d42c78552258c5f8420185522fc41598be302ae2fbc3bf89b91376038437a82010f690a962e287ab0de2055c15982d5098e0aa45f88bef058e2f8c5dc84b50db601bc5e882a505d20b4c4778a771f6a23840a48d0085d30aa45f8877f02ae2fbc4dc89bb0e561bd43da87b7040317dc10042d59ad20b52169c2a917e21dfc0378bd105662f8c0ab8bef0b1a26741698bc70d1e1db45d782e791c212dc45e8d051702181216ac2d5073e2b6a16ac2e7173a0acc5f1806f17a22f6c2eb82d505522fc41b9812b030222ac00488bd178e1634884860885cf0aa45f889b91376454216ac2a917e226e44dd900f0ba2170c2e68adb17b62f1c16a915117390b560378bd105662f8c2aa815717de06047618d9285831d9c3af90f70b623f4a154c15721da0aa41598be300de2f442af87750f22243c15bc8c30c190aa61598be302ae3b0c5f741a9876a0d3a037c2b700dd041e48a884d242101be0d48adb073e06a456d815717de0acc5f18bb9096a01bc5f882e7055241c408386f517b6038447788f1112a21cc5d782c114520ba420f42c1876a0eec16a42a9977201bc5f882e705662f8c0ab8bef096a06a456d89b9137617542fd860511821f3407086f51ff608060f991d4820f2ee40378bf105662f8c0ab8bef0db606a456d9197084640447768baf178e0eec083406f85662f8c0ab8bef096a0b04486890f12121f3446186050baa1dac0ab8bef0db60acc5f1878704021ed415486f500de0382160c76b0566055c5f786db0582080447082a500de0bae3bb879085830acc5f1815717de12d417641a985662f8c0ab8bef04020b041758bc70eda06a45dc82098db645620d4c2b317c6055c5f78209117a06a2104c2eb178e0b043c381a5137226ec427889511561bbc3d585c317b6135c9468a77041217542fe85fb0b4a06045ce838721fa405a104d0f70f722e741bd820885d71ccc160820105662f8c0ab8bef177212d417582ed917a1832175c2b317c62fbc5dc84b50db623843b58bf10b02131c69842c18f0e06941598be302ae2fbc4dc89bb054a0eb41c390f7037648ec2ea85f30bf61bd45ed90fd01aa07dc3048a77117a230444a87cd251a2f1c1608bb901c201bc1738bf085d30f447768bc685cf055c5f782d1858e2eba0d4cec30c19055e74389bb13721a845f481a917a21de416986f5175e0f546778bf10d2a055c8098755121a2414466889f1472199a0d4c70b137626e43c381cb0352248c5f841a986162ebc1688201137626e43508be90dd206a43b98695122641dc26180eb1d6613f216fc3871fda0e4a100c787223e080471942d5a1c62f1a15bc2d1175d06a615982a51cca06a41c383ac83530acc15286ed03520ada153c5f70a7106a60d48bd105a60acc5f1904b03522f4426d82b317c6175c45f88a31fd241ba0d4c2b3054a1bb45d781a9178e011415982a5075a06ae1c38e64835306a44cb8bf083530b444dc89bb0352241c80982a683530b440d581a9177106ae44a88810f4a0acc5f184b10776114422b84fb1452108c0d58bdb148a2b6a0d4c2b3054a1bb4455889505a20b045e3878705aa3e142e18adb075a2f6c87b84d7108e17540d485a485830acc15285cd1f0e0b02168c2b317c615d42bb82d117e10b5615989f705490b4e1598be30aba2eba070c6db01c10b462c38a7685670acc5f886b1056626745f842cf8eda35da166c58b1f710b2e0c0913a80df001c03742c78d261a8c5f442c59bba1bec69042c195b60de43d586f3167d0af61bc86dd1235000e24d80028577385c5d742b9866a000c0b2424984923c2215bc97f17b50ace1a681f914ed0aa6152891a854f1a845f4407180e23d3a152cb3f06e20de45ce819115b50a8e37882fb10350a5691084cb0c3906b608f81ac851f17dc6bd418f8bea063a145c70f06461b4437387f084e3042418f426d8dbe49ba135c6af247d092e12585631529092e12585670ae630e2125ca830ab22a120c3c1871b7a3702124ce530c39090613d821a847f0c441b78328844b1ba4324422384b6084e16d82448423109449286b88413060490841c5838a1ee2102c387038a43da007c6e3001d08062f990f6816f06ec365837b016d07fe3d0831311f507862f981db89ce37620e9c269104d074629981e2839f15742eb8f66839b138421a92490a250056313802f0dde003c232820b009a0a9400a41cba3aa48ec68441c98f0a17bc0e3c7190f6907161c991d70f6d06fe1bc8373169d068603291a283271db4764418b833606840ef85b4830f02246de8e5f052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c130823301563d5c0fc81ef028217fc09f40ab8aa602ac031805f04c208cc203879f145a27ac0fc84f0880f02ac031805f04c208cc79481ef080e27ca2a7c7a10bca277a203c0a905f626644bb8379060e292436e81f90a9d02ae05584070369184611b86f11d6902ae055840780c6017c82740ab83f202ac2a985910066251c0548659072207bc3e787b9117a22fc2ea88951212101c31786571ca20c1c3c6899f1da626f2203c9eb080e184232cce3d134d18461a589ae895b00cc3e78946836b07e4030805f0156282a054c0a9036902ae2ff84f0815302ac06680bb0d5e132c05484ac8c071bbc7b840ab8156180c3088e6303f216ba308c1f91cc61852301c0ab00c6017c00e801303ea07e412d82330271117622e857b0ac6250222ec9390ace2792055c0ab00c6017c22e86030bfe137c131825b019202ec0fe86432459180e22e80ab0c06398c4c246039fe613c203fc94700c2017c4a7807f096e12c452489a91401117605580c90176117409f85ff0c0616ba22ec0ab08ba17fc3088615869a0d2c49846118bfe032405d8603826a07f222ec0ab027f032405d84f1026a04bc0fe40ab8156018c02f89d3003a004c0a081ef027d02ae22e806300c2017c3018947015605e42a985910c22098c347877709a217542d9832f0c291846055805f00c2180c0bc855300c6096c1198611128d195e3bb84d08c5f0d2c4aa461180c6017c131868f08ba0d2c3bb8791121e230c30684b706ae26f2055c60300ca018c030805f0b36001405589388c071174030805f03f2180c49c80050c2218561a5899e8c070194031805f0c0602ae03880ab11d5180e0fc81f50c22212c30189ed13f21eaa308c06500c20cbc3b3876103f230742cb445d80c6017c4f98a1304c6096c321845d03ea25dc308801d002636ea22ec06500be27cc031825b04c6190c038859b08ba284c032805f13e6018c12d82630c8601c47d286118c06047c11989c08c07019402f89c91c8a39041fe8d4c8ae30ce42b845ff8b0626322facded170203822f3c68f01c117960ba90068bc713540ff45e18f3228122d9c06500c2281a2d8cdbf1b89119e03083fd0806058c2d8850908ce38622d8c06500c2017c30d8d568b5f43cc4e045ad8ba61eaa2d0c5c11d45163637b806e81671e7c48d409b813602ca2c4c6d912b9161e58781812506201a2c0c06500c6018470d8e808ae3018c030805f1aea0cf46aa454f9d9a251a2a2c06300c238ac19e8e188a87033405d90d08a830cec19c8e6e8907120c77a453f89aa0bba29cc6d50dee1caa29bc34b15a114d65658377168108161c3911d040914ce2c184f08a4f17dc4d14511825e3d5c011812f066640043b3851100aa0c64293920c8a630dc41b98aba8a5f1b2436782d9243914b62968bf5096a3002296c4b1096e3032293c3172001148637783c70b9a285a260c3770981147e2e785148a3b1b6c6e6451b9e6e240a0e5c1cb23aa06ea279c181123d13b60418e7a89bb335c62f8ca48993023c00044c19366047c1d4444b9c063d342258f42897b16bc24f83ae8977171c28a44b99ed2144a257c3610a2112ae3b484a589de13b4016449d8f72000c30e44979aa64a6c3264493806a128449044918dce189c77c448f86e60dbc56f448d898a1d02245cc9b19ae330c2aa8cb089131f2c12d433784ee0cda1b1c4a10a5907760ee8363252d036606c8e0086cf0e1c1b344879dc6203c02e43ed87da3ec2242c56f0ad62d52241c33d1d1112061b78ab888ff2d0c1a48a6488fb1edc8eb87b881ef03dc26744778a2e2a846308561152111c65508aa3189e15dc65d446d928a351c94c850e88d7155c7ed89cf083d11a631082ee88a301cc12d40fd81fa1a32226d1eb0ec637f2215c55d09b6175c4b741af835e211a214c42b085245145e1442b94d229cc2b48a6c885315dc2b68ba4835b215440481ac82971e840a544278d523b02204c78707420e541f744078ad6211a176c6a905d90c8e387832283af075c91d44018d1e48fa1ffc4a108750bf61ab82fd05690fee36a86d717750fe636a806e87eb00a400d814087db469c4f143eb8e260c8a1f4cfd9253502be0578a97023e29c208dc3e90236299a1f4c11702322e5a1f3c4df1e110f8e1f1925d0232045c5e543e3953e296c08f8a7a8127024c55a43e1a43e22f425885690c190f7e260874487bb189c358923e82370f74571811b14a10f7608f811714fd0f6e0378ae7023e304a1e9c4e70be635843c382210a950f463e5824505ba16521d8c231216d0eb649785b4875306bc19443a789ce17cc6b087870f723f540ee9296873b162429982211e0d0e6e27385f324e643ec3c38331044215442c4870f20210e663839272872f39d41b7837715d10e562fd8f38871f0d2c0374381831616ea1b2c4db211648ca1b0c125025a00b2145c62d05150b162e082c4800703d400141ad86ee06b2100cdfb04010d5e374907686ab10c493c43538b7e179a176c2ed12850ba606782e886871bcc7ff43418b9a459219fc6e113550cc62e08d20864b1b8c6ad43098f0e498217ec0eb08d10bde3b9918285e30e3487e42ef8eda24fa176c8f322bd0ba61c4914285ab092c2b842d38bf20e3a168c6f1206d0b1e1d083ab0a250aee073862283131dac3b78bde807306243f98038856704e409e80531bb9) (ReplayFast.packedGroup 6 0x1dc1e78d891a5e34cc67c83f5089233ec5d18c2f023e2bb2064c0a9070e05c406480cd018e0362066ce570f3a1e7c62a8c5918a620943488c56819302a41c38e5718e61e7c06680df0192031c0fa8c3b188e31645788559037e04640fc8a8681bf02a41c381711bb61f2c639910b1e421eec72b879d0f3e037c06c8c5118aa209436087f5021d0366054838718e6395c0b8910b1e42376c3e580df032e0cc406c8e5881bf220c2c88d231a220d1468140d9802602a4639910b1e420e1c3dd8e57223a1e743838d0918ba312c63590d503ee166454681491a05033600980a9070e1eec37a8ddb05b2395c8858c73223a1e7406c80cd032e037c3838d0918ba31ac86a91e703ee166469940dfa1ee1d7c1c38e5718e639642da83310b86220c2c884c71a65033672b879d0e9a1e8c3cf8c5118aa311c62c88250abe033206cc0a9070e1eec37a8e5718e61e743a687a30f3e03240638c5518b2209464a80cd98ae28243c840c7a1ee1d7c1c381710f76376c8858199032e16fc2da80c701bd0326054838702e21eec6ed910b0f3a1e7c2e387ab0d82315419880c79cb21bac2ee40bb8e0e3a1a054c0130f421e745ff879f17f6271c0548c030efe0a3c05d8c010192395c838922307161bd40668bfd01b22fd4263852d03ee03b43ca8a7d19c61a3c06380f791ee038206cc5c3086a1b946ec85b91f0a13bc0cd40cd80261e8406489c70f3e2fec3ce8bff0152300c3bf828f03f6488a064c7a10f3a2ffc06686e30191033600987a10f3e2fec2f98bf90bd22ff42fc85d50f3a2ffc0548c030efe0a3c4e387510e2e03540fb8a7d0ac2182445f88a31fd10326009879f0f422fec3ce8bff0152300c3bf828f138e3fec8ea85f30bd21eac0fb8f9f0b82164a05dc7a1015233bc60140a980261e843ce8bff0f3e2fec4e380a90e0e1b84064875d01f21b2421b80bb104a47541858741091a3d8a05dc0130f3e1e845fd879d17fe02a438386e101921d74364843707322fe44e385f90175032600987a10f3a2ffc3cf8bfb01520e645fc86e10e0e271c06b82a70f6a0e2c05dcfed01761a3c29140a98152004c3c587a10f3a2ffc3cf8bfb138e16fc2e185c117fa131c2968bf71a66166c2c881f70f0e0a3c8ed40a98f4202a205dc79f0f422fec3a685d50bd22ff42af84d081531e740d38bfe80ff170c86f40658be6152a031c78502e21ed41bd86f506b21d5c35d40618e1e18d202fc79f1f0100ce1e0901c803f3b4c34b8f3d0a39004e4ba8012803b18847584013802607d44a3801d01520bec183803305c2007c4a6892d1272265436e86970aea1cc4478890905d5007e1a6801d8026036400e8135003d007600e8033129e004c030805f000a07d42cc401d806616bc009801d003f07d44f98033129e02a418380cd00ca018402f80f70b3601c400289ed0d16007a00ec9f3002602a41838033019a3d0409a80f700fd004e01980130176253a009c033025e02ec49c8233006604bc03180bb0eee02a4183894d00ca018400e801306660cb409d87610b664a1c2ea901f128d02ee0318033003a004c097813f0276137c06480bb00ca01840fe8a37183904fe05d806100be0cbc00290cf0b6504be06c80330c29018e0198063130903664e0803321e5018e7318033003a004c09d80bb01520bec04e8063025e04fc494814101b20cf419d82c905d6242420387a11a0e0e1c49a42c98066117206cc03308ba050401980a9060e253417d892d0dba0b84032806300c2017c175890d12121f34398872d0952101c6818ced19fe338467e8509141a0b2406c4407806602a4183894d05f624b43b582bc836b17a43da414180c6017c828413f869a04be019801d002604ec054806500c601844a78a21029227cc09f85650b8e1eac1c8812f02820ce473684671ccd050609780610b02119c742412f80c6018402f85711aa102ae2c88178806707e401981b501561a3c054830705f6095420381ef028204bc19984f0828307e401985530bc21444278412f85d6241c3b58141025e13c20a0c01d002628444c3896102821b747de91dd1395101e05480ab04aa0bec18381f9006606d434781ef128e15ac175890f1186241c44a8909080e044c19984ac880f15ac3b581bf1e1e287c4c582bd12c900ce0fc85ff036a02ac34780a900660c1c17d82551422261c36e86590bfe019403081ef065a3ef44b087670ec2272c1bc87770a9a1e8485f4033836a02ac34789470ad600cc0f787770f22241c3b580a9080e256c18382fb04aa27c44c08fbd0dba47744e24407836a02ac34789470ad600cc0f787770f22241c44a876b0152101c25b830704aa25cc1998fbd0226276c27d91dd076a1b4c4be4407836a02ac347856b0eee1e4448788c3015218142ea85b304aa0cb2019c1b501561a3c05483910eee00cc4a3856b0e9e13420dfc74d0ea240a20dac1b503de101a0dac1bf036a162c299440792ee06fc4e081b5003a004c5098141023e07e44a380a9060e29244f98543096e15120dfc1b50aa602a41838a4905f6266436e80ab04aa07bc19990af1f7a153c4bb8113142606fc3b68d7709aa135c51089eb145906d6054830714920bec4cc86dd0156095403280611eae07e40f7811312ee0de40da832d215e3ef43b387611426277c2a687a10bc22884130c4d5059d02ae031805f003a)) (q (ReplayFast.packedGroup 6 0x8ec3e3837b0f660d1c0a285510b2205cc47547c7872605d412688ea8d6b3ef419986b50f8b1e843ce8c288f331e3c3cc87850ed60ab41a5806f166208145c9831301221f061bd81c488bb07ec22e47998eae1a5c3cc85350f822d041b89173173d1f0629a81f50e251e6634b87570d1e1e623dfc13d00011ef629683348f331e14312876b069601bc5a0879d0db21e6480d909509aa2f741028bd324e62e7c37a874c87c31e741f0479b8f3631a436c8b5a8f371b5436e8b588f330ed41dd927d0f2f0d2c5dd47958b022aec1ba8ad08c9f28a45ee45358a6a193c1bc8adc8f1b1d4427a43a986ee0ea23abc2ad0a891d3e1bc8375159d1d361b8826920361d544d84243817e090c8bc474b8d2a1a445ad43ad8ec617a41d681b48e8327a4547473b878649f2091c0e902451ca62ca803f0e2a10ea1fdc3fb00dd1bfe39486fe8d4f1bbc3534739878e49f211ec5f304791cd639a869121e91c0611987008c9f0c841ba8534859b1394382403b859a00ea289c2ad0d1e192c32787630c5218ac3d483610a251cd65f5869517611ca636a86dd170d1c9659e837106f22e6c0c88ad88e430dd41b7837716960644563471b977601bc2128bdc8e270dd41b7853503222d32382c235045200b237dc4770df51c06156868f0c9602e4314862b024d1bfe66c86d917111bf605f80d3099913762ba84dc8df70d848ef46d1860e3a1c82f80031db11b1e2b5855918f11b1658a8b0a8d872aec36f8aec8d8340e415846bf855a1a3c3278649079a05aa35ac11303251aa61e38f0523d51a9e156868f0c9e0f0c25e40c5a3ea03140018e648d430ab434791c7078e1484323862b06c11a762c1806c87db18a41f644bf898612fc06a469b86ee047c16746999346127c346418f89ce063a10cc2190d991a3627085c107030e0408085ba8d17465c1109280826f13843b44127826e049a343c5cd0792143c28683c106c10f262e684e308ee0d841e485148d0348d4287467f8f521cfa2b3c67f14da159c5df467f8ab215cc5374127824e00b233ec6db016519ee38d871901a919e61bd81508753135408f83a909ed19de1a58c968ceb0d34541467395ea0de45ab466fa12630ea1efc6eb07bd092626f85c704910f9e2bf83e6849338742bf82488cd71bac7ff465788721b222d9c34d14f9101e7d790f686d309a432b41218b66101c5c940a98e0e1b8405480d6819b1c1c370812101ae20943b0875d019a0da2334c30b1ff9199e1a58b308cbf0d3452f465984d23aba32bc42509b6060445485a6875f1e1c2f987b881530ebc054462f860a0bd406a42c58f0a0b1230ad22b0f6d17fe3c28204826b07dc2a640c3818604b409a45f18f520ad224ec49d0f690e762708ebf01ba47e2179c5f3073907560ea8154831b063417945ef8bf6035223ec39108f9179600885328bc317c42efc71d0f75071e3c385fb038d070e8df81c28bbb445c3dc45b386de0dd45a242c583920b122d7c5d720090fd621a83f481fb1d8c3b380fc83970c240e545a98f0e07122c9c2c11cb216d22c2c787040916061bb837916610c760e0819d063a207a063c5e9018d15c607480a28a9f05ec39b44b9823e0ddc0c94013802612e2276c01309d9153600991da8957004c25544a580261292102c01304091276009849c895f004c257451b8026146a23ec01308f90d8600983608573004c15c40038026000a0e2c0130389025600980948397004c0e5454b802641520b5c01302d5151600986a08a87004c62442f380260bca299c01323a914b600991e28a47004c8f3451180263422278c0131a9113660098c1089a3004c8cd44cb8026440225ec0131af912b600990a28937004c39d449380261362246c0132181035600980d4805b004c016447780263da2153c0130efe17ac2c282a6852b18c4274407582ca17ac03a849b052911c62f491f91d1e16e21cec787073a0f4a233c03d0b7103662df85e901b20a543af835288bb004c3c281c9244511661bd852485af0d2c8b44285850a48a416b87b6889318b48e7440786e20dbc59843f58dca0c8a16fc77701c9017e16f805e875f0b5c10c82c9242902a668580a9067d0d161b891b4865f0d2c5d2425180261b84383873d01be310412886c90bbe1d7406b42df8baa18d2164c75f075e12f46bd42c580264792153c49d02c90a3e13b90bd006909e605280770096144a137c0a500ee01340074197a49a37a20a0c5c1034d04fe009826e826b004c2e084e10bd2162c91091f901b20d4c78483310c3a3ccc3ae82c508b2132c13d833e81b3004c2f48ec5093a06d2066c2150d91032638b87b6815318c4780400b81521e743cf80c9001617a42f7812f18a9002e00980c901521e743cf80cd18aa036462c8205025e1d843ae80d309260d9c7e9800b06962ea2066c0c9015217dc066812f80260e1c88e820524961d847d5827906cd046623b8470819b033406485f30baa1e743a68c5d01b231ac86a84d081b3004c0548387223a4542066c013015203343c28204819b004c0548387223a4544009868f019217e42fb85f301520e1c88e879d01b231ac0668fed01bd033634780cc81b3004c06485f90bee17cc0548387223a0b7c06c40df8dc2148a06cc68f0f3a0334631869118d1033605486e31b960c943d58a1900aa17142e185ab0b52220c2c89231098e) (q (ReplayFast.packedGroup 6 0x15bc2b18bbe8ab32e9c2ac8ba48fcf31c42af8c6e8fbb1b6436a8b408fb7188426d86aa8ccf199c5df855f1785199651c86648fb31e1409d87688d0f473493a868687931bbc8e683c723d641f41e447d7878e16823a7c79d0e9d1f4e27091a513451f4613482831bf11f3e52a856314a5060e2cd81828f8f001c11886f1055d1e6625b85388bdf17f42f742938d5e0a4a3c7c6210d551d3e36c926e855f0abc15a87cb23f9036e1ca80da87db18941f646698dd619a23a5c76f132117961c385e4881310248bd47438abe3f7a25ec341097904ee3b0813a8e830dc43a746a18dde1a8239dc5c51d410e563c383948e6b1e7403743558b860d521a0c6290e7505f6271834080f701ec0be42cb8f420b2a389c79d1361042e08586ca839f1e7c0e7425f8d5e097a278d11d09e11b1636a8aa485e3033c17842118dae084202dc6d500b507362e181cc81f71b9c07d46ab8ede4202242c48523311a6636f90e08a8744742a1401d8ef20072341c6a50aa112168ce84850aea2db22b5c6c50ad6157c58345318c4a429a268c6a516e10e86377864881fb1d7c07e43338d1a10f406881430d3104ee3b3853123f100963528625046644f44f386ef027642bc765833323d200941d08ecf03ee068638c854c82771a94312913d0f0a398c8118023231a014c26881a1078a1a0c09d43a58ed20e9428191e889270c1c82f87090d560e2424987428e0345fc12e44dd8f16137237fc5fb02691bb654489128da3071c09a46838f0a0714341838b07121c64360c1f301a91ad61b88375173d1aa611882fb04c91a9e0dd85fb0a6518561c386148d2b06443898689973e0dc45a0467f8cfe2ba41b88aca8cff0dcc1bc8b4c826b1e1c09a467582a645842728d4481df03bc55b8371159d0d962eb83648ce71bbc354466f95b20de459e46678ad615645e6463b8932474a308cbe50ad62f221d6ce5d04b90e062b5855f1931089e00c822723e50c3694e826285b7492c158d1d9213d063e26b8848825341fc5e24127860e09941318cf305b60e4a090c18f09ce3bec86c40ef86f20dcc59740038cfe0e4c001874481731a3c1d686110242199c33783ad0f1602e409483808173199c337879b02420c3405c86910e96199c33783ad0c7630d433783ad0242199c119868f2046049c3b282b1227e03ba05cc1210cde199c186879b00161e2c1d6876b0d1e31946318b570ce619d46198901110e02e40fc8381869a1d0205cc00b04661dac62d84b521c20d3c21184251f7a0ed46298f97227a02e43d48763070119d631d83ac8cdf0eb434786110cce048434b8695075a19bc094834d155919be34b86670d2a04841d6866f024e32a2337c6970cce1a540908b89164e0eb437f863b19160de4119856f07761ad231dc2330c761a9a333c3ad0d1e3d4232cc3130cb10c5618a85228cbf1e843ce8c248c770c648114471829a0fb216bc5bf05ad0ec636082ae85fb1bb417f83b104620bf21d6c12106961cd4156868f0da10c3657a869115ed0b5e3ae83ac856330fc3488c4284931bd474341318e421c92090c0070241039e07382b0824304c4093812108e20c3416b412188e20c343ab879b00161dac0c8812104910b5e0f882d688e304c4093863b02620c343ca868f0eae1544312879b00161dac48a884d0f0a072418e84710f2a0d2c333853700de2e4c5d4831304d206041af463b861a1d5c3ca879b00161dac124c9151202213446a88c30f0a1a3c098830d0eae15443cd878f0696199c102806f0c762ec45d18b93049237b22f6c68d1d7d16ce37987f488e3171c23845318bd216ca186c75702620c340fc81270a6111c62f48471026e16ce0ee87b8863b1e141c38ff1018e43dc3db81df063915463128738861b001c1864129846604a21a3c4b103510c362ff8131061a049e15687011cc6408c1e28317024d0c3618683468a631a5c19743478d2e1d5c197c34b22c50c363ab86970f8a1a3c09886250e721dac18684110ac6105c2ba8cb91706321c801834f16450c360988ff30eae1a3c09886250e721a5c0f7830d069618ea186c5350f8a2d9c3b588e1122a22f442688d5069601bc5a08bbb173e4314124c2690baa018a11dc5ed049104c6003813104760cbc119830d025219d2186c32f026208ec3ab86250d1e44f411989e70dde3f6461783b516a2002c3b5830d15de30f489b834e865f04c4197823b82621d5c34b86250d1e08ec89e823313ce1bbc7ec8b73068e04a454e43478d2e1a3c11989e70dde31d4312913d076a32b43ce876b16220d3c258830d194908ee09887570d2e0d2c5e441318f3208cc11d879902621d5c3478b71076a07d43cd8191001604a419991150226064c2d983710cbd08ee3cc82330f3204c43ab879b0d1e2dc44f387a90dde44947ec830d076a3ef419683330ece044c02984d907020d1c298823b16890d1e005876b1236064c44b91c10cdd08ee298837915c103be634800b0ed60de403486b5084610942ac8c5f18ae03bc6264131847607d43cc823304761e643ab878b0d1e2dc44f386ef098e0ab43478129065a0ccc2cd813103423f04475423b8f3208ec119832d06320c363478b710666014c6dd423b8f321d5c119868f13ce1bbc2638b711fb20ed43bb856f0c4a1e2c156832d06663b2c3b3830d0226014c09d84fb0342224c3418689108a) (ReplayFast.packedGroup 6 0x1e4448386571bd21eec211837b12aa0bda087c4c70f3e1e84699810f18350bde455884f0eee1dac47082f70ffa231232bc7770dea1ebc32b839305c225143d2873692b3339469684031a6525561bb80ee928f2bf457d8f6515fd245e3c889090ed61b7c20880b3023a2c6a1aec0e10cfa2c6a17bc84f0ed601a447082f7122e06041ae49458eee1e4439b8907122e213c4558947128a0d2c0c08bdc8d87195c3c88907121a22ac43a86c30e6f1e4448687cd0e5a1042361c9170d86251c591873709622c0a39bcb17164e3d7c57b440584ee042a07dc43501f200bc13a802d094a1cdc6ec810d0809038e2758954809f03ec02780e292ab1e1c8c48fd48ffb1b6c3fe831306b11ff65fa8c090ffa407a0e2c1c518f5253e3b387610c4e1b8c29787290876034c90e494d8ade002a4a5c6e31e15222e36e84fb13262b0408f8b368f1b1e3447041c5923a1b7c0e244d98dc6003c31391251fb224ec38b888b04fa1362101c4230405251e36e86db05ee2af45b0812b16c92516189835e92831a3c6e580b8927f16fc2db493b8b2a37a413e80d31291245e48b8b470db62d3249cc3bb1fe924d6064828292633af4492492d817a443a494caa7084a2a4a366cef107721b32493c5831cd121f610a8e588f03431c43e87808013175c0044555984630542aa8c18924b1c5c38a80d492470c4c1b8925282431e1c52285f30241248613480911cb61c4a28cc77d0a311b1637b84250d89247648e8c750dbe2dca48ec6dd0db62d7a48bc6df0dba3032142c6e12011085e10b828492230e248f6490b86be1f7c481c26711ff108c01f47d989c20b5c3ec48fd8302136c10848f78dee03da469c8d31911116e22d800e8a33146489a47d78ef61df465e40eb8fae03aa479c5c7237523ae5bc808f18f9239665b8ca291c7330466a8555195d177e0a18d470bbd196636c865891a7155463e48d1964a2c4c2aa8b18919f1a3c19280b890cb2b145608f651585178606780d1071617823d1c86516d61b6c5c842f78f461e945bd8b7d05ee2d8a2efc0cf01a20e2c2ef40f781ee4a42462cc8719023d9463d41c385d23daa0d1c1c3034644c2400c4b7100123062738fd4917315a40c948b7996a3c3c66348b5993a32840958ca6902b15dc40a48b3993a32ac1ea8c4490331f2c40c48a98eba1b2a43fccbd19561554669433f8d9e1b2438b8f6a85bb1ca41d1803e82434044090424596ea31dc0478b128427091410982dc82db094443f816d0eba0cfa448c7a10f3a30aa447cf7b205e1eda446c59701b1032613e88050191222e00d80190e2e1c5413e843b0d9d219636f86dd19251ff63fe8c0690bb3cec025800d013a11cc0608e768caf1e7c3d0885d0016007c603413f8f5a3c0436440878876486c4324085810e021409f86570059114622880d4911314e48128f9887330034239416d8dc21c1c06f873d236e00ac0b641a3809e068a054c7070f0e0e64054487f8e0e02a605487b48d0b1e14342487d819e09fc1b6487b98d630dc2128c588437189c10d84d88d0b18b479587f10d0921e67788aa90d9121de7bc92270e7921ae129886a898b3c9412984c490e7154c42c8118898b13143a2486f9436062a0e8d1af03a2268a1f5c62d07d63dac367485b916612942db41a38346070a40cd1b704b5172e2e581a68347028405e81a284bb091412e4631995e206460a40f38c6203cc42d448985861222436cca103022c4a1ebc6e507ae20bc36448499ec22122435c257238521a62df902a87df0fbc1dc8ef101a60862433d09b059d219638a87ba90c71e1c38a915c90c31e7c3d08c2090bb1e7c3d08c1e90b710cc1eb484b961a0de45b7467f991a019c594402380463f04731441d955223aa20bc26915d5104633f8912881b0ff476f42a1811e0a82205c40b081a107420884171b05113e4e68e4107fa391220dc9ad1a9910662278e4b1c7d102e20684190826102c6cc44199b0e10647a444159d4a3a446af440d88361054206840f1b3510566cb84151eb521266368c37096a3182422c7e51ef237a240fc6450f55046640f81189073171c774481f9542207a41ac5cd08f5136600784d9007d19b63f2866d1bd120be16c827c810f1b2c3668087027d1866387859488373d2c7a3841b1b090ece30c8ab0818b20bc062435b86b60cf419c8e8486b73c44779432d9ef20eca18bc777122508ce1c8822283fb1f041ad41c593262dda012c0bf019e07f2011c233065a1d84012802303890096119832d062e0e4401282229043188437b866086d30de41b443f79ade35cc1fb8d6c82971db40a5422384460e4a40fc81f0aee1574551481f9556159465d481d898e01c240dc2690e2520661348b74902f12c464944cd81ea13320bfc4b3077605fa40ac4b7147d2036259880c901f1a4c259846b877611aa406c3bb10030f5423544dd98be137462140eb81d6283a3fecc050bae3022075d1cd078e173437791bb1e7601340099275013a030407584431fc51f4e27087d3074616ea3fdc4231d751fe63ba855f12251fde1da80688187162c061839c85bb0b743db47f3a39a283c6fe8125025a05aa3f6c62507a71a9493e406589ce1e1c03243198b860f4a11bc23706311fae17f82d10d5e34923f4c23100b11d9652290111ac90c66377832d0eca0c6418b864d07860f2c01645598ab2)))) (q (q (ReplayFast.packedGroup 6 0x325c12fce3309fa244c3c8803701b208ce48784b5056d086e00f81b5003e1b8c4bf87ab09b207fe10281b71ba507160439003225e29ca0dac6e30089066e0fa801e82e31ba482986af019607bc1838ed904be42ec1494141876a1342059c05701662f7209bc64f179103665998371172900c63448030806f00dc59d405780ae2d0436f8bba819b17cc639408596720de456a407983921c3c3c28323036a252203ac3870199016e259912d1755015e36d86dd1665007e00f86f11e060a8c003804985f6122200fc057003e0a4c35786e923c2414c18380cb0c52097c02483ce806301bc5e48be50f3a0b7a00fc05700461e2c00f86770696007c01180570ab202142a980750f0e17ac0b283350f520e241c58e6b0e3a0e540fc85470a9213ac0a7401f810a2d9c02b8023128200c400f8535069601bc5e48bbb17ca0f845d8401f86961cd418b879501de0e1c02d801f03362b4a00fc777003d016e03786f50dee1edc3c28724806300c402b808500461e2c1a58bc915ba2eec5d883bb00b62eec5ee8437193e28a2018c057010a008c4a0878b0062016e09d82d711820bda018cb67052e1e5402d837706ea0dbc55f8abd15721ddc1dd831d0061016e03c80ef063a0e1c7f885e10eee06743c880170052241c2a1889511ae099c02e81f910962f6456c928d0119015e02b86af0dd2163c18380cb216a097202bc05700b60364011834b17ca04362ba8bb081b3008c02d80570aa6021406c8797069633343b58e8d15ba2d0438d87f707cd03662e384e11d7e0d4c6ee868121e21f4c346819903f204e2046c08d06ee0dd4526408d94ba0de4527405b80ae02145b3802300b60364086808d069642ac5db410d804609f409f40d98f2a15d40618ac506ea2b5a061c379057d01e6037837700f10236011838f0f3a008c3b588f9110a236c0468425022a030c26883b5023a452c22a8b55011e2bca061c34b175a15d45f0408d86962f5c2ba8ba880b7015c2a9808516ce008c3b580d91256050402d9139043624541c784210ac630c461987db1745016e495838f011a030c02d408d811a016e3b5927b11de1e743b588f911b60d2c02d8ba920622eb202dc5630966016c5e740c38f2a07e42bd87ce811b0de40fc8a6280f3435c0374057804601e43cb894105d6008c03c8535010a2d9c4a0808d0b82015c13e8905113e241c3b5831724f61d443e2800b19b232fc2c985d520190236483876b199a238203cc07912820234175808516ce008c3b5890701862c045698abd0f3a454a061c907010a2d9c011876b0336030c2e087770ed6030c47091dd0f3a002c6428c0b203e17542c940c3a2722382046c079010a008c4a081c500ae1ddc3c8890d01861f341a584ac80af13842e0808d0c4a1a943c284d100ae04dc1e283cd03ba0434265886f02e1030e042802312822d9c3bb80c3046507164a082eb00f2021401189410ed6243448789090f9a230c0e287850bea07fc58d8ac515ae0dd433e41ff998a24243b581ff057a0afe1bb8b3a838b24343e68079010a008c4a0876b057e0714256879506ea1c8428e86f71591071648687cd121219f40e2835c895b01bc56b8ad10f322b6215fc085004625045b381ff06f20ddc0618773167907fe48489070ed649ec33e9174818724343e6890711ae1e5415f803080f301e40428023128212b406181fe895b02140a041ff92561ddc1c781ff114223241a58beb17ba2f4c5d8862109b60f5433241ff871e24ac3bb876b069622ac5f58bdd17a61c6c31084db0b4607fc5cf443796ce2d0438d906688430d2c5da4079810a01e40a0c31d00220b1203cc92b010a2d9c01189410eee1e44483890d11ae23343e68141052e01e410d82bf08420dd45608ac7003a2b22210c06f0e062b6215fc37906ee01bc3818b3c852f1ddc119c91306961cd20a0c92b0eee1e4448688750282244c03c80310437066c1a58ad283370de41bb8b3280f3160429b40318f2224343e68875120e220400f84b308421cc422b8031057e0a5c03c837700de14e459e40c38bc2171c27080c7018617a48fc819b0662177c01380171c16128406087bb208608ca0e2cb1d0dee2c7a0a0c79f0f421e740058141018e197c6059191182d05066648c7f232232ca042c1c50046189c042800f028244947ec821b0f0e17cc46090f7063d086e2e981a68283050410d427d8b820e6c2f985928437003c1e683c5010a137c3138ebd0f0e444428d894e838b008c042892b001e3f64892862722e2136418f88c0810b1e2c04281c5110607e416a41c5810a008c4a5813f8696021e8b38575224d02166e586a50dc6003c043813f224a3f640e28de90b2a021421b8049095a20620e2d2250f16003c043813f1b961a9489283d105ee131c2c88fd90eee1b8c3138879076a008c4a086f50e2e1c543c88907112a12b418f827d04360124280825b05c21cdc48e888b13260712256c387249604bc8ec8305095a376a280c95900150bde0fc888c827f0504043410f83d207dc49840878dc6003c04384d91fb21eac2e991d90c1e06748854087801e0b746e586a5076a4894371802312820f1478587ab0a0a140408783872496021c18291d9126237a2087c7770f22241c45582e904ce1b8c313921d027e043c17b86571bd2108c43289470e82245a32bc6f50f5e47c436142f78eee) (ReplayFast.packedGroup 6 0x47343f986a10d3a0d4c0f786830c6a1a9c00982310076154c3cd879501f61f5c5ae8c6b18b22be4633830f057a18848ab40fb80160c5a043c34b06922a4202dc97500462ecc1a68a69035225d40118bb3009e021c5d68691069a29a43b5800b01f62e8c00f86db04622cc42c088e111f223bc44281f917462eac02d869901c214e421186f51bd201ba07dc97500462ecc0278087175a1a441a68a690eee268437780fb002617341e3863500de154c33240fb8046013c4ba8bb3069a29a40438bad03f21dac4d0800b192e2e9477189071212225446b82bd16620a8c133805d00de03ec24891211751021e01180871756008c4d082c4810f008c4ba8bb3000e2cc43528625069a29a4027876b010e101405c8325076a0a5c39c81ef09e22b4214bc6a5064a0ed4371804f0046001c59886dd056608d4312876b1342002c5d281ef15a21e5480d909509a613545d483530f1213c41a0851b052d13c60058ba30e360d3a202c023000e2cc436e8a690eee1dac0058791120e49bc0d4c1ef15a1021e300802312ea2ecc0038b310d4a18941a68a690ed626840058553192e021c31a84df1f723f745d1871b03522b421d1c6010dba2ecc3b5800b11de23c4937890915a21e440e2c1c5192d013e02780231761013e4ba834b18d900be37886271bfe09dc0078405005e013a1a9c35300462e9a1d0c09b05f90e361c3838c873b1ba41c38307071b3a1c1ab90b50196037c13f84f081370bec118809a86a70d2c4ba8c4e8007000c3d542b38c4a1a941d0801e83d7171c2f484e11bba3afc1ce92210c3a21a419883531b220e8c15981eb01aa409c492838c8ad715ac468427191a631da106c20d04e1147e1a58a5c89cb1ba482b41a38b9e3afc7b7851f09ca068a2afc19105010c762af8fc8831b0e1c0c6831c86bf0ddc18881810f8a06b4211835f0fa7099c01f47c785f61f1a3e7c76f06ee23e23e2c11f030208fc75b87de8f7b0dc440d47b18fca489c8bd847281f712441e180fa8f2f29941348a808adb29ec5f3856d1795188e80189dd0c45184e3098a25127d1e3649691928e9b24b47cd43f387e60fc40608fa6858f0b1c1f84701a3661c023a0ca0f003d1cde25390b88e4b1dbc8894721a07a292a38ec7751ff11c4638885948e3744b45d84703a4da2ad237dc4b711751b86378862b04561932073c0e70761026e04d801e8d8f099c02e40fb8c4e3a7407d45af8bae22ea255c79f0b5d0b5e1ea8e0482770b5c09d84aa8d87171c2c586fb08ee0f1428646a78b1618d234ac09d002e013425e468984ae19321d5cf1d24060fc41d585b48d0b41e42b88265a0da0992264c4c914c91986310866089932a4c09e83e30146132452d46818f3e175c1c7467d8dde189c0078435067d19de5a186dd17e519963c8890d0f9a222232fc6e90d5e42d488c83410059116e3d5845b003d1486290862b0e7114be31087128863131c7a742978c4e14ba01dc4e10dde18d41e3859920fa168401d8297025a10c2290c34106c21482009c62700261a9439c40138d3a004a32bc7f3003d079668e8d1a8027189c1e385cd0fe641f411a8477002607941b0443188620e622acc6930ab1193e2ae82088c6b00cc22682cd23d5183e31380f881931ca410780c88bf32cac08f8cae8beb32ac08f8b2888b305ec22c45ed9a9e434a2f0cb75023e2b322efd09f07250b1e05882c6889f2b3408b8a648837113c20d45a39ed6096a0bec0b102f9163e25b8f668af7123c5d0837715d515e62bc8b4306e22e822bcc37506de2d3a2acc5590f310036026800c8a5f10d42974559918e00722a5cbe71c422f2a201cedb1dba100c1fb44339092335c40b8c6c873317341cc8834878331f41ea8c8c865b332c6468cbd0962073a0e2c1c50af244aa142c6c70fcd07961e08d0d08660cb206bc707050a035c3da81e5097d0e061c088e48a6f1e1c431854c8a0b1e1c35387b4885b17dc21644fd812a37aa19bc5f70e3218d20c6c18d066d13ee3d0836f11c1020617d8081091910be3728925085d13ae3c5867689c71c3c34244d9870e0c72257c8630f7902160428377010a0dd456144ad80520672246c86302690e361c687ba884f1b8421344818f42081453344718baa401222ac77317d5059e0b381b2886f498c5a9414f80460cba071c0e3029d10ae18282f52512035201bcb49006d090631982408843171442d43e18b821f4a01dd003007500ce271803287371db43a6438f8db628ca1aec79f10450cce2e0839a83431e140d043038f3e10aa165c3730595042e373810a85f31a5429a42518c4a11c201dd1550075046e0d2811a82db094406f87070dc20c0c17c830b0e7a152c1c587b7104a1d8424685f91fa605b218ec2772462376a147c8d70d75063613b828f06d6461c250818c85ef44a403742eb81e2465215fc02703390ade93f893c855f14748a586f50f610a5e6ee85a106c2166213ec4df0b0612ba12fc8950f1902be3d0879d182502b627d8a29015a02bc52b421b827a1e7452c8cfa833717b475f8ddd07460cca0b8d18d092d03be077874106ee1202018d1ff1bb9007e01886f1003e001c17d81ef055d00c600f821b0336008c4a0834d069600c486481c503220d2c3bb876b0f22241c12f81911c6613f434a88e08063086c011819b003e06441a584fd0eee25043c581710062)) (q (ReplayFast.packedGroup 6 0xfe6b48035003e180411882f8806b1b8c68f86e31ad2007c10e810d17922eec3b589bf0c2201a401a80571682066401f832304ce082c5f58773009a12948be8add0a6a023c033829f0ea220b448488970f22125c27a404d968235a402b801f043a2eec02a8051009a233c39d860715ba14d4483808f105506666b4801f046a10e46b4801f045226fc03484cb005a06647e940358c4e00d4115823924ee10e401640698c4e35a400f81a70b8a12f45e984e70f0e17cc46087b900c207745f585bd0ee6108c1188add173e1e84086861117761dac02b8b410822125c03444bd872e2e7c3d0810d0c222f2426a87750922015c208901b092f0ed446744918462007a22ac3bb009d0c761da80159bf60052086c10d003e08c402784a715ba04345dd8b41011e14d400f906d00ae124418e8be50aea12c42638e0919ee1a9422a891289230434253801f15ba0c745f28bbb0ed6233c1da8bb1098e12c41188b4100ee023c5c6431d821a26fc00f832f045208d4361410d878e125c5f284a7021a00545ee831d0921129e0f7832e892f26fc353832e821b125c08683c71bba162c1974497821a0cbc07583c70dde17342c5812d00661a1c1cccf3b013a3f141cc410d80de2b74086849197a61a74197410d97ca04341e388cf0b9a1dac3ba8791120e1d3c7d08b40863b1dd41e388cf0e860c7425484231fc501e63718079064912262ea85e90b4a2f72237c7771da511460258101037204e21abca79060e1abc743911906ae130c8218709024d11261838356882b29ec3b58a6714ba1ed448887b706f60c4c07e809100dd03f63718619089248e43f8921d0a7603f2205cb1907aa2be21c0c38111c50ef60118bc312ea41a21dbc6af0739078e8d781e3228216da1b9cbf306de30b2112ced904a60892196c6670a950b9625380d4820b04f409c81050a190b8e1a08705097909ce2b7835282171b5438940599f0e0bf400380590eba189c151810b04e61852085c62b0c4e0a8c8d587fe80b308c4378805905f6042a12ece9317e5042e3d5846f056901ee03d87ff02160e1c613410b8216337422882fd00f5042e2288b2900f6008c5f6825d0daa1b6c66d8c8d0c4e01fc2d98ccb195606041af81ad104e0874133810b001d097603d82e308a22ca41b987a10f4e215c12e802317da01ec721826705450b8e3b7841484bb0dec3ff407b80462fb412e807b05c632345208349155e1abc29042e3888a01ec20586e9060e1abc1ab821fa32a03c6078812680f711445948b8b0816334c66e8489191a023c0118bed06922abc3b784b5098e01ec1da8077171901ee244840b098e319c0118bed061e1dbc66e8cd3191a12d45c584511652023c36e825d06f201ec10e906d19ee246c7f7832902261684493832c80f711442058cd304ba2e2c66e86dd0912323425a802317da1dbc594808f06f228f4289800f19b61e740de88f90f4e494468283b7077a221442b82e105c60b9437c869924961adc61388270cfe087c03d44898e66097620a8cab08a22ca42058cd317160c3c2fa8489197a21fc78783a9113a225440588bd04ba4a3c646425d98ce09742488cdc84bb08745208e870cbe0c1c357870d004e0972248c40b1462334a244c4510bea0c3c655876d1652102c6698b8b06f2122466d879d0db2246c7f78329043a319c2b48193076a0a4c7668cdc891311442fa832119562ca45c586e30c4e1224646826f011e000424b8103020a3f52244cb8b1482124436e848919b912462288b2903c21e1c665814b040a309a244c1cb0e0e19a2205c02317da07e420544838ede246a228c02317da07bc205444b84ce23fc2d3441d894211d220ac02317d9102e1a48aae87e31dbc27d42b380e2002a14bc41d0815054e1f9917b07e2489c0148153082907162a08482835318bc22840fb8bc22d0a02dc5ed1a9e2b7a01dc78b0389002e02d834b007625d402d8087056606a41c9800b00b60dd43b7804f007625d461b86db01f623e43e68433098e0a1c0d489f5010e0b843978ed70dea07bc0dd87bb0f6e07a457c85710f0a18bc1a78c671e3a127c1da8655089506a6027803b12ea30dc36d805b061e021c3b7800b06f603ec63081a9080a2d740f7837515f2176448a808f110e21346a58423052e1dbc0488e430fa631aa202c0070546490417d8231054a12220d4c9750076016c04381a905672d7400382a324820bec11887cb04b607bc16141a9807625d407d8c61009e0dec02d830f03520a5e1c38c0283531dbc61b86db00160dd448a884d11f21f340488e4318d6099c31386e3007e16541be86f50bcd03ee02d897503f2021a01dc05b06960e7c4ba805b010e013c57c837701f600ec5ae82970daa06a214bc04f12ea016c04382a304ce001c633876f001623e446d805d03530204635403b81f600ec4ba8c4515f2016c08f8377061e1bbc043876f009e002c15e8fef112e0ca410e8e6b18ce0a5c6358627001e0ed443c89b309f2154c26987870352151a14bc30f06ee047c3b7800b057a3fbc19486dd11f2236c2c4805d022a134c26b8291084631642a78dd6835327d437f40fb92ea00ec1a980fb0c06220a07dc9750efa00ec62284d515f2016c08f830f0dde1dbc027800b075213dc10e8893112e1f2430f864d057a2d744ec924080771bbc011897500b6021c3b7804f0016) (q (ReplayFast.packedGroup 6 0x1a3c3578bf30cee1a9403d80df01ee021c4e1825904aa11f48db800f0f0e0064013840917aa075409c814907aa38540b18d5881ef1b8c357924b040a47643d5824f04aa0c143b081ff048224c47ca836702ba37a206fc47f00de01545d0924b040a47647f891730ec2427c1b380c7057e43fa02ac37104d20c4c3bd86210dee056c33181508087008c021815901ee01ec3e385ff01ca01bc5d0831308fe467c3c2888f0af219dc5f989c308fa408404887491a32344c3918150808705640b080550046270c062830708fe492c06f919f0926049c07681cb17aa07540a4856102ca1bac1c98043205e081c0c3416581be032c14085991cf103de0118349069a2fcc3e3867702ce0d241a6802302ca03da0b3c0230dea1bdc0378dcb0dc60c942ca8de90452057494987aa82bb1eec72c880481ef008c1a687c708fe0d2405180f705c20bd439688ef0f9a235c0b38169174215e43d0815b1dc201bc0da815c82d306440ff81a682cf0d3423f8349014602cc15888d71742056c8ee806f1cfe372c37183251d8e28647b582dc81ef1dec3288023069a1f1c23f834902c2028c1c9838b07120c3491e839f02be03dc0708577074505963498bb282c3028c4ce813b06920d340118be682772aac1a5802314e504de14c8328814701540fa81370146267452d4137933a015405181370c062a4a09bc7c70146015409b899d14c904de0518055133a04dc55a81f50046023c05184450d0a4a2c0a9413783ea008c04780a3088a1a144ce81530b8e015409d821d1b962a442598161076a0f9c268813700f50586559879d252a29ea09dc0550046028c53d830f03ea023c0a9813b00aa028c0118a7b152212cc0b0811312a21b7c047837911e6059417082a11062221c22b83b511ea0b34268416580aa028c4a8824303da07ec0e480d482c3023c1bc8329108220240d9413b83ea008c04780a302a6171c02a807b125604de551815315220b1c34982d68147008c1a5860300aa07d4527801f046241b4051813714ce08c41db924b070e17fc53c824714ea075434881c4826f29ac1188a5d011e08a41a887a1026e02e43e8806e826f2974535876b0c4e1b8c1928137067d028e02a8a6b03ea293c00f823114ba023c11a906d045224cc8b88a670f0e059419a813b105e0e2c538819f0302377c05c82dd119d015601180550f060d3445381fb0146410c00b82e300aa1e0c011834d03f6246470e81f50faa054c059815f011e490423f4087810e2eca0aec3491795028e1a680550f06008c0fd81f50d52180c23f80b30146057c047815302ba387411d816102d20f6469e415f86922ef20aec1531c3a15fc11d83d91a8605746e7415387c61efa02ac023069a01544ce834902a6001c5a14153869a26741a48bd500aa07d40598153179614f42ea89c308b9054e02a8551050e0d344ce834917aa052402a81f501662ef4047815317420c4c0af816705ea15c40e0855302d219d469e824d072216c20b3c99d06920d340fa80b300aa2f540a4815317420c4c3d08bbd0dbe023c1bc8287033206542a981670cea202c67587a6832b07d4143819902be2fcc5de85c7176612cc121819483832fcc5de85c7032a12cc5d94199858609920cacba10f422ef4047828717aa06546e586e3064a0fac7b591c7076a1c441a7843b03c633aa0cacba1011e0a1c037919f05020da46fb8dc103a22f7a0afcba1177a2f54183842700de0da43ec8bde82a717fc02a4141843a050209bc4230fed01564ce834d0692008c5d98349069a26740118bd5029201ec0fa80b30aca0f5408685c7058e04dc02a816302a6024c88d8e9b240a363a0a9c023018a0c1c093847f07be1f549028bbd011e372209bc1f5004601ec5ea83d5021a171c16391611d363a5c88d850917e60a4c09386e90989015603d802317aa0f5402a8e49024e446c5f9410d8b2e0f8c09e81531c8d02ce1a4834d00462b7a02ac3f3240a385201fc5c9054d00d602a86e3006a2f740868bc90166225c01f82ab15ba04dc53c8573251904de0fc803f8166225c484803f00aa026c0728beb006a04343088137092e181a059c03f173e0154189809b16821ad401a8bdd021a2f243b580fd03022b741cf80b281fb22b4428890a81cb1c3c48880610f0a03f204dc0590921015601a810d065e129c02a8ee903f2015e02c85d280ab00fc5cf803517ba129c56e818100aa0c4c3bb80b900de04345e484d70f3e1dac4df8b410fba248c072885110aa2f9447388b10c42122422e8bea80ab00fc35a839701362d0201fc05500de00fc017c231005d00fe253803f021a184456e8057120e2ec480985ff17d5015e0868611168201540378627006a2f743cf876b112a49bc09b8057076a49f4007806984aa492a02ac10d0ed61acc05c803f0c221ddc3c8890700aa2d040c8874f15b9015617d924a809b07047e9403f83f20cba01ac03f018e00fc2df8ee9168200d40378b9f04d2013456e803500de1e746b4801f043a2eec3b58067168101365cf803f006a01bc6b4801f009a2d048d9826900a900fe01f803500de1e746b483fb017204345e482df17c9015601a8d690172007c0868bc917760aac322864108aa3c5a026cd69092100fe01f8be50b7e015402686b51a3e1bc45a040559dd214d2026c03f17ca16fc6b4801f032a3f5c0af85e90841) (ReplayFast.packedGroup 6 0x37741cc40519542092c2a981c90b8e07d405186430046014425d41e582fa217209cc3710f4204e2082c6dd05cd038e2f581d71daa038c2a4405180a204120f1c97503ab2a040e8c34b004600fa082c1050a29073601180c5007d0726226801e838b0f547a741c18d261e620dcd1cd0c6906d68e685208367170c21641a3806a2fca0ccc79d073506563cf8518830f1e7432c416d8eda097a0aec6d7229d04be07b800a818b002c357899d00161abc1a4834b0dd227d45488e87018a01ce093807303d21442062c9f505d90156677800a800703145f3805517ca0e8400140c580aa2f9400186ad01890156001812f17ce0154248412f825e01bc1ee8002825f000c4ba8be7000e0a8c1188be1003e099c24387c70aa60f2464b40c385f60a8c1188d3480ab016400140378dae08b2001c00312ea2f9a001c18715ae030c01b8b3b025e02e40378be1136a01540018be480ab1b643ce86f700aa031c92582e124e104be3c5818715ae030c01b8be10ee62cec4da812f02ba3a1c3078be517ae1b74348879f1226154c31a8c9682bb0d340878a72825f0d34539810f003e08a410e8bb7030e2b5c3b58b3b1bd21654743815d04ce127c033812f0f42031a01bc03701cb1c3c3c28dd101c900de01b87851676061c102816c830f0d340f78a7282db02e43c5876b15ae01bc06382690db21e7448d87a71212215c491818117ae0c4c3bb83590f220dec1a6855314e605b41d7832c82db0f240cd4037818600dc0c88ad682cf13842d08465039a06e48fd41598ede0dd409cc6dd120104ce3c38e2d023349fc14a4101812a0a2c39b40dd83d207dc33d40c781ba308c01180c681bb1ac40118b990696267461140c786962e62053c8eb163100a676285e90b7e031c08081f503da14b40fd82b908ce035472b87b90f761c5c3af91f901ba2894014843d014e18740fa81f901d6165a053c1010bd207d42df80c703da119c762852d0f7607ec0538e57057207e40f1861b08f20b541ad4101866e034406080d30bd2031c2df81f508ce125425084fd0c3a1eec3af86130f560e4401380171f52088c320830c815b16345f9408d822e2c9203cc30f065101b66fe801e809b0d2c01f404b89463ce2010c55300da008402286e303ea012c3b28ddd0c7e27bc08c404b8aa601b4010804d03ea01e404681f31dd2179402286e3009604cc8218faf03ce137c0dd850d0c7e19144f7801f1522254433d8296811b154c2fd8f9f023101e62a9806d0aa63ba402286e3009607d42a9903b1f3e21cc08c85031ad501360fa90c9098d012e8b981a280433ba42a9806d007e012c0108ebf0a1e387c269875f0ece258c03c804d21ed01e62a9811901ee3ba41da834b150202cc5538a5b15262a443d18ab512a20604259849d08ae175441b4021879a154c09c810302023f4c010877f13de18dc1d24021879a04e40818021004e140c2a9924300f2189c7ea811903d60b74417893a80f30f142a9819b08820a0c03c801f0c8618f47ea80a30231012e2a9806d0a2a377428680b1020a1d8c3b380191d320144025801f001e11043c0828312c601e655980b3021a1e5c6f9406d8ce61134377839f078e18e428a8937020900fe01d86ef0fea01e4536803b126629a40368429230200fc53d407980f21a8c01d807914d218941cf8a4f14da48bc1ab8a7b08de241c4848895011a02b41da83d2811b00ec1ab83f50b861cd47d0816680f348bc4ba8a7500760e7c527835714f63b8c48487c714ba0af43cf873500fe29c201dc03b14f21abc01d8a79133a29ec00f876b14d624cc2a28a750dd208c452e86df02da39f41db806f0dea299c31087bc807700ec53d899d00761ac453d403b94d61b6c00f803b02b229b403c81950d4a29d43b9808d14de159c7718907112a385c534408d8c821e1c3e38481030e0aac0468912832b028c01d407980761a3c05c869100f229d20b1c4e10b6e16848528f308077058c01d41878d6210dc53d417f8db605fa0b3c2bd14b905962638cf682c7058c5398a6b02ca038453488f10aea242423741598076056400f403b807629ac5278a6f0db61dac534869709661c74483890d23ba1f34533873105c2492a0b2ca6b0dea29a42ba846f121e230c87485d51b0100ee534801f14d61a5c01d890d0f9a147437a816480771a5c38e846f14de10dc01d815982b20f9a0b2ca6b0f16059403786f714ea1e143da87b70baa0e1c3bb8415203e1bc41558a7282cb172c01d8a73046611ba036ca690aa6158c21b806d14dd058e34b8a6882c31dfc3c3859682bf31ac1ea8cc082b3190c05140f78d5e03da0a4c3bb06a504364948ab281ef07e405140df8c521932059ca932426296a043c231000e1faa001c6e90d5e0c1c0014043a4960e1c8ec83050856177c492916e804b010c347802302b21abc3e386a517e619dc03d80df0dc603dc5d085790f420094155839f008a2f9c0af8e7f0ada0822012c02302b21f1c021868f0d5e2fcc33b86a500f6037c07b85791742021c012810d0b2a1c5438b80b302b211fc4e1878703ae12bc23e852309362f9c25b881503ca345c1468cf4804b056402187c700461a3c3578bf30cee1a9403d80df01ee270c3e58161021a075c257923d004a168a086c6e302b2021c5ea81d5108a05242b283d5021a3a5c785859882c3056402187c70046))))) (q (q (q (ReplayFast.packedGroup 6 0x3f454f8aab0f3a1dbc93787a7123623bc421889700f208743778e6b039a263c03d884703822a9c3358ab48087010c3e38a6480872a4c0118089027a0f8c52d804300820a1c04784c902a602fc07480771ace41b4052801904fe388c2238e271c720a247184089808601040448ab501423bdc08640a18ba2077c044c023007e03f40208ab30142299436c819103c61e5c555891f00861dbc3ce842306ea05ec04485d1025a2a9c2cf81391186263c304412da06a16e451a89a48113008c01f80fd00822acc0508a650db206440f187971556247c0bd83750086108c3ce876f152604342e29035146a0822021c04301122ad417e804301432a7c07e8aab00822acc1548f8723622a9a044c04115661b54050826700861e74011803f025a237446d88870f9e296c92080fd155602246a59264825b0104559805d000e01ea050c2a3008703f40208ab30f3a008c01f876f14ca0dd436c80a1025a1e5c1488042825b01045598a650db2008c01f837501fa2a7c3ce876f025a38a43aa862100f613444c788ec825b01045598a650db2008c01f837501fa1e743b7821d008608740208ab314ca1b64011803f0f3a1dbc0f1831101223a9c11740a194ca010455980a1043a05a43cb812c82d308740208ab314ca1b64011803f06ea03f43ce876f008706441f18042825b010455986d9004600fc1ba879d0ede38ea050c12d073e010407e812d0322078c5328aab004600fc3b78a9302d205f405084410b8a06340efca9b1569063609c88871a95028600d81f3014105f602080fd02fa2acc0c88797031a12548dc84cc831b03f422487031be905f60c8855f0506034c6f8416980822acc07e812d03221e5c0b48df30abe0a0c82987030dfa381a0b4c04101fa04b40b48a93156606443cb8a650db2008c01f8375153e1e740be84a908a62214770417d81fa3c6c224870282d306442af8283017e441a096ca650082008c1f1813d02a604b40b484c9014a15c4060801b087a38941448e3682d305f42318460825b008c0a9812d02fa118c22f80411566299436c8023007e0dd43b781690c9905f6011813d07c603f42cd898f1c9904b6011813d07c6010426480a5017e030400c801b04fe10f471740fd83ea180c3e380b3008200a40868a9314b62acc36b879d004600fc07b8ab5039a12cc22988850f9d0116268807a808720fc03c40418082080c5554041804600fc02181e301fa0874022804107c608fc420889b1fde296c54f836f0f4202ec55a876f06be3c3c48d8aa715461b6c0f08a92808303f410e804514b6008c01f804303c60dbc3d080bb156a1dbc4a88041152604b47f7807902261f1c11a822914ca02cc23b817d155604e4033888704ce23fc6a5417d8146190c47a412d80822a4c05d8ab50db6008c01f804303c60dbc3d084828083173409688431f42010c0f18023007e0dbc3d080bb156a1dbc0208a64825b008c022817d078e03f410e803f0086078c1b7895100f2044c1668a2a81fb063455587c703be003c1da8045004600fc02181e306de1e8405d8ab50ede03f41e381cd152602cc88640fd831a2aac3e381df001e0ed40228a5b004600fc02181e306de0c443d08a9f07c608ac07e8aa71d5a04b455140fd8302470444b80fc8457011401180b304de054a101c7c7008a1b8c01186030f5602cc13785c702a5077e05d8ab50db61b745498f7314c9063600783b5008a008c01f804303c60dbc3d0862701762ad43b7860101322a4c6fe898f153e0f8c0c987c70dba2992022c045073e2a4a022c1a70b9e011204cc4b50db6003c6e583b50d1e04741018d04808b171455380bb156a172c555804303c6008c01f836f0ede254411581f30d020632021c6e301762ad4011803f0ede010c549809903be172c022897f155608ac553879f0411077e05d8ab5004600fc01791d90dc61eac04c804315261b6c3b780b304de0ecc0a985c7039a10cc555923d19ee350451384130379010e4a8839f0085063629b8aa28133008c01f895106ea0ddc1b78a6514b607541c3818d04ee376c8c3809906d6077c492422f94ca078c3cb83710535079e5de8adf011e2d0a0ebc575001505b63b588e1129a05b20b4c61f1c51059e2eb8f6509b61de41ea855d211504ce1e381668247079c360411990261c02012c349069a25d401241098c421f0c0e0409783ea05a2015c0e70dce3af429b83010056025c11782b48057039c09181090dce2864763802b0e51042601181188057075c07386e71d7a3b1c50c802b10c6048c21d802d064637a401184df0f661a7c084813283af039c75e85a88247039c373804509b1039e15281d701ce1e1c63983870be6447417881f70bdd039e0eb878709be085c37887ab01ce0bec1df40e78b0616cc37880e70602048c311892681cf16cc073423b8a8612b41b541d78b6624ac3c384df040a085c37881d7213e039a015c02b0dce18cc13a823a8483100c1fb840f081908ee36583ff0d9d08e61fc81a2846717cc34589d4845b47447c38c8e8457154c7cf898e84471e843cf8ca1019a3052103c44f168507660ec82e483ff137c7f38e6883d73d3c7ae865d1e1907262ab906a825b09842ab80c480a304b40fc8050825f04bc139812f0696008c5df412f8ac604bc096413f8f160d2c196412d804604fa019c5cd006603ac1e386ef025a) (ReplayFast.packedGroup 6 0x19400f413f8f0e29143938233252e036c46040658f0e008c15b84a1087a24bc1b186e30e1e2304366820d13a900560118015019a49cc03285f30d1604fc00f892f041a230209fc39f03c500ce3bb876b00de00cc36c8621165e2cdc2f18b34814b008c0574015802a0294347814f12fe02a4011809b0d5e35a400f8255249602be0778051015e03f60a88316815f1e843ce80af07b606fa03fc791120e0544489816d015d005600a807f003d005605d80a50052190c00a84c70d4a095c42282b2814b00a40548023027e053c02680a9014a02e407e85c31f4206ea07ec0a51282233c31e80b9029e0134054809b01fa058a052c14f009a02a4052809b0377189c6e580fd067e10d40bacdcb0c4e058e1be833e814b026c0a780a5070e1eac7f885ab1bb61eec772914c814b01340a7897f0152008c0088d3900e6054405240738a8a01cc73e41518f160d2c11c414f809a1b8c05c80510dde007c3208d390de21ea436980a903de02941c382c105a6492c086842a814b008c07787770149013601180250099050e0128168824300940a783170dba147a08dc21b017204f47278f2314c2296413486d90236031c3fc8ae4815302a4399801e81531704054881f1bb902a605486570b821eac32285a102ea3772054c0290f1602a41cf897f0dc604842cc40a980521e2c05485f30b3102a604d80410b8200a43c580230b26268c0a885a102c611440a1801f1d7202a20a8c029078e0ccc2cc41318d5e0b4417f8231075904a61d88227245103762ba85691941035e06b8b3d004a00fc06e8131025219bc1b88097173504c63cf87a117b22e6c07ec387021e03f2094c777167a2fac36e876b12362424769800a81bb075c00140d780062cf45f586dd01721cd4098877703ae244a019c06f167a1b643ce80b901ee1ba40988025007e1ddc48981ef0d5e0c1c2248553025200cc10f40d5861e18842c481c709ae3082067c3c501bd010606b83c70d5e01043ae80cf0dd2192407b825305d60892067c6af00821e1409340418d5e1ba405d80f7019e0104008854501ba072a067c6e9143206ec1c580bb01ee033c0a885450dd21abc06a80dd8616037206ac0d50a2218ec39e41bb81ae03dc1e387b90f1a11220a8c0831fe249aa078c47d0e7e1d14386831481af1ba450c80d681bb03c43a240d781ee033c05d8e870e1641643748eab01ae037400881cb017a05447b1844881bb03743748e87089203dc38580bb019e3aac06b926b20b20e2c18a8151897e3f8a06ec0dd01ee177206ec75d09c9035e02083670ec2101a067c0cf01a60e24386902c816f164440e40a98dde46f203ac07503f207ca03ac787050e285405b81cb017e0c2c06e807501ae02a206ec0b700462f2c1ba8287195e010436c8c150c62037442988db02a21d5c03d4151995e06ec1bd802317960c44310824902a106ee0dd89430dea45ac03d40dd80462f2c1888a15039602f405f8309068a074c1bd83af0d8221b205bc22300462f2c1ba8e7f050e32c436e8915109a235405b804101ba080a020c78718e63fc41c380cd03220bc42fe819d211e0102101ccaf00462f2c1438c150c620c441a2815b06f601ec0dd83af1cd61bd465086ef1eee31da05bc585182a080c0118cb10dba2f2c1ba802317960c4473f8223122a213431386e31b9602dc3478c450dea048a101c7870046081406e41239ac60ef206eccb1004a00c45e58c151cfe1b741de83111bce236c06e8caf027222c44438287142a189c371833f084607bc589869918ee10d424688b481bb28540ad809100f60dec3c280dd0f6d00e650a86e90d5e032c01c8b131d0e1c2c0914039942a1ba4176807b00462f2c1188b7506ea087474383b70dea1c1c60a8631061e32bc36c86210d7605442ed88d911be0dfc0c08fef10660d2411f8039053d07ce0128a9e83c7033418c41cd8ffe49041518059070e0aec0e640b5809e1e6c05a41df909a1e4c0c0844b104d07560628bb2835f047c0d7832883a3008c0018cbb077a0ea459241cd8dc2003c8d541c78db20c44490419797be01ec5908cb51842328484c8779023e1d2c44988b682fb008c0628ba882d30744018412fa2b62daa096c7ad0d9104362fb92690f7503f63dd86e3032d03a63bf80230af21fbc02d40a5817204bc48940a18db612d468286f508e21eea044c0250061010e07b91d08083067c0ce8017047500c6011803f008203f40218089014a1384010837506ee0dbc5328a5b03aa00ac6ea917d0b3200c2010c0fd1556028455a8023007e1dbc0208ab301122a4c3ce8043014a1704074842306621754010838e81d303f4555808915260104559879d01422ad4011803f0ede1b5c47c88db008602942e0811d022a0ed403d8ddd0f0a0cdc2cc80cd047a02ce15b843c814b03f455580a1156a02243818a9300822acc36b80430f3a008c01f876f154e043405288f9122a221446d87931a9604547b2807b1546244407381c7016610fc0c8855f0f2e131c78d40a58086008c01f837506ee29941528a5a8143010c86487c714b629940448a9301fa2aac0208ab30f3a008c01f876f0142188403d81cd068e42c2050c08915260104559879d004600fc53283750ede1b5c47c88db0dd2010c50c810d04921ae2044c7330087010455987c714ca1b640218023007e022452d837707c6)) (q (ReplayFast.packedGroup 6 0x1ba405d86af09ca01bc1da879d0c4214fc1898307071a2e8201ac75d04d500ce2bc819100b5007e3c3877f110500661428270802f08144ba8387223a005c00f82c1075e07e40f7801500461d841b38fd320be01943ff8f21249621f406985f7021a09fc40883310f52006472a80ab04b2471200fc387002e07dc0f781f923b2005400f876106ce3f4c174819d004e1ffc13f401f870e44740194017870e447400f802903ea07ec00b8033a1ee1edc17881d8802f007c0fa8975000a00a400a8043070e45c40fd803123b2008c3af876106ce3f4c0ce8017013e00cc1f181530ffe0014882802300b60914053855b10cd00ce014819d004e051c7858d45219e1eec378914c803f0e1c00a82db0ffe064200ac0150d46005401987850e1e1edc1c3895300c218b448881010a99006e0468002802b001400a8025003e006c01a81f70102004429b40358d6200c200dc0150d62007c0118025002a1a3c002807b006207e40f7857b017607542198845098e00d400d8c8919760f5423583bd080a061403e8b848037001403d8023004a00c40f481f7126202ec0fc80150866211426386e30c4e1b2c3e5803f003e075401d81ef0af61a3c034801b19860f54028406980f60f0463e80519dfa157419e81eb02de3a5201fcd0f1a6e1974695403b8ede34a41ea8bd480371b8c05080990462006a01ac4c70866102c5828b2d16322c946948d2b0c9d007e0128005070e4764102924b250a1d843bf8787060a3f4c018892503f21eec10a8de8803700441c4853304323dac45484fc802b26740a186e3216a0f4408781f71bd2005413182f5072202543dd4015821e16540fc83251b96189c91f86e304a61f8c0b9924b02ea3afc0e140058136007c3018051003e005400280350076006c06080a91fc600fc008804d15120e7c01180ef017213ac07e401b80a2007c01f80350022013400a803b073e008c002850500da3f8c00d83b509d602e4077877700fd006e00f86ef073e014400a8005007600d4008803f0a0a01b47f186f5009a2a2401180ef01721e2c83e80690d4a084c23a907921b6027400b801b046a34fc326876303061bfc12d854705c2154c05a841b04820c9c11c831680db128405440698dde0d0434a841d02ed014600f803f006a004402680f521ca1412026c4490986072a01fc0350076007c1cf801500d2013431480b90dde00fc31e80a50b9a2174075403f804600fc0284069803e0e7c01d8035009a0014028802300da03ac0dc8229231a13fc8c7405181720292026c035002200ec0288005111e007c1cf802301de1bbc3c580f700821abc2c88073023500fe377806d0fe617343a083c703c900ee00282050076189c00f86ef007e003c77386c8807f08a400289350b2a00ee3c5810f028500ce0fb8142803f001400a8023003e00d401986e30c4e0cfc16482b7019100ce01f80f7002a00d400f8005009a012c0fa803303f2038c30b803b0f55013601a8011007e14b4026403396ce008c07787770065013601f80f7006a0054011833516ce1ddc0fa80ef006500fe01f80690082007c114804d006a00540088097003e1e2c01186290c7a053c13e8142812f0014011801f045200d411a803f00d2004423b8769063e46341068041002a2a2402680ef0f16009400580970aa601442ba81ff0da204ea04bcb6701720c5a01fc015003e00d40e18005004600fa034c035004601340778015000a1dac05c8a8900d22d9c00588e1117a025c37a87b50baa03341de857521d20b9c63a40cd817215bc18b409796ce2a2405c802301de0c5c3b584dd0ade048a034c005006a004435786e901e101360f7804c807f1b8c313833f056e1ca201ac005040900ce05c80510dd9001601a801f006607e4002803b8c82028a002c03303f21e1c0f6815503f607d401a801f004608d4821803f016223cc0b08005069600ea01fc0331e1600d400f8235045200cc0fc878703da05540fa875d002a008c1e7813d0c8e01a4008819f239200b201ac603006700cc371803f006a0e243d78de90b2a3dac22d4035807e00cc3ae8015006a007c0e182dd012d00d6019875d006a025e04b8392806b1d7401980cd0f0e1e14422803f01e600d401180ef01763af43b0875f002a1e2c1e385911106034405e81f701ea067c0aa813d0a02035a068c78b0f0e1d7401983c7110616440668785108a00fc0798035004603bc05d8ebd0ec21d7c00a80d11f5e133c3dd85010e2e043c2768d79027a035e088870512820482068c0d1085d033675e801501da02bc1e59043021e07a4217902c815f1b8c3448324812f1b8c19282550c9900fe0198ebd01761d847e9878710fa37a438a8064806b025c1cf801f00661b8c3ae8015067e070c39485951dd61ebc12a8392806700d41a5877101721e1c0288791120e01043c280150ed6008c88f803f019a03bc01988e0807f008c01281ef007d00d63c3805101721e143b88761002a008c057813f06ce2a243c8890d0f9a053c1cf8b670696035c001806f006a244c37b80e101b1053e5448051017203bc07e40af81721e1c3ae80150046007c036839f019a02ba09fc2e9102103367f8924b040a0bd43b091d921220d9a054c023056e110a032d1d90c5e492a00ac0a900521e2c00a8591002a033493983af071604fc03285c3073e0bcc31283a680cb) (q (ReplayFast.packedGroup 6 0x236c02e811504ce45dc151812f006900e600480290efe1e1c84c878500f603dc0118e7f0ee21d8401c8bdf015a01bc3108603177a1094108818702f63f4c5d0403986ea0024014877f0f0e42643c2807b003e008c73f830f006616246488cc118d6057c4074035a20a05f4667869307aa1982019c6030011007e3bf800500462f2c004834903f200c2005c0090c063c4c3ae87e905764902004c005003e008c3bf8e7f0f0a1e1c3b8875f00f600240058035036600cc18780390076010c3ce862100a232ec26a885f18c2233400e40518efe1e1403d86f70daa1e743c3805106a612dc34980651a0901463bf878500f60c3c26a806512b9010e38f85c300f633542c88c6b0756057c25b8ed11e9d00ee01c800b006a00cc3bf878500f61e1c1de8043193900e63bf875d007600e4658403b801600d402880330efe014c66f879d007601961a180e880a7002c335803480a300cc3bf878500f618843358cde80770024187800b006a00cc00f877f0f0e1dc43ae8051198200ec66f405180120c3c00580350efe1e1403d801f004639fc3c387710eba014436c866b19862e4429f83b50fd10146187895d09aa19ac661403b8a7e0ed427240358efe00d401d8cd719121e1c65d83bd0f0a01ec3ae8051247e1a3c4068c6080a31dfc01a8c890076335c36d878719760ef426a8009061e002c3c2807b003e008c73f875d170a03a40288cd50dc625fc59281d104de047c047821d00020fa43264051861e257201fc6e90d5e01ca01ac035007700243bf87850eba0d2401886e90d5e47844358126806b00d43bf878500f600ec658803f008732bc2ac8c44807f1dfc01d8c77196212d400f87850f0e16444598845086100ee01a8009061e002c3bf878500f6007c3c387710eba135401d8993113221d401f836f01d248fc3f4868f0866010c7af802f180500fe01a803b007e014400f84d500120c3c3bf878500f61e1c3b8805305de45ec2c884c7086644947a783d10cb63c32029c01f0f0e1dfc2c884c7086634ca028c03f003e00d401d84d500120c3c3bf87850f0e1dc4021c07b0b22131c219917b1e9e34cc234815e807f007c01a803b09aa1dfc3c3875d0fd21e8c80d85911a4d00ee01a84d500120c3c005877f0f0a01ec0118e7f0f0e1d741da87e90f4603a401d895d192202bc61b8845016d00ee00483bb018900d6004800b0efe007c0118e7f0f0e327463e81490f0e1dfc63e878500f61d7401a8cc10f3a1b5c01d8cc30dee12d401f8c190fde12e458c403f8f3a0dbc0cc8d0508022de201dc30f0efe1e1c3ae803b1dee2c6201dc4c1043a478201ac7870efe00d405d8cc2806b1e1c3bf8c7d0ebe00d427a89b30ea22c643f78c1906de0e3c3fd811c806b1e1c3bf8c7d096a1b6c3af8899112a221445e88e908ae37b421185d51bd2462c3d787ff014d002e3bf878500f6007c3c3875d2132002c01a8fad193a32d463e835307763e4c27a8cc111321b8c05d88850f9a330c36d8693055d00d601f800b0efe1e1c84c801f006a328401d8c76807300e48f0403b8bae1dfc3c2807b0f0e1dc462288b302ce40341b28423114632bc8fb88bf1bda32c201ac03f00161dfc3c2807b006a05f464184b107aa11ac3498cd101761ba401d40358efe002401f85d7061e002c3c390990f0a01ec00f80231cfe1dc401a80430c423244635815f1271010e2eb830310f60d7201ac03f0dc600243bf878500f6007c3c38591108a00d4062403f8012002c3bf878721321e1403d801f0ee20ef46638c89007e188466a80bb0b22211463084c70866071201fc79f061e46b4177400b8efe002c8828787213200243c2807b003e008c73f87710eba1bbc2c8803b188a0d4c635817d18c218842eb830f0eb60654177889b114a00c41da8f0f0a5619343238113028a095c0bc403b8efe1e1c2c89105213200243c2807b003e008c73f87710eba00fc01d86af23c21394065887700720ed467984f51126226c021878f1981010e1ea8f551dfe194c3ad403fa20a4264349803f197633541ea830f104100fe8829099007e33041878108807f12dc2ac8caf0b5e333a01dccdf19ae330c6688621061e0c0a005c77f0f0a01ec00f87870dca002c2c888450176330c668804f19ae00d61ea875d0bae059c211812d1ea5002e3bf87870f0a007c00583bd193a32842eb871f0b2231144598845096e3d4c3a68f4e80171dfc3c390990012007c0058cb5061e1e7c1cf8b1906ee06bc34d821d0dba07345bc400b80b21dfc00f878500f600243c390990b22211401a839f001605f45bf8b2107aa1b74696869a80171c7c00540358f0a1e1c37288450efe1644630839f0efe1e1403d83d500120c3c66387872132007c3ae876100462c940e8811f043a0724723864d1126014c72a81df1fa6031a005c5d70df6002a019c75d0ebe03e43d68dd88013008c3bf803503462f2c3c38bd500061e1403d875d001248fc11886f10d1e19345d983b510010026011877f006a19dc0d18bcb0f0e2f5426a80030f0a01ec00f8e7f0eba1d8401980090af22e843d0901b076a02bc4228bb3016e12dc0e7867d17bd002637187870efe008c5ea87611fa61eac00b817b036e170c02d800917bd00ce0118b43034601bc05680330c42042c1338367233d00d63bf802317961e1c5ea878500f6007c3b8875d006a) (ReplayFast.packedGroup 6 0x12dc88d81cf01fa05d43c3810482f30074143815309c61a3c3c281a301b20dc43d0800302ea39fc082cc97020905d60a980138dca0484009814282a70a1c0a881a301b20dc43d0803102a61bd437b807b0f0a1edc1bd8313068a213448a86831cfd054e1438153006205440d180d906e21e8400181751cfe2454480852f109a2354461807b00c6175400e8c97202905d600e84b702ea34143958749051e23ba0bbc4b501e105d63478551223505ce3b7816319e905be211811500f504c600783b511720072039c6af00e606ac1ce40bba032084a039ccef00e602ec01840738262004437486af00e6050a098c6b3026105b63da87b90dea19e2044c5f30011021e043814e810b1114211842500121a340424005800a02220b3c00524bd0116002804480a700140294075800a01d200fc005003d006e002801a82c700140f34161800a081a0afc00506e50576002822c814f001405340fb800a03ea0abc00504b901ee002807a82ab00143904153800a46a20a8c0050ced053e0028578829300142f0405b800a016a0a3c0050af505160028e92828300142aa413f800a10ca09ec005112104ee00287a282730014318412f800a123a049c005012504b600291d0825700148b64127800a323a091c0051405048600289c2823700144bc4119800a288a088c0051429043e0028a4a821b001464e410b800a330a084c005183104060028cba81fb00145ea40f9800a31da07ac00516d503c60028bbc81df001463e40ed800a324a075c005191103a60028b0481c7001459240df800a2cb206ec005159903660028ba081af00145e540d5800a2dd2068c005172103360028b84819700144cd40c9800a335a062c005181d02e60028b4e816f001461640b5800a3052056c00513c102ae0028aea814300145bc4057800a2d0a028c00515bd01060028b18807f001465840398c06001404391d0806300140188c2b00ca00140188c2b0e66005a018c0050042008c0378b2b06ee1dbc52383510f420c44012803100821e1c01f803900561a742c18c8f03361e9c0048857030207f201cc0a9004200e47748057007201043c38351075e139c1c48f9d054500e60028021004601bc2fc8caf015200fc66f80410f0e1e8466a8b2b06ee1dbc5c78c8f003a39c408280a1007100fe00280250062291c01f4041800a02b4020805119bd01060028cc100422cac0548cd50082002409588b1015a1e84011806f06ee1dbc2ec87331921010600280ad198200940188351004202a466a802300de2cac3b78a470b8202ac77485d5171e01041988cdf084604e44438699192203ac37783c706aa41f41b040ad800a33043be802300de0c443d0802101523354595876f195e17e41c08f0f09aa0ea4449889b043a07343e48b8f0c3e04e48f08cde815700143d0802101523354011806f16560ddc3b785c1003a3ba42ae804119be323c2c740a983f2050a052c17b0302149c0044021800a0082051c201002d02863b7891b112e3fbc0c981410eb1027e37783c301bd027627080088137076c00440978b42002204ac5b5001102364d18008811303ec31891a9023e105c2fc408587c21682022d0e7112215e40378b4300062e848d48adf177a079c0d188f900ce12d40de88db043a0ed40ad80448103155c00e407f9f26007203ec58310b101c60a58157001101b635880a280d301c400e405d80520022029c00315be2e840958bd4809f19b4422404d8b860022023c04707ca255a004c97500110126349801c80130014004802183de0222004c00512ea013c0108975000a014c64186ef009a01245bf86dd00462f7c5908189009e00240da8ca1023e01940058861061e246c7f78329043a39ac6e5807b01aa333a004c01d12ea00140298c8300120f1c02e80658016081202ec975000a008c0298c83003a00241e3868f009a01245bf86dd0312013c430805d03f2331a02ec00b01ba0b9a004c00512ea1a9403d868f00a6320c37780091ee2331a004c04d000a25d402480230312013c30084b700ba0814399800880bb2dfc36e88611a0a1bd437b8ccf001e070c2ca4053800a25d40248b7f1642008c026871f031211140478053198e12d400b817d10c23084263826d069e063447783b50846017434786a50a3a01ec37a86f71bd2333a02ecc2116fe0c943428119199e09a46fa405582fe0072029c975000a013c0fc8020809301640038231054601249204021804a0082026c975000a3344043804100a625d404380f7145e008c05d8545199e0edc03d8621009a065a029c0f70dd216b4028c0870081013e011804f06ee0214061809b17bd013e042804f01862c82027c34b15a9010e0b8800080771e740ae888702b100e6349869700f500d628b888280670cec8a4401d80aa001400e401f800e0a8c363807a803b03140118bb2801700cc00a8005001203dc014877f0f0a01ec882800b19be18843bf800901ee00a43c38cc30046068c00f878500f6426435588930afa00c402781c903e20972005c00900521dfc88280230072002c01a801d1ee62d0a00ec0090efe1e1c01490990f0a01ec01186211cfe1dc418788fb11923dcc5bc801d16b900d63bf8059171d002e3bf80350072002c5c740358efe002401480390f0e42643c2807b004639fc3b8803500162d0a01ac6f70c4200a4882830f10be)))) (q (q (ReplayFast.packedGroup 6 0x213446a823f104e1af40b3817b0109033e047803104d20d440a7821d064e0e4c170917f0ae20a746f7800110520ce419d88d51bca370435e86bb049e088407f861f0c96021494d404b802a00c400b837b068a214c46d815b00f61e140fb81a10a66012c767405f8dea1bdc0cf87b6806f00c4212801704d20d44011814f00ee056c01b8f7700f61d5437a805e818b012468240938326000a023c9011186044c02340438016008c31386e304de010a00bc0170125026603381950d31024e0128169012607e406340938132008c06c876f0126053c0628073016e1764443802502d2033c05c81ef01561a6421280db802a00c2067c0210132008c03b8093029e01cc02e80b70172031c06280d902b2221c055869908461dbc461806700aa02d4058c0d3013a048404a40998f3e1e74018809901ce069a04cc0930f3a00c41378017012602ac0c48073016e03143cf805d018e12d40b24093802a005c0188077004201cc05b802301b21dbc3ce814700fb23e446d801e808f12d494884ab008d01b60fc806c80ef01cc00a812c80d7032436d80ea80b701347d04047813a034c465403b8ede246c7f78329043a04c2015c04d02a211ca013c79f0f3a022404d8030803703e408f80e8801f20ec0138e1d13ae01cc263813f001e011c2c1806b124e1ea406983cd078a00ac6e58649003600c40ba82511eb205ac21281228057009c0238927055a0f142c18705029a00ac2fd83950a9100ae09a80468037009c023806b0f52160c007864904a21afa007c83b004e003c0358142801f20ec013800f0c8601f2007c0d30b9e1ea4347883b004e38744eb8073027e131c0678023003600ec015805b124e003c920803102ea109420c8e07011e0582015c83b004e008c069879f1c3a275c039813f024603b4078876f06ee00ac09d8d050dea0d240b481f70a09016e01d868f003620ec013802300e6275c70e805b034601dc01580d080ef04fc263808f00020c9c6f1405b876a20ec013802301a61e7c70e89d700e604fc36d805b00061dbc1bb816f1dae0b842f8405b9076009c01180d30b9e38744eb8073027e131c015879f00b605cc04c80b0807720ec013802301a61e7c2e787a90d1e38744eb8073027e014407480df01c61dbc03b83b50056016c06e8099007600c203bc64d001e39ac30f80310d8a01ea00dc02713ae173c161883b00461ea40398e1d00ee39a4493864d001e154c0b48e6b006201ec06d8093003623dc08b40db804e39a441d8e1d13ae01cc09f84c71a9a39040c280db1c8901de01385cf13ae00ac03b40b1832a047203ec9270285009e81d883b004a05a42c180b11dde137c013807d078a1d848e581f7005617fc48880110bdd02c641d903b004a05a42c183ed2221011e41d8142804f40ec283850b0b9a171c3d483ed0c9a191c49b8073098e009c023802320fa095c03480b102064442058c957063e13a2023c4df0f1214c48c6820f06560c7a013c5cf01a61ea4285850707da193401385c70b9a01cc26389370c8e137c01186a504ae09540348393070a0e0c023880301623f1c3384047824a07dc0234027804e0c6c7eb820b06da48620dac1d3006106ce03d877903063fd20d7c013002906ae2638cf4833f1e1403d401380ae0d443018012822b1884745811480cf23e404c8885043a1a64481806682df05bc075419d8156047c05a4177800605dc0d1419b83de05a2051c1f50145065e0be888300ea12120c8c197055606447c280148333135c7fb9132832f3e1c00b41798f2605e42118322832b10940184081810209820c9cf13005220e473f4189831202e2036c06d0285062604780c4822f03c408b80e882f303247b2810a82df0d3c066415f813a034c28740e189322872037c151009a0f5c0a98095004e483a029c04d02a2057a014c02f01e201cc0d1802901b21e840a38051020a014c02e800311f2477446d87cd117a038404e80d30fc201bc0908095016605ba090c0d3013a17546f6855308da14348ff815281671e143da80950e3202ca070c0f100ba000c005812101c201bc039801f0345038603080e082430174001807303461754044832d1bd9038603d807303461ed437a804901c1014e01780f100520364028818100a63ba42e380d702420054037412180e6068c0908425225222bc46d8115058a01ea029c02901b201440c0802f01e21e840a38105122a1e4c029802b02f2035c3f082f6805f00a406c87a1028e014408286f3122a1e4c7d087f5009a035c0058181226617543dc837b005d061e06180890011007620f801c830b0ff400e418387aa00720bfc55d003905f62b4801c82f316742e941758b3a1102004c5b70011057e2dc800882a716ec0044151886a0022083c4ef0011039e2e2800881a7170400440c389ce002200fc0c3003d030606080d2815f189c0574087810e057a069c0d309f900be3d08106805300a4003807a805301cc0d1802f0062007c017803100e6068c07386f1001600a400188d711de070400e402980e600bc328802905560bc430a40e780e6068c01780310de2039c78580fd0006156400e4133896e0072082c07303461b6c078805902a1004e0bc8153050e054406c83710f42004c4808105113600240f0813301fa0cb406b831d1325004e0098e7e820b0a1c0a881a301b20dc43d08003003a) (ReplayFast.packedGroup 6 0x224c426889f00320d14026837b000e1ee4085848b0baa13540194003800200fc05480b70042037c011800b02ae1bbc06881a30c4e03940b8807b003a224c00c8003009a042c24587b100350076011802102ae037c05b80a90192000401f800d1e1e042c0a580028033213426b818103be06d200bc79f0022017408481410b22060c696400d80ee01cc00c839f01be00fc00687a5004604140ab80590b0a034409380b70c4e0c4400b84d70302077c403883d026e06c2006c0730032003403280b6801b0064006801d091600c436c80d10216055411b80310db20064068815d01be00fc0828311075208740e6401d801a00c436c801901ee00e4068400da3de0064039810b007e01643138ebd0da6122c00e804d02a21b3c133800d076a0f0c1e589931126008c4268323020a01ec3bc81831fea1754029809502f6041c413802d04f602da006c1511bd2189c36782d9009a1934015847b1ed60644006401d803201cc064810b0bae122c01f86270da6164400e83b524fa02bc3f6804f00f601a40c18eb901c23d4a00ec0c90216175c4c9889302f206ca00cc07700b20064011810480331b7406a871f0276006430086d500621b4c242830f003a01ec73587ed043a0ed42608dfb01b9007636e80190c021c7c09d86d50062121419080d50c4e1b4c328800b073e01940b880dd029202e407983ef003a000c26b81df1126211a00ec4850142006e2c881831c8d006600c80590e3e01b403540198dba1c7c369813b1ee2033200bc0c300dd005602c80008023009c000400f800201cc041811b02aa0444056811f00e1001e0448011030d000e044809a8003005400b87a1000618040008077001e008c73f8021025e001c28b835100e603c406b8e210052014426a82cf01f6019c0224015802a00040018601006a001a00ac0010042000c0078077002e1e843008007004604bc00a8e7f0411005628b80f90032006c130401188b21ee2007c00700e6000401f84d50006180428b848b0046068c00b87a100ee008434d80de800f0054039800f0216008c0d1810f000e0004005801706a200943ff816905f60dec1c581f7026a1bfc0f785050252030406f81450f5200f42c38186801f001c007801700ee379c46d8015003e00c2007c0db0046000473f802901ae000c0788ee900fe039a003c023000239fc00b87a106a201dc039814f001e001c0d180f101ae015c47c891511b6213400881af0061004601180011cfe005c3d085d9116201dc0ad826900f6018c2ea818f0111001e00b83510046053c0008e7f0f4201dc008801d1bce245446d884d006e00c4003815b04d201ec279808900c5001e001801d002e0d44011814f000239fc07a800701a900de00b87a1000201dc1a88023029e39fc48d8fef002206940058863006e03540658149004a14dc0a5823f02d202fc05e80c3011208740d48061017500de00b87a10006000403b831100ea047c01d401d80220694000807301da0514068808f003a010c018401d80e600440688001007e043c00b831106a2008c0a78e7f001601dc134802502d20074368807a803b1e843bd862102da175404481810331004600e8011004203a200ec0730042037a008c02101ba046c012816900221234018401180ee005c01180011cfe379c46d800b0d661c941bd803701121ee2007c01706a2008c0a780011cfe1e84039810d01fa03bc08580a10bb2221c02a80410692066a000c003002e1e841a8807700e6008c007800101fa03bc085876f06de176444380210082004405380a11a96108c2ec88c3110e026403380b0802300040078021008201dc00b802301fa0dbc3b787a1122a213408c834902d207dc3ff853306f6029429240018042000426d80030bae012c3b78023002e04bc03b80730596037c00e80e88003034c774804b0046005c097800300e6000407a80d10ede1e840bf82088003005c3d08077004604bc025876f00e6000c300800112363fbc1f888bd002208fc089815f0aa604fc306401180ee1dbc00b87a1122a21341f888bd000618040398291104e05ec04685d5027e182a000c09d01a6012c0118017025e050c001860106a201dc03983f110e222f400080ed01d2011c089815f012e154c1da813f0022181403d85d500c202ca000c7a10ede379c442809d01a609e430083510002037c0238113012e0ed409f8456808f1e843b787a7101618040d8817b011a175409f817f1ecd000604e80d3008e352c0008423024a062c0a9404b8046005c09780030f4201dc03981a301e2014402f80d3013a012c01485d9008e015c0b18809036206340bd842302a5012e0398023000618040bb804a80bf008c039800301e2068c00b812f0039012e774816304f206aa00ec17f096a1a0488185d709b62da43a380311bda108c37188bf0646228c03d81830a5100460c180490039001e3d0817d0411000e039800300da0322001c06d00063ba400b802301260c443b7801500621e841a880eb000e01ec37b862100220ef4025810100be109426b811480bf002c06182170545012e77486f70c4200441de802301260c443b787a109aa1de447388d9003d004600782a501a6040447e80e2800f001c001c0a9004600940b4801706a200440a78015006201dc00180eb019a0c3c134804b00be07bc071808f019e0a7c41688291fde)) (q (ReplayFast.packedGroup 4 0x12343cf84d702820b3a004c007000a019405c8003064200840a3876f001a00c409e807c800f01940548005004202ac05a800700121d4c008810902820ea2004c00500060084055819d06ea1dbc15e8fef00f1001e002821d0152031c00180b5004206741ba82870ede0034000800b013e1bbc0cb81331cd6022c03d85d500921ed437a83b9002e3412002c00b000200843b7800d06de1e844808809122a21340a1800503f20ef40718167161e01340038081020100160a1802106a20014004800f0dfd002601087a10ede00341b780050baa0004004805b0c0204ac165856b12d1002630080050f421dbc006836f0baa065c4b44005801600043d0876f004200341b78003122a213418887b50f721bd41bd8525002a00140c080dd012200c4072807b02660312002c7a10ede0084006836f122a2134292817b1c8618041a88321009a014c0048031000a04e42698725090a0b3a001c0730006008c0d1808706ee028c06f400380ca008406f80b7000200fc08780230016068c001805b030206b43e08524800702dc01181a3062200840ab800b01be02a40648001007e00340688003006209a400c8f0f0216006c0c081ad03a5006e0268089030e030c0b687b903ba187c7ea4019800600c401f8001015202dc01080df0046002c06881a30622) (q (ReplayFast.packedGroup 1 0x1c7c00380050002004c03280d8800f001401180011f4239fc2e8802e800b0024003800500ca02e405480b5015a00840ce8321028e0034000814300b6) (ReplayFast.packedGroup 0 0x4ba80030e660002001c0230006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34698 : (runProg 6 (evenMask 217) (s34698,get4 s34698 0) p34698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h80 h84 h94 h96 h100 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34698 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4546,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R Z5529 u100 100),Z1824,Z1824⟩,⟨Z2454,Z7016,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3672,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,Z4824,Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z5729,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2659,Z7258,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z418 65),Z3840,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),Z5008,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2167,Z6213,Z2167,Z2167⟩,⟨(R Z2850 u63 63),Z7615,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z609,(R Z4206 u100 100),Z609,Z609⟩,⟨(R (R Z1577 u32 32) u63 63),Z5294,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2271,Z6857,Z2271,Z2271⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),Z4614,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1844,Z5564,Z1844,Z1844⟩,⟨(R u57 Z2518 57),Z7064,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z296,Z3718,Z296,Z296⟩,⟨Z1102,Z4869,Z1102,Z1102⟩,⟨(R u71 Z2019 71),Z5766,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u114 Z2693 114),Z7281,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z461,Z3879,Z461,Z461⟩,⟨Z1288,Z5034,Z1288,Z1288⟩,⟨Z2200,Z6579,Z2200,Z2200⟩,⟨Z2884,Z7677,Z2884,Z2884⟩⟩,⟨⟨Z650,(R Z4268 u100 100),Z650,Z650⟩,⟨(R u65 Z1689 65),Z5338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2313,Z6887,Z2313,Z2313⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z4704,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1922,(R Z5668 u100 100),Z1922,Z1922⟩,⟨(R u114 Z2599 114),Z7147,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z322 71),Z3761,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z4928,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,Z5812,Z2070,Z2070⟩,⟨Z2749,Z7363,Z2749,Z2749⟩⟩,⟨⟨Z491,Z4014,Z491,Z491⟩,⟨(R u28 (R u27 Z1351 27) 28),Z5205,(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨Z2232,Z6726,Z2232,Z2232⟩,⟨(R Z2928 u128 128),Z7786,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z696,Z4306,Z696,Z696⟩,⟨Z1743,Z5374,Z1743,Z1743⟩,⟨(R u126 Z2380 126),Z6905,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4774,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1959,(R Z5691 u100 100),Z1959,Z1959⟩,⟨Z2634,Z7204,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z341 7),Z3818,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z4967 u100 100),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5963,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2800 126),Z7552,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u28 Z556 28),Z4082,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1484,Z5259,Z1484,Z1484⟩,⟨Z2249,Z6761,Z2249,Z2249⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z748 71),Z4416,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,Z5398,Z1790,Z1790⟩,⟨(R Z2426 u63 63),Z6953,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4560,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,Z5535,Z1828,Z1828⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7029,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨Z1077,(R Z4842 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2663,Z7263,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z427 65),Z3860,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5013,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2177,Z6425,Z2177,Z2177⟩,⟨(R u127 Z2856 127),Z7621,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z621,Z4216,Z621,Z621⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5304,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2280,Z6863,Z2280,Z2280⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4636,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1895,Z5581,Z1895,Z1895⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7101,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3733,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,Z4885,Z1118,Z1118⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨(R u84 Z2699 84),Z7314,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,⟨Z1313,Z5049,Z1313,Z1313⟩,⟨Z2210,Z6633,Z2210,Z2210⟩,⟨Z2897,Z7707,Z2897,Z2897⟩⟩,⟨⟨Z658,Z4276,Z658,Z658⟩,⟨(R u65 Z1698 65),(R Z5355 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2323,Z6892,Z2323,Z2323⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),Z4722,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,(R Z5673 u100 100),Z1928,Z1928⟩,⟨(R (R u114 Z2608 114) u122 122),Z7156,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z3786,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z4933,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),Z5828,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2766 u125 125),Z7383,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u27 Z503 27),Z4024,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u28 (R u27 Z1397 27) 28),Z5228,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2237,Z6741,Z2237,Z2237⟩,⟨(R u57 Z2935 57),Z7810,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4380,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5379,Z1756,Z1756⟩,⟨(R u126 Z2388 126),Z6910,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3325⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3645,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,(R Z4787 u100 100),Z1032,Z1032⟩,⟨Z1963,(R Z5702 u100 100),Z1963,Z1963⟩,⟨Z2642,Z7221,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z363 71),Z3824,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4976,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z6031,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7582,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u28 Z566 28),Z4092,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5265,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2253,Z6773,Z2253,Z2253⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4484 u100 100),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1805,Z5408,Z1805,Z1805⟩,⟨(R u127 Z2430 127),Z6965,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4578,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z5544,Z1832,Z1832⟩,⟨Z2485,Z7042,Z2485,Z2485⟩⟩,⟨⟨Z268,Z3696,Z268,Z268⟩,⟨Z1082,(R Z4847 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5748,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2671,Z7268,Z2671,Z2671⟩⟩,⟨⟨Z436,Z3866,Z436,Z436⟩,⟨(R u57 Z1242 57),Z5018,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2186 u122 122),Z6435,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2863,Z7654,Z2863,Z2863⟩⟩,⟨⟨Z631,Z4226,Z631,Z631⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5310,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2289 u100 100),Z6869,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3533,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4654,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1902,(R Z5655 u100 100),Z1902,Z1902⟩,⟨(R u121 Z2550 121),Z7113,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3739,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),Z4898,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,Z5786,Z2041,Z2041⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7328,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z483,Z3986,Z483,Z483⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5196 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2220,Z6673,Z2220,Z2220⟩,⟨(R Z2904 u64 64),Z7720,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4284,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1704 65),(R Z5360 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2334,Z6896,Z2334,Z2334⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1006 84),Z4737,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1945 u46 46),(R Z5680 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2613,Z7174,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z3799,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z4940 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u100 100),Z5835,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2771 u125 125),Z7496,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z541,Z4044,Z541,Z541⟩,⟨Z1447,(R Z5248 u100 100),Z1447,Z1447⟩,⟨Z2241,Z6751,Z2241,Z2241⟩,⟨(R u57 Z2943 57),Z7825,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4392,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z5386,Z1765,Z1765⟩,⟨(R u126 Z2394 126),Z6914,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3351⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3653,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,Z4791,Z1049,Z1049⟩,⟨Z1969,Z5710,Z1969,Z1969⟩,⟨Z2647,Z7226,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z367 71),Z3828,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z4994 u100 100),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2136,Z6077,Z2136,Z2136⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7599,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z581,Z4108,Z581,Z581⟩,⟨(R u62 Z1509 62),Z5273,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2257,Z6800,Z2257,Z2257⟩,Z3018⟩,⟨⟨(R u80 Z797 80),(R Z4502 u100 100),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1815 u100 100),Z5413,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2437 127),Z6974,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4594,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z5557,Z1836,Z1836⟩,⟨(R u80 Z2495 80),Z7048,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z287,Z3712,Z287,Z287⟩,⟨Z1095,Z4861,Z1095,Z1095⟩,⟨(R u71 Z2012 71),Z5757,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2689 u20 20) u50 50),Z7275,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z453,Z3875,Z453,Z453⟩,⟨(R u121 Z1271 121),Z5027,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,Z6485,Z2193,Z2193⟩,⟨(R u127 Z2868 127),Z7667,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z644,Z4246,Z644,Z644⟩,⟨(R u1 Z1666 1),Z5333,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2293 u100 100),Z6876,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 Z909 114),Z4666,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1914,(R Z5663 u100 100),Z1914,Z1914⟩,⟨(R u114 Z2590 114),Z7123,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u71 Z318 71),Z3757,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z4923,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z5799,Z2052,Z2052⟩,⟨Z2740,Z7336,Z2740,Z2740⟩⟩,⟨⟨Z487,(R Z4002 u100 100),Z487,Z487⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5200,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2225,Z6695,Z2225,Z2225⟩,⟨Z2916,Z7782,Z2916,Z2916⟩⟩,⟨⟨Z683,Z4298,Z683,Z683⟩,⟨Z1717,Z5369,Z1717,Z1717⟩,⟨(R Z2345 u125 125),Z6900,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),Z4747,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1951,(R Z5685 u100 100),Z1951,Z1951⟩,⟨Z2623,Z7183,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),Z3805,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z4947,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z5863,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z2781 62),Z7533,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z546,Z4068,Z546,Z546⟩,⟨Z1469,(R Z5254 u100 100),Z1469,Z1469⟩,⟨Z2245,Z6757,Z2245,Z2245⟩,⟨(R u57 Z2947 57),Z7835,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4408,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1782,Z5392,Z1782,Z1782⟩,⟨Z2403,Z6926,Z2403,Z2403⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3663,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,Z4796,Z1064,Z1064⟩,⟨Z1974,Z5718,Z1974,Z1974⟩,⟨Z2652,Z7234,Z2652,Z2652⟩⟩,⟨⟨Z387,Z3833,Z387,Z387⟩,⟨(R u96 Z1217 96),(R Z5000 u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2161 u46 46),Z6087,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2828,Z7607,Z2828,Z2828⟩⟩,⟨⟨(R Z596 u92 92),Z4116,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1520 62),Z5283,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2261,Z6823,Z2261,Z2261⟩,(R u57 Z3032 57)⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4520,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1820,(R Z5523 u100 100),Z1820,Z1820⟩,⟨(R u127 Z2443 127),Z6980,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4548,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R Z5530 u100 100),Z1825,Z1825⟩,⟨Z2459,Z7017,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3674,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,(R Z4839 u100 100),Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z5730,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2660,Z7259,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z421 65),Z3854,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1223 96),Z5009,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2171,Z6219,Z2171,Z2171⟩,⟨(R Z2851 u63 63),Z7618,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z611,(R Z4208 u100 100),Z611,Z611⟩,⟨(R u96 Z1581 96),Z5295,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2272,Z6858,Z2272,Z2272⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4616,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨(R u57 Z2521 57),Z7087,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z297,Z3719,Z297,Z297⟩,⟨Z1103,Z4874,Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z5770,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u114 Z2694 114),Z7282,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,⟨(R u28 Z1291 28),Z5039,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2202,Z6587,Z2202,Z2202⟩,⟨Z2885,Z7683,Z2885,Z2885⟩⟩,⟨⟨Z651,Z4270,Z651,Z651⟩,⟨(R u65 Z1692 65),(R Z5352 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2316 u46 46),Z6888,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u62 Z3181 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z4712,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1923,(R Z5669 u100 100),Z1923,Z1923⟩,⟨(R u114 Z2602 114),Z7152,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z324 71),Z3762,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z4929,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z5814,Z2072,Z2072⟩,⟨Z2757,Z7364,Z2757,Z2757⟩⟩,⟨⟨Z492,Z4016,Z492,Z492⟩,⟨(R u27 Z1355 27),Z5206,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2233,Z6727,Z2233,Z2233⟩,⟨(R Z2929 u128 128),Z7798,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4308,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u114 Z1744 114),Z5375,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u126 Z2382 126),Z6906,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3635,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4775,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1960,(R Z5698 u100 100),Z1960,Z1960⟩,⟨Z2635,Z7209,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),Z3821,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1186,Z4969,Z1186,Z1186⟩,⟨(R u121 Z2117 121),Z6011,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7572,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u28 Z560 28),Z4084,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1485,Z5260,Z1485,Z1485⟩,⟨Z2250,Z6767,Z2250,Z2250⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z749 71),(R Z4476 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z5399,Z1791,Z1791⟩,⟨(R Z2427 u63 63),Z6954,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4562,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,Z5538,Z1829,Z1829⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7037,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z261,Z3690,Z261,Z261⟩,⟨Z1078,(R Z4844 u100 100),Z1078,Z1078⟩,⟨(R u7 Z1992 7),Z5744,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2664,Z7264,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1228 96),Z5014,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2180,Z6427,Z2180,Z2180⟩,⟨(R u127 Z2859 127),Z7622,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z625,Z4218,Z625,Z625⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5305,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2281,Z6864,Z2281,Z2281⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z897 114),Z4640,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1897,Z5582,Z1897,Z1897⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7102,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3735,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z4887,Z1121,Z1121⟩,⟨Z2031,Z5781,Z2031,Z2031⟩,⟨(R u84 Z2701 84),Z7320,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z479,Z3976,Z479,Z479⟩,⟨Z1322,Z5052,Z1322,Z1322⟩,⟨Z2212,Z6635,Z2212,Z2212⟩,⟨(R Z2899 u64 64),Z7712,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z669,Z4278,Z669,Z669⟩,⟨(R u65 Z1700 65),(R Z5356 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2325,Z6893,Z2325,Z2325⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3586,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),Z4724,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1931,(R Z5676 u100 100),Z1931,Z1931⟩,⟨(R (R u114 Z2610 114) u122 122),Z7158,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z3787,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z4934,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u100 100),Z5830,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2767 u125 125),Z7384,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z515,Z4036,Z515,Z515⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5230,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,⟨(R u57 Z2936 57),Z7813,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4382,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1757 114),Z5380,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u126 Z2390 126),Z6911,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3326⟩⟩,⟨⟨⟨Z163,Z3647,Z163,Z163⟩,⟨Z1044,Z4788,Z1044,Z1044⟩,⟨Z1965,(R Z5703 u100 100),Z1965,Z1965⟩,⟨Z2643,Z7222,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z364 71),Z3825,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),Z4977,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),Z6033,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2812 126),Z7583,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u80 Z573 80),Z4094,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5266,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2254,Z6775,Z2254,Z2254⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u80 Z791 80),(R Z4486 u100 100),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1808,Z5409,Z1808,Z1808⟩,⟨(R u127 Z2433 127),Z6966,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z5547,Z1833,Z1833⟩,⟨(R u80 Z2487 80),Z7044,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z269,Z3707,Z269,Z269⟩,⟨Z1084,Z4857,Z1084,Z1084⟩,⟨(R u7 Z1997 7),Z5750,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2672,Z7269,Z2672,Z2672⟩⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5019,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2187 u122 122),Z6449,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2864,Z7661,Z2864,Z2864⟩⟩,⟨⟨Z632,Z4228,Z632,Z632⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z5328 u100 100),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R Z2290 u100 100),Z6870,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4656,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1903,(R Z5658 u100 100),Z1903,Z1903⟩,⟨(R u121 Z2551 121),Z7114,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3741,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),Z4899,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2042,Z5792,Z2042,Z2042⟩,⟨Z2719,Z7329,Z2719,Z2719⟩⟩,⟨⟨Z484,Z3988,Z484,Z484⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5197,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2222,Z6675,Z2222,Z2222⟩,⟨Z2905,Z7722,Z2905,Z2905⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4286,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1706,(R Z5361 u100 100),Z1706,Z1706⟩,⟨Z2336,Z6897,Z2336,Z2336⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R Z4739 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1948 u46 46),(R Z5682 u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2617,Z7175,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z332 71),Z3800,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z4941,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨Z2772,Z7498,Z2772,Z2772⟩⟩,⟨⟨(R Z543 u91 91),Z4056,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1455,(R Z5249 u100 100),Z1455,Z1455⟩,⟨Z2242,Z6752,Z2242,Z2242⟩,⟨(R u57 Z2944 57),Z7827,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4394,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1768,Z5387,Z1768,Z1768⟩,⟨Z2396,Z6919,Z2396,Z2396⟩,Z3352⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3654,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1051,Z4792,Z1051,Z1051⟩,⟨Z1971,Z5713,Z1971,Z1971⟩,⟨Z2648,Z7227,Z2648,Z2648⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3829,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u96 Z1210 96),(R Z4995 u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2151,Z6079,Z2151,Z2151⟩,⟨(R u126 Z2818 126),Z7601,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 Z583 80),Z4110,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u62 Z1510 62),Z5274,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2258,Z6801,Z2258,Z2258⟩,(R u57 Z3020 57)⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z4506 u100 100),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R Z1816 u100 100),Z5415,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u127 Z2439 127),Z6976,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z4596,Z859,Z859⟩,⟨Z1837,Z5559,Z1837,Z1837⟩,⟨(R u80 Z2498 80),Z7049,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z293,Z3713,Z293,Z293⟩,⟨Z1098,Z4864,Z1098,Z1098⟩,⟨(R u71 Z2013 71),Z5758,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2690 u20 20) u50 50),Z7276,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨Z456,Z3876,Z456,Z456⟩,⟨(R u121 Z1279 121),Z5029,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6513,Z2194,Z2194⟩,⟨(R u127 Z2869 127),Z7673,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z646,Z4248,Z646,Z646⟩,⟨(R u1 Z1672 1),Z5335,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2294 u100 100),Z6879,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z4668,Z917,Z917⟩,⟨Z1919,(R Z5664 u100 100),Z1919,Z1919⟩,⟨(R u114 Z2592 114),Z7139,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u71 Z319 71),Z3758,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z4925 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z5800,Z2053,Z2053⟩,⟨Z2741,Z7337,Z2741,Z2741⟩⟩,⟨⟨Z488,Z4008,Z488,Z488⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5201,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2226,Z6713,Z2226,Z2226⟩,⟨Z2923,Z7783,Z2923,Z2923⟩⟩,⟨⟨(R u80 Z689 80),Z4300,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1723,Z5370,Z1723,Z1723⟩,⟨(R Z2346 u125 125),Z6901,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4749,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1955,(R Z5688 u100 100),Z1955,Z1955⟩,⟨Z2629,Z7184,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z337 7),Z3806,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z4948,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5864,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2786 62),Z7539,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4074 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1470,(R Z5255 u100 100),Z1470,Z1470⟩,⟨Z2246,Z6758,Z2246,Z2246⟩,⟨(R u57 Z2948 57),Z7844,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4410,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5393,Z1787,Z1787⟩,⟨Z2405,Z6927,Z2405,Z2405⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3665,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z4797,Z1067,Z1067⟩,⟨Z1975,Z5722,Z1975,Z1975⟩,⟨Z2655,Z7235,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z392 1),Z3835,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5003,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R Z2162 u46 46),Z6155,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2847 u63 63),Z7612,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z599,Z4190,Z599,Z599⟩,⟨Z1553,Z5287,Z1553,Z1553⟩,⟨Z2262,Z6833,Z2262,Z2262⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4524,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1821,(R Z5524 u100 100),Z1821,Z1821⟩,⟨(R u127 Z2444 127),Z6986,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4554,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z5533,Z1826,Z1826⟩,⟨(R (R Z2475 u46 46) u64 64),Z7020,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3675,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,(R Z4840 u100 100),Z1075,Z1075⟩,⟨(R u7 Z1986 7),Z5734,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2661,Z7261,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z422 65),Z3858,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5010,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2173,Z6245,Z2173,Z2173⟩,⟨Z2852,Z7619,Z2852,Z2852⟩⟩,⟨⟨Z615,Z4212,Z615,Z615⟩,⟨(R u96 Z1582 96),Z5296,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2274,Z6859,Z2274,Z2274⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z888 u20 20) u50 50),Z4622,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1879,Z5577,Z1879,Z1879⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7089,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z298,Z3722,Z298,Z298⟩,⟨Z1108,Z4879,Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5771,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7283,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z470,Z3918,Z470,Z470⟩,⟨(R u28 Z1300 28),Z5040,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2204,Z6599,Z2204,Z2204⟩,⟨Z2888,Z7699,Z2888,Z2888⟩⟩,⟨⟨Z652,Z4272,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5353 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2318 u46 46),Z6889,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u91 91),Z4714,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z5670 u100 100),Z1924,Z1924⟩,⟨(R u114 Z2605 114),Z7153,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z325 71),Z3763,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z4930,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨Z2758,Z7366,Z2758,Z2758⟩⟩,⟨⟨Z493,Z4020,Z493,Z493⟩,⟨(R u27 Z1358 27),(R Z5223 u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2234,Z6731,Z2234,Z2234⟩,⟨(R Z2930 u128 128),Z7799,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z705,(R Z4374 u100 100),Z705,Z705⟩,⟨(R u114 Z1746 114),Z5377,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u126 Z2384 126),Z6908,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4782,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1961,(R Z5699 u100 100),Z1961,Z1961⟩,⟨Z2637,Z7212,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z361 71),Z3822,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,Z4970,Z1198,Z1198⟩,⟨(R u121 Z2119 121),Z6015,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2806 126),Z7573,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z561,Z4086,Z561,Z561⟩,⟨Z1487,Z5261,Z1487,Z1487⟩,⟨Z2251,Z6768,Z2251,Z2251⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z751 71),(R Z4478 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1802,Z5400,Z1802,Z1802⟩,⟨Z2428,Z6959,Z2428,Z2428⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4564,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z5539,Z1830,Z1830⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7040,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z264,Z3691,Z264,Z264⟩,⟨Z1079,(R Z4845 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2665,Z7265,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z3862,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5016,Z1235,Z1235⟩,⟨(R Z2183 u122 122),Z6429,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z2860 127),Z7623,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z628,Z4220,Z628,Z628⟩,⟨(R u127 Z1594 127),Z5307,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2284,Z6865,Z2284,Z2284⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),Z4642,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,Z5584,Z1899,Z1899⟩,⟨(R u121 Z2544 121),Z7110,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3737,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),Z4895,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2033,Z5783,Z2033,Z2033⟩,⟨(R u114 Z2703 114),Z7326,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5054,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2213,Z6639,Z2213,Z2213⟩,⟨(R Z2900 u64 64),Z7718,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4280,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5358 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2330,Z6894,Z2330,Z2330⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z4734,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1934,(R Z5677 u100 100),Z1934,Z1934⟩,⟨(R (R u114 Z2611 114) u122 122),Z7159,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z3789,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z4935,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,Z5832,Z2080,Z2080⟩,⟨(R Z2769 u125 125),Z7394,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z523,Z4038,Z523,Z523⟩,⟨(R u28 (R u27 Z1404 27) 28),Z5232,(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨Z2239,Z6743,Z2239,Z2239⟩,⟨(R u57 Z2938 57),Z7818,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4384,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1758 114),Z5383,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u126 Z2391 126),Z6912,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3335⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3649,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,Z4789,Z1046,Z1046⟩,⟨Z1966,(R Z5705 u100 100),Z1966,Z1966⟩,⟨Z2645,Z7223,Z2645,Z2645⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3826,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1206 u32 32),(R Z4991 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2126 121),Z6035,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2813 126),Z7585,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u80 Z577 80),Z4096,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5270,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2255,Z6798,Z2255,Z2255⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4488 u100 100),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R Z1813 u100 100),Z5410,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2434,Z6968,Z2434,Z2434⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4584,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨(R u80 Z2489 80),Z7046,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z270,Z3708,Z270,Z270⟩,⟨Z1088,Z4859,Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5753,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2674,Z7273,Z2674,Z2674⟩⟩,⟨⟨Z447,Z3873,Z447,Z447⟩,⟨(R u121 Z1268 121),Z5022,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2188 u122 122),Z6469,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z2865 127),Z7662,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z635,Z4240,Z635,Z635⟩,⟨Z1659,Z5329,Z1659,Z1659⟩,⟨Z2291,Z6871,Z2291,Z2291⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4660,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1905,(R Z5660 u100 100),Z1905,Z1905⟩,⟨(R u114 Z2587 114),Z7120,(R u114 Z2587 114),(R u114 Z2587 114)⟩⟩,⟨⟨(R u7 Z316 7),Z3754,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),Z4901,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,Z5794,Z2044,Z2044⟩,⟨Z2729,Z7330,Z2729,Z2729⟩⟩,⟨⟨Z485,Z3994,Z485,Z485⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5198,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2223,Z6683,Z2223,Z2223⟩,⟨Z2910,Z7770,Z2910,Z2910⟩⟩,⟨⟨(R u80 Z679 80),Z4288,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1712,Z5364,Z1712,Z1712⟩,⟨(R Z2342 u125 125),Z6898,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),Z4742,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1949 u46 46),(R Z5683 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2619,Z7176,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z333 71),Z3801,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z4944,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5848,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2774 62),Z7506,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z544 u91 91),Z4058,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1461,(R Z5251 u100 100),Z1461,Z1461⟩,⟨Z2243,Z6755,Z2243,Z2243⟩,⟨(R u57 Z2945 57),Z7828,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4396,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1773,Z5388,Z1773,Z1773⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,Z3353⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3656,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1056,Z4794,Z1056,Z1056⟩,⟨Z1972,Z5714,Z1972,Z1972⟩,⟨Z2649,Z7232,Z2649,Z2649⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3830,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z4997 u100 100),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2157 u46 46),Z6081,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2825,Z7603,Z2825,Z2825⟩⟩,⟨⟨(R u80 Z585 80),Z4112,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u62 Z1518 62),Z5275,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2259,Z6809,Z2259,Z2259⟩,(R u57 Z3021 57)⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4508 u100 100),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1817,(R Z5521 u100 100),Z1817,Z1817⟩,⟨Z2440,Z6977,Z2440,Z2440⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z4608,Z864,Z864⟩,⟨Z1838,Z5562,Z1838,Z1838⟩,⟨(R Z2501 u128 128),Z7059,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z294,Z3715,Z294,Z294⟩,⟨Z1100,Z4865,Z1100,Z1100⟩,⟨(R u71 Z2016 71),Z5759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2691 u20 20),Z7278,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z458,Z3877,Z458,Z458⟩,⟨(R u121 Z1280 121),Z5031,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6515,Z2196,Z2196⟩,⟨Z2874,Z7674,Z2874,Z2874⟩⟩,⟨⟨Z647,Z4260,Z647,Z647⟩,⟨(R u1 Z1675 1),Z5336,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z932 27),Z4701,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1920,(R Z5665 u100 100),Z1920,Z1920⟩,⟨(R u114 Z2596 114),Z7145,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z320 71),Z3759,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z4926,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,Z5809,Z2055,Z2055⟩,⟨Z2743,Z7339,Z2743,Z2743⟩⟩,⟨⟨Z489,Z4010,Z489,Z489⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5203,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2228,Z6714,Z2228,Z2228⟩,⟨(R Z2925 u128 128),Z7784,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u80 Z691 80),Z4302,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1725,Z5371,Z1725,Z1725⟩,⟨(R Z2347 u125 125),Z6903,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4768,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1956,(R Z5689 u100 100),Z1956,Z1956⟩,⟨Z2632,Z7185,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3808,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z4949,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),Z5866,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z2787 62),Z7541,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4076 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1471,(R Z5256 u100 100),Z1471,Z1471⟩,⟨Z2247,Z6759,Z2247,Z2247⟩,⟨(R u121 Z2955 121),Z7845,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4412,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z5394,Z1788,Z1788⟩,⟨Z2408,Z6928,Z2408,Z2408⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3670,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R Z4814 u100 100),Z1070,Z1070⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨Z2657,Z7242,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),Z3837,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z5004,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2164,Z6183,Z2164,Z2164⟩,⟨Z2848,Z7613,Z2848,Z2848⟩⟩,⟨⟨Z602,Z4192,Z602,Z602⟩,⟨(R u27 Z1564 27),Z5289,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2266,Z6850,Z2266,Z2266⟩,(R u57 (R u27 Z3034 27) 57)⟩,⟨⟨(R u80 Z806 80),Z4528,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1822,(R Z5525 u100 100),Z1822,Z1822⟩,⟨(R u127 Z2446 127),Z7003,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3451,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z830 1),Z4556,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1827,Z5534,Z1827,Z1827⟩,⟨(R (R Z2476 u16 16) u46 46),Z7022,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3677,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z4841 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5735,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2662,Z7262,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5012,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2175,Z6415,Z2175,Z2175⟩,⟨(R u127 Z2853 127),Z7620,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z620,Z4214,Z620,Z620⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5303,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2278,Z6861,Z2278,Z2278⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z4624,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,Z5579,Z1894,Z1894⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7090,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3729,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z4881,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2697,Z7291,Z2697,Z2697⟩⟩,⟨⟨Z476,(R Z3927 u100 100),Z476,Z476⟩,⟨(R u28 Z1302 28),Z5048,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,Z6615,Z2207,Z2207⟩,⟨Z2890,Z7706,Z2890,Z2890⟩⟩,⟨⟨Z657,Z4274,Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5354 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2320 u46 46),Z6890,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),Z4716,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,(R Z5672 u100 100),Z1925,Z1925⟩,⟨(R (R u114 Z2607 114) u122 122),Z7154,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z3784,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z4932,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u100 100),Z5821,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2761,Z7379,Z2761,Z2761⟩⟩,⟨⟨(R u27 Z499 27),Z4022,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u27 Z1367 27),Z5224,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2236,Z6740,Z2236,Z2236⟩,⟨(R u57 Z2933 57),Z7808,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4376 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1755 114),Z5378,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u126 Z2386 126),Z6909,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3322⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1023,Z4785,Z1023,Z1023⟩,⟨Z1962,(R Z5700 u100 100),Z1962,Z1962⟩,⟨Z2638,Z7220,Z2638,Z2638⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3823,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4975,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2121 121),Z6029,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2807 126),Z7575,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u28 Z562 28),Z4088,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5264,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2252,Z6770,Z2252,Z2252⟩,(R u121 Z2963 121)⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4480 u100 100),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1803,Z5401,Z1803,Z1803⟩,⟨Z2429,Z6963,Z2429,Z2429⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4576,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z5540,Z1831,Z1831⟩,⟨(R u80 Z2484 80),Z7041,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z267,Z3694,Z267,Z267⟩,⟨Z1080,(R Z4846 u100 100),Z1080,Z1080⟩,⟨(R u7 Z1995 7),Z5747,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2666,Z7267,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3863,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5017,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2185 u122 122),Z6431,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z2862 127),Z7637,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z629,Z4224,Z629,Z629⟩,⟨(R u127 Z1595 127),Z5308,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2287,Z6867,Z2287,Z2287⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R u84 Z902 84),Z4644,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1900,(R Z5653 u100 100),Z1900,Z1900⟩,⟨(R u121 Z2548 121),Z7112,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3738,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1124 u94 94),Z4896,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2036,Z5784,Z2036,Z2036⟩,⟨(R u114 (R u84 Z2705 84) 114),Z7327,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨Z482,Z3984,Z482,Z482⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5194,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2217,Z6659,Z2217,Z2217⟩,⟨(R Z2902 u64 64),Z7719,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4282,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5359 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2332,Z6895,Z2332,Z2332⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),Z4735,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1937,(R Z5678 u100 100),Z1937,Z1937⟩,⟨(R (R u114 Z2612 114) u122 122),Z7168,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z3795,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z4938,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u100 100),Z5833,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2770 u125 125),Z7495,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z540 u91 91),Z4042,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5233,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2240,Z6744,Z2240,Z2240⟩,⟨(R u57 Z2940 57),Z7823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4388,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),Z5385,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2393 126),Z6913,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3337⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3651,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1047,Z4790,Z1047,Z1047⟩,⟨Z1968,Z5708,Z1968,Z1968⟩,⟨Z2646,Z7225,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z366 71),Z3827,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z4992 u100 100),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2128 121),Z6053,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7598,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u80 Z579 80),Z4104,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u62 Z1507 62),Z5272,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2256,Z6799,Z2256,Z2256⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z4500 u100 100),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R Z1814 u100 100),Z5412,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2435 127),Z6973,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4592,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z5555,Z1835,Z1835⟩,⟨(R u80 Z2493 80),Z7047,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨Z285,Z3710,Z285,Z285⟩,⟨Z1090,Z4860,Z1090,Z1090⟩,⟨(R u71 Z2010 71),Z5754,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2683,Z7274,Z2683,Z2683⟩⟩,⟨⟨Z452,Z3874,Z452,Z452⟩,⟨(R u121 Z1270 121),Z5026,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6473,Z2189,Z2189⟩,⟨(R u127 Z2866 127),Z7665,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z641,Z4244,Z641,Z641⟩,⟨(R u1 Z1663 1),Z5330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2292 u100 100),Z6874,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z908 114),Z4662,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1911,(R Z5661 u100 100),Z1911,Z1911⟩,⟨(R u114 Z2589 114),Z7122,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u7 Z317 7),Z3756,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z4921,Z1129,Z1129⟩,⟨Z2047,Z5798,Z2047,Z2047⟩,⟨Z2735,Z7334,Z2735,Z2735⟩⟩,⟨⟨Z486,Z3996,Z486,Z486⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5199,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2224,Z6687,Z2224,Z2224⟩,⟨Z2914,Z7776,Z2914,Z2914⟩⟩,⟨⟨(R u80 Z682 80),Z4294,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1713,Z5366,Z1713,Z1713⟩,⟨(R Z2344 u125 125),Z6899,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1012 84),Z4743,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1950 u46 46),(R Z5684 u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2620,Z7182,Z2620,Z2620⟩⟩,⟨⟨Z334,Z3803,Z334,Z334⟩,⟨(R u71 Z1169 71),Z4945,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5850,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2780 62),Z7516,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z545 u91 91),Z4060,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1464,(R Z5253 u100 100),Z1464,Z1464⟩,⟨Z2244,Z6756,Z2244,Z2244⟩,⟨(R u57 Z2946 57),Z7833,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4404,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1777,Z5390,Z1777,Z1777⟩,⟨Z2402,Z6923,Z2402,Z2402⟩,Z3355⟩⟩,⟨⟨⟨Z194,Z3661,Z194,Z194⟩,⟨Z1058,Z4795,Z1058,Z1058⟩,⟨Z1973,Z5715,Z1973,Z1973⟩,⟨Z2651,Z7233,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),Z3831,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),(R Z4999 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2159 u46 46),Z6083,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2826,Z7606,Z2826,Z2826⟩⟩,⟨⟨(R u80 Z590 80),Z4114,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u62 Z1519 62),Z5282,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2260,Z6812,Z2260,Z2260⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z4516,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1819,(R Z5522 u100 100),Z1819,Z1819⟩,⟨(R u127 Z2441 127),Z6978,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,Z4610,Z869,Z869⟩,⟨Z1839,Z5563,Z1839,Z1839⟩,⟨Z2507,Z7062,Z2507,Z2507⟩⟩,⟨⟨Z295,Z3716,Z295,Z295⟩,⟨Z1101,Z4866,Z1101,Z1101⟩,⟨(R u71 Z2018 71),Z5764,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2692 u20 20) u50 50),Z7279,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨(R Z1282 u91 91),Z5032,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,Z6577,Z2198,Z2198⟩,⟨Z2878,Z7675,Z2878,Z2878⟩⟩,⟨⟨Z649,(R Z4266 u100 100),Z649,Z649⟩,⟨Z1680,Z5337,Z1680,Z1680⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4702,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1921,(R Z5667 u100 100),Z1921,Z1921⟩,⟨(R u114 Z2598 114),Z7146,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z321 71),Z3760,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z4927,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,Z5811,Z2059,Z2059⟩,⟨Z2744,Z7347,Z2744,Z2744⟩⟩,⟨⟨Z490,Z4012,Z490,Z490⟩,⟨(R u28 (R u27 Z1350 27) 28),Z5204,(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨Z2230,Z6725,Z2230,Z2230⟩,⟨(R Z2926 u128 128),Z7785,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u80 Z693 80),Z4304,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1735 u50 50),Z5373,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u126 Z2377 126),Z6904,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3627,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1019 84),(R Z4772 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1957,(R Z5690 u100 100),Z1957,Z1957⟩,⟨Z2633,Z7203,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z340 7),Z3809,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z4950,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z5869,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2792 62),Z7547,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z555,Z4080,Z555,Z555⟩,⟨Z1472,Z5258,Z1472,Z1472⟩,⟨Z2248,Z6760,Z2248,Z2248⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z746 71),Z4414,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,Z5395,Z1789,Z1789⟩,⟨Z2412,Z6930,Z2412,Z2412⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3671,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,Z4816,Z1072,Z1072⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,⟨Z2658,Z7245,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z3839,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z5005,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2166,Z6207,Z2166,Z2166⟩,⟨(R Z2849 u63 63),Z7614,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z605,Z4200,Z605,Z605⟩,⟨(R u27 Z1565 27),Z5290,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2269,Z6856,Z2269,Z2269⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z811,Z4540,Z811,Z811⟩,⟨Z1823,(R Z5528 u100 100),Z1823,Z1823⟩,⟨Z2449,Z7011,Z2449,Z2449⟩,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34698 ok34698)
