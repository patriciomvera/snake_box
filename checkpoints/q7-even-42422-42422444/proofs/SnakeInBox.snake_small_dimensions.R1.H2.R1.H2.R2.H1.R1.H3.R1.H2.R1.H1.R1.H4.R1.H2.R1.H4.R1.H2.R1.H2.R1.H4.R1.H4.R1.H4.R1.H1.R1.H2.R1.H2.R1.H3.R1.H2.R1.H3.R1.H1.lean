import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s38392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 7231979452087373643814) (lf 90117)) (node (lf 10625756950164884652048) (lf 126454307012636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866527) (lf 126458467762266) (lf 140200551866527) (lf 140200551866527)) (node (lf 745549) (lf 8781587002582412951560) (lf 745549) (lf 745549))) (node (node (lf 106507) (lf 3277151) (lf 8191291225207982391364) (lf 106507)) (node (lf 127005338427555) (lf 9150359772062875484200) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 8265096220299510841420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 8191264172823892541452) (lf 1859683) (lf 1859683))) (node (node (lf 14026940553) (lf 92368305455144) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 7822338316140471222316) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 9372026971011221946454) (lf 16040730831) (lf 16040730831)) (node (lf 1630363545429098538) (lf 7674566193072293806102) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 270345) (lf 1080980468130512980) (lf 270345) (lf 270345)) (node (lf 99517749035156) (lf 8855392018564662329398) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151126) (lf 7674521149379438624776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15168323762) (lf 7010510433512864399392) (lf 15168323762) (lf 15168323762)))) (node (node (node (lf 1597575) (lf 3211569) (lf 7969786166841337839658) (lf 1597575)) (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 128658296356966) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 8191020978444014092300) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112710479093893) (lf 3359083) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786647049) (lf 126455112319016) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 8412724216084984234060) (lf 58829979623499) (lf 58829979623499)) (node (lf 195719848542244) (lf 7231817312605183361044) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 12013756563) (lf 1026919680415924276) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 9371972933313251541088) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856897103) (lf 7674638250666331865110) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120409073868947) (lf 6641584557038233780252) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 126456320278586) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999917878962077846) (lf 8781370829800298774536) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1720444884563640414) (lf 8191210140623480274976) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 2483200005) (lf 3277119) (lf 7969849220534656024624) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 8043744272225569259548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 963886874261880904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202833862863) (lf 7674539165976971395084) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1187979) (lf 3391859) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 8043735271623384268840) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 8855419056655101018196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13208400242012120989734) (lf 7969732111551181389844) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 954862087519248530) (lf 13691347020) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030833321) (lf 9371909858729212428340) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 9372063008604333998182) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485287) (lf 8191264178321450680342) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10537361557) (lf 7822194192156302082076) (lf 10537361557) (lf 10537361557)) (node (lf 1414164371814629402) (lf 16107044936) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973385289) (lf 6494019600652427411464) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 8191327234213792120864) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3260747) (lf 7453376422963449479230) (lf 1122439)) (node (lf 8412526037914533249156) (lf 9371954881531346681884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56629748359235) (lf 1053965465221333064) (lf 56629748359235) (lf 56629748359235)) (node (lf 6510338129) (lf 7453250294686092181516) (lf 6510338129) (lf 6510338129))) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8264952087519248678956) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 9371999948313946046548) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175128745) (lf 7674737328758622568468) (lf 16175128745) (lf 16175128745))) (node (node (lf 963870386419851398) (lf 16107266160) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12148170899) (lf 126456051843126) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 6124985639985762959368) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 202317723713584) (lf 7305676349792728727578) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 6375596055) (lf 6375596055)) (node (lf 1482925) (lf 125358553464916) (lf 1482925) (lf 1482925)) (node (lf 1794139) (lf 8781505937789120135176) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7674638258362913259556) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 8191210143922015158310) (lf 155659)) (node (lf 1008894837821505680) (lf 139648446742556) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1144019321196298414) (lf 139652607492186) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 794653) (lf 5682263784414951669772) (lf 794653) (lf 794653))) (node (node (lf 1155211) (lf 3514795) (lf 8191291226307494019142) (lf 1155211)) (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852103) (lf 8855392030659290234956) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023779) (lf 5903633724897170210836) (lf 15504023779) (lf 15504023779))) (node (node (lf 7674638256168252833928) (lf 11543085063) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 9150566939844758159404) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 9371954915616207143002) (lf 14966972615) (lf 14966972615)) (node (lf 131407411765419) (lf 6272631657866327261206) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269787) (lf 1080983766396960858) (lf 1269787) (lf 1269787)) (node (lf 4228309015) (lf 8412697182392592056374) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748167) (lf 5903651732698609958920) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 7453250305681208459296) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 3375413) (lf 7453367404769078444074) (lf 1335443)) (node (lf 12013887651) (lf 8855355975473992138780) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 131957099724906) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418639) (lf 6272568601973985820684) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7526974222789667537028) (lf 3162479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318121824421) (lf 139649252048936) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291233317385788735498) (lf 9150621000632472748108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15369789637) (lf 7969687075554907602964) (lf 15369789637) (lf 15369789637))) (node (node (lf 3557007381) (lf 12214951990) (lf 3557007381) (lf 3557007381)) (node (lf 8781505959783715651750) (lf 981883680853655604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 9371981940512506298464) (lf 132505178595533) (lf 132505178595533)) (node (lf 110620845065368920025317422) (lf 7674701301061115166742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8043618171440365453450) (lf 756690504137375772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 450601) (lf 8412634134196832010298) (lf 450601) (lf 450601)) (node (lf 48934106603593) (lf 7231862342004387381256) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773386943) (lf 7969876233336327274528) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 7453376415266868084784) (lf 13221568645)) (node (lf 125905424130211) (lf 8265123215508996046876) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377247941) (lf 1080980466318344264) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610245099679) (lf 7010483400919983849484) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695889) (lf 3539315) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 9150548923247225389096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 8634085149367948017748) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007335) (lf 7453250299084138692628) (lf 15504007335) (lf 15504007335))) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 8412724202890844700724) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698586323) (lf 5460866824533992112136) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485231) (lf 6125039693076896153626) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805813389) (lf 98966515908636) (lf 10805813389) (lf 10805813389)) (node (lf 12819325099) (lf 117661435084876) (lf 12819325099) (lf 12819325099)) (node (lf 8120967257) (lf 7010555456314998652936) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3244369) (lf 7674755366246876266558) (lf 1122313)) (node (lf 56628540153895) (lf 9150611967044938924060) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 1144039658134208584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510223393) (lf 7453277316283856453644) (lf 6510223393) (lf 6510223393))) (node (node (lf 2214731785) (lf 9060286475) (lf 2214731785) (lf 2214731785)) (node (lf 1351104630041640972) (lf 7896044227642150830124) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 8265123247394833252438) (lf 5436465223) (lf 5436465223)) (node (lf 16711983273) (lf 8191264177221939052564) (lf 16711983273) (lf 16711983273))) (node (node (lf 188437) (lf 112159514787912) (lf 188437) (lf 188437)) (node (lf 12550824099) (lf 139650191573046) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 7453151213295266594824) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507191877809) (lf 7453340374375221149722) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12819112095) (lf 9150404801462079504412) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 7969876220142187741192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7453340379872779288612) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 7674737338654227218470) (lf 548899)) (node (lf 123156108116112) (lf 981870486714122268) (lf 123156108116112) (lf 123156108116112)) (node (lf 9371806279240076607646) (lf 131956428636256) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12839366270349736509468) (lf 6272559594774731063308) (lf 12839366270349736509468) (lf 12839366270349736509468))) (node (node (lf 1155085) (lf 3457381) (lf 8191291228506517274698) (lf 1155085)) (node (lf 1384489) (lf 8633913988392851816488) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 8855401037858544992332) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772475619) (lf 7305586274501646270484) (lf 15772475619) (lf 15772475619))) (node (node (lf 82814444134824463330082835) (lf 12080701492) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 12080185396) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434573) (lf 8634112174264247173210) (lf 62127843434573) (lf 62127843434573)) (node (lf 130857655943338) (lf 6494001593950499291158) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 85232590831888008332066826) (lf 1026943869403299936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841255) (lf 9150593966940080570422) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 6493974564656153624584) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 7453277327278972731424) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3522869) (lf 7674755355251759988778) (lf 1089541)) (node (lf 55528894275619) (lf 8043735265026314502172) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 139654083887216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424395685918) (lf 7674521151578461880332) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (node (lf 11342766217) (lf 1008898681950765096) (lf 11342766217) (lf 11342766217)) (node (lf 120410282221763) (lf 8265105231896812109908) (lf 120410282221763) (lf 120410282221763)) (node (lf 125909249589412) (lf 7231844334202947633172) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 83418980840616371454885892) (lf 981886982677020730) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11215841098488869093392) (lf 8486421107193269551156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 9150666047623862812768) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090855) (lf 7305793441184017317910) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143888236557) (lf 8043537106642709839900) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606761) (lf 13690830920) (lf 8120606761) (lf 8120606761)) (node (lf 6510288983) (lf 7969732104954111623176) (lf 6510288983) (lf 6510288983)) (node (lf 140203706269886) (lf 7969885240535582031904) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 8191264192615101841456) (lf 11074183301)) (node (lf 125905692598437) (lf 8855419025868775440412) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839618) (lf 1008923970718318664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140202699579551) (lf 7674566187574735667212) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 8412724196293774934056) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 8855464092651374805076) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143526599) (lf 7453340371076686266388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5838921751) (lf 15033491552) (lf 5838921751) (lf 5838921751)) (node (lf 1080961228892078224) (lf 8633913996089433210934) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 6272523563778688778248) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762366017710) (lf 7305631313796454940698) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214846491) (lf 8264952078723155656732) (lf 2214846491) (lf 2214846491)) (node (lf 12550758555) (lf 126457528238156) (lf 12550758555) (lf 12550758555)) (node (lf 136904298930391) (lf 7674638242969750470664) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 7453250307880231714852) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 8191291221909447508030) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553286) (lf 9150620974244193681436) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 1080992560946430024) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 7453340366678639755276) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5436088337) (lf 918820095219302428) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 131956832239784) (lf 5903651740395191353366) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 188425) (lf 123154631229512) (lf 188425) (lf 188425)) (node (lf 3557187621) (lf 8043699250522946633782) (lf 3557187621) (lf 3557187621)) (node (lf 117112082825364) (lf 5903633718300100444168) (lf 117112082825364) (lf 117112082825364)) (node (lf 974899) (lf 8191264180520473935898) (lf 974899) (lf 974899))) (node (node (lf 14966579355) (lf 8412553052910864777244) (lf 14966579355) (lf 14966579355)) (node (lf 11732696719070832541742) (lf 125358687682646) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 120410684874907) (lf 7969885227341442498568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 7969885242734605287460) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 8781587019075087368230) (lf 1204357)) (node (lf 2886000675) (lf 1144000075715379228) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 128658162139236) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034719) (lf 7305577262904345001996) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670247) (lf 117659019165736) (lf 3288670247) (lf 3288670247)) (node (lf 12101460469257547055112) (lf 8486484170782192386124) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15772442787) (lf 6051225691885624573972) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161191059) (lf 954862086377865268) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 9150666044325327929434) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 6494019608349008805910) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 120407060603027) (lf 1117021359777448042) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465887019174) (lf 117660227125306) (lf 104465887019174) (lf 104465887019174)) (node (lf 122609976533143) (lf 7453205256490795139080) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161176) (lf 7305766425083811184672) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 8191327239711350259754) (lf 4630585349)) (node (lf 55528894341157) (lf 8634031075386093895708) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 1035940071326974024) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862875) (lf 7010456379322219577356) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 385055) (lf 3441009) (lf 385055) (lf 385055)) (node (lf 11879653513) (lf 7822338313941447966760) (lf 11879653513) (lf 11879653513)) (node (lf 129207314800843) (lf 9150548947436481200212) (lf 129207314800843) (lf 129207314800843)) (node (lf 65427854647335) (lf 7969714097152671875092) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117110136348821) (lf 1144016569262653498) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 9150539922645040398388) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360118928) (lf 9371999957110039068772) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203907735783) (lf 7674737329858134196246) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88521223397525) (lf 9150341751067296202780) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 15033172040) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 7305658325498614562824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 8191264183819008819232) (lf 3195139) (lf 3195139)))) (node (node (node (lf 73735) (lf 3490121) (lf 7453367415764194721854) (lf 73735)) (node (lf 125906229436549) (lf 8486511165991677591580) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 1008926169741606984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9371954918371161129118) (lf 7969732107153134878732) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 8633913990596238000266) (lf 9150620980841263448104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 9150621005030519259220) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175128805) (lf 7305793440084505690132) (lf 16175128805) (lf 16175128805))) (node (node (lf 118209782210711) (lf 15436144742) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 7674476113383164837896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 6272631660065350516762) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080595991) (lf 9150395794262824747036) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 139651667968076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454570708) (lf 7305766411889671651336) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162383) (lf 7010555471708161441828) (lf 3162383) (lf 3162383)))) (node (node (node (lf 756683911430455428) (lf 3490135) (lf 7674737355146901635140) (lf 756683911430455428)) (node (lf 127004935774371) (lf 94569274638376) (lf 127004935774371) (lf 127004935774371)) (node (lf 963883583311200390) (lf 1144046255204073544) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123709958062240) (lf 7674737324360576057356) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 11879456909) (lf 1116978478823964700) (lf 11879456909) (lf 11879456909)) (node (lf 11879686285) (lf 126455380754476) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 8486529212276024311894) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 7010483406417541988374) (lf 1925227) (lf 1925227))) (node (node (lf 270357) (lf 1008918476045942860) (lf 270357) (lf 270357)) (node (lf 12148170917) (lf 8265096208204882935862) (lf 12148170917) (lf 12148170917)) (node (lf 52232641470535) (lf 7010438362724686807048) (lf 52232641470535) (lf 52232641470535)) (node (lf 1666396739890462770) (lf 6493992592248802672672) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1318945) (lf 117658213859356) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 136353804124246) (lf 105015911309487) (lf 105015911309487)) (node (lf 120410617757850) (lf 8191264170624869285896) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178785) (lf 7453250308979743342630) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 7305766428382346068006) (lf 155653)) (node (lf 123705863954589) (lf 128653330300956) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833775) (lf 128657491050586) (lf 140200551833775) (lf 140200551833775)) (node (lf 745501) (lf 8191327221019652587528) (lf 745501) (lf 745501))) (node (node (lf 221195) (lf 3318163) (lf 7674755370644922777670) (lf 221195)) (node (lf 127005875298467) (lf 98967321215016) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 8412670172889455689804) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913040483) (lf 7969930265536739541004) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879587985) (lf 1026913083346157608) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 8043699245025388494892) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 9372062999808240975958) (lf 13893198023) (lf 13893198023)) (node (lf 1630361895557480490) (lf 7969714098252183502870) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5972959241) (lf 1026938371845161046) (lf 5972959241) (lf 5972959241)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 7969669054559328321544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 7453232291282698944544) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1204363) (lf 3244337) (lf 7231979454286396899370) (lf 1204363)) (node (lf 11476983971) (lf 8412634117704157593628) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 131956831289446) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 8781316788803793485836) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 112711552835717) (lf 3391851) (lf 112711552835717) (lf 112711552835717)) (node (lf 2751766537) (lf 128654135607336) (lf 2751766537) (lf 2751766537)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1603336999258325028) (lf 7305604288900155785236) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14161240211) (lf 1080962875676033076) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 8634112177562782056544) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826438324327) (lf 7231979443291280621590) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6862900449933387776138) (lf 6715371533333206204444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3691421737) (lf 128655343566906) (lf 3691421737) (lf 3691421737)) (node (lf 999917328870719638) (lf 6125057697579801018376) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1720444884563640382) (lf 8781505950983259668512) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 9463472261) (lf 3309887) (lf 7305793455477668479024) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 8265105201110486532124) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289283) (lf 981901273039798344) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202833862815) (lf 7969687071156861091852) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 8265096200508301541416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 9150566961834990714964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108203214782563297027211302) (lf 7453232284685629177876) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 954862087049461892) (lf 14227767303) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030833297) (lf 8265123228703135580212) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 9150666053121420951658) (lf 6107619411) (lf 6107619411)) (node (lf 131407411994831) (lf 7969930271034297679894) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537361549) (lf 8043555121041219354652) (lf 10537361549) (lf 10537361549)) (node (lf 1414164371814563866) (lf 16643981384) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120901717) (lf 7231889363602151653384) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 8781623044573571514400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3342667) (lf 7674737351848366751806) (lf 1237127)) (node (lf 8412526040113556504708) (lf 8486529180390187106332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 1117015860944044104) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690018385) (lf 7674611223571009454092) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968211596) (lf 9150666041026793046100) (lf 114362968211596) (lf 114362968211596)) (node (lf 16711999657) (lf 7969885233938512265236) (lf 16711999657) (lf 16711999657))) (node (node (lf 7896026205551422750854) (lf 16644104312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 128655075131446) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 7010429355525432049672) (lf 119311307530437) (lf 119311307530437)) (node (lf 202317723467824) (lf 7453250302382673575962) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6375858207) (lf 8043600157037493141532) (lf 6375858207) (lf 6375858207)) (node (lf 1482909) (lf 126458065109076) (lf 1482909) (lf 1482909)) (node (lf 6376087627) (lf 7305793433487435923464) (lf 6376087627) (lf 6376087627)) (node (lf 3326223) (lf 7969786163542802956324) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 7305793449980110340134) (lf 286731)) (node (lf 123156108132508) (lf 918820090991411228) (lf 123156108132508) (lf 123156108132508)) (node (lf 1144019321196298398) (lf 125359358771296) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 696397) (lf 5903624713299868942348) (lf 696397) (lf 696397))) (node (node (lf 1269899) (lf 3375461) (lf 8781587036667273412678) (lf 1269899)) (node (lf 8486322021408760414342) (lf 8412535045109425029160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 9150539935839179931724) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772459235) (lf 6051207677487115059220) (lf 15772459235) (lf 15772459235))) (node (node (lf 1204243) (lf 11543863340) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 8412724198492798189612) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 8634103167064992415834) (lf 16040714439) (lf 16040714439)) (node (lf 129207851638955) (lf 6493992586751244533782) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 50031738724379) (lf 1080983766665396314) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691307031) (lf 8634058111277509328950) (lf 3691307031) (lf 3691307031)) (node (lf 119311441748119) (lf 7453178234893030866952) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 7969759139746015428640) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3391797) (lf 7674728333653995716650) (lf 1597587)) (node (lf 15235113123) (lf 9150503880653881835548) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 136355146301546) (lf 15235342531) (lf 15235342531)) (node (lf 69825364418591) (lf 6493929530858903093260) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7527046280383705464964) (lf 3244399) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92919941079177) (lf 918826688061177896) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455107) (lf 9150639015030982262860) (lf 113813212455107) (lf 113813212455107)) (node (lf 15369789605) (lf 6051252713483388846100) (lf 15369789605) (lf 15369789605))) (node (node (lf 5704491029) (lf 1116992772475125814) (lf 5704491029) (lf 5704491029)) (node (lf 1450033) (lf 1080962874132201524) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 8855491120846208843872) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332567638062) (lf 7969849206241004863510) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8043618172539877081226) (lf 7527028272577902870556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120623145) (lf 8043735281518988918842) (lf 8120623145) (lf 8120623145)) (node (lf 66526426882133) (lf 7305649318299359805448) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114710238) (lf 8781532972581023940640) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 7674737344151785357360) (lf 10000375941)) (node (lf 125905692565667) (lf 8412697168098940895260) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 1117009263874179144) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202699612367) (lf 7231844329804901122060) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1302667) (lf 3252619) (lf 1302667) (lf 1302667)) (node (lf 129205167038635) (lf 8265123222106065813544) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 8855446078252865290324) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 7453277320681902964756) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838659603) (lf 14630838362) (lf 5838659603) (lf 5838659603)) (node (lf 8855234388183685070992) (lf 8486511179185817124916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916739) (lf 5682227753418909384712) (lf 14295916739) (lf 14295916739)) (node (lf 140203773452495) (lf 6272613645666841002010) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10537312397) (lf 810733699665920028) (lf 10537312397) (lf 10537312397)) (node (lf 12819325083) (lf 119860458373196) (lf 12819325083) (lf 12819325083)) (node (lf 8120901705) (lf 7231916385199915925512) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 7453232293481722200100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2751602697) (lf 3342673) (lf 7969903271426765963326) (lf 2751602697)) (node (lf 88858040197222780681601030) (lf 9371972895929856196636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1053968763756265544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 7674638245168773726220) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473609) (lf 810733704162213916) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 11543314476) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 8412697199984778100822) (lf 6376005711) (lf 6376005711)) (node (lf 16712081577) (lf 8781559987581718446100) (lf 16712081577) (lf 16712081577))) (node (node (lf 2214780937) (lf 117657073008712) (lf 2214780937) (lf 2214780937)) (node (lf 12550824083) (lf 954863182198407222) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708356) (lf 7674512142180183867400) (lf 118761551708356) (lf 118761551708356)) (node (lf 16174948529) (lf 7969849208440028119066) (lf 16174948529) (lf 16174948529))) (node (node (lf 14966595743) (lf 102265050841116) (lf 14966595743) (lf 14966595743)) (node (lf 34638576148511) (lf 139652204838996) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066955) (lf 8191237149027105013768) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7969849213937586257956) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 7674755353052736733222) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1008892084880998428) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3506533) (lf 8781650089261079969866) (lf 42334217805837)) (node (lf 26940786663461) (lf 11274879016) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 9150548943038434689100) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007363) (lf 7453160227091591118868) (lf 15504007363) (lf 15504007363))) (node (node (lf 10134659219) (lf 12080734260) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 112162266251316) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434569) (lf 8855473103149164445786) (lf 62127843434569) (lf 62127843434569)) (node (lf 129207784521898) (lf 7453232285785140805654) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 85232590957989897477251082) (lf 1117015862219309152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642841239) (lf 9371981917422762115126) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 7010483398720960593928) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 7969786161343779700768) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3277113) (lf 7969903260431649685546) (lf 872488965)) (node (lf 29140078370853) (lf 8265096193911231774748) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (node (lf 105785658223678075989245982) (lf 6051225687487578062860) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 647185) (lf 3342703) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 1026913080728682536) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206375243971) (lf 8486466160781729382484) (lf 129206375243971) (lf 129206375243971)) (node (lf 1892455) (lf 7305631310497920057364) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670547) (lf 1008908580441292858) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126824) (lf 8855355988668131672116) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132506252353681) (lf 9372026976508780085344) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735787) (lf 7453367393773962166294) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15944730714125) (lf 8264898035527627112476) (lf 15944730714125) (lf 15944730714125)) (node (lf 991285) (lf 14227767368) (lf 991285) (lf 991285)) (node (lf 66526426882121) (lf 8191093033839028895752) (lf 66526426882121) (lf 66526426882121)) (node (lf 140203706269886) (lf 8781541979780278698016) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 8781587024572645507120) (lf 13221666949)) (node (lf 99517145063557) (lf 9150566931048665137180) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284410613892) (lf 1053959967663112264) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9371954918371161194702) (lf 7969714092754625363980) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 8486511172588747358248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 9150611997831264501844) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526567) (lf 7674701299961603538964) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84023517546408279781031942) (lf 15033171979) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 12214403126) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 6493884492663606050824) (lf 14430134419) (lf 14430134419)) (node (lf 8855513644349823500462) (lf 7453205266386399789082) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214846487) (lf 8412526031313100505116) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 128656551526476) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930389) (lf 7969786148149640167432) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 7674611236765148987428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 8781587032269226901566) (lf 92918464454789)) (node (lf 88859811120685952352403462) (lf 9150638988642703196188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393151171) (lf 1117021358502264904) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025113761) (lf 7969849200743446724620) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5436219409) (lf 954848892238331932) (lf 5436219409) (lf 5436219409)) (node (lf 11611234445) (lf 119858310889516) (lf 11611234445) (lf 11611234445)) (node (lf 7449731147) (lf 8486511197877514797142) (lf 7449731147) (lf 7449731147)) (node (lf 136354878750888) (lf 7010456384819777716246) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 5972877321) (lf 128652189450312) (lf 5972877321) (lf 5972877321)) (node (lf 3557187605) (lf 8412634131997808754742) (lf 3557187605) (lf 3557187605)) (node (lf 118761551593620) (lf 6051207670890045292552) (lf 118761551593620) (lf 118761551593620)) (node (lf 811091) (lf 8781559990880253329434) (lf 811091) (lf 811091))) (node (node (lf 12819095703) (lf 10469572636) (lf 12819095703) (lf 12819095703)) (node (lf 11732696719070832476190) (lf 126458199326806) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122060489244874) (lf 8191246156226359771144) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277083) (lf 7674755351953225105444) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 8191327237512327004198) (lf 1335429)) (node (lf 11208532131) (lf 7822338307344378200092) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 131956697071716) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701911) (lf 7453151215494289850380) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 112709673787525) (lf 3424615) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786663433) (lf 119858042454056) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039095304) (lf 8855419052257054507084) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8634112179769926238370) (lf 6125012668180596998164) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10403111059) (lf 981883684142137396) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 9372063002007264231514) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 7453250300183650320406) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 120409073885339) (lf 1117024658312331376) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465887019158) (lf 119859250413626) (lf 104465887019158) (lf 104465887019158)) (node (lf 999917878962176198) (lf 7674566185375712411656) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2040024) (lf 7453340377673756033056) (lf 2040024) (lf 2040024)))) (node (node (node (lf 1409392645) (lf 3162431) (lf 8781623050071129653290) (lf 1409392645)) (node (lf 55528894275589) (lf 8855392004271011168284) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 1053954470104891464) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195679) (lf 7231817308207136849932) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 8265060171711282511912) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314768067) (lf 8265123246295321624660) (lf 129207314768067) (lf 129207314768067)) (node (lf 13208400242012121219142) (lf 8191075026037589147668) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 117110136283269) (lf 1105992) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849709) (lf 9371900851529957670964) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670224) (lf 9150666049822886068324) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192058031) (lf 7969885235038023893014) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88521223397517) (lf 6641602571436743295004) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576115755) (lf 15301640264) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769429) (lf 7453232278088559411208) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 8781559994178788212768) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3162443) (lf 7674728344649111994430) (lf 188423)) (node (lf 6641602578041397330052) (lf 8634085118581622439964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839556) (lf 1053962166686400584) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9371954918370892693662) (lf 7453232280287582666764) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 8633913991695749628042) (lf 9150666016837537234984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968260804) (lf 9371981933915436531796) (lf 114362968260804) (lf 114362968260804)) (node (lf 16711999717) (lf 7453367392674450538516) (lf 16711999717) (lf 16711999717))) (node (node (lf 819742003734659206) (lf 15704580202) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282405043) (lf 119858981978166) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 6493992588950267789338) (lf 1974385) (lf 1974385))) (node (node (lf 4228112411) (lf 9371756723147742019612) (lf 4228112411) (lf 4228112411)) (node (lf 1532085) (lf 117661971955796) (lf 1532085) (lf 1532085)) (node (lf 136354006221012) (lf 7453340364479616499720) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211535) (lf 7231916400593078714404) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92368171745412) (lf 3178845) (lf 7969885260326791331908) (lf 92368171745412)) (node (lf 100617059377319) (lf 7822194198753371848744) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035941177349128326) (lf 1144050653250650184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709957996704) (lf 7969885229540465754124) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 14026940557) (lf 810740301231980584) (lf 14026940557) (lf 14026940557)) (node (lf 11611185293) (lf 131952938975276) (lf 11611185293) (lf 11611185293)) (node (lf 14027448523) (lf 9371972927815693402198) (lf 14027448523) (lf 14027448523)) (node (lf 61030076604459) (lf 7231844335302459260950) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 172041) (lf 1117004867103031372) (lf 172041) (lf 172041)) (node (lf 12148170901) (lf 8412670160794827784246) (lf 12148170901) (lf 12148170901)) (node (lf 65427317907527) (lf 7231799291609604079624) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859795) (lf 7453223284083444187168) (lf 1859795) (lf 1859795))) (node (node (lf 6509830173) (lf 119857237147676) (lf 6509830173) (lf 6509830173)) (node (lf 105015911309471) (lf 139652339056726) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 8781559980984648679432) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 7305703377987562766374) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 7453340380972290916390) (lf 286725)) (node (lf 123705863938193) (lf 131951865233436) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551833759) (lf 131956025983066) (lf 140200551833759) (lf 140200551833759)) (node (lf 794709) (lf 8781623031379431981064) (lf 794709) (lf 794709))) (node (node (lf 352267) (lf 3342687) (lf 8191264204709729747014) (lf 352267)) (node (lf 127005875364007) (lf 810740296735686696) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 8486457149184428113996) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181475939) (lf 8781587004781436207116) (lf 7181475939) (lf 7181475939))) (node (node (lf 14027071633) (lf 1035920282600914984) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 8412724223781565628506) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962059) (lf 8191075027137100775446) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 729121) (lf 1117010364661170262) (lf 729121) (lf 729121)) (node (lf 3691405351) (lf 8486466144289054965814) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215052822) (lf 8191029983444245594120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 7969741125347505913888) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335435) (lf 3260721) (lf 7453340383171314171946) (lf 1335435)) (node (lf 12013854883) (lf 8486421093999130017820) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 5682272791614206427148) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 112711552966797) (lf 3441003) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670217) (lf 131952670539816) (lf 3288670217) (lf 3288670217)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1603336999258325028) (lf 7453178241490100633620) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7748434236364146507923) (lf 1116991672695062580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 8855473106447699329120) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438324303) (lf 7305766419586253045782) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 8043492070650799079562) (lf 6862945485923151052828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 450613) (lf 131953878499386) (lf 450613) (lf 450613)) (node (lf 1777753) (lf 6272631650169745866760) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 7305793446681575456800) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 7453367408067613327408) (lf 10000343173)) (node (lf 88255274414894044227608580) (lf 8412679153700431380508) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907840311491) (lf 1008922871206674504) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099727) (lf 6051252709085342334988) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302673) (lf 3473779) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8412670153098246389800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8412724220483030745172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911075) (lf 7010528441314304147476) (lf 16040911075) (lf 16040911075))) (node (node (lf 7822230220957683957892) (lf 14228185172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030800529) (lf 8855419039062914973748) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839151171) (lf 9372063010803357253738) (lf 5839151171) (lf 5839151171)) (node (lf 131407411994799) (lf 8781623039076013375510) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223348365) (lf 8412490002516081475612) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414162721943142426) (lf 17046683720) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 7453250292487068925960) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 6494001601647080685604) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 3178833) (lf 7969885257028256448574) (lf 1368199)) (node (lf 8412526040113757855876) (lf 8634103132980131954716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 1144037459110920264) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018337) (lf 7969759128750899150860) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 16712081637) (lf 7674755343157132083220) (lf 16712081637) (lf 16712081637))) (node (node (lf 2214780949) (lf 16644137080) (lf 2214780949) (lf 2214780949)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 7231790284410349322248) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194321) (lf 7453277323980437848090) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805829787) (lf 8412535038512355262492) (lf 10805829787) (lf 10805829787)) (node (lf 1417373) (lf 128657088397396) (lf 1417373) (lf 1417373)) (node (lf 6376087579) (lf 7453367386077380771848) (lf 6376087579) (lf 6376087579)) (node (lf 3522835) (lf 8191147092427720228900) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 7674728331454972461094) (lf 548875)) (node (lf 1008894837821505680) (lf 954848888547246108) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1144019321196232862) (lf 126458870415456) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 696349) (lf 6051198665889813790732) (lf 696349) (lf 696349))) (node (node (lf 1400971) (lf 3391845) (lf 8781623065464292442182) (lf 1400971)) (node (lf 8486322024707362447494) (lf 8633895973994342301736) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933166964745) (lf 9371900864724097204300) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789635) (lf 7010438369321756573716) (lf 15369789635) (lf 15369789635))) (node (node (lf 1812111379) (lf 94567328710700) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 100067638165556) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 9150612001129799385178) (lf 16040845519) (lf 16040845519)) (node (lf 130857656139978) (lf 7010501420816051503126) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 50031738740763) (lf 1117012563684425818) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 8855419040162426601526) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 6051252706886319079432) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 8781415878990712094752) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597603) (lf 3424565) (lf 7453376411968333201450) (lf 1597603)) (node (lf 8338730055520019054755) (lf 9371864809538799108124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 139653681234026) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 7231799293808627335180) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7527046286980976582794) (lf 3260783) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11342766245) (lf 954855485617012776) (lf 11342766245) (lf 11342766245)) (node (lf 120410416455883) (lf 9150666036628746534988) (lf 120410416455883) (lf 120410416455883)) (node (lf 125909316706469) (lf 6272613642368306118676) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5704687637) (lf 12483387450) (lf 5704687637) (lf 5704687637)) (node (lf 62125695672361) (lf 1144013269854912564) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 9150639026026098540640) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332299202606) (lf 8191210135125922136086) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1286173) (lf 7822176177757792567324) (lf 1286173) (lf 1286173)) (node (lf 991287) (lf 9150539925943575281722) (lf 991287) (lf 991287)) (node (lf 5973401685) (lf 7453223270889304653832) (lf 5973401685) (lf 5973401685)) (node (lf 17114710206) (lf 7453376406470775062560) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 7674755358550294872112) (lf 11074117765)) (node (lf 125906229436579) (lf 8486484144393913319452) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1144030862041055304) (lf 125907840311429) (lf 125907840311429)) (node (lf 140202699612319) (lf 7305631306099873546252) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1433739) (lf 3375481) (lf 1433739) (lf 1433739)) (node (lf 102816082649251) (lf 8412697174696010661928) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 7231979442191768993812) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691241495) (lf 14630871130) (lf 3691241495) (lf 3691241495)) (node (lf 1080961229026328720) (lf 9371954894725486215220) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 7010483408616565243930) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 720662262378037388) (lf 7527082315773431414812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550824107) (lf 123158993305676) (lf 12550824107) (lf 12550824107)) (node (lf 123709622509781) (lf 7305703361494888349704) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 7969741127546529169444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899086345) (lf 3391829) (lf 8191264200311683235902) (lf 4899086345)) (node (lf 88859811084653856798556166) (lf 8634112140179386712092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1080990361923141704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738332016672) (lf 7969786150348663422988) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5435957257) (lf 10470121500) (lf 5435957257) (lf 5435957257)) (node (lf 11879686315) (lf 112161729380396) (lf 11879686315) (lf 11879686315)) (node (lf 7449747535) (lf 9150566962934502342742) (lf 7449747535) (lf 7449747535)) (node (lf 136355549855972) (lf 8191327227616722354196) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 270359) (lf 119856096297032) (lf 270359) (lf 270359)) (node (lf 6863008549520194945170) (lf 1008906378532159542) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118761551708308) (lf 7969660047360073564168) (lf 118761551708308) (lf 118761551708308)) (node (lf 132507124760752) (lf 7674755346455666966554) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10671579287) (lf 7822257242551085383708) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705591) (lf 119861129461846) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 7453376393276635529224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 8781505953182282924068) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 7969903258232626429990) (lf 1106053)) (node (lf 2617548835) (lf 1053928081825792028) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 139653010145376) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 80999653353768227677749252) (lf 3539301) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782949) (lf 112161460944936) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852041) (lf 8265123241897275113548) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007331) (lf 7674521155976508391444) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403094675) (lf 98965106786356) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 9150621008329054142554) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071985919098699946) (lf 7969741119849947774998) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 85232590957989897410068490) (lf 1144039658738401380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 12482838586) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 7231844327605877866504) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 8781442900588476366880) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 8191264189316566958122) (lf 1409359877)) (node (lf 55528357437477) (lf 8412670146501176623132) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530236715075) (lf 954875276826345544) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025195735) (lf 6125012663782550487052) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 385035) (lf 3375473) (lf 385035) (lf 385035)) (node (lf 11879653541) (lf 1053934678895558696) (lf 11879653541) (lf 11879653541)) (node (lf 129207314784459) (lf 8634040113371674230868) (lf 129207314784459) (lf 129207314784459)) (node (lf 56631493189671) (lf 7453205263087864905748) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117110136283283) (lf 1053944576715079738) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 9371864822732938641460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898670284) (lf 9372063005305799114848) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192090831) (lf 7674728322658879438870) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1946378253) (lf 8412471988117571960860) (lf 1946378253) (lf 1946378253)) (node (lf 991273) (lf 14362001480) (lf 991273) (lf 991273)) (node (lf 5973401673) (lf 6494001586253917896712) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 7674755349754201849888) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 8191327243009885143088) (lf 13221798021)) (node (lf 125906229469349) (lf 9371927859933582409756) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 1117010363385823304) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8265145767599913156766) (lf 7010501415318493364236) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 9150593959243499175976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 8634112170965712289876) (lf 114912724082829) (lf 114912724082829)) (node (lf 127008828350631) (lf 7969849205141493235732) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 100615985488019) (lf 15301927012) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 7231754255613330292744) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762365821102) (lf 7674566195271317061658) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 4228128799) (lf 8486313007608072929308) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 131955086458956) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570708) (lf 8191147077034557440008) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 7969759141945038684196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756683911430455428) (lf 3408215) (lf 8191327250706466537534) (lf 756683911430455428)) (node (lf 96218610196643) (lf 9150666010240467468316) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023044291) (lf 1144042956669141064) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709622460577) (lf 8781505939988143390732) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731940489) (lf 981870490002604060) (lf 9731940489) (lf 9731940489)) (node (lf 11879686309) (lf 123156845821996) (lf 11879686309) (lf 11879686309)) (node (lf 6375989319) (lf 8855446079352376918102) (lf 6375989319) (lf 6375989319)) (node (lf 136355549855912) (lf 7453178242589612261398) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 729111) (lf 954875280517398604) (lf 729111) (lf 729111)) (node (lf 3557072917) (lf 7896161326730020814902) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 6124994647185017716744) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 8781587012478017601562) (lf 811059) (lf 811059))) (node (node (lf 14966579351) (lf 112160655638556) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719070564040734) (lf 128657222615126) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122060489244826) (lf 7674755336560062316552) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293467) (lf 8781559996377811468324) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 7010555475006696325162) (lf 1597573)) (node (lf 11476967587) (lf 7896125283639350624284) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 136354743648356) (lf 6644359235) (lf 6644359235)) (node (lf 53332690001951) (lf 7674512144379207122956) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112710479126669) (lf 3457383) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751782921) (lf 123156577386536) (lf 2751782921) (lf 2751782921)) (node (lf 12101460473106039078920) (lf 9150566957436944203852) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876069) (lf 6272586620770541846548) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 1008905281637974068) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (node (lf 62127843385361) (lf 8634103170363527299168) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929871) (lf 7010555464011580047382) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 120407194820755) (lf 1144050654123114616) (lf 120407194820755) (lf 120407194820755)) (node (lf 100617260679318) (lf 123157785346106) (lf 100617260679318) (lf 100617260679318)) (node (lf 999917878962176150) (lf 7969714090555602108424) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089087) (lf 7674701306558673305632) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3211583) (lf 7231979457584931782704) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 9150539909450900865052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 1080976068271767624) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862871) (lf 7305604284502109274124) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 8412634124301227360296) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 8412697198885266473044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13208400242012121219110) (lf 7305649324896429572116) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 810733704834072708) (lf 589835) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849705) (lf 8265105214304626065460) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898653840) (lf 9150639029324633423974) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203907735759) (lf 7674755344256643710998) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805813403) (lf 94568469331996) (lf 10805813403) (lf 10805813403)) (node (lf 34638576050203) (lf 15435874376) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 7674593206973476683784) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 7969930276531855818784) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 3195211) (lf 7969876249829001691198) (lf 319495)) (node (lf 8412526040113757855906) (lf 8855446047466539712540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 1117012562409111624) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 7010528436916257636364) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7600842271574581133446) (lf 3359103) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 8855491114249139077204) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15504023721) (lf 7674728321559367811092) (lf 15504023721) (lf 15504023721))) (node (node (lf 963857191810515078) (lf 15704612970) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550840499) (lf 123157516910646) (lf 12550840499) (lf 12550840499)) (node (lf 5704933445) (lf 5682263782215928414216) (lf 5704933445) (lf 5704933445)) (node (lf 62129856716849) (lf 7453223280784909303834) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375596059) (lf 100066027552796) (lf 6375596059) (lf 6375596059)) (node (lf 1532077) (lf 119860995244116) (lf 1532077) (lf 1532077)) (node (lf 136354476007638) (lf 7674701293364533772296) (lf 136354476007638) (lf 136354476007638)) (node (lf 3244303) (lf 7305703376888051138596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92368641532038) (lf 3211615) (lf 8191246189211708604484) (lf 92368641532038)) (node (lf 127005338443943) (lf 8264916056523206393896) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 7896161338824648720460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976446263456) (lf 7674755338759085572108) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10805715081) (lf 11275395112) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 136350985551916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 9371981935014948159574) (lf 14027448519) (lf 14027448519)) (node (lf 58830516477995) (lf 7305631311597431685142) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5972860937) (lf 1008922874092453972) (lf 5972860937) (lf 5972860937)) (node (lf 99517816152213) (lf 8486457137089800208438) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 7305586267904576503816) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 7969732118148251156512) (lf 1859763) (lf 1859763))) (node (node (lf 53328528777233) (lf 123155772080156) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866551) (lf 123159932829786) (lf 140200551866551) (lf 140200551866551)) (node (lf 794715) (lf 7969930263337716285448) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 7453277330577507614758) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 7969849215037097885734) (lf 548869)) (node (lf 88521290514576) (lf 136349911810076) (lf 88521290514576) (lf 88521290514576)) (node (lf 860289795624386718) (lf 136354072559706) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 794701) (lf 5534689831825006821388) (lf 794701) (lf 794701))) (node (node (lf 614411) (lf 3408225) (lf 7969930297422576746566) (lf 614411)) (node (lf 6715398561535624495238) (lf 8264952085320225423400) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 8634031101774372962380) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181492323) (lf 5682272796012252938260) (lf 7181492323) (lf 7181492323))) (node (node (lf 14027202705) (lf 1053934681110429736) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962027) (lf 6125057705276382412822) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 729097) (lf 1008926172627337306) (lf 729097) (lf 729097)) (node (lf 4228309031) (lf 9371909859828724056118) (lf 4228309031) (lf 4228309031)) (node (lf 122610110882003) (lf 8781325793804024987656) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 7010528447911373914144) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 3309873) (lf 8781505956480817807402) (lf 1597579)) (node (lf 15235080355) (lf 8633995046589074866204) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 6051207673089068548108) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 6346382602072256233604) (lf 3457387) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10920688686960707141640) (lf 136350717116456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 99740291233317385855918090) (lf 9371972922318135263308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 195719848296484) (lf 7674539170375017906196) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 9150621011627589025888) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291535) (lf 7453340372176197894166) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 8043618172539944263818) (lf 92369446043676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120623157) (lf 136351925076026) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348821) (lf 6493992579054663139336) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884026638398) (lf 7674728328156437577760) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 7674728336952530599984) (lf 11074084997)) (node (lf 99517145063587) (lf 8855401011470265925660) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377182403) (lf 1053958868151468104) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699612375) (lf 6272613637970259607564) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1433745) (lf 3506547) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 8265105207707556298792) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 15504007367) (lf 7305676346494193844244) (lf 15504007367) (lf 15504007367))) (node (node (lf 954862087519248516) (lf 14227767307) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 797232803100295312) (lf 9371927873127721943092) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430150867) (lf 9372063014101892137072) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485263) (lf 6051252716781923729434) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805813397) (lf 6715425576528734748700) (lf 10805813397) (lf 10805813397)) (node (lf 12819325107) (lf 116561923440716) (lf 12819325107) (lf 12819325107)) (node (lf 6510288969) (lf 7674611221371986198536) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 7010510435711887654948) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3211601) (lf 8781541996272953114686) (lf 1630343)) (node (lf 1368103) (lf 8855464061865049227292) (lf 1368103) (lf 1368103)) (node (lf 47834057990211) (lf 1117018059967332424) (lf 47834057990211) (lf 47834057990211)) (node (lf 53332689952801) (lf 7010555458514021908492) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458404) (lf 102266124582956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 9372062998708729348180) (lf 5436465227) (lf 5436465227)) (node (lf 16175112361) (lf 7969903248337021779988) (lf 16175112361) (lf 16175112361))) (node (node (lf 1543675913) (lf 17046790270) (lf 1543675913) (lf 1543675913)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7305577260705321746440) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194289) (lf 7231979445490303877146) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805829783) (lf 8855256896282189807644) (lf 10805829783) (lf 10805829783)) (node (lf 102266662387868) (lf 131955623329876) (lf 102266662387868) (lf 102266662387868)) (node (lf 6107521051) (lf 7674728314962298044424) (lf 6107521051) (lf 6107521051)) (node (lf 3227925) (lf 7231979450987862016036) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3424553) (lf 7453376409769309945894) (lf 286739)) (node (lf 123156108132496) (lf 963856087936204828) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019320927797406) (lf 128657893703776) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 630813) (lf 6124985642184786214924) (lf 630813) (lf 630813))) (node (node (lf 1663115) (lf 3424613) (lf 7969930299621600002122) (lf 1663115)) (node (lf 8486322024707295297670) (lf 102265856147496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 8043744298613848326220) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789603) (lf 7231799298206673846292) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 9371972930014716657754) (lf 1712209) (lf 1712209)) (node (lf 130857656139946) (lf 7453223278585886048278) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 85231410240267290920763402) (lf 1144034160575987719) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 8412724203990356328502) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 6125039683181291503624) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 7010555469509138186272) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 7674737340853250474026) (lf 7158066364012550996100)) (node (lf 1351717) (lf 7896161312436369653788) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 136355548954736) (lf 15235375299) (lf 15235375299)) (node (lf 105785658228184424664121374) (lf 7453160222693544607756) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653543) (lf 981877083783888936) (lf 11879653543) (lf 11879653543)) (node (lf 129206509478091) (lf 8043744303011894837332) (lf 129206509478091) (lf 129206509478091)) (node (lf 15369543845) (lf 7010483405318030360596) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 102263910105146) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672337) (lf 8265060178308352278580) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 9371999954911015813216) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361574202983892762670) (lf 8781505945485701529622) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 18143888236565) (lf 7895963154052764991516) (lf 18143888236565) (lf 18143888236565)) (node (lf 434217) (lf 9371972912422530613306) (lf 434217) (lf 434217)) (node (lf 53332287348809) (lf 7674584199774221926408) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114579134) (lf 7674737335355692335136) (lf 17114579134) (lf 17114579134)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 7969903263730184568880) (lf 13221601413)) (node (lf 95119098552453) (lf 8634058096983858167836) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182341) (lf 981902372551442504) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202699579599) (lf 7453205258689818394636) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1695883) (lf 3408249) (lf 1695883) (lf 1695883)) (node (lf 129204361715875) (lf 9150566937645734903848) (lf 129204361715875) (lf 129204361715875)) (node (lf 5167996941) (lf 9371954912317672259668) (lf 5167996941) (lf 5167996941)) (node (lf 15503777959) (lf 7305766418486741418004) (lf 15503777959) (lf 15503777959))) (node (node (lf 5838725143) (lf 15033171975) (lf 5838725143) (lf 5838725143)) (node (lf 1080961229026295952) (lf 102266795671606) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698602707) (lf 6051162634893771505672) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017742) (lf 7231844337501482516506) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302559) (lf 7896017197248293535772) (lf 1302559) (lf 1302559)) (node (lf 12550824091) (lf 125358016593996) (lf 12550824091) (lf 12550824091)) (node (lf 136903762043093) (lf 7453277314084833198088) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326217) (lf 7010528450110397169700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899282953) (lf 3473749) (lf 7969930293024530235454) (lf 4899282953)) (node (lf 88859811120682653817520134) (lf 8855473069064303984668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 1144040757645852744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179345) (lf 7231979437793722482700) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3288604689) (lf 85771235688476) (lf 3288604689) (lf 3288604689)) (node (lf 11611234469) (lf 116559775957036) (lf 11611234469) (lf 11611234469)) (node (lf 5302214727) (lf 9371927891819419615318) (lf 5302214727) (lf 5302214727)) (node (lf 1117024664420122792) (lf 8781623037976501747732) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5972959255) (lf 123151745351691) (lf 5972959255) (lf 5972959255)) (node (lf 1482805) (lf 1116992771199664182) (lf 1482805) (lf 1482805)) (node (lf 972894631594852500) (lf 5682272789415183171592) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974947) (lf 7969903251635556663322) (lf 974947) (lf 974947))) (node (node (lf 12819095707) (lf 8043618171436002656284) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 123159664394326) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 7674737322161552801800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 7674737337554715590692) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 8191264187117543702566) (lf 1138821)) (node (lf 2885984291) (lf 1116978477548503068) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 126459138850916) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 7231790286609372577804) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 22542605918217) (lf 116559507521576) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095364) (lf 8412697194487219961932) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15772442819) (lf 7969669061156398088212) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013707411) (lf 918833289358835764) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 9371981937213971415130) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 8191102048734865047574) (lf 1957999) (lf 1957999))) (node (node (lf 120407194837147) (lf 1117019160754192486) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 7305631303900850290696) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7231979448788838760480) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 8781587021274110623786) (lf 2483101701)) (node (lf 55528894308389) (lf 8486457122796149047324) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042021443) (lf 981896874993221704) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195727) (lf 6272586616372495335436) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 385031) (lf 3408241) (lf 385031) (lf 385031)) (node (lf 11342749833) (lf 1116985074618269736) (lf 11342749833) (lf 11342749833)) (node (lf 120410416439491) (lf 8855401042256591503444) (lf 120410416439491) (lf 120410416439491)) (node (lf 61029808136231) (lf 7674566191972782178324) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108525670533) (lf 1116994971498381370) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795094032) (lf 8486457135990288580660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1008921229322190992) (lf 9371981942711529554020) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192090799) (lf 7969876227838769135638) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143888187405) (lf 8633832917002489233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058061565992) (lf 14630469704) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 8120901719) (lf 7231871349203642138632) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 7969903254934091546656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7305793463174249873470) (lf 7231862348606289805445)) (node (lf 125905424130181) (lf 8412724189696705167388) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276495052932) (lf 1144031961552699464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9371954918371161194654) (lf 7453223273088327909388) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 8633913991695816810634) (lf 9150611973642008690728) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 8855473099850629562452) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071983720075411622) (lf 8781505944386189901844) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 118209782145171) (lf 15301959780) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762097385646) (lf 7969714100451206758426) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6375612447) (lf 8633886960198017777692) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 136353133035596) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159866687700) (lf 7231979435594699227144) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293453) (lf 8781415881189735350308) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79174032212100) (lf 3424599) (lf 8781623061066245931070) (lf 79174032212100)) (node (lf 100616656707747) (lf 9372062967922403770396) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023109831) (lf 1117024657037197384) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958062288) (lf 7453376395475658784780) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 10805715085) (lf 1008892087766876188) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 9150593984532266614870) (lf 7449731143) (lf 7449731143)) (node (lf 136355549839528) (lf 6051252714582900473878) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 2214764553) (lf 981896878281670732) (lf 2214764553) (lf 2214764553)) (node (lf 1387137825643986964) (lf 8043735279319965663286) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 6493929528659879837704) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 6125057710773940551712) (lf 679987) (lf 679987))) (node (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 96114251522628260181950494) (lf 131955757547606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489179290) (lf 7969903241739952013320) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326235) (lf 7969930278730879074340) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 7453277332776530870314) (lf 1204359)) (node (lf 12013838499) (lf 8043699236229295472668) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 139653278580836) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 7969660049559096819724) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 112711552868493) (lf 3506535) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670245) (lf 125355600674856) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 9371927886321861476428) (lf 1663051) (lf 1663051)) (node (lf 195719848542276) (lf 7010456383720266088468) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 14161207443) (lf 1008905281906409524) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 9150612004428334268512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826572574823) (lf 7453277321781414592534) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120409073901723) (lf 6346436651858344083484) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465886920854) (lf 125356808634426) (lf 104465886920854) (lf 104465886920854)) (node (lf 972895731106496662) (lf 8191075019440519381000) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69826438225983) (lf 7969849211738563002400) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630618117) (lf 3244351) (lf 7453340386469849055280) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 9371900838335818137628) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042086981) (lf 1117004865827602504) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162911) (lf 7453178237092054122508) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827026571307) (lf 9150503887250951602216) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634004080183119200394) (lf 8486484175180238897236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13208400238163494748198) (lf 7453223277486374420500) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 954848892909928580) (lf 1138760) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318390276241) (lf 8855401024664405458996) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 7969903249436533407766) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86322065875085) (lf 7527046286976412385308) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629418) (lf 15704342600) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 7969741112153366380552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 8781587015776552484896) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3244363) (lf 8781532989073698357310) (lf 581639)) (node (lf 8412490009117514285188) (lf 9150593952646429409308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 43435608825923) (lf 1144034160575987784) (lf 43435608825923) (lf 43435608825923)) (node (lf 1843297) (lf 7305676342096147333132) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 7822230229749414133804) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 9150639019429028773972) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712081639) (lf 7969876226739257507860) (lf 16712081639) (lf 16712081639))) (node (node (lf 963870385950048390) (lf 16107233392) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12148170915) (lf 125356540198966) (lf 12148170915) (lf 12148170915)) (node (lf 5704818709) (lf 5903624711100845686792) (lf 5704818709) (lf 5704818709)) (node (lf 202317723713616) (lf 7453232287984164061210) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 4228112407) (lf 7527091322972686172188) (lf 4228112407) (lf 4228112407)) (node (lf 1532061) (lf 123159530176596) (lf 1532061) (lf 1532061)) (node (lf 136354476007636) (lf 7969849198544423469064) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260687) (lf 7453277329477995986980) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138699) (lf 3244383) (lf 7969930296323065118788) (lf 1138699)) (node (lf 127005875314855) (lf 8633850937998068514856) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575865442438) (lf 8043735291414593568844) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 123709555343520) (lf 7969903243938975268876) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 11879456905) (lf 11275427880) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 9150639020528540401750) (lf 14966989007) (lf 14966989007)) (node (lf 1630363545429098570) (lf 7453205264187376533526) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 729109) (lf 1080980467862077524) (lf 729109) (lf 729109)) (node (lf 12148056213) (lf 8634031089679745056822) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215151174) (lf 7453160220494521352200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 8781388857392947822624) (lf 1728691) (lf 1728691))) (node (node (lf 6509830161) (lf 125354795368476) (lf 6509830161) (lf 6509830161)) (node (lf 140200551866543) (lf 125358956118106) (lf 140200551866543) (lf 140200551866543)) (node (lf 745557) (lf 8191291192222633558024) (lf 745557) (lf 745557)) (node (lf 3227941) (lf 7969786164642314584102) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p38392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ea909c1eb041319c4104448180ce1202908c1eb0cb9483e0ca920da32a0b22905c6590cb648262a785f8a40f1ccc3d85195a32a1fca8fed1fd240e47fc9048dbb02e23c4a421c8831085482690092091e3605c46e25209861e01740ed91b724064492900c2992401481e6ed920582e23c9a901c807119620fa900c29d1b9d47fe1c383891e2547f66c581711de9218e4228862a3f700ac22c51f98056006422b51f7822a00ba03cc04700f147d60f380dca3e7086c12f517fa2fe0b22853c08d214d47c602490aea3ab01748ea51ef81e613ac05f47df8fbe02fa8f6c1ad031d47ae08384ff01b901de0318076a3d3037400b8076a3cf1d7429051e58ce2167a8f1c84b0f8d438e02c90e2a3c306b4103518b80ca462a8efc2dd0661477620c91baa293452405f51db861244928ecc10723ad345e68b846518bd217646c885ca3af023418a80dc8983023c26051d5870e09ca8e9c059017e1f6446b87c700e200148934343868603728e8c58f0739473e2e68452898b023c26251cd80ca0c5c06e51c983b6020c8e451cb870e44928e4c10f071e452a8e3c71918e947160198098a387197c31850e385360cdc8719124a37f139c02c8419237d470602c91bf891611aa3eec7dd017d46f64328520a25f44bc05f47dd8fba45d403847e38fc602fa8ddc6fb095146d606280cb236942ce33390b28f7b01643de51af8fb202fa893d12704d9236e8d780be9183236c4608778a3731dac1a751b7877a0fba8dac4d9015146ce3338524a3631d6c1a75149a29209c28d7c7df108322bc42042f785ee46b63b5834aa3570b741a35139802602fc89c87b8a353220c40c51a783e60e628d2c06303ea163c0ae51a183b6020c8d0484991962122429c84510a5468e3b3834ea3430fbc0c7884311061fd28cfc7db017d42ce05f852521661f628cec0c5068d0b0e1de82c2a3370c642065199810a0b0a8cbc1ef074120de46d8836a32b22bc40b5193858a464604a918f9032220c3eb518d81f20bdc1a3518b8d9e11fa3e0c7c110d501d606280d100e9234646988d0a1c31f8405f48e790f22224473486d91b621b2408c81121c20cc28c4c27b0731461e02180f5217545161ac83ed0781443607b914491bb237c46e910ca30b140406e5183808a01ea3e1c0f50f85447e06280cb223d460607e8206a2ff02fc89c8812a2fb235c408517b808e43a28bcc2190d6e09ca8bbc8cb100d45d646587caa297016c05f914b02a520d646f8834a2e704148b8c675041d45be409915106691f4e46c87d2a2db448419a516ba13a222a8b4c6a122671de4899888aa2cf01340535165810a017410c915b058a20148b1c8d9102545268a48806a28f01748ad47c38112010c05347c1817e1f0c3f147b79006202c3db87c10f8e21448a3484f8fba02fa3dec0bf0fb21f743db87bd0f8e213c8a3d14700e14586465884ea2bf202c4418850a2bb141432e515b843209b28acc1c5040d455e20c857d08e1455602290bca16f011c85b5153812a0cc43e9915191b2208203ac04500e9453e04784fb01b91fa646587e8a29b03bc891514b8fd2452646587dc904f1f044135147800e11aa8a2c089038a447a8a1c8af0fe544d689a8802a283235c401513f80c201d289ec8d90fdd212e46b884aa27702fc3f7913991b21f6a897d12f0fc1069e04581a6a26f044c0ad47eb8fd622bc404513591ae1f1a899c8df117d09960468264a263010c03b50d1811e4342897c26b225b1f04405512b86460e72894c8e11147236c4515127901602fc3e087e084cb0c7c16b425d84ba006c1325125843209aa891c331224302fc40f88d70fb1447e02580a680f7018403d48bb80ca0c8c10d82888f8b1f1445d511d8f061e8c84fd09f0f31446e00e802d04b5446628784da8357022c0d5440b8a1219da204c40b01ae102288bc7390f5944562e7879aa22708941138780a2230274271510f8f0a1e62886c7830f4920ae46d882aa2171bac1a351098f2211942bf51078b0a05c424d510583ee103406d865aa207087c01751018f1e1e9287fc1390ad9230e4618778a1fb040c1a3487391be21ca87dd0f90f0120b6469882ca1f300a4015869aa1ef08ac19082d4a1eb0c7c16950f3863a0b52878c44909b543be25a84da8a7b1e843af88dd11be22d229ac535019214f2876c0190056114a177c21d05de0b4a875c5990b260492874c061056e01ea873c37d022e04f2872c08f0a06109c26250e39006438646b881e9077235c41d50df8192036410450dd81fa01da86dc8af0fd5436623d90d78d8e1e0286ac0cf01aa00ba10fc21f04421e02869c0670a0611e2868c5050989433e030810500ed433607e90cb83ce081a864c50d01b9431e08c8558a18b1dec2ce50c383d61952860c4e70a4542fe07e81e7041142f607e90bb80c201da108c113027d082e10880c5041542e633982b389fe14ea03cc06101fe0acc03c50b780c20adc03c50b582060d32859c8d710c942b60478421215942c627e865780ce107c23d46538cae036432950af80c2040403b50ad89a613ec25e50ab89fa11e2854c259049a00ba853c32105ad429611182d2a147233c446c8db111942863bf81ed03de0e6a84fc8cd213b237c46e509b8246069284cc54b0a9a00ba84bc223063a0a3a2d7c5af0a2a125a84ac5170a36328a24bc465092d) (ReplayFast.packedGroup 6 0xbbe04682ee9033019c8554813820a42e225ec08f097902be04480ae81570224055428780ca0a1a25fc08f097d130e04784c2851f0194147428b80ca0a2a144c06505110a36032828c85b7023416d42d3811a0b4a16ac08d05a90b5e04682d69007023485242d9811a0b6223dc06708f5056e031815a82c3018c0b0416380c6058a03ec06100f902a604480a8814f022405340ad811202b20afc06302bd0576031815c8fc3022c84d41a5811606920d1c08b034506a604581a888fb019c23e447f80ce11fa23cc06708f11f6e21390d28fb3040485b47bf809242f2230c065212d02fe0e291ca81330c9c8c24077813201dc802903f1ed240941818083043202fc7cd80ef08c239c417082991021118605f8f9b100606046ed40bfa04a08647b48083207e0c0c4038ed1017e39c407282e1007606cc8c940bf900e3b447b483f31bb640fc0f3902500c6058405f81dd20da163c0be906a817f00d414d80eb021a0864041830300ba05f483585910b1e418405f906c87e703dc9064077813201dc1f987bf060a11843ec8f5f1b1638fc7b18f53053602041708219058a1fb48f047d98fb21f6c3f78dc48fb7020c18283bd04320b243ed829b23211f6e1828d9923fa355a3ecc083060a3fe46dd8f831cb60ef407581b100660b843f0446190263714403817b1d9102fe27a80bf224e1f643ed88d711b21f1c3dc807108c2004a409c305010a204c7af8d8b1c7e0864075829b05c2204640882c490270214403830503b60ef4409821905922054465921a9027021472d8ec305c204340d982c7232a063a403c1e70feb018c89b43f380ee0fcc3dfcf651ffa1c8680f8083077a0c3c10c872087e701dc04c83f31ec637143df87ef83023e223e5c697005d1efe7fc81e700c6056c0898ec9006a00640b080f7053601740ed8083060a1efc0be90328f7f03ac04485910b1e40b481a84f5017e448c3ec82dd11ae02ac3e380710916121c81884d920510fce03b809924320fca390c2c9102a232c89243f38fde0fcc6c5862583023d4a1f9c21900ba0214182806303b60ef416488151026206446588d91106201c3ed8821107a1fd43df87210226056c0af81f50f9603ac14d80bf22b61acc06c80d703b60c141f98331066e1e7439382dd0eb6447c3ab81ad212618940c947cb83ea044c02581db060a36646fc80ef23de02fc1f98df509ea18946f681930b22165c0d6813f236a15aa3dfc305010a08641de82c9102623643ed88151196201c3e587bb03b6017408690dd035e3664075829b006a02fc8ad801300e21394359841308c211ec7d64721860a021410c83bd0592204c46c883d10421f6c40a88cb100e076c02e80631ad203ac14d80bf22b60cdc1f984e50d661d6c390879d1dd61d5c06380d70f7e056a3f7c085060a018c6dd8f5f1f0603ac0ed83bd02ee3b0c089815b02be03140fa9017243e23643f788130592459c00791eca43f01643ed80bf09ea403c2c881832029486690c8098a4370c14892c80700ba0e1c9009124a433079c8efc1c9239703dc10351b781ee022417d80a68f7f042c00c83bd010a0c1404482c921ba204c0d688d9014e20848ef407780ee3d943df8ffc9017018c0f3815a8f7f407c187808304320ef4164881311b220f40ed8387236d01de04c83051016472c7b180830f7e3e2407788031cc206c490c806300ee03140bc815b02263b2290cc031008e3f4414982e522a548360218076a3970c1404282190f7e200c8e58e3f1ea60b84162881311b2208414c91e0a3fb039417081b123f947fe8ff81b1035e386a8ffce4f03663ad28fec085077a0b2440c88830fae43740018094a3c30c148a851cb8432021402e8305077a0b2440a88cb100e0e1c90c5191902a232c403805d060a472a8a8c0ef066144c6162881911061f5c8f08094a1bb02140ed83bd241a063a405c3051ff23d7c04281db077a1efc7c180ef1006396c17081b1058e206444187d70fea4882401c06301ea44c23f6d15110251efe03181e702b600643df47e1a3220b1a3dfc06321b902668fe8099200a40fc7b490251e4e1efc0b68f9a8f7f0864041830300ba1efc73882e1058a20544658807071648623dfc219060601741c58299224a201c465881502d20b1476882dd2219026604c8f651ffa407c78f85118106076c1de830f04320e3c164881311b220f48db4099860a461c90f91ff1ec63c6c730808303b6043c1c780991fa2119c0b68f8888cf011c85e409981ca0174030821505260b9401e826b1016200c44188d70fc21efc3eb87ed103e02fc009809902a60cd420984670a2215d481690ab206147fe18280850432486c8ff8ef4a4430254001818ea4370864042805d060a0e3c910838f0432021402e8305077a486c16452219c7e0b84162921ba436205290fc3051ff23d7c7898e5b010a076c1de810f05c20b1c40c88830fea063c0d881b31f064554761521d808642f290dc8cb100e48628ffc3bd05922054465880700ba0c148ff92198532449290bc01f005611ea907c083241d459e042808905920b1c10b82dd22ce3f2a3f9c10f03b603ac02c83bd010a0c143f98195031e06b446d901702d63e0c07b81732426405246dc6212296054c31287ed10860fda310c6230c42236c1fb47f3810a1fcc4578817058e05ac0b382dd1f06443476152158cea)) (q (ReplayFast.packedGroup 6 0x56c0ae91a5070616447dc909b1f5a07748b2d12d2025456e8a0917d201f09ac80782c8831f063c8ca82c8a1eb43d40015125843e098a88fd17500e143d60f491de80ef064c10c808521ea01dc72782e101ca204203bd11f01be03946ab90b71cae01dc8aa8e1aa23f0864042911f224a355a88fc0fd216e447a8abc219010a39f4892c2e11021447e10c9124a1eb43d488f51538e4220528a4c409226f101c19387aaa1eb000c0f4921d017e43d2893c0df21754496042846710220b8472b511fa30e366287bc30122de0b1287acd6900ee117c6d650e78392029a871c7a9064e103a85cc2dd207f07243e1501583ba404e27a90e09197010c85d41938326404c465487b90f221ea809c29f22f63f2a807c3830772101a0c9c1931f06403c0c08dbaa01f064c7c180ef230e396c0d882e10602021485c800510211fee01e8217012a463c1624467810a0b7c81f41938602000c0c98e5b05c2039423388cb052203f43fd8ec3036600ec04a87d122fa0b1410b8fcb1043011c89f44679cb6438c7e588211d86119c0bd8dba9043396c8aa8dbb0066438c7e580e505c207a487380c10186041480981711e26044c0ae8821035a02543ea917500e2061c24590150b22403a410c11300a2208410582110a8e173410f87810ad6109401750e78066081c10781ad012a1f548ba8071030e05c480a8f130cea044c0ae90130b22122c80750e381ca0b84042903f842e2042465c2a51b7520f621284230f010b1e0ee84eb109d064e8c38dbb054a000c0f4819308be3f2a0c9c077017e3b0a0bec63d0f5501de18082df008200d610b8375058a08f43ff8814800701dc163803502fa40fc7b2901f1cd20c2c1de81db04320b2440b91a922861f5c8718f910362038c0c988cb000620f2871d03f0432187c765830b077a0e0c164881522ee09ac14892010ff703f4022913e8c3f06cc86e417d806a0b1c0be861f1f121fec0c08dc48ff739847c48f63036206d43e9d17b1fa106d6181829301ca00f417290b882fb0b1c14c8077058e187c7b180351cc20e7c072902503b6020c181805d07061fec6e2803321ce20148969141036a1f4c3e690e1103e3f4403884e5066e438c0c38513012e40cc81884c702fa041429b50e79b8a0c0c1c1826b042a3f440bd8ec90732071c41050e3835a06cc87a8ec8836b00cc07288050fa60b940da8094907b180404b47fb81fa1ee63dc90b71fa11ee60728303007a0854172826b100a1f4c04a81ad2199187e1638303006a01dc1c182190c3e38fc17087b90589187e10c83030c3e1ee640a9177053209aa390d1772135187e16482c5077a0b847384035858e461c01a903f0e423d9201ad187058e01dc30f8f631b8a1fbc1cf81e7204a076c0418383017e3b240868035042a3f4422fc04d039246da0bec6710cea40d42759030806b079c05f8ec9006a03ac14d830300ba09ac402912d0f9a4384272817d00e21ee4819841308be439c816461f858e461c03b90e30c3e376c0c08f9a8c3f086418183830c3e0a6c6c583bd214a0b248b1883c8c3f0864042830300ba0e0c84d8805101244b48b187fb10820b2416283bd05be362c7a98f5d01d605dc0b581d51d4a0fd477a90e1022643d40d682010306187c7b791a51ee143d64108398a1c70864181838321c6376c14d909b100a458c16282dd221a43ce0bd8ed0a1cf164423c50e38706480410c8303213620148b182c9058a0ef416e8d8b221a05ec75250dd821a232a3f9d15f08d50b1e03b83831ebe40147fc8ffd077a0c2c3f98e5b05c20b1c40b884121491fce8028ff91ffa01dc1c191871b761fcc869c1811f051fce7af87f31e26079c8e590d3038a3b0a869cf5f0fe63c4c0f390d32395436640b884107dd434e7af810d06160ef40d691a091b7078c46d462183c61882408c301102142e60409152a157017489348df80ba452246cc06721b1235e02290ba91a70c0c87147b780be1eda465c30b21b90b0e04282c2919313ac8d948c7810e46ea462c08723b9230e18791c8917f017c8bc48bd89e2455a459c4e9238122c604091c4915f0c248b2407180b201c20c7c083031d09ae02e826a858b02141624191810606420cac083032911b602f846c88d7017c235409581020252252c087094911a602f846888e3017c238446f80be11ba0c9c083032509be02e826e84e70174139426d80ba09b2138c05d04e1054e02d81528947021c25144a7810e129a04bc081012d0b2604282c88953021c25442c7810a0b1a454c8d31185226e469889a90ef234c43b480f91a6203a447c8d3111d004e46580128fff232c3ff47e791961f9a444c8d7235d1ed646b87b490b7235c454484791ae216a088c847022120c64238830903b211c40e4879911221e2438c88910e121664448858914f22f4453489d917a227242bc8bd10ad224645e88908f77237c3dd48a191be228244bc8df112d211642288b2910b2114442486b908a21aa441c883116120064418800910322bc4404833915e20ca3fdc8af0ff51ee646c87b88ffb23643fe477991921de243dc8c70ef11f9646287788f7722fc3bc461190f61842088c7e50221004e3dd80128f731ee400947b58f6a004a852c3bd03b60c2c1f7509b80ba476a07ac0f5008644fa84bc4fd2315418604690f6a02f02348794eeb811a43d2410c05121cd) (q (ReplayFast.packedGroup 6 0x38fa738c16902fe3bd47b78675217d064e03c81031ce2064c18c81e91f974654107867307ca42d43b487aa8327064c6ddc043219d36b600181030c3e086402e8dad22aa362c6fa8dbb038d39de18482191bb60ef40ed838720a136b600181030c3e0c2410c805d01563f2c6c58d691b7605a40bf8d7f1bee018c81f81ad21ba0c6473b820f1aae19c43fd8df91b5a0bd40ee84eb068e0a44807503f9b763fce08182069f97000c30f830900f23f2c75280359eba010414a803500760b7481f8e3e9f97000c03c861f020639c47e581931fd30c641f282b9068d3f2e90680029ce301e4081920d2026064e1849221243a3f2c73881931fd13f2e10c829523dd3b0e14891b69b77073c0f481eb1bb63f2c6fc40ab82060c246fa8ee500f23fcc0208295006a00ec16e8e7d0f7e010c055461f8c3e36ec76190d29e2710ac21487809d87187c6dd81711e26000c0bd8ec303ce040c0e3500590a611a27e5c4eb1ebd187e00180ff11ae187a7c1c3e3027d3d7e042830b077a45fa72dc0ff11ad187e761861f02f23e0a30fc00300f23f2c7618f5f042e03fc3dc8e5b05c6187c80281e9040e0dd41f283e315b902ae26d80aaa4630a7484d5153853a487a865c1c921953b4610c91531da148be27e847aa24f0114893522d83d2071a915c5470ad548a6727803b1ef5489e91380e301e239f2913ce4f01ce3ed217bc291052a0bdc6d6520d83924832912c2b9227d488e75a80e31c35488690f8ed11ce200ec7f4521f8432454a86ecddb21ba35a290ec2951d7d454e1de838722a60b2290dc73d0f554866285847aa41b0be43e1520191ae3b228dcc107237144c61849130a3bf1424240518d80c607cc06e4ff5852e03e41848219010a0174148918d068e0d3c16e876b0ece0b147f991df1fe947f631e87aea3eb1f3c4358524a3df395c30f8ebea3db07d40ad51e18e8e1eaa7b9c4f909d63dcc3b48f6ca3bf458c276919e838f071c1034e7786320c24044845f01ba36b42728295201e07746fc8e770a1237ec6f686b7115e451c16e880d069a21148eec75b0e51476e00c913ea393005c89f51c587ca0d1a8e0c7330e2146de8d582c4a32b0f7c206500f86120864042805d109e43848bb91a9201d43a6148913ea1b30e1c84d50b980c647d2828d0d90591413e1a381032093035c10350458bc2065280fc1f7080d404e0f482069ffb0c640fb91ea9f2307dc73b4f658d221c4a78fc41508d100ee01d91949d971cd406e4e698aea05726e7c041217200d23dcc0ff119501de17c910c8007000c03b8ffd1eca407c02e830901061ee46e792010302061c0b8817b1f22413c78f8ecb03d202fc40381131cd20e0c8d2815d01c2426c8288591225a077480990488f733ff48db8ffd0f72037c8228f9102f2235c765504581be407c184918720891ee67fe901f0612461c73487b921d23e423dccffd06121ee485e51bd908a20328ddc11302c502660f98063013146de14882951fbe46d6023807aa3671acc23d50e983621ee43fd90e91fbd41360ae802b08f1411673480e7209a47c4822803f22aa42ec76580471fbe465617180348f7301140238ecb1fbe064e0d987fa80ef000c0c9805d060601dc7b1808305321ee46e280eb0302061c0b8817b1f1240cc78d8ec903d202fc40381131cc20e0c1c9815d234a00cc2c58591206a1e0481681dd09ea4384444912d0f8e09ac0388215090e3f4481480510d5615a43e9c83d08ad1ee614c8f6301060c0c02e87b91f1203bc0e88179030a05b476490331e36044c0f9815d02b646942c88383206a40b427a90e1225a09ac10a87d28f73487473080fd0532465478d87b901fa0e0c8d7c80b2343006485d519582d245968aa8ec8a19314348ca4e81883e11e273bc327219120462848e76886f1a2c3894243886e090a3e8d15f08dd01de0c98085043201dc17080e50532204203bc19300061f4471f82991d0201dc0c091871b153a060f480f7017e3a940bd88cb1b1539de2cc847e8fa302140c9830300ba000c3e880ef03a2468414c818502da05e473f8e2f1c3607cc089815b02ba46941c185911d02426c8b28e76a3431f440c98003230e06040e880ef010a0c0c02e8299030a05b40bc8df71afe35a40f9811302b605748d283830b2237e484d91651bd920ce4198808a32b1ea487a47fb85c61fea8c9c75b0de1064e7af81931ff146462cc8478a31f13f429b518b8b1a11e28bcc02d08a9456e44487e30f8e214c8ad407780ee3d4a8b7c21f04bd456e038800708d1455e44491bca1eb0c9c3ab5015a2a60b12458c5750ca91f5e1c184068fa3064c14c8076812b107c240407783260c04001807701d63ee487a80770326405408280eb04320c0404a91570fa20b8401982c521ee20548d491750fae01c428b88b08fa30174042818702e239fc717880702260e0c8d2909b1d020b1e8bb82c6812b0864180916705c202548be82c4812b1f1c3e880eb05c200cc458809521ee01c40d985171dc944c610c915aa02b43d403b8193000645bc0f480eb0432017418080852262061c0b88e7f1c5e201c089838302ba469484d85911d0244b480a8e76a2df064c10c8077000607a489890f522cd44c60758301010a0b840199130a2cf05ec70d50f580ee03ac0c98301000643d47dcc08502f63ad402e818702e23edc77f81f30226) (ReplayFast.packedGroup 6 0x9b2322c08901ee0372312c6bd0c4322743f2461f809e02a21fbc3bd07ed17b626084c50842138a070c0ed01c203ac735451188d60fce8f1807085ef0c141f742438d221c32100c5010ea507fe08d880a838f19140e2c54f0be5064e0f6811b0345063e2f687e082630ad48d640e78ece0d32071c12106ba068a055c0ff0092489204bc6af08a901de2a786350be501ae08a81e50372068a020c1a3034e048c2f9403585be085c87b4003800600d47fc80411b8a01ac3f7406d8f8e01c2035c0411b8a3d8c041829d030e05c40bd90331e363b240f38113100e05748d285750b22162c81a902d03ba13d40358e61006601dc070806c80ef040c2459171206101b602e80710f8e212c4448469061e104c20a902520520e4c02985690f021aa422b406b82064562020c0ff00823e240bc9200808301ac818804101ce1ee4730406ba2aa03fc764817f02d240cc0718f1a808301e47e8821500ba3d8c818829500824592021c08300ba0c3c0ed912e808301e47e88083021a01041ba87bf20521ee473081b309a2025c3ea87e70ffe004c1218130806b000c30f819301be02cc01a806b00da03a407680e100863d4c7da8e4f011214440b886211dfe3e6c0898319013246340f98fbb09fa056c0ae8fad070615d435b87d12135010e02180ab00ee061c0b88e7f1c5e038e33a81e7041d02ae3fc90cb22cd010e7b68e7d1bb608040e29012806b064c06f80350086362c7a980e3119638fa021c035032602cc05880df0c3e000c0558043031e366473b80e303fe0c640b68d5705ee35fc0448063022607cc7fe815b02ba37e41c185752136202444085e50c59063e893819280870c24738807901be01f485d82910086488c0e380e3245102ae01a8193000602ac72d818f1b3108066d69068831f03c46fa40aba44e037c4658e70806b00d405591551b1502ae31280358c3e0c2400180ab1b163a9403c80348157064c06f861f000602ac1f9820103ce1fec0c743f38cea063c0f4820e831f0c2473b8079219e010c03e8291244102ae0c980df0c3e000c0c780ab03ce039c1f9820711b607246ab48db83ce037c7f4820687e7064c001861f0156039c1848e7700f20fcc72b829524410fce30f8e7707e6063e0c9818f01e205b479e418f8326037c0c788db11ae366246dc18f0c4b064c06f861f245a18920c7c8db031e3bfc0b48eb4831f064c05880df0c3e0c2410c80030156039c6f683191ad207a4103818f232935a66bf8e931c5e01e407a8f0f0522373a0c7c20f0ce2081c0d6810f031e0ee4203839d0f561dfc3be836506ce05a46b48e1b00c21efc044804301ba00bc28584309bdb39dc03c8ded1e4e3c3c14a8dac9bdb37b40b48e1a9bdb0c2407a829102d23b4246dc1930c3e080446d8eff02ea3eda46dc0df0c4a07a410381c511b605d484780e71cfd236e79e80e71c5d18968aa8e768403080477381691e7d08060bf81751d25064e0c982010c4a08040c9861f11b6187c0c98201030218847cd47cb8d321f2a46dc309053a06047dc47e98fd213ac27a90828fd3424427490848e4f1b443c0451182f6060475a42018326187c001810304021c9c7b68511041e19d40c38f6e8a23040c06b80d903d2079c0f58f691dea3dc40b985111ede3dcc90a472782f63a940818727245a3da2393c103061201740428727041e0a740c3838721363dbc89686711ee213ac0f190e08e4f040c06b81eb1ee213ac28881e71de91446184821900ba02140ef838f21c244b48d48ec32135080600181030326187c18482190a2208043f4831903d2081c10791950cea19cc0b88727100e0e0c3d58769069a0d3c16e829120291fa6001861f032608043f481e70c4248123f4c103041e19d4310818720d51c9e0c38f3e8403000c30f81930a22040c9168200858f1a6c3c0420182060b1c06b81cf03ce07ac1009204858f0c2402e8085041e1884834829d030e05c48358f270ce20b1c4034621853a36b2100c3090432017404283bd1ebe0b2440a88170fd245dc4208201021e0e3c0a9920f213609cc1fb862105221c9c8d19092858f0e0c83682c721351fee18c8fcb040d144608183090a220c640f48207041e06b48ca88db22ce1fec1f2834702f60ad475f4ddb82f63b9246dc7f9063202248c684e50c82236c0ee817b1dd1236e18c8ff5201d1fe60b8817b1d251446184915321e5080679e84eb1e81064e30f83090432017404280030326236c6c58d9903a239c410081071cee06140b683191bee35fc08981f3234a056c0ae8df9070616446f684f5233e43848b1912d058a426c45f82dd052237ec3b4834a84030744184821900ba02146fa85111bb606140b68df71afe044c0f991a502ba37e42ba84eb0cce467c44487df22c61fe444082c90c5a062c100451183a2086402e8f5f09d613a46fc8ded0a2235fc08981f50b320572738cd9902f235a246dc00301fe187c46b88da9b5b0c2490f48db91b63d4c0bc8ea491b701e407f8309119647fc0e387fb1d7e05e47bd41c79c3605e472741938c3e000c0818dad032645546c588db038d36ee18c834c91b70c2410c805d010a073c0f481e703d6376c6bf8df9077a043c1c788db241d064e08182190326362c6b48dbb035a43740f4820f0cea05fc6fb4dbb8206404c73b4193861201e40c98ea51eba39c40d687fb1b76)))) (q (q (ReplayFast.packedGroup 6 0xf6c203526b80ca018c1ad839ca4d323f41d78910a4cb03440619264a4cf035406880c30dd614ec932c20f24c7018c03092631b0205b46cd5263830205c4780526184c2497e1f0825e90f71e4443d9108a40303540619200a4bb0ae403e42f783aa0bda92dc299066d496618190aa8f6f1edc13652578ef61dfc116525585b60f7416a52538b220572928c415090a11a2927c215249b0c44136524b8ad6050a924c51f223f447c4345247809201ea424c84910bd491686a847aa4871a4438a52418d9e43da91fc4210979043608681b3032148f68898286a3c70f7c05351598bd20652087c1d9021e054a7ecc05b03c24382760c5511a2710bc3c04cc1861209ca5d2c05308a92e0625681c693cf3f64394497f889e014435841c18382051a41cc839174a3b048fe817d0f120ff43c2863d13122e044f38ddb12fd2e06760878923fa26241fe860d17012bee05284de90733b040be91fd07d218f43c287870f121dc43b7898912fe3bfc0c483c11072229c57d4b8d8a0e1c1421784be931318f40be91fd0b9a40948ac91e30cee201c1c985470b3615ac39390b092ff0c9c4c486010bfe180c6448b81130225fc66b8a3b080a1d2c465867b0a5e03724c4c327171a344c4c48cc1131610143a5860d0c1603745288c9b0a5e35fa760c78717ed3af62f684de95f72fdc75e91fd02fa0c9c38b895f184625845b2874b0e8210141fe80dd18522e9437f87010942127c1608bd515f614bc04f84de9d7b05f438b8c23180a1d0403b8c29093e1bfa745cebd1d8215dc745523b80c6057401180dca4730194144802501b948de39c87aaa46b151c3c05233887a48b6342869ea453153c2f983510b45489e21d869ea44b07a47da4ee78d1610dc773870ca44712d427052218e36487e3428ec39d861bfa90ec7190d0e1bfa8fdc01923f5483e02780ae9ecb023c0468f64a41b223c45c4fc787123f1a902c2350d4d402628b875e9c63023c04585f69c5b402471884c91c59402626584cd1e693cb6796838b201148063b2853aa3ff175c3cd51ef8ba21e6a8f1c5470c7a16728dbd09d0f453926047808d086e0224013801708ae1382723c60f0c0625da712ce471c920ef471251ad912220ba812c5cd1cb53f6644190e09ccf3aac0d88e0c9c4b02240458e251c91395617182df1ccd248672a82e11fb123ee47d82330472240a47dc8fb046a24827fcc08f011214b426f4f5b8d0a1a82756c2c11c8d3a76047808b0c7217da723c08d1d3a391c0d881b31d59391e74e8089011a38440d78e469eb3023c0458e3491d723ac0958129123123ae475812d11e53c6e16084a1204a3c6c1c78ff89d0f0224046808b1c663d641708f5a9c6b15242fc4e259c6a0e3c7438ef1036e38927a4c8f90c06263274dc6c50f0138d6044808b1e923a6c0db8e34a32b032c011815a878b0b041e287011e97229c41c4e9d811202340458e371e9606dc74e496792520fb44b3517f811e022c2a786470bf545c6047808d23813926044808b1c73392471c51539daa06cc7394e49a2a63abc0d98e489c7338e47a651698a76137a8b3cf6b1f3e06c47395165811e022c9044e41836e06bc72051598c7a19e274fc7330ed938e674f81b71c71454e0d781b11c29394e0d98e529263185c4984ac5863a088c14442a9862e086c154828895732b1455c843b155944be3b787730afd449e114822b0f0143fe042830121c143de10d82ad05111ed602e82150f6943ce27984190d6e11c27b3cf9703623d9a86eceff0989434e04384f11111433e18781e3109d039607280ef1a99432e14b8215047942fe3318630a1271e2c3d15091820642160f480dca10707ac06e506d8a1611fa835c76b09fa14e2834c21d05a541460f48fb6a07f00ac7bd9099027d40d607e882091bb237446645a180c616826edc54f1bb540ce2e6854721fd40c634286a4a05301543e950158996132470b50138ec23fd63e288d49fd3387c0b98e068b43019c2d04fcb8a161eaa7ddc10501ee38721f9c4e909160fcc23746d18b1a10ac3d586d108f53cde24a84911e6d206e422881a9f7301440a14fb78632101a7dac08d063e03727d6c70f21c93e6e02a802e9f1318f42044f7b8d261e027b9c0c9018e1ea43aa47ed86020cc43f691989ee30c0410b82df05893dbe06d80c91edb0a2400d913e9ed31d7419b4f6383da046c0b14f5d8b1a3b26284847e86a3140c764434986a2031c1a44f5385821c6c8134f418a7219ea78ac3891e293cfe34186a09e4f225c4454f0f8d0645a277fc54f0be9051e08a81a28283051c00c81409deb1c6c3d14ee98a9215aa773c32105dd3b462e98ea49d93109c23d4ec38d3e116e44788a488a3114400e845a9d7f013c26b842108a53ad621e869e9d4b15242b64e938f061e6273fc4b500ed39f63cb86ec9cef15242b84e718a9239ae22485708adf151c2b74e5b8a8e15b2727c35b070138fe25a85f89bf711243584df98a5a19fa6fbc68b0e1937b625a85f29bb7066c2fa4dcf863e10326d6c4330d3d366609b85709b171a3c346802e868715242f9433b86760d0a6bfc8cb0cf535a639f873d01ba232c46dc5330cf5234639f80dc9197081410180dc8ff70c9c3a947f98866136a3f7c5b70f311f9e46888a48fc313fc29980dc8fab1a1438147d18a0e1d4a3dcc05d10a24584896884f0016) (q (ReplayFast.packedGroup 6 0x276e44888d507be3a4c4ed537787be18144e849d387be274a9bac52d0cf54dce2968676a6e31dfc1ec536f868a0cf406e5353a6a62c9a9b6cb4d0e462d2a641c60f19054dae3058a22a6d34da41ef9354a6d30f7c9ac53678a1e4d9638b876ca6c701340574d13885a344a885c0c922154d8612d935f097d096e016801d04b54d7e06d80c925f21b9c1a3535d8d0e1c8c37f535ba2521bfa9acc60d0c1627d24ebc3df13ad442e06d910b25f1096e21784210d621b9c12d4c81a6b2320450d860714653206304860f19014d6630586050c1a28829abca3d0c1e322a9aacbc70c1e27da9a9c723163d4d463c38bfaa69f10bc34d534d87562a0a9a5c4bf25f313ec97c53498aae06842fa534789f612fa9a2c3fd0f5d314e2d585bf18a54d0e2138503097d4d0683790650906417299fc3270ed94cf626984fb0ad6152c2a484c4a67713ec29d53398eda0d043795337811e42642b5856d084204cc0175335a5da4872999c4c509f6138a96fc08f005e04f496f533183f627fa8fbc08f0ad615b421091f699d7186c675532f803a10849954d9988963662996c8a5111e48b2995c571022a04f2994c06b0cf14c9e26280d902b54c960f7840ca64700ac00e8142a63b008498e53218aa200ba98fc6b104a21bd298ec0d509894c6e21784c4a6330cec3b6531790e2224a2ddc5bb0b7e319298ac5bb0b7e3182989c71f22394c460f6811b03494c3e76084c4a61b228c985c8b70ebd4c263c5871f0f414c169828cdca60f041c1a753058e3e3352636c71b0e4631b2692c71b0e46349266bc71b0e46335a981d0c70f014c062a98780a5ff015422b52fd81e6455a97dc52d0bd94be6283876c99b71c6466d52f788ca1aea638c8a9114a1c0a635cc6b18e14bd623c86d6a5e71c6c88e52e7a5ce30aa978c8a91149424e38f9092a5df113427152ed8fce443a975c223063a0b6a2d3c5b90b76169c62a52e98db21d62973c3a716c54a261908754a49303b4924409780aa025a7afc1db1ebd496e3c592889cab0c1492d49219caa24827b4c0f31ed1433e02e90cea17f13ac85f43f381da0fca1fbc30b07ed4b0e08088d691a703ac469515983ba4562865c037219541ae083906aa1230c648484131820e04c2161c30b0585232607888c8918f13cc46348c589de231245fc30d117d22f602f88bca56f015496152af89ce4ada953c1f1255d4a5e0f89296a52b079c0ae40e581d60392871c1f721c5499e36492a6a0c30c7c94a502f8b9e499a0c7c1f1031d40ae383906090070c744014dc7a05e40ac2438dc6a5cb013413152e38dc211ea970c4c1097e152496fc4210ae14b7635b87b6a5b7066c2fb52d98a1a0c8406e52d783364afa96ac36307314b4e2e9879aa5a308d479f52cf862e0a32873c0f721cd4b3610d828aa59703ac3db527b8efe0e728e3c50706421c243a947b7a4f61eda8a9c215052a09aa660c21919813dae3238efe828b01440a24f578bfe18343058a1e9ca7454c7b54e439c86394c7ab4d6d9d12360c0b48d6c9ab71e443c3878d1a8105fe0bf8d5a98df31ac8e38c6e98d71c7c38d8c6aa5930ecc58852c78b320e72555c43f087a2aaa962c215061e09aa108c045042127164df89c5087e2702961c2b505d61abc960c21d04bd4afe2a485f4a57b07c40a352bb8f0220f495cc695005d427e3c1909f0f414ade20b84c909454ad63659218a02f088c80b5293861e0e1c46f4fc99f920a6c94952b381fa01f2958c7ab08194abe28285ef0cb14ab634b84b30e194aae95592ad137608dc4e252ad846608d44e952ab933e26d411c89a0a38b040c8e28206a49700742108ec106b6492a954c1f3081d1d4610d828e8e9f1d3c06d8750a54f1dec1579113062e0a22952c04f014d3a5e6b681711d2d4a8e2d685b1254316dc666529f809242ea94ec0ff24b94a6e03e807b0192007423c524d8d6e493294cc4831bfd44be10a912ea52f17bc0d2529587920bba8ccd199235243fa721c1b7035e390a949c2971fb94a46068801f037a0f2c0d1528f8ef615c2946c5df0bba366e2a385709b2f36546cd84831b2d4a2e2418d808a471f0429152898e3e1aea943c77f0b454a1610c90aaa28f0c248a3512f852649626fac2e105ca36926accdf5099a35627d3d12f0d753e967d2848b1f4d4a0e3bd859e9ea31bdc37a8e6b8d121ac2726c6830d3d38f670581d31c0d1dde3bb8f51036639323bbc1b7035e38f22bfc7770ee215fa6c4c5471cd5357e3c187a09abb12d43864d4b9a96357c6a481b11ab9352e6a58d4d036636226a5c1b7035e352a93fc2390d4d480649d920124fa1bac93f4875911a21d2940c541250149fe4a8851b12bd49f693e927ea5031a0c43d527fa4d249ac493527d875223f293dc011000a144293cc541221149de03392771db3122c2488ed8a4ef019c0308d679ace120c6b2527380c601849394ffb8aee3c1a7e4cfc905423fea937c293052e374a933c06700c6151c2cf5201a4021e6a932c1751ae1480606a80d100c6018490092670cb6173c932926f24e73a24939817924eb05b46ad527380c63a2403092719ae205a46af526f803e0054936c13f07c6050a744c18102f605c4744415384e61fac0a9526780c64994933817103023c12933c06300c236140b68d9ea4cb0344061820ea403499c93292010f5a034c068926924d6) (ReplayFast.packedGroup 6 0x188c6af49958a8e173c2b549918e3e1d7a4adc46524b520b621084c28f2b151c4c843558096029a12dc25b16d60d521c6d0812112121c6ff4355871a096c1ef8c0f0c12345212dc3550a921e5441685d31da219dc2b5933d04b62e92416c3550f2a15242fa819f26924b5c1c6808f105a4e2c296867b12b60f3c10380c701ee040c271876d08964aec4ca875884b713ec12d84be932b4d149738b208f2b0d541c692d7181e1824501455d867a0aea1c6c355071a15742e9867709f64cf45be84bf0a9210842b5455d8aba0d543ca838c9307185c6754795a63a0f7c88584c5005a00ac00e842d25bd15761aa85490bea15741aa92d7071a15242fa932f0f2a442c25f479586aa1e5496b8b4b16351e561c686df06aa0e342a492d7269217d41e786e52656112c4c183dd093e26543048a0914021e544de4a45847208dc53e4995982a2bd43ca8c0c9307152404789832576152424f83511322291460549918b9e166a4c1d02f240226544c8861b13054cae37283cf0a924cac00d86df14c74d3c3c04a458c12298c5228a6b0c3644a2651d39b0c0217f4651539b9a0e181c64e53998eea0dda352c2390d494e5e34a8780a72b012c07c80a6a727188c30b8cf6a713347c683860314bd347e2fe860914a5343668685fd1a3d4bb6050844b09c50e361c692ed07be4e229c8c6a1271f428c3cc5389a6da2dae1ef8b6aa6db27ec2fe89fca6c30d8c91a52ed835a0e349768b6b87ba2daa976c38d23ed33c63118cf0a3ef180c3048bfc96d72df433d8b6b105b03649c446a5905a223c1bb93850d4927362198570923b15249c7438d871a4d841aa89cd071a0f742a484490ae24b5c48e8ec39826182450349cd871a0d5476183b30a9211242b585a50db215c496b849f07ba24744e68b4b8c1227224e6cb4b139a1a1c46788a326ba1bfc5a687170f553b0e1aa85490bea067c9a492d7271632824e6d10f16952476296867b221a138a1c6c355071a247496b8a06923b0d541c6854925ae4d242fa819f183a127c304891d18261a14761491da7164bb21c6c3b306aa4b5c4e483550a924b5c2fa9349033e273424f8609163a1a1448e85a5163614b433d85cd040e2c5c08187870eda1e6438b838c923b0d542a4933d0ad6112c33b85490ad610cc34285f52692023c24f891d23ee0da4916888b11421bfc38b87ab25764db2761c52d0cf6081c08180f70eda138c38b84331d8527369c589cca71f15ac7528ba588422e929c6c3ad16194e2e9c484bf005a008400e92dea713032427d9387840e19ea9c2c433024e15c29c1d2ed1456181c52f52ed8c1e18246514b2f965e181c3048a22994332845e6860f13f932863038b758c1227d2597cca10c1e295a4e8c8a511361af24e6c9cd165e183c4e849cd8c0e18244e649d38a920154028857086ab0f7497689d306aa0f7c5ba8a32997f32fc3008c84a2170f748854cbb86c61e02519ccbb0bfa180c5194cbb99761824518425b87ba096a976c9d325da0ecc5f453818c02322a9bdc36307b14bb64e98b14a5d34bb49ae5129a6ba44a49af49d386aa4ba45be89d307ba19ec90d8b6aa6c30f749b05377847208dc53c4b098c1a2c224e9c9d306aa17fc6014d158bfa293a4e9c9d30c1a0d541ee8b7507be2c262ff860514911e56391879493a70d544e9835525d22df41ee8b0926ed2df627d8b7c9613127c33d867716d6169406d80c925f24dec2ff9381161234343ca8723068e1b8468a53819d26233c4468bb724662ffa9bdc5ff18114dde1aa93698bfe2c625b5c4c516d617b24e9c3dd13a54d7e391878b0f414bee13f92d4a5d30d54818c5ff0c0a2ff25bad10b16ea2df629684c096eb442c260867b2216131497d8b6b803a439a4e9c25b26be13124e7c57d1c41271e8978e0e9153186c3d0435593a61eac38b835520622f949a29237093e271c5f18bb317b61a1c3c988a8938f127c5be8b7516d61a1c3c888a988ca1bfc452889b0d75100620087ae8f2b1a1411c86ff08b63d6a1c6c7e70dfd0d564e98355071a2c849a286e525cd0e3681887ab0e2e0f7c9a29237093e0e3430689f9140227742a087950d0e4ba2361c89711990e3681887ab0e2e0f7c9a29237093e18344ea89c71396273c34387930a8211942d486ff114a21dc44d88a90b060e3436152f191aa227435d50319ed615761e587ae86ab274c1ef83dd0c1a280c3d5871707be4d1424f89c9246e27fc34286ff114a223c4de8a0113ba08e43c983552062157445452e986aa4bc437f49d393a64ba41ef89f6a5d34da425681ad26f64ba49bb537f8d0e1c8c97b537d8c1233329bdc9d326d20f7424f937726f62fac58a8aef17c22f9411c8f5b11161b7c450935d17c54dee29686770b4a2fac58a8aef17c208e45f28f5b112223547498be8a6ef274c3048bde93a74da44e983df095a4ba49bb49db8c1a276a974c52d0cee19ec974937b0dca176a9bdceff033e081a974c0c702064ba43b6537986c60e724ebc54f0b35274e30683dd13a60f7c4eb89c9137a08e4501849f1eb6222c4508a0714121b7c9ae8a00a09f040c82749d38c1a274c1ef8a0293a7274c306936907ba4ddc296867707be16944ff89bd04723d6c44888d51d2628229bbc60d07be276e30289fc93af0f7c4ff49d38c1a275c306936913a64ddc29686770b4a276c91983df1395))) (q (ReplayFast.packedGroup 6 0x1b2a43d28f0d613da6893925496130c1c7b443f783b60fda3f4c6130fd1029605284e094672c24519548582264a5281fc02d207d492e216924a81cf0c6c0735483870e4b128afc6b721e6457c13847f38d6e1fcc92654818c7a19eaa3fc09d095551f602990ed027d51ee3d59479864e1ebaa3bc46500de37c23f7c7870fdd160e0b88582a62b1d343d6518580a6114a5c5c5ff1715234608291848e7b1cf44684c538c7219ea623cc530c6a4c5462385c51991237646e8e92a8eb1c3c40186d6a8e7022404784e0a8e3022c04785f8a8df0d4491784daa8db055c2cf90390b3951ae13f946382ae0e729e1d41b26014e36045808f0196482c71853698dce518a7efcfdf1796182c5ee4d5fa786357c9c6497187664da458a45c98b92172c4b854698efa0e6a4b5c5b70b9625aaa33c27b081951960fb840ca72715242a681aa9a0f014c0a14ccfa726333c68343b19ab60ec2a31c3e3280b4a84a025445876a4be61d68a889ef70d6c7bd50218e6e515c3b642e785820b9a80ec6351dfd3f7e2ff8601178d3f56a2592f89fa3143c24b4fcf8c162c4a736c4470a9615c2398c7310e1d395e72b8fdf05c23f4272ec921203a39741728fce9ccb023ca224e599cb2408473682e31fc5396672c82df05ca399272cce5905c23f52a30d41b28b1517e90485f728bb13fc32d545b818203341a353ef83324fbaa2cc54f0f01512e06d944aa8af0c5418d870ea8ab0c54169545383da0572a28c3ad16a5467606b919ca89f509ca26c319068d512e06483469d2f3a5c0bd81691b0551260f6811b02b5511e0f781aaa88b1084017544381b60b4a76fcfa91bd205dc76f47e989e21fa2a20c6fb058950fe21684bca87b15c4812877f0a9a426410d943b873a0e640f9815ca747406c98093a2a7af03149eb543986460a22950c3b3076a2a0a82ad2a10bf1412e1938758a073142423d501b86b61e02701c4b109b5234e701903920aa234c80d50479ba2411c243904aa86f4d342fc5435832e17d2a19d41b0f0150c6a118780a85b50b45f4542f883e508aa0bd417151150b63028c12a0e31724838542b873a50a608f8780a84f031c062840ca84b1c4c39b82d2a8470d7c1b0802ea8370d94a0d53f180ca034c9f85421a83a1db2a0fc58b0f01507606380c90eb1506e1b3802ea83313fc29b541787da2a3aa0ac32505114e9e2e185c9188933b62a485f9037e3a925b3cba707da2d9a667c61b19d9333666793a719994d4e9a98b208b5b4fb42d654138aa60d9c3c04c7b8a86188c8844c4da13200bc099856c8b7731ec2dd8c4ca823166ca07c77f0731503661983b3164d31ee63d8ce70b7234d2a05cb930f31502685d82baa80f145c24b4d339a662d72620c5bd1881501659283af154d500e5b383a9154d50065cb83ed16ad4ffe0cb85f8a7fb05642d153fb9da22a0a08bc11702321e029fcc36707314fde0f4840ca7eb083c0e653f384323d7a98ec51526394fc603180d1081a0e7a9f7c5570be933f658c8623162d0ec63c28cfc874f0e9c1d8531d887216e483f43b187622c921d3c3a726394fb62e193ec996b155425f4c4b8e3614f22d6cc4b0b5a2fe2255c4df0bda12ac8684c5398a6311c2d98cb4a7db2ecc2d98bdaa7d74fac2df85ab189d4fae65785b31885312e65c85b518953cc679a8d7b09163cc29f4c59f23da166a9f3cb6302a22fd29f2c685244d4f8e74993510f3134063c187871a014f861d9938ca7bf031c062840ea7bb107c23e53db8d0a1bfa5a3c5ff168d404e38d90131d254f6631e9236a5ef1c6497b4ddb8c6a376a985c88d26154f5e064865ca7034f5c2ff9380a7af330c3058c9ca7ab44cc79f53d387fe4f4639f87ac9ad335a43d553cf8a5e149c06e53cd8f024ae634992b8a7974e5c01753c9888615c29e3c5470ae24f1602a8455005a097a473c8e70b014f0e6af8b248fcf091c129802e8fab1f9c3ea53c18aa23dea9dfc64f0f554cb699693b6a3330c048cc53bd81e61d74183916ca1471e648518f5a987b10fc21e8c3ca36f46dc45a53b38fbe22043164d3387522a72694c7af27661952692cd251a5234ca9ddc85911254ee602891f2a76f1a1438042e984720ba47ad881d11294ed69068762a7671eb49d8c50d0f5d4ebe32584ad0bed4eb611c8f3e9c6b066c71a449d9126216424e4c418b8e16c462053ab8b8216b462853a98192196a9d3c5c718954e9624f921ca74715448545119893e44629d0c32d0ec14e7e2a88780898313ec26047f9893e1fe29cec8b50ebd4e6e44b88b49a531c64694538b865a2a729a6c505097d4cce4c88ff5221d4cbe00d802d08a54cae3448780a63b4d3458652ef8d1e092435852e781424bba667c5bd0b82318a626cccf0b8a313296fc8070b394a8e9648bc287632d9c1d18aa6874f0ec41d38a88a543141432d51698112023c06080cf22d1169e95085a70b924a8c65c52a1a5424b9c96f52a1a54232c2973c5ab0b7e314296fcc630b5233da5c9c7830f121e145c952d782ba0e7a885c5052113141c3d550818d0e1c6438050718b6e172c6284fa181921952332c66520e219ac7d046658cca198c7ce50759f3e41bc3339074a05f0da41b5802e9da30e941d78a889bff1e243c38b589abf0ecc1d28b669a2b4ccc2704ceb874a2d725c1c7870f122e0a5d2c431005d2df621084be96d7) (q (ReplayFast.packedGroup 6 0x37f2666cccd0b964e9a9c6ca23192f180c64b527596260ecc5eb4d0f94d6180c6874aff96be0fb45cf4ae78b121e02571cae315ce0fb457f52658b26444a781d2651b3a05c47815265830e4992938c1871b252d9e5b38c329c571a0c35f4e279c4e0b8c16f8e2a9c4f389c1708f0a95bf506c1cd49bb95be270409689ba95bf04a40958adea4db06040b88efa9dcb405476e44cda4da3b942668e1ca4db13442648e1aa23f0c143ee4e8981da447c7444f2d89d219ac24485249e2f190490d486789923a2437d886710ba1292754c383117d3a2626494b29c8f0e6c0f78124825f04bc5564e43809244fa71bc42108ad321678b8f2c930f181430489ac92fb2a740fd89a692eb196474c80dc92bb04840d1494195064ddc54f49359d1249d4938492d88ae108426f49178c1a183c64248f591ea242a47bd5590ef651c247ac8ed12ba25344a0892d03170b040478089011a022c0498e611c6e12840c5893491e7390c75448f191e6261c47b83e311ea18042fe88f091ef246c48b85fd1ff2247a479c08901163d6475181cd11e61834307860912ea3fe44be48f391e6182c30288f191e23fe447b49878c12180c7238ff9130d240e483954d120525e6224947292ef49b44bc85fd12ed49b63008607130d245e48d8601122d490e1d989129e8f0f8c1034eab82ba0e6a751cf590046005c9364e99819e4e32733c08f011a490a722ce671d3136967228f4703663aaa6a9c0cf01963d642e985cf0ca91dde3bb8ea29a9f3694aaf8d4f05be354aaafc2e105c6369aaaec0cd0196101a8e4c0c12391556e046808b07fa4deaaacc08f011a1c4a6e0c56908ad36966a88da505ca3702947c449251e37eaaabc02b0aaa55562fc94df0be5554e5028a0921262802aa8cbdf0c1227da5d5d38f2459297e51e860514bd27be3048605146927b64f786030bfe27b24f7c9ef0c1a2eaa684ca550c1234229b6c4e309be10cc24f9220a3ef47dc9b6554f895a18dc2f9554d811a023c21b424b8d1e092c6fd554b8c8e1eaaaa4c6d70fb61c32aa3c26705752d263098dec9617085414b826e95c32a1c5a4823515c129165228b0b04662b42899c4d501f613ec29c461fa2661a7a26cc4d90c3d551614782baaa87193c90d5541947a04b44ec4a8582b600a4147412f950a04bc4d4512181e64482a9fc6910e1d54f6348953b8e821c3aa9cc1f70ca954d636b953507230e443c055378b1a1f6aa9ac323247954ce202815caa6310b42f584c4aa5f045c017552d87320e740f9942b246a0572a95c3fd25f554a62a4856d2a4f17e4a92d2bd0be5548e89382d4aa431e1c9c7551f8e2e1d7a7f7cdaf091a3fba8bcc01b22f1547602580aeaa3711242b553c3a78600baa8cc7410f554ed69da86a6aa2f19443d74ffd95f230841608ba091cf016402d805f1af921263d58ffd0f591e963c688e70f49110620b84a510921102a8ad2330b7e4e3aa89d0250b9a5446029856aaa1f0fb41ac83be8e631a44398550d822a04642fa550b8e3e1e2c29e55098a5a136aa83c08d06422342a82cc2717420fb45b052dd89ee4b729d8c74f27621d4aa81c32105b53d3e27e847e9c9719dc08286789c7738ec0d981af1c9538ee71d81b71e9d3a8e7518e189d53387c75481b11d71540675081b11d613a8e75981b11d4553fe37d8972a9fb05b40c081851b0553ee0138454a9f31d14167870ea9ef449c16954f583de0f5c02054f38a0a48faa78d0250cde07d42b6854d02b953be3668288a9db209c19854eba24e3baa779c1d51de553a606280d90a712df627d8b7ca9cf127c2f954e589163a42a71c1a329af0064a6b54e186b20f02a6fc1f1034553760fa8160a4eb05e40fc8e8924e9536e04280831c6d4486183912116111fb610b82df0fd953667098e0d08ce3842a6bc02b08a953564f1860113bd534e042830105be448a783c3871e0d0e261c58388a0eb040403e4a199432284c30b8a108ccb199483a54d184460c7414354cf862e0d3aa29c11b28a5533607e820ea34305840af80c52341532e2818427090153263dc846b298f003400890aaa98b186ca61c1fb13f1530660a81fb141152fe210934ca97b13e439754bb8c7217d2a5cc11302bd52de192828ca96b07cc0b04751864a1d42a59c4e70a4152c602a8262885f1dec2fa85f9085e4d32a57c7ab0c8e52b628284bca9571dfc2ce54a98e364c2c7ad520d8a2e10ec419c75f241a1a7a1dbc387290620cc1db46218c421aeaa53c4e30a7612bc2705335913a239288cd1192669529628b8990a94712ec2f954a1a12645ac79f549f85221e5c37a549d81e613ac891530da61a1bfaa4dc0551cc9071632381c4a5970c0c965549983ca068aa4bc1bb03ca068c00f8644a3cf03cc8f347dd80b21f7294bd11305154a263678656a4630e2c9185269811a0c7406e526389de1064234422b85ae0b4c115870c92bf046c94b49518e124a22054c0fb09f61354054801d09792496345870e92471ccc387491592a2035406880c324d2257c107948f124a1bac491853b24c62452a4ac3a5124d257e06880c3041e254406a80c30766258c375895f0a76498c49d549381d601c2a48c43d1db9498e28d9262a91f0ecc488548d89ee08543f950038df21d4a1c4c38920053c5e1c483871e2d522e3be839ca9130d5c3dd47b59e4e1afa036c0370f6a) (ReplayFast.packedGroup 6 0x5ce7038e1f018e05ccacdd0bb1a91566602495979fd23522acace072b270e5c70a5429823a50a2ac8c21706120a5c1365135a26a01c2ac7c15b1c0d560e2ba857d2b0507fe0f081dd03ae381c70481ff1c1556360878e06ab17166471050b389d642caac4c5f90cb9561637c82daaafb1b3c7b7847aaac7018407f80dca99b122c2468e1d0cde387a8ecc70924a90c2e042830b109d3e6e37c94d89ee70c0c1848e1323b238427b1c2a524ce384a796c83d1f3523260c38f62916319c40f594cc90b7017c273808701e2216c24184890c62385c70f8e210156384c87a88c9109e22248cf916122ee217445848c9839e074c0e88e071c12163c08d815c90b703c420c805f09ce021c030929d1c2643d4464885f10d2213c0e781d503ae074c0e88e151c42381c704811b10b63cb47b1d1a51c3d216e04584e70eb61d747118f911ee61be425485e110b64c424e3c1f502b92326273841922c211ac35992630aea03c402f808721ea271c71081d70cce15f444487df1c0e219444088c92afa514c3ad875d018e03247048e230eae17a43ce862e938f139c20c916108d6498c2ba917700c2271c0ea81d303a238547038e0901163d8c1c183971c1e1adc14c909b1c4638443d48f9107ae509a4e3c9c722f638324e3d0f500be021c27380f11112207c8bb9563053e2a4a458c4e7010e207c8bd8e0d138e3864ac295630cbe491c03e8e17018a032424192af24c6178445849c79eba1acc36789c6ab0b45ec70684e7010e219440f9563248e385c80a84830a3d558e87a82910562558c7078e23290644bc19b8e150d661d6c8644631810e120c70b80ab1c2643d4ab38e0b01e213a402f81d721c22224896863101924a7a87ac2ff06020c0c1838e111c1e388c11182b129dd18c6ab38e0b0cce075c04384831c2e02ac709804901e213a402f881f00f645ec14882b12ac638347078e23042a520c1819259066e38543ef86b308ca1d6c87a88810f3a18c288fc293042a0c0c274805f01e6032428685071c42386c043911f1c16075c333888910ca55f4241929f1c2d55f6274851f253e405288fc08709d2017cab3957d10a24584896884f04d607840ee83831c0e07fc7044a85aace017c70980f3054200dc03887c7109645045428e0f06060854ab7826b1c460e0c28685071c42386c869926303c207742ba8e071ec63822542d5671c2603cc150803700e21f3c43587cd104e1f1c42584e52b0a1accac38e230a1a141c7108e1b010e498c2ba857d1c0e2a14a2983971c1238540ed911eab0f384c15080f3060e55a43ae8ac5066a0b7c708558589ca03cc8df8e1b0a0e388c3ae8097812e1492ac1c1631c0d3db60238e2301fa0c9436682b11ed9011e86180471c2556061dc8410a1870ae4959404781fa011c857913f2ac63872023c0fd253e385c86180471c1a4e9c70782b100f955fe37c8f711c214e9e14993a70d6e2144896924eaaeb4a7470950c38aea430cabf8e06a18715f48618e21253a13fc70995751c3955fe07e81e702ba0064857913f1c3a558c15c8e12aafb1064277926308d655ec71186b71c1e0ac4959557b8aea55ec8618e0703ce55f2861c5750aee15f470f8e210f7e19c48618e770bad55f607e815d28a6058491d80191c120e0c18d832706420c94857913f1c2638547088e0f1c3a0a440798219008555ee2ba80d90a1a38842be8e0702ba006485e49cf81fa018485c80dd1c0e07ac4e7557981da01c2930c21b24c155d6ab192b2aacf122c2418d490f7e385aab1d5632ace352230ec7092ae9025e24584f7116646fc23791571c36187404b8e2090370c34162881b0e5155de2829530aaeb405c1ee92ea9c87105c7218e16a50b0214942557385260a6c7068d492ae21f6470e5571aade45ec6a4556f81e60c4414d956d89164b725bec4d316f955ae14982df115d55962698e16a54f17bc8725061860642ac89782191c1a418470851bd83c6076c71085ef1c11257e0b88e069157073c0e981d11c12381c2f7895f10b7046c1ef81aa812f13a48de88ab10b64584432846b23ce104c0088415098e025c70b51bd860e1d7407984e90e521cb437c879d237a11ac8b088690a4a197c9538e0903b6076470a8e0706460e5c95451bd839e104c86885ef1c12076c0ec8e151c0e0c8c1cb840e812f141404783070eba13a4a79934d0bde1be4704809703b607440ec8e0d1c2a382c70395651c1e1adc1498729237a09b2ab2c063039e1d740798323072e037407e8d49054a559c01a94d11c21455e00683070eba03cc274805f0fc6455c4359564aad3384cab3c30701e60a4424592dd1c1e1d7427482ad1c1a00dc03887cf10d6479cab2c6070a49558e183875d052203cc15882b71c1e383435b924f22ee208c19b556183e605840ad858f0032387c244848d1c3a42bc6a4555f80f20a5470654b3862613b423c847b0aea16642c886b31c42387c3cf81e30e5a42fc44088ac987303f485b807d2176006400e880b0b22387c2b785991c42165c727955f187252cc23d4c399c2e11dc27e84dd099a38742478c38aabf164470f85991c42165c281835129671b8c666817d281a1e7c70a839311b14e9e35b841509ee11c28e1c5750b324b8c710853b09f21e7c0f191c2a3cb47942d14dfd81ba1cf490d84ff0ed937a66fe8de9091641fa6fec483090e))))) (q (q (q (ReplayFast.packedGroup 6 0x381c2ba815d02c200a400c8367023e0a8c9958e0d05ea097a0f6c30d2881073e07680f30d66073c6a4848b03da383c18b82af05522b1491c828906963834708850d0a0a084c16e80371c46386c18686fb058a20548ba82a300e107b60e78d490d6613a4076805f01e61adc711850d06361d4c86486f91c2a07b48eb80dd1c22022c10c8f5f1c1107b6031895e839f03cc02382b91c16472442d8e1b0a0a4734ab18e0f06361adc711416f818e141438495311ed103ce0e78e2103ea381c85c8d49008e382c0798e1901b203140b790bb1c3e00748c541cfa17235243968e1d01da03cc70c90c31c1e073c06c80c509d642dc85d8e0d003a11ec35981ed225e55d20f6c72d1c3a03b40798e192186383c06c8087010602d470d8e09084e07b40f78e071c2a00242ba847881e3164470340ed81da03c48e148c3808e382a079d0c31c1e03cc70381f31c2a0c3c3968e1d03ce382c07888c31a92122c27492c50d6e42cc71152c5853a1eda859c72d1c3a03cc70381e71c1603c40f68e090106073c8618e0f00ba07cc70a830f03ea38844618d49091642cc3ad80d901ae1acc3d787569187430c707805d0e5a38740798e0703ce382c07884e903da382404181cf03e63854187884f22ee458406288c321760e0c02491a11c2e15d478fc4831e3d230e8618e0f018a42dc03e8e0d05224b12079c8c301e54bf60878d4891871cb470e84e92186383c02381e503d607a46a48e091c423854076857d11851cb685c8d49008e382c8618e0f0e5a384c18180ef25f91cb606b872ca5fb42e46a487d91c1a011c70590c31c1e05b470381f303da07d497e8e151c1238848bb8083219e4abe27a92af1c314bf68618e0f03e638541c39152a55f13e427892a79c46386c21392b4a4b30bac0985225a24e0b6a822c2db098a0ee482250c3a186382c02381e70a45430e8618181235d47a606c80c50a7503ae07780eb2387382c0238d48a35f0ac46a450ff9c2e42c470c50c3a18643fa8a5c6cf051143fe85c8d488a47148c70350db82d6381a861c0c500f943060c28e0aa173060470581e712bd413627b84f909e6386471095371c353eb62be846e9edf0bac1a54e819d02385a7b6c70f2a61311e89f8d489873142c24049e785520a8c70649cf820642e2458c5e91043064430784a281c30a44192850f05620abc15686cd1a92384c70680371042386424595790f8e1f348be883b104e038406c883f950a0fc60c08e0a81c335240708e13064a1d5c3a9879d0df23dc470884610706148c70383971c2a0c141f8833107720b744014821806e1b34287850b0cae208470b86f9092255e43e3917d108e3dc470891c71c361334273841709492086192850b0ea51cb615c91b8821f011c079c16d1c15011e0878e19008e03cc70a46198636468a087c0fd021e383c158957d003a44fa087c0fd021e388c95a841d803a42ea087d2b30c32385415c8e13070e043c703841d02ea387a087c0fd216e383495982910c323854a41917710460ae47098b091c3a13f4404888103ce413485d801d238503ce7b68e0f01e64aca023c0471c461cb470792b3056e0ae47068e13021e140488f8e1c8e5b03f439687eb856244fa396c2b100360c8c14486cf0d9a38640238e228c331864087462d86a2386a2dcc47b083e385a20ec41d0a4705c46a4441d83be03f445890b7217601f47108e0d003a148c41f841c8a470a448bb92c50562383a20ec30507ea1e7c199d2b51c4503ce07e90b71c1a0a44a4191771046203442988091102210486d880522c60ae47098387061e011c71180f31c220234190833301b207940f389cf2b1a3822199c321011a03f403095071c3a447c06e40f3808e388c07e90b71c1a0b7c7b8833306621be43ad80b1016603cc1fa957b1c3a1e74280853b10261d3c3af865f1c421acc45b862d08e2228c2f1841d0dfd043e07e806103d2043c70c80471c460c9c8f4410f80c203f49128e11216e383495982b91c260c2410a829104ce07a4291826b100a458c7b886f9101222043968e230df6386c04783510fb6037437185b90f7e1f6c872854f0bc215d41a886b31c4630e46cd8e07021e38249538e210b3a07842ef865f0c59186630c8e0f05621b3c7b746198a0613f428484e500c203f40f4872d1c4618648618e128c330c4407e90b71c1a0854133805d1c36021c7108e1d053203cc3ae87bf1c2e4054291826b100a20348bb885d10d6213c957861921811cb619392b50a16009c06e4523870603f4707838b235e381a139c3bd0329054e711875d09da03cc35982ff01b615d43f58e0700b6077c0048e0f063a1b5470890ff11061ca439686fb0f3e386c7108fad0b1a148a004c1df00b60e3c004884f229645dc00782728013002400581528fd711d4a5945bb810a086489792591c1a0a4414d88211a91148e23a82bd0b72388c2ba86b3010a0bfc06385990c6a17bc7038e0900b607642dd8e130a4650649a68e1d0df21d7407989e68a471acc2f78e090b76384c7528e1f010a0bfc06384c70a46387415986df199916ee17f83170632383c70a8219071e043a291c1d900b61d7407985bb0b8e148a087c2730fd6043a2ddc75d25f916e671180c709da13dc27c84f31c3a38647108e1b0b1a387ca9f858d21ca396c31a864705661b7c2dd8725188e31cc69685b919bd) (ReplayFast.packedGroup 6 0x386c3e0925521a238442f082728e4b00ac03c80b3023638240ed80b91c1e047408f8023003e03cc06e833703fa450c08580290e4a495470883bd0bce0652392c05d0df21e043838724901301e4059811b1c1202e4707802b023a047c011801f01e6037419b81fd2286042c0148e211012386c8ac83bd1c22316c92a48099c121f043f8c5f509891f0602e86f90e121c969f98e10866f0cdc71084f509e2386470d83f798721f043c04337858638642748e1d066e13bc70d433787ee14c45c687808587166461c41fd80f202cc08d8e0903b602e4707805d0106047c08e801300561f7c1618e2103fa13a42738e191c36166439394ca83fb00ac08e811f00f2046c70481db0106004c05c8e0f00ba02cc3ef8023003e03cc27280dd058638844128809005238748f581011c26352414d83370eb607f470c84ef1c360fdc359914723b238421fbc75305ef1c143c042c389ea38640fec727243102ce00f802301e6037c07680dd0a02387203cc11b1c12076c05c8e0f0026042c00f8023005203cc711807901be03b406e8e1d09fa13fc27d8e191c42386c35b879f0bd202cc4568861297a23140c8c6f924aa3842059c0ed1c3a13fc71084fb1c3617a405991431102064431781ad0cbe07f486f8e0a80f3388c08d8e0903b602e4707805d0106004c16183f721c21f7c427912d1102458403c857505ee386435b84710022475217bc575023638240ed802b0b3216447108e1f0f3e42fc9178e1c80f3046c70480830026076c05c8e0f00ba0fdc8708883225a00ac03c8e2105ee1adc23e8e1885ef1e7c05c8e0f002600a4a5e86f924aa3844660838305ed01e605c8e0f00ba046c70480830026076c1fb90e1225a00ac8ef8e190d6e0e1c94991532ae60a747068e1300f235221fbc11d023613e427b84f31c42386470d90eb29950bde08d8e090172383c08e801300524954708838705ed0b0e3598e23023638240ed83e90172383c02e8083023e0474009810b0056006401487810d221a2492a8e1107b208641de83f705860b2416e86fb1c3617ec3ef928522860a440ca825f0bc2383486882351c421ecc3cf8bae8bf7047408d802b09f213b427b8e211c3a3864875881887ef020c009810b102e458c8a1919f032a13dc27985e11c32439470d42f783b60fa402e8083057a0ef466083d916a220248bb8841109e1c941fb40b982363824041811f023a004c3f88383072e1e0470a81db131e386402f82f704fe02dc3488e2301724bac27b8e11077a17ec8708843214917ee9758e110032007c01180f301be03b406e913f1c3a13ec6a48e1b1ec61bec54842f7931e38643f883971c2a055c08d8e09023e007c01180f305ee037c07680dd1c3a13ec28084ff1c3617ec7118e210f6617a43cf8d1719dd0bde0148289131e386402f811b1c121fc41cb8e1503b6047408f87810706020c00982f71c46234470e84e921c2210c0ed8013005242941f78e1107721c1ca8148d1823638243f88383072e38544c78e1900520a2417b8e23003e008c07988d10a02382c06e81010302352217bc29100be076c0418013003e008c01480f309ee43843ef8843104e450c4408f691c3a3dcc06e8fbb020e382c709915105ee0b7485283b905a638427b9ce1d09ee076c08584fb09fe386c71085e90f3e0644304862e9ed30ac46a482af2ad1263e08d8e090fe20e5c70a81db023a047c3c081570706020c009802b0daa30e4a6584811c46386c27284fd0a12387471085fb0f6603b42f4879f131e438442183f498c31b543c048c389521fde1dc95848fe3047c08e8029050e0a3a369c2ad1c190a1e364878080270bfc1438e230052004c36986cd051d1b4e1438e2300261b3400982ff00520a241578e13060a38541cb8e0702e246ba189c03721ee3832143c3071c26004c17f802906260abc14343138626385400983970c63381c0b892fc817b122c3188d4881730d9c08d8397016902de3698780816b0f7480b83d88027383c18783091c2a38441e48e0f0606384c079802305fe004cab18d49061e385400f90911c160c2470883111c4600a416d840706ce316c08f90da8027383c1878e1505fe03cc009840d0612384418783c91c29004e1888e230a0e386c2858e1908321434710801f18c238741848e110606384c1878e15017a02e405b80b505fe042c014879d0e8e0b5416d82eb07720f5c7068e09042a17a48ac87f10fee004c44280370c5e352433388c298c30c4471180f30a023dca62dc7070f011fae2ba86630cce387c7058591008e38646a4848b24c51f06283870521b90c367b492651c4208941138ae71c3e088c016801b08f6388c708830d010a03b406485031c361c5437d86270fd63522313c66309da016424a8c6102fa01dc6378c7518b6149431387c09ed300b423e404380ba086404280ed053a0e1c021909b1c1245dc867830b1c42077c703811b11913d7e18a92589d530a6ca4949e7820e4972396c0470697061c6a442c5891603b418682c503c6075c70a8e0b06320d2c14892dd055e383a1a5c0f323890b1624580ed09ee017c186808511121f1c162834b0d6e383c1548e0d006e279c038434b810a0c3427b82c500be03b4870912d0fc6214c24580f30f7a3eb42378e070aea279c7078ea902c10b1602f80ed0fc6214c24580f30d661ef47d6846f0522)) (q (ReplayFast.packedGroup 6 0x47c08e802b11b102ce8e987dd0d6600e42dc40998056026427684f71c3a0cdc70c409980ba03ac058807902363824041811f023a004c01590e1225a026470a80b102363824041807901b600ac8c88e190d6e4a4a04cc0db063e384410c924d01323862058c07901b6031c08d8e09023e0474009802b003e008c07980b103ba07440ed8e211c1638547c8804721220c8c7118d491c26383c14d80991c324b74ab7848d1c3a45cc70f40998b32435c240407982363824015809905ee386403c81dd2322388203cc023003e03cc04c80dd0322382c7dd80ef1c46273c70984ed0166037c03c8e150172383c08d8e0901061044830419181de388c2fd8190866f166440c4191823638240e884110322386c0778e230166008c00f80f30132037406f80b91c1e01740418013021600ac01487df21c2450c4418337250a1cbc70886f92089104617b8e19013200ac8d94337823638240e8809905ee3864015879d236602e4707805d0236382404180130046007c079809901ba037c3ef91430322386c05980791c2a047c08e810b0056237c94283831c2210441dc81950bc21314385878085ef064470d80ef1c4602cc011801f01e6026406e80df00f2385405c8e0f00ba046c7048083023e004c085802b0d6e13dc19b8e0b03a21f7c870872d11be1ee48559143110638843f8838300221be4238872f0c461e74ac08194832303bc71180b30046007c079809901ba037c03c8e150172383c02e811b1c12020c009810b005213cc0c8879d05ee386435b83371c1607443ef90e10e5a4a148a188831c4238448ac87f70e5d0cde06f80471f76559c96e8d4885ef0264015847903221e740778e2309e6008c00f80f30132037406f80b91c1e017408d8e0901060474009857521d638840ee85e90fbe2204319419181de388c2798023003e03cc04c80dd01be01e470a80b91c1e017408d8e0901060474009810b0322386417b815721d6104471083b903ba44ec8ac42f7832238640778e2309e6127c0598023003e03cc04c80dd01be01e470a80b91c1e046c704811f0026042c01584810d661c94ac48e20832303bc71180b91c1e1adc3e040ef8166008c00f80f30132037406f80791c2a02e4707805d02363824041811f023a004c01581910fae1be417b8e1b0e4e0cdc3c08707081e38441c181570432426c402917722c6217442782c9031a03ba393c11d023e1f5c17b8e1b03221acc39387c11c311f5e0c8809900f2385408f811d1d36412a3e0c0b30046007c079809901ba037c03c8e150172383c08d8e090026042c27787251c421cb40e88e0b008e3eecab387b71a911cb604188df29920e0cab0472580ba020c0ee88df0fbe0e0c8a18411077245620c8c0b30046007c079809901ba037c03c8e150172383c02e811b1c12020c08f811d0026042c01580290f3a1ea43c08e2103ba064470d84f10bd21f7c87087e322862204896886322b218cc1dc857501de0b6c70887d7213503be37c8691095230e420c8e188167026408f811d005602cc46c8e188167008c07980990172383c0598e232ae6384cab181fc816700ac08d811d023e0264011801f01e6037405c8e0f1d360cdc06f80791c2a017470480830026042c3c080ef0f5238840ee87df0fc6450c43180b31c36064638287f081df1d5c3b382991c2502ce0ee84191161026605c8e0f00ba046c70480830026042c27280ef013202cc70c81910e4902ce04c82910172383c07780b31c221394064805d0236382404180130a12140c2858e211c36388c0ee85e90fc6218c4638e4303fb0a746a440998172383c07780b31c22139403c8e150236382407980991c321424281850b1c42386c71181dd0df6403a04cc0991c3a02e470780ef01663844272805d023638240418013021607f4392ce230a1a141c7108e1b03ba17a420c87df0fc6450c431882083fb0864272811b1c12004c00c924d0d6e2034942885303ba07f4710841904e7141470d409981de02cc70884e5019201e470a80b91c1e046c7048013004613f404c84ff1c32388c71086b703ba4a12077c0f301da38740778d4901d2382c8b9872d1c3d03be0768e1d008e382c07789e71c250646ab98e13053a557c6a440b389ca02e4707811b1c12004c05981dd03a23884705850d0a1213fc0238e231c3238746a486b72ace4b12059c4e5019201e470a80b91c1e017408d8e090106004c00c87df21c2213c3f19143225a220c8b088630166388c0c8850309f6386470e86b703fa004492682912ae6384c13986f923621ca2139c02907920b6a0fec0c91166566a0c8c11b1c12020c00984e50172383c02e87df22861f8c43180b31c46213c8b080c9021600640148e1b03220b6c1dc91591c42142427f8e191c3a1adc8df959a8323386c71184e50106004c02e87e310c6213c8b090e111061be46fb81910bd2388428484ff1c32387435b84190e5211ac28b84a48323139401580190952129c20b84c708aa385a059c4e5021600a4285850d0a0e38647108e1b0bd2456420c88c280f302e4707805d023638240418013021600a40ed8079016607f48a1827309ca142c28685070fc638647108e1b10c617a48ac8419077a0644254427380f2047c08e8e9b0046007c07980dd03fa450c03c80b3023638240ed80b91c1e047c08e810b005600a419b88090e4a) (q (ReplayFast.packedGroup 6 0x1c440f686272352387c7ec80f084831bec28784f30072124426684170882219c34e9192842b0a5c10a80372af2090440087cc8553019c06e802708f5046e157831708221acc1578ac51c2203cc3358e23062e48e408d8e19008e3524933848b058a388428287131c361bec0238d490552383415782a3156919ae15783172345046e18b80471a920c3408d4667961600dc89a4625a2260a22087d58b1c0d03fe16f8334817b03fc03e4047808e043c70340478af615d405e8e1d0fb201747068e23008e387c2c8929d20ea47c470c8e130562385c9d38e0e808f011c86040bd8af6011c70580bd03ae38842cc8e1910b622ac70d40bd817a55d22bdc01301e6057205ec047017a3864705801301e605742c881851c3d02f60238e0b10b6386c00980bd1c2e01840248e6509d2017c07680f30af6122470f917b248e057470682910b16534c8938e108af7011c705885b1c3602f470b84210092023c274805f0c4a43d403080ed002603cc2bd800d22ae222471188650a0e147c263815d02b62e34a3084bc8c4b011c70580130cce19ac397457b808e382c42d8e1b002602f470b8049084213a402f90f501e615ec8b08e6908d115ee076801301e621a4427851f12de0614263815d239e387a05ec4e900be43d4076801301e6120c20a815d0aea11a48b0893d109d026670c8e0f0132383410a857b1c4649348bb882316110266181805f01da1394064801301e655c471185070a1a386c7108087083202f431290e11112213c89687c722c211a4ac18383013242dc6a44625802603cc0eb81e11c16381c02384f91a92498c4288853225a1f3c31680988af70c0c19585071c36143471080bd010e03b427280db01e6447c6a48037150a1f741ddc1d71c15088e71185071c36143471080bd0832021c109805f01da139400980f304ce086c1118e0d1c220c0416f81ff21c2213c8cc91a922c23dc4234846b0dfa560c2bd85790afa189470383bb2b2507fe0ff863383c2078caca430d8c66142c157830d229518ce3dc80f30c651c8607985090e420c5c3dc86328e433d742848e130e4212042cc8fe88e433d7470f849501da00b4209841f084e385c70d84e70e420a4456294151c22388c3ae88668e43107c70b8039084e386c7ae8e1f092a142407680711d121d7471183250e411ee608183f08e5f387c8d28e2082df383406480c71c2605bc3a991c72afd05be7098e0d01be03243ad85250a42198c2638e21097e05bcabf472d82ba381a392c303002603cc8ba917701623fa4316c38302b50cce20f80eb0a4a1d7419940ef9c2e00e424a829b01de3a2431647218f9e21ac3e3884709ce195c70b901500723a2420b91e7094a1d6c8018e228bf7123424990fe8b731a2c3584523806e0c1c07592dd00e2383c3e3806522fa03cc1838f7125ba38449348e0e86631b2c32b92b50dda10ac358430b864a1b3491c405d8e5a143c02e8fbb02020fc46a4405d9c261d9428080f300ba387c19885fb01ba0234708830b1c1e1b343a9879b0b710c2e14c8e1f06621d94280830b228e426c359838707161d4c70a8e070f3616e48c6430b85320c0c075830a866303ac17f832706420c9470a8e111c1e0e1c14c909b061745dc411833105be38343ec834a80bb1d94280853b0a72384c07580f30cde19d47108e0b255e075c3dc8e0f00ba0a6439786b30a461c9419383211c2a38441c3872106151c963a9872501b9148e03080630a451ee670980eb01e6019419286cd247249a4156875305223e6a397c0eb01e616ec0c08e111a920234190806101b91cb63b28501020e279c6a487278a76061c70f867507e11c96aa68e490ba61bb2319c2af247117ee03080632b2d16e6aa686ec89f3004c0798e68882346e470e43f7835638221dec6cd0ead0cde384950285ef1adcab982c38f72531c238419189fe047633786548027004c318411b89fa3872085ce151f6a3842077c75b0eba432471140b98716383a04cc09900e102c614d8ea901330014135408398c211ea03cc5090a0638842f48e1a8027004c085802b0236047408f8e09010601e405880991c460c6c1938321064a384c70a8e111c1e03ac1de805d01de02e470c82c31c420fdc70d915909e244ea05cc0790132388c18d8e13064a383c14c83271c2a0c8470890d900f2026471183251c1e017408d8e09064e38541908e11077a086418d8e1301d602c406d80830026042c015880522ee458c89e884f0592065427786f9017103be04c8e23023e047474d409980f202647098319062a0c5c70a8e111c1e03bc40281910d660e1c660419181de201403c80991c260c5c70783191c2a0c5470881911c320e1c45f419180f2036c90b40ef8236382403c80991c260c6470a83151c220ef418b8e0f043202c406d8013021600ac8b1913d0592065437c86fb017317842628e1a8133026470780b91a920a9408d8e0900f20c8c70a831d1c220ef407780eb0fda1b4a077c11b1c1201e404c8e0f0646385418e8e11077a02e46a4811d054a0f6454740b98236382403c80991c1e0c8c70a831d1c220ef408e83d9018e006487480eb0fda38341558a8e813301e4063801901320a4414d8c46813303ac04c8e2109f202c402e811b1c12020c009884f22c2438489680f30172386435b924d11be00441c184710aea058205cc07901b6) (ReplayFast.packedGroup 6 0x406a078c035063a384417f8043008e352470b8039090e03c407fc0eb008e352414882ad00e238343e682df29d903c60238d491c2e121c02182a51525035601a83251c4613dc18e83231c2a0bfc06d80cd00ca010c07580471a921acc364827d050a0a0406a8e1b01da385c01c8415090e01b428840ed82361cc45be40d59c4613dc70880850656011c6a4849f0df61c540368a8d156a121c70b80d51c1a0bf416f8a7e81ab03ac0238d4900b2004c02a86af1e5a098412f835d05ba2a441f5912280db011c1528d48806b019402180471a9203cc0368e1d229e386c06a8e19054a00d206ac06d1c3a019407984fd01ba009c367922e806b01b470e8065008603cc24f80d51c4213fc93480dd1c22017471186fb006a017471184ff0086011c6a4853b299a148c3698900806b017470880eb0eb600d43888e0d055a241a06ac06d1c3a011c6a480d5091a387c0238d4901e645cc1f840d589de021c0368e1d008603ac0238d4900ba388c18381ff0f7a1f74359831280db010c19580471a9201b470c80d50d661b347119569060e1d7404b82a501c303ac0238d49022200c40038039006e22cc70b8e0d10a21abc10d882704be0b7419a40978eba13a40238d49091603ac3e387cf109621ac04b40d580da3864021832b008e352407990f71c1a00dc15081110f9a209cac380d50512088c91c40d580da3864021832b21ee38340238d49054200dc08887cd104e561c71180eb01c21d6c07680d51c2103b618080fe81ab0194021832b008e3524079883f24d101b602180eb008e352400980f30d9e49043908e0d1c4200dc15084eb00da388c3ae841101e101b636780f30a160aa2021c0471a92384c06a80ed1c3a010c70783170d9e0c32021c0471a920a740768e1d1c260354033806d008e352407981c71c1a073c7089147100a458c0f681fd1c36023c06e831b0632388c70a84ed008507f60e38e0d039e3844709806d228e20148b181ed03fa03b470e80d500ce011c6a480f3093e139c0218e150632037448286c70d961c5471186fb120d07b610c81fd1c26035406d85030a16386c71191ab03d9073e0fe80ed1c3a384c06a8067008e352407991d7039e4adc281875b1c2e386c01c84911d11071e0768e1d1c260354033806d008e352407981c683fb03b470e8e1301aa019c03680471a9203cc14882b5055e383470781c7838e1f1c8a09591249e3844711850b23ad071e0238d49006e004c0799579092a03c60b884411c3d03b670980d5008e35243b584fd0e4d03a60c38e1e81ab03b43b580d51c1e0abca6740d581da1dac06a8e19008e35240748e1b0236385c2438e1901aa03b43b580e91c36046c70b841500ba388c07881fc8237134c29c40e99c3203b402e8e2309ee1dac06a806d008e352420c811b01d2382c0e3846b109a07f48b18291069e0d2418a82dd1c2208640f641fd89ee1fcca4682191c1a3d7c70841c7808e3524246853b0cea387a08dc08701da017471183111c3213dc3b580d500da011c6a4801301e603c43db848d0a76387ca6686751c42382c0eb88df05860e0cac140ed81aa386403680471a9203cc70e80ed091613a40e38e1b237e458443481fd1c2202348e68e0f042a1d6c3b385211c464054188811b256e0a5c70641fd857a071c70d8e19008e352470e848b01aa03cc0fe8e0f055e499c18591cd0e2a53fc71141fd80da011c6a491bf10a244b414e9146838f386470e84e9008e352424580ed01aa01b4079808f239a383c0e3821503fa384210ac06d008e3524079831523ae0d341a7806305d60a447038e0d0716199a0fec3092589073e18a8f6e838f0354079808f239a383c70e8e19008e35243b38e2306220a7408dc0471a9203b4ab640f1808e07f206ac06d1c320354a2582dd00da035427280db008e352430c91b9069e388c70e875b05da0bd47088e0d042e0b1440d8e210df609ca06ac0db01aa033c0238d4901e60a4415a82af1c1a383c01b80f11c46493c406914110a61f1c0888e1d23d613ec7108e1b117a43cc27c8e068223122cabc40f1808e352401b801301e601742868e1d1c4203b41f9848b2b060e0c333406d808e352400980f30236383c0788291056a383401b81c71c321adc35c86b51c4601743b380e71c3a0b74076848b09d2073c10a95791c421f1c3e4884b2282211c3fe9483219638541b8866b0a0e386c043841924c601b42bc857d2b061f943bc8383114e044484d86268cd71adc711831b0d6603cc3a986f922620bb470841c78d66071c70e906b21620d4427041c7808e352407882b51c1a00dc148811b1c1e1acc33584e50a12140c2858e211c36388c18884171c2e107c23e81c70dfa125470f859112bd1bf604380ed008e352400980f32af21f743e381e103ba078c4258e071c1238542cb87eb0b2206ac1ea856d24921e0426386a908a1105e2878491099a3a2420b95790e321f1c42384a48cd7011c6a480f1056a383401b811b1c1e0a4435980f30cae385c24895790f8e4504a418e1506320aa2313d3b70bd212a2220d2531c0d03c608d8e0f0d66186471186b71c320d440788e1d20d642c427040f181e20c5417683468823125433191f52af103c607686191c46046c70786b71c321acc1a88e1b09e6021c18880471a92384410c86fb0482385c20f865708fa40e4a258e2105ba)))) (q (q (ReplayFast.packedGroup 6 0xe60048e1d00e200dc70c80351c1e010c07580471a9216442cc8e1f1c42125433183510e4a386c434851f06664052007c00b006e38640ef81e3021d002e0048e1d00e200dc70c8067008600d47078303008e352414d80eb01e6025c708800f1c2e00e4248805d0fba1f1c043800b2282386c13585031f6a0e1c70a400f812e384404680091c3a01c401b8e1900ce010c01a8e0f0606011c6a480eb00b203cc20f800f109e021c70d85031f6a037470a832100f2054c3ed4079806e38640438e1b0a06195a007c0971c2202340048e1d006e3864033804301e6003c23d8fb501ba11e470a832102a5003e8bb8071006e38640238d49008600d4707829b01d6140c70d8087001e11f435980d520c23852007c0471a92016402180eb00e200d47078303006e38642818e1b010e467c89e829b01b6025c70880f301323854059879d081e373c1c183b907ae09ac704800f00f20652059c575008600d4707830301d6011c6a4805900e200dc70c85031c36021c3f18845110a0a6c0048e1d0a16388c3ae916d05ba142471080db012e384485f872b1c3e1be42c495228133010c01a8e0f060603ac0238d4900b200dc70c85031c36142471090d3103e002470e850b1c461d7472a40978012387403880371c32010c01a8e0f0606011c6a4829b01d601640429285109e1acc8ba805d1c2e107c90c91211c45017601c84912af1002602e80371c3213f403380471a92010c01a8e0f053603cc05980991f6a3844004885f22ee025c84d4009806e386427e80e10d6611ec2098f4f0012386c71180f300ce02cc04c8fb51c221bec0388013118e12942f084c7231e03b471081d703ba382c70481bd034903b62cc86731c7903860048e1b1c4600dc70c84fd01e6019c05980991f6a384437d80351c1e086403880430606011c6a4829b0026451c402880d22c6217442282c90e520ee43ad8539098e129c2f0818d07ed02ce0048e1b010e00dc70c84fd00e2019c02180351c1e0c0c0238d49053603ac07980b3250a035408540b3808600d4707830301d6002470d8087008e352403880371c3213f414d80b301e61acc7a785fb1c3e1644703816b22e6382a06ac071008600d47078303008e352414d80eb002603cc46f8383071e563a04cce1509fa03cc0ef81e303aa381c7108e0b102216644098673222e196a004c0371c320d4435980991c2a00dc70c87db00e2010c07580351c1e0c0c2ba80091c0e164405dce1f0173011c1a54099806e386421384fd00e2019c0238d49008600d4707829b01d603cc7da8e1110320d4435980ed228e16ec70b914100721f1c75484931c3e1644a9b8e0703c23882038c0471a9201c47f480711c0e139401b8e1900ce011c6a480f3209a388c04c8e2109d613c470e8e1b229e0d440b5873b242a382a04cd04d1c4600dc70c858d0d9641b2038c0371c32004c079815d0b324abc7104037802603cc01b80bb00e100de00980f3006e0e0cac78037006a02e204bc383002603cc0a6958e806f025c01b8e1d008e352402180eb006a383c181829b00da017471187b7090e385c138880d108a02648af8e1b09f62df408d86f923b9026600980f30aea053c3964097802603cc038c6311cd201c2036c6b700d901c604b84ef09ea386c0388e20812f00dc70e8043006a383c18180eb05ee01b2038c0371c3a13fc0238d4900e2121ca6695650a6d01c601b8e1d008600d47078303008e352414d80eb25ba01b602e8e22806f117402180351c1e0c0c0238d49053603ac079956f0132122c2748e23006e3844046832101ba018c703806d11d2016442787dd22b645dc002815104d501b60ef80711c2900de01a8e0f008e3524021829b060613a4075848b0f6e1accab78e2308ba02640098219006e3854193806d00e2381c8c6808b011e382470d81dd083238843d491a520961c9437c881510be0b240c684a880e30c9c07981d903a63824705808b25220372036c0351c1e086404284e9008e3524245804306060a6c0758059002603cc427915b22ee15d413581510e5900de01a8e0f0432021427480471a92122c0218303053603ac02c801301e600dc427915b22ee15d4135838f0e5900de27480471a92122c02180351c1e0c0c14d801301e6077c703803704d620348a087c71d52001c0ae8575200900de01a83871c1d00d602180471a9200d417f83251c4601b470e80d51c3200dc35982a500e100de0238d49008603ac01a82ff064a388c18e8e1100da387406a8e19091600dc706832b2ad2033400981c71c2e00e41528047012e352206ac06d1c3a00d418e8e11064a388c17f80db008603ac0238d4925121b3c70b83510072124470d80ff0481025e08887cd104e2c22038c32b008e3524ab4875d012e038201bc03705420b7c03894ed0f9901b601a831d1c220c947118043008e35240368e190d9e425c91783510856386c37d80d5055a4b349cf839512bd035670880eb008e352470682a108cd01b601a831d1c2202141918e15064a388c17f804301d6011c6a4805909ee03c40368e1b16fa108426990ad0df2249422a91bd00aa438470691a91ee101b601a831d1c220c94711804301d60cac37d806d05220ab4a6c406d806a0c7470883251c461bec07880d5019a010c075832b002601b4a6c81c780ca086c02a86af259a00bc13084250846) (q (ReplayFast.packedGroup 6 0x12c422284e08a231a1c39186bc8a071924a1a44f98e82090a27bc3992a660e72278c4b52a4e155c09f80530096488a277c68326124cd492d44e78e364c2c91644e58e261c341908756899746dc3af44a98e3e02ca253cc41275631142da8cb0894b15a4186447780a63702048c0911c4e38a2238c5491eb240942e68635203a01dca8981150b422df42ce867d100e064c2cd836325760d42237d2df0cf111b6081820e88d7167c08993e888d30d5c1bb446787360e74191862488830c8c14744278aca1e6a20dc20b126910661a18417a8f61f4220ac35b2745104630489c087ef191c2a78dec87eb08e4446882b27321a821f9c0590ef638fa1f8c7cb0e250fae27384cb094d0eee61e8c49087632221dcc1370ad22e921cac58f29b90e3e079869b21f2006c09e42f18a9212d4a938570808f1a2c02c85b92446087402682f1008d0e1636694b68697190419ac74b0f550cce3c88873112e3e9a0b7c50502dd0c76033942e8627379c2658de485db38b479942dd85ba0bb455e430d80a64c8c22b40918122389c78482e51e3100fe1d48b52806700cc01e803f1b510c2e7898478860f006c014813e85ef0c8c80f42f5818e4122176cab905ba10e455942eb80a61f4a16ecaab15710b5602787d2859745ac91642c98e364eda162d1370f5d0b0e0f98323080d0aa61f68bc4850313ec25e42738182032c106427185824202136c119264109ae2d9846525e2443a120c7011e960efa111c35b1ef64f2a10cd52524110856789847c83ff155c2aa90a883fb333c69a41ed8c7650d20ebd38f0d4d075601682d305b20c8495641cf896a47020e3c69900b10696014801904bd065639987ac831b1cdc76541538ef6096422786b0829b112c2b8410f82a6043c0be814c8307224c42c849882ff0f6c206410f821e054a0b9c3db284d054e3c18c08821f043c0a98bfc82df108426241538e961d343c4814d16b647f44c4863d080a25344a58bdd02a635fc30689fa82a7252c4a693cf1fbd05363c38bec8237162c74d410f8f0a3002085c60d142103fe3058c9881e700ac00e813c81e3023c282908281df03bc74a817b1b0103be0b481711ad503b60768f0502e2367a076c18102da3612075c77f073503a623286c081c34d7434389d081ab035c14440bb9bd212446f840b98d221a2c37640b38d0620ca004c065001102c608382b2813353f478140978a921e0c75285710b4a10cc5d540958a8e546a041c7190ebd01e6160950e80e317742b6406d85961c4a02ec02f0d320b4402cc4b50e25011e05380c701f643bc16a404394be18349be4039805e42649e4403789b600d6270801381f6029a008c77d0731003e74b8175030e05fa006c3272109002e3a787570a0e1c4a000c0010c61002610d8f2c800f099c1cf40018012011c6a487b90af6000470c85911c3e011c6a4800b092a001c70e400b8af6000470c85991c42164470f80471a92384c0068e0f0012037c3928869000e387427586630a3e149419990150eba4a9a003c57b000238642c88e1f008e352400481050306382a000ce13001a383c18180471a920a6c2bd857500021f1c42591410016001c036826d002211b2003c00f1c3e15ec2ba80010f8e212c00592631c36384c0068e0f0606011c6a4800901be0a6c96e8e230f9e21ac8a0917d018e030c00980f31c3a13a492892cb08d2385c35986b90d6a104c0038011083609ac0b78383293608747088385070e1f9470a88a721c644c4710921d0821003e00580010f8e45044258e13001a383c18180471a920a6c2bd8575002603cc2c78e2109ea11a4008862d04d5002e00087c71c26003470783030af615d40238d490916123470e8e1f00da163c0058e208003004c079815b1c260034707857b0aea0e0c0008e210b1e02ea000c303008e352414d800909ea00040eb8e0b1f76559c08880b1000e401440640018012037c0238d4900b20b0c0368e1d09160002006ce130af615d400480df008e352402c801301e6056c1cb8e15060a0a940068e19001e1f1c46481811c42382c27a86331f76559c000d15b00020442007c00d1c32384c079801302b60e5c70a8305072a15ec2ba800f0d661b2400587810b2a3882007c83b008e3524079801302b60a941cb8e15060a0e0c00480df018e016487b8e0d0172387c8d28e2109ea18cca6990d307ea384470d879f0c3a388a006c0f30026056c1ca857b001203242cb8f130105002e27a884b0012037c0238d4900b211bc238848b001a3eec1dd88888013004c07980371c32002c00485091c420784703815d001600dc70c80090a1238840f08e0708ee00e2004c0371c32011c6a480351c1e002c0048e0703be385407980671f6a384402e87c7228248c2004c00f0012387403880371c32019c02180351c1e0c0c0238d490536004c0798163070601743e39141213609ac1388e11000a1acc04694cb012a037470d8e170642105c711405d801e002470e80371c32011c6a48043006a383c14d805d1d01003e01b8e19008e3524007859101d1003e0238d49008600d4707829b0012387407980371c32019c0078e151f6a384403c86b3228e45043e3805d1c2e002c70381d903c23824710808b0b1a0374acc817280f3003c70a800b0012387401b8e19008e352402180351c1e00e470381e11c42163470f865701dd) (ReplayFast.packedGroup 6 0x369a030c06106fe019a069cd71090e3bf2068d26d1af6030e0b68d9480cf03440618f4724e5018603380d30186019403082bb07c20d32033c0671292019c935948e92930eb4493406792c62c248f789491276019c0308021002a1e6c2e986e50dbe1bac4a2845712aa256447e806f087a11946f14b0992c61bac47e83a9124e49ac48a4aff9aba1dec6f64ae1854236fa52bc70d0e260c84a7b47c7863e1f1a522c395296a1eba38ec71d0a261d7a4f7c4052a2d116e22d93da903b27bc662860d14ad06de5228ae0836706dc72241af835e06cc0d88eb6835f00040d78e50836f36940db81af1c650b9e40e82e68f7b34c42fe8d1885570aac8da45eb8bd61414a1f4087819605fa042c7870f7902060428081010e398255ed0990ae12ae69cf93c2956b1e1c8514ab38f022aae2ab8555005d10b62168f7a85db38b41768e2f09a23cf2548c7ad0cb901d6089807502b916c698380db0b61051608c8144950b19fc0f5867694ff159c8634a5f8f5e19e42fd867694a7036425e49e78dba1a2c98f49db985e27461d98b22939f14cc3b641df88ca1dda0edc5dd1239076613b82ba83a7076c0ec81d303be3d320edc9cf03a2076c77c49cf9de63bc24e0c4610e1d263e337853492eb05c40b48d6292df3a340bd8d7892bf3494695495d900609941cc49518aae04924a6c08d25b10f560f783d512b9252e6788d20927b185c30a8c56920f096c1a1490587163f1a427c84f2189240603080452a5d23a6307860b1419237e1cb844091b34d5c306860b1455234634b84bb0e2923262a48557027d231e31b85f68b63041c29d45238aea41c42d88c628a43148c29048c5a0e231542e38cf69187137c95284da917f17fc52948b1916228aa45ec683244d22ce31c87ae9163180452948ad86161b5a455d51b0ef637ea454c3e5140d229e23287911116224c44b88590b324d9c24b48898d3208b2091c12310bd0bee17982fb0d623afc3894827883e1f0423d41238352048c0158121034e4c4406c81f127fa07bc413847a910b506c01786992469220e00b94fa90d711ec9fe484d8bfe27ea094c12913e5028e1f2884d014647da434c3b31631219e0f482c490cb022417e44fd881a0c6499f440b89fa102a431c63d06d921865a38b3a90bf1df43bd81570249216e1f29180909b21341f280a323de0ecc429ca070c06301a428c60313b9213e81c9282909b0f841f280a31632180c4e4484b8e8a090a422c0eb064649ea41fc0cd283620fa324c64913d5210e7c491488c931924504483fa2562b7a324c3ed13b90db672582070cf1028e1f283dd0c9240740c986350146153c1f08d5f280a168c914882304fe0db240dd541025604a459c464981460f943248ec2902b182441948138c1227ca324c64907ca0f84400c3b3169519261f0859d87662c6a1b6c801073d028e1f283dd06da2024051436d8a9e407431a85d10b39028e1f280a3222a3202051c3dd07c20f943cd85cf0fca17440a0820b01461ba442140a387ba0f841f2879b107e174410585cf02821f945c0874b0a9e211437192290c2619249008841102648240518935230e45ec15882fd224e1a6c40d878100320db2051d47107ba028c40a48458ba2082c2e781410fca210e41089349083257487d81a2907f17442e78b810a9e51c41f283dd1bda38fc25a86130c9225740d192010f02006434587d3244643bc179809f0e22063429d47a7a6b61e9a41dc9db2aa120ce4e483b3140d20868c3924720ea138a127caa5075e2c8a051c3dd27e20f943a584b528362084051824f05f920ae35885b9085d209e63083a09013153c323954b1ed6202441285f30a0e064c36885a2904b153c323859d1ed5208e630839c9043373c975839e903f1ebc0f782c490370bf415d82db018e42ea40cc2af25d60bf240bd4d72aa920561ce839b28ce119a409c339067e25d22cec1930b392046230828f064a2492406cb8d0be520262a786471ed61ebc3c0880183de25723fbc7e524511fce80e8635293219ea3f5cb1d075e2a7a3f2c58f03263bfa3f1cc1d0fbb0ecc58e47d795fe307a3e7c10105751f3680e863526511f26399954a8f8f1dfc91247c18c9e3f2a090c12103511ef63c48783170d1ee63078a488f6f333c68d45fb820a17ea288c78b0a211de63c688a88e9712c4aab472f8f0a38aa274c4e91e3d043e32f810e85870e5c161472d83ce45ca395c69529f11ca6283895087631e5c1d847278102536a392c5472a25136607d84d88e43009c81f46fd86ce50aa276c4ed27791b4e921896487631e0c1d844018c9a1002365c365272d10a620f84290ae11b066278c5f0c36316235cc05122051ad62f790d08cd719d42b885d6817702ec6f4848d091212146f340bb817619ac249848f1bdd19ae83c84951bc502ee05d907a8ccf1df410a428d86460a322d7d3bb0b5d198e22e82672821070e2fc81c309bd18ce0a88f42893b489c21d849c8c631c7c265462d8bba3a92313c283045918762e9856c829f09ec13f87528297053c0a591388c3307bc0d345fb8a0200322ddc04f21cd16862a580f32791167e3418eb48b331a0c35d458d813e12aa05dc0bb210d16262a489d322dd15ee31c87aa8af3114429bc457009e137a292c6a1235a11a2291c5231a7e1c8c6a145238e361c7c69e45219a82351c38c8d448a3f))) (q (ReplayFast.packedGroup 6 0x2ac2633c93f0dd61342094c93f09a20f945dd86df07c21bac0948b949563182455842378c9a1ebc0f792be82532c445de8a9302521a0c11b852498bb19541624b0984824b4c26845098a120c2a19dc6410675231670b838089a32314725893f04821344462860307b62edc6a48639120d1346462860f0c0609040d6893f09a2319c62e8c3f1a92152431c8c7329760d0c9ba849f05ea01ac71e85710e2e1f56219921e89a3134446286030482262432f893f0f3a34ac5df8bbb176a2bac5ca8bb7058216dc584923706862ef424f87d5221d34ae49f8d491a5631621e1c3e90785231671992a28bd706543d585eb118938ce1f189f29a2f1d043488d1709f12e1e9d887ac927f38cc3cd8b87127e27cc71982411c8a392a734c13b026a39462a38e1c9c8b39447224e659c9e094c1238de30ad9398652f87aa9ca3152475294bb0c724ca2719c93f048238cc4f98b870ba6392a505c601141538ce49f82411c66174c72589f29c6738cc7288e4b8c122ee2719c93f1c6609044c48bc117862ed43f788d51c96391272ad4511785394649f89f29c971f14629857b0a1e547a2f2c5430bca16023fbc125029a00ba19fc6470fed0ce619c833f01b939164f98603176d390ea74867a9c6b19eca7482c49c6724fc105893f048238cc268867105ea38f471a87af03d2101c1f3835b0d9a1b14a964e3d8f6207a49584e35848224fc3768e338ba6082a717c7410f6535660f381609aaf032406c820689a30f8495144c98f961c52189c2ed02e20c4c6ac84c909a2355a0d5d447035638b632187ae8c9f193c19a4e29a88e545c0d54d47869e0bf249fc3df127d285e25a8e34927f0f8c50b8241177638a45ca893f17822c445dc835707ca2bac11c83af222a2a4c5da86e3177a3cfc6a3888b0a7e150c4508bb704e2181c5df8bb11c57366471f84b503321f2c52b441988321eaa507c7ab28f6283c1624e29942e4b4c1204e2788064c52711cbb90bfa2eda55ed0a704ca1eca50bc3e3254522b63bd877f1159283e06c87528b57285c2d58a0e815b03e40564015802a2af24a6c01512992ace00a8ab2955700545554a5f802a297a55cc0151571221600a88848d73005435c483f802a20fa2fdc0150bf5388600a936e87e300541f843b9802a0ee20ffc01503fd03c600a80f084db00541364d7f802a35fa70fc0152571387600a93cc9c370054a184223802a088a0c6c0150319386600a914e9c2f00547964e15802a526a006c015001900e600a803895bf005456f4dfd802a37f2709c0152865362e00a8d8a90930054424473d802a1cf2708c0151cc9383e00a943c9c1b0054a304415802a1052626c015189935a600a8d689c170054a114e09802a4f3a703c01528351f9e00a87e69be300548174de9802a4cda6f3c01525751c8600a87208c8b005432248cb802a232a3f0c0150fc1379600a90a881bb005406e402f802a00ba6f1c0152131370654983a31621369645188989b2b0ad43b64c5f87fa47f2120cbb304820f7c62f4c5b802a18f42e88c5a9b0f1a5c9cf4d85a8a60e6a6bdc6391bd932d631c94bb196a17da0e7c733096a073c1158d71863e06523fbc7f710493596306860b1415355600a87af080a35a26a4c7330af531166228609141909061208bb2942718343028a12848309046a04d478d061e449ea4d19896a17da120c24118bf18344f942419a322e545dd83e30c7215ec38b87af07d20f94575824116221a0c62f4d45847214922afc55f07e909065758b11177a0d5ca8c8bbf0d0a0b041204cf1808217da621c35b061516366788c42867700547fc852d0c860cec3b687330b1a1cf26a1c77d06be065477589229a8318145dc4d3f85b6540c18f87ac9a6b14b49b9867f095603dc87388c3003a4342695c0151ff214b439992ad02fa1db468d86430c8211e49b786f31a431a44a3a4d1b8e661eaa68ccbb30bfe2eda68bc7db28e9042e2ff810a85cf0b9c7ad4cf18c0628323fcc7f927b533be11783808af315e426d4cc5876a2a4a173c2e71129330600a8f170fc24c622f5c31f045617aca7548c5a38223144914c618942487a2f5d43f0bd6478262fc239025a149262dca5f02f931663078603186d313e221844b00b9312604d84de92ff113c4bf8570988f12d402c87110d224322168c01507be553434582d1008d310625a805929ea17da168c059089a0b441e68ab2987b005455594a3005d2ebe31c877b0be61c142bd4ba58a921eac3d792bf06861c141ea8780970f0f6c951405d802a115471f81a100b92d463e587809697174c5a347cb802a1f2a5a3c0150c723a7452f857a967710fc5d94b39802a091c3f386971565231634b94ac8a47148c4624b0b8c7219e229bc53721dd2c265dc86391789258e221856a92b31e647fa900892ab36540bc816d1aca35ec4a4c11302b92516a14815c86270c4c6aa493b890e4032493c68725ed24560b68d86920b24147838f0c9223095437648fd890e3eba335d3170d3d0a5e14b8f1087131d4c3d540658a821582031c77f0ae101862da84651be205c479d40218a821e44341843d0c3d007e1c48f24802b018400a948f12c5005693e806112221ba4a4a895500c2244449d806500c6008400f801524f61e6c48a85d10ba6050c4a28457025a49cc93b866b2921018603088fd24d60ea449340678532) (q (ReplayFast.packedGroup 6 0x3872532c3e310760f6c1f18b7f104a1e5c72a85cb14c9298668485fd0c062982532c54723ee29945c188cf111a273465092350e9643025c1c7991d261e245b44a658fae307c9798a6496f743940b785a2939b1a0434986950d3e34ac4e648518b4a16cc2df8b47145e180c657482590a220945c1834b18860d6c13f8399080a100c1ce81290f2e13dca2983e30052008c00c8113023e393ca5d822f16f6176c3e982b7017638247ef4b7b8ada00542d2843316f61e1c087860313f12dee0eb8b7a97072094428827f06b60e64202839d0f2e13dc4a285dd07c600a40118e9710752096428835b04fe0e64202839d104a05f431e811b1d112096428835b04fe0e641fe87971706177c1f1882497070d6c9e0827f073a055c1f18b7716ff3d648fb4b778fce2e2a428c3db10a1278e5bb860d0bfe278a5bbcb770c0627825bcc77f279242aa532ca651a39214683581290f2e2de442885db168e0eb45bf8b891bfe54545ab4851a0d62de440f83ad07c621445ad481f8a9218e440f94ba96f727fc3018bfe96f304a43cb85dd1dd22de4607860517c92de61d68b7b16f218145ab4b79970654545bc4b7b96f618145c74ee987c647dc7ac85491d4a3ba4a948e81026a379c2108e0a904b2094519506ba0d642661f19098a0d70f6c83550c1a1563282835c3e320d542ae1af8d2b029a382a835c989101247da5c5c547246a4e5c1c086931a552dfe5c58b7e9e7b2f6c30689f899eb18e4629886790ce1eba622c7d71889332e77489770ad615cc663c54b1a5529963048a64994f06e433e4b37994e183c5354b319662182c59b4cb78a963792648ccf50c0e324264bc63906961eac3a68d7e9913066480e4c8782be52e42a6856c949700ac25f45c39496183c64b407980f22faa2dbc5b70b8632da63fc60318fd296664386050c1a2962643ccc70c1228da5b9c5fd1441245e85589171e79289e5b98a390c16289a5b9c60d0c1e321a4c1d06b130527965b9860f13c9297652e8a3b0c12332a52ec6050c1a29723fdd1fd0ff605f24c1cc890c1e28ea4a5c983129542fe32887aaa173067c2fc50b384b617da5c4cb8916f541e6605860517c1320e83c8c82970b1e145c24f738ef63dcc6c54c83990628d2855c917146d42a613c9256991b323451f860b14593236306860f191942969ac9354a1330eb484bc9dd0c1a2d5a848c6090c0e26aa83cc60d26d541861d689dc80f32bbc5cb807917c92b0e5e7860f13fd261e830898715852e163c387891709326e049907888df18d42374a51875a2d92514cc9b145218045284c9b8c1e180c64d50858c724212843d3d70cf542161ea87aea107111c1af8d2a96e3183c3018b70a0f7378c0384a4b949618045115079825600020cbc1ab032e18e4162506b8c1a182c51450618c1a18144d9504d955606742fc504b818e50625c4c5ff171141261ed8408a08b2c6c81fc607162540be10d82889ed31ab47b450178c7215ec55587d10be520363bd8639101a15ea80ac117027d403e08f839aa01b1df42334b8d838a2e34aa550098aa651b2802c40327a1400e6f1856a9feb15341244fe99fd24d7a4ebc0772686275a124c257049200ba7f4d35d1fb3184ca734fcb8232341a7e3c68d0d1e34aa7b7c77d0ef6119c089815d01ae07cc7b74fbb89c60f8c0534fb59aae19ea7d7c3b316293eb606c850d270d3e9e31d867a9f371e5c7c8d2751f13183c4194f7b8c06183c64c4f73826615c261dd45318753dc60ab84669edf1a3c14480109ed3158c3c04f63876a269a7afcde50d1a1052427c68d109d3d36298852901b93d2e87c81169c5b10147164f4787662c7a79ec60b14493cce87c94129e5b3bcc4614a9f876a2a7a78fc02d003a097a78cd453073d341607586249297252c6824f13a57e141478345038a9e140a786c22b0e213c2673b94e3257d3c1e2a495269e0b378c3c04f03a14217da77fc0c501921962779c0c527513bc60c9839a9d9715243c04ebf8806037275bc1a50ab13ad61fc83fb01b93aa62aa8557097e52642fb4721803a1c8274bc77b0d2634ac2b649a99352180c5574d2b827634aa6c2c4df0be6026c55540b586c64b546c280b491b7236c06e42d589b60b5426f4e958c1e180451846d58ef61b542d14e8987c60db2725c7251c953a06a88856c9c9711549154c518a923142722cc0b1c6718244ff4dc183ee0372680d1f3186920e641c8d009acb18f473049d78c6a275a695c135005d1e96311854307320e741f481490f49319e30685ff149531660cc895098a3274c8924c4598323bd460f4c3b822623ca61ac6fd28752c264f9860f17612ac62a88e1c822b045409f4a139bc6258a508ca131889282e62c8a0b142123a66b288e91869139e21984e6942b30ec3078a1488df151c237493f8b9a48aa237d0250b9a11ba30bc6c10c2e188c628474387da427441a91010c2653840c492be8b1b404c16f82c88217042c2c645ab8b562832268c7430e8a0372154cb5305522e52120d12705b104a6268893f048204a455883fd268a445c0ca92d3161244541b183fd1a52152465d90f91d552c261b181f503e202d41d04129848224fc2688c6715622c242a4823702521624639879b06b6173c72786df026a05742334b099612388a639cb11075e2a4a558cc67156237045a94ab19612319c1f189f3007e) (ReplayFast.packedGroup 6 0x25a4497890d11de062c4b64dbf9b7e0a6414e8dd29b7f36fc1528ffe9b7b36f41c583871e5536f678a9006927741b421846c192761b026dbc02b003a04fa23cc479017536be06d8a9098cb0a94151829d1f8924f66d58daf090636a2360cdb71b79185e30b86c1127a319222dc45b1eb536de6db84831b713db614e893b92761244245900a927724ec8084c6f9b96120c6e64c6d98de31b27b5c16d0716363a7a5c1711d923cc2061c0c31e613b2624884871e713a560bd817129c939b62da8ac899ef1c6c26545c78b8e16d467b4da58efa10c2653cec920da1eaa64fd4b529ba1eba24ec517093931e64938da504e131b66368c7899330b0458348bf8c1a22fa28ac5151959323e66a94a119c131d60298477005604fa635cc6b18e931fe31e8d54986f172c0854b099b16381c91a4a55889e04dc73b4a4192f211247b94a2d94162ea45208a25143a30dc9bf860314592876647860314392936a8484c521a2355c9ba424b84964a3a19dc52d067619ea520c6010c1e2954520937f149928967bd8a248b6f16dc5848c7f0c1e27e49bf8a008f73181c30087b8986f327c61b937f193131fe5ec8bc917624dfc5e8424b92f211247368d15009a005412580a7019203ec26290f097973a5450dcc7f14352c0e9b9852d2a122a148ae4a219bf214b45108a85239511c6812893f00ee407431a847116fa329a4e1c9bf0c1e18044e149bf937e180c5814ba98f0e043c3018601143927ee4fd8bcb0c0627d24f8cba90c1e27c2789ce2d197a18e42bd8cf10a0e12fc65a8ce98056068a4d6c9b10bfe26b265ec3fd116527de4fb860317b92826504860d17d51fe644688a30ff248b2633cc67197a180c51a4abb8c2618dc31d909f1c424d92510c52d09564dca4d9c54919d210842fc48478c06180451046119576183c4d944a38c22211c2514acb9366180c5654f098f0a1e1c5f94ee9838a3dac2588199005d09ae3c3826a9d2f08bc3514e89a21a029c297867e94b70c943d6406380c60e0218ec31d0c0a183452d484d8c1a213259dc43b167527ee307860113f5380e6fc910d14fd0f4ea8183d30f5937fe12c801492ef3d644bb45ab8f2e28bc2d985aa941b28bc51b8465141934be710876c9a3b10cc73b4d0b818203341a64d0993161e02135c68704d533a62a49437257d334686884dc88df11bc2e594509487290c3018ce899931114701446f875a11bc1da8a88995f1a2491a4c97934e31a63068a9698af111c7054c45826e04cc6c54ae3a6ee250411a8adc94a327743078b5488df0eb46228ae314a22774301909708de2d6a622c3ad15c62d7430489dc860b0c14a4e4c439e9604fa601caef17ce2f8c1388b969747146c0414b8f87662b72528ca5121324f825b8c16129ba079c33d4b6996e25352528ca5115c70f8c9f04a5195c62e143cc88d5113a1e5c72a9061075a24a45b08b6316b21a1c493860f0c1209ac5288b550c062d7438b872316b614b45b485492976553c629876d03ca38825b9cdfb12f23f1c9474a1f96e6287a5c5c1270a7e15c25c4d33118151b463e086d097073a7464b484f8d12213a19dc6390675279e37489e6904f209c9ee4b7f8a0a3db25bbc5671f9529fe29684e28847108c53f47c7825231a21e9c3d30f8d052e2a593c880b7016c0a543b98aca0ee2285c02b2495038639180e08663142c19842198a9e0862188c31125b90ede14a83b6924f1e444934ae380064f8255ac9dd03f62d72532c04b1a29297e025804510320aea456c77d115a382a4f6c3bf13d9273678384bf01b2051c789400387c2000a4c5c77f210a52ea4c0c05308b1258606c8f0880071b7400148398f0220f42b39184904b1dfc2a6854b0fce0e022f2c547204a1c9409a8e1c8b6f28243078bd8823750045f540038dc229941ad827f07320e740f980030236057461a80290046044c08f86811c9e08bc2f288250b6e20e49c88c1a8bcb1e5c74b85a50bba20e43cc88cf111a273460d411b92c220942f2835b04fe0e740be863d0236297c5a389810bfe262a4b0c35b04fe0e74a96869302ae25845bb4a658006294252eccd10c1a299a51cc5db168d235e70f8f04904b0f8c52e4087819a021a03ccc7518d22ad462b400380f2209400148ad88ea1b5a001c8ad06b609fc1cc839d03e60fa42f2894528a605743bd86810d260f6c0898241081a393c3f680db045e3a4c97988dd119e184c44685f50fe21a8400185e31a1517961ed835b04fe0e641ce81f32336509c20685e5019a1e22456c3db06b609fc1cc839d03e6466ca13840d019a036c19385e5045e1e244a288ad0d020dfc3f68c1f17f6548435047ed8f2e16942b685ac8f130d6c13f839d02ae4f043f345e59c9e235c15d431d9992182451c407980f220941ed87971caa42642e582910f120c745b1808517461e644668873119e20dc8a2874317ea4f9c2f28c028f130eb45b4432f9a5e1814670431d9d26233c451878325e61c6c80987d715c64edc19790a305821fb203cca650f2e3954412831d07b6172c3c48e93119e223403c8b5f16c648cc5ab40798f123a4c467883716fe01e45f285ff180640740c4914517452dfe74988cd213a1e0c6224789983e2da43c48799119e30b403cc837111a48cc03c431da06617342a390250e4a15ac09a846b063a03040659195040e42ec04c431d863a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60ea5c82a907da1f5ca8285b508ca3bfc0348f8f0866060c7264eff81320aec2b4945706992ad62a8837b12c20f841f183db1e562ad437482eb1b6e0c1c77f869b0f0240542a78a649dff3e3c6db946f060e13c47c08efe9f1f1f0c96184e29dff3c9477f8e909f0345a43bd826d1e86012c06394a6956b3cac1f18c5512c23cac1ed85511f0216e422683e31fd62ad26f5c4611bd52ad6204820b0bbe3334183813f1022044c55a4f818aa21bb2795c55112c22dcc88a86ec9bd73acc57083251bd51546371855107b610241f1820b0bba148ca5c8f811f3e05b47954f818c922d9c1d6860916b915461ed86e306f6258420483e308e63fac2a88c5588de010a2a8d1690d221e042a885df18a90d369ca834d020e138a62ac20b199a0c1c4808f9c88e70dec62a84729ea7377423f847d01b603240168f8e891f4d04247905b0912415a247c485091e418a4b0c3e319411c1e3e58707011a2b82416c82d297e25849704efb8dba16e440890331e860124349d457057511ce237837b07c20f6c91a813b026a1a5470f869321aa03343aa442b86a23fdc215847309c936960b48f229b433be41c58f8081a7034c77d491592ea060448a49759f563ecc2438da092df25d44b74d259e5e05c46f04d23a586421a66bc635187932961d68b5485c7408c7f382e31cdd32666708c9895cb36f472c8ae49933336c7c783250575266e961867e8eab1d544cd499d8336155425d85f8933702342048999121e24dc4ce899b16ce3d4a5d6d06720e6122c6f0495f8d061aec79386a0894f175c2539076865f1adc302895f1a4a348c19746fb99be32645d646b7994a335c9824245a0be415c811905920021bec35b8c20847f1dfc6d24005847e00141224f5b84aa16e2681c697199f07546674ce589ca036c7a14ce1818e03243ab47078e9e1f2c38380cd1a05337634b8ff099b70c6c1a64cd3856e37721f6c3ed17f5330e15b80ba87db2d641f68b98994b339466d8ce0991f12ec2184c8b9916329466949f793ee3d6c44588a1180527de6478cdc917f22fc66186031479213642689f69ceb1d3c6358aeb1fda409c1718e749b631c4c6d8870c994b10e421e8ca4991710ec21e8c8a8a33425428c50338b72384452b44b782963f8caaa84b725c1404e7e5860d17d1401e0fd8c12956b36f455a8f9e9fd71924306811a9e5338e47e54eff9e4a196477f80db1f1d3c9606b80c51f1d39ce3bd95591bc506d67f58e73200e41048b381b4926310247ac89309bbf3c947944a2b862632745154d7988de10245b3817582ea3cac0b88dde82eb05d40c38d7892cf41bc6ef848b20c924ce204893316ce24e64ba80ef1d2a35e2499c08503ae170a048cd4f02e2024232ec65d0cf524c68ca80cf0196082c32c8fff01da259c49989311271247648e8f06992b182464a4f9d9bbe06047cf4f9988de4e0a7b3d115270532763018c9c9e4b3f2c79284831ece39ba792cf9902da3c92794cf2902da3e72808c0c7051d402e23e903929553a3e7478dde9fff3ffc0c0816d1af13ffe77c81711b253db637585de86bb0d7470581d51ed93fde23d921906a2036c7864ff1a84a1c327f1c02b1e6d3f3606b80c506993f2e8308a069f8f10240bb86491bb93f166ef848720c9039e06b80c505a61cc4387828f01ce0aea7c7c34d2a893c76366870e877b035c06c82d3069a1c3c1de82ba9213200c15d44ed8eba05b40488f1d1e5e3ca448484ec8ebb3e3c7d1875d1f391c5623f94430e293dee25d8f069ee71d1c9df4f6d8efa333c7054d238e3e348a7a1c2d31bd53cde25d955499cf338c3068a7494ef339c3068a769dcb320c4c1891729423232318c78b0c613b86aac8ab89a071a5c57090d50ead333e25987128f6f41542fa4615903a428c18e41fd999e07f43db86151a053b6e2c5839c92d3023c044831312d10ede3608ddd1e960edc49e4b01887610f45804e4b8b9a24fc41e8e4a81873d2c0614ed99eca06c2759d1690f953ac607d84e09d431b3c15d4e918fea168a567cacf0c0626e2747d06f09224172363c6c715cd37767478ddd090e12448314e8fa0b6375c24590569bdf05f428087fa82cb05946b745c18b82172c51e41b18d22360a0b3c24d0d12360a0b2c1671b2e059463141778eee352c2438e3b000205dc0d88ea09b074c04558802e9ad73b6476e84871dc105ae27a84eb1bdd059e0b3816b02ed359e248848b2085318e6b38d6a899b13347728eda82ef3ac42438eb282d705dc0b58e8f090e3a4262ac691246930fe7a18f371b0518ce29a863296df1a247b7463398aa2dbc319851998ee30fc28c8c629bff09343578dfe9e630324461468f8d1e1ac2764c151012137766ec84831bb91326a7484c8972327a43048b909cdb1b3415d47158fb61c526bec7db20da37da6b7cf311d9235f20eec1dd03c235ba061cd97018605b46bed28b1af9171e066902e8a47171c2914dcb8d820a647b68dcd208e120c6e54c6d8b9639b2635cc6d18d53c5622191691a55171e83885c6886f16e47088436899314e42808e19019e132238ad06d0e2937ce84a8cad19c64c746984deb80161c3a6e9cdeb253237ca6d8c32105a52b863878711011e1f2a53dca7b24de36c414d8fe294f73ffc5708fcc92e7014c80a496d9b623fdc2458ff0925f014c22b490d933e183453d48ef92e6) (ReplayFast.packedGroup 6 0x1d2c45f447396fa11cc3ed85db0b5a259a239c42116fa1fcc9938b7a88bb555445f40af87c61b8c00f80af08de404a1aec4e30cf636dc9a642438fca22fa0d8c46f11b102be00f80ed0dc60f8c1ed80af0362090c0248337204a0e043bf83612aaa42f48f8908721750cde2b491551335090e1ed846f16ce1024121902506630e0415ec36104f3057c4b7424387b611cca5c85691af106c636e808f16fa108412185690362455433f4243811e0e045bc882c836315a46958a850cfe09e47f982ba815f007c07686e307c60f6c49f81b100c604ec78380af2176455469140af927e0f6c2378b6707c210241f1813b29723c1c039846f09b602bc51541b181da24fc37183db003e11bc5b383e108120f8c04787db0362090c13ec8250ae1090e49f91a10f861f6c2378b6708124554961867b257a377a0d8c93f1bba13ec0399449190e057c1ca811f00561fc2039c1750cea3ffa00fc3db0dc61b7400f807306f2091c7b2825303620f841f180a9048612d4426426f892612146ec412182ee19d472940ad8bb616b413790b71f8902a67f584511caa1024042826e80e71b7400f83db01da1b8c3488f6507c20f8c13e83810efe0d4c1af836114ae02b41ae84b502421a4403983bd0d2202a402482bb1f9a515c85a815b126902a672a8feb096a1a447b286f90d66102414880a9200201a43e185b309c60b4c190850f057901ce72a8feb0d223d942048433015201a43e18073056210cc271850f1caa3fac25a8f6508120af419b8cdb0662192215ec6910e1e1b5c15e82d308ba0bd471c85c10936215441b89ec8663134431f83310b46166c3968e3920c229a421e8a3c8c93176c2d6815f15ca394c83040ad87b60f84348827d07021dfc52b86dd003e03b437183e30522114472a86911eca1be420480851fd609bc05683bd90063c72056c36106be1acc80083bd003a02b416980c701b614e43f984bc815b3f9c81185b32ad602b481e43bda0020d7c35980af115a0cdc2d9427d8dba007c1ed869107c20f8c3248ccf125e1a447c7869304fa200c1a683bc8d273e3c32ec6930cc9192636e801f07c642922d9c2e3115e408a240c43b087a286a137c5db0b5a4172042cc8b190610ec652401f81da3d941ed83e107c6007c81288250ae20214123837904863854a6b84af096a134c1c5906904dd0e2e06b82f50cb909be3488e9b0e1d090e348884b20d21c4a042c01f1eca20942b880ed204a0f6c34883e107020d7c1b08a5702be38443ed80491a4239b43a2803da16a24d200fc3db01da1b8c20483e107c60dec1bf8473027652e4240872b04f2090c00f890514a1007e1f183e101da0dec1bf86e308e60f6c09d84810e5609e412194b90d6610241b78291003e021401e42438d2219942b485671d36090c6ae84af09a6084e33b92110cfd00f610980af22f239bc7919001007a0e2c13788051f961ff45aa8093047902161bf813b07b60f841bd848104f21cac371847329723954348840907c619245b383ed0b66180c30789f70cca15a42b38dbd1d3635745ad401f86fe04ec1ed83e106f6120413c8691045a1cac37184731caa0f8c2198665003e307404285cb0f32170c4f289f1166e1d0c466401fa9721a44204843b13ee449c2a485652a922da4198801f090a36f24fbcca516cd19961a68f8f057512063488f651bc63a6c387880305a65154063940881db0f6c20483e107c603b4117837f048e09541298379090245a43328a430dc61d3c5308feb103a27dc519832f0e96115c82f49f79fd6284421e89f694c3052c6f182c69487199423783e3008603b433283db048e12048b4825306fe0f8c6f1856d11de17742378b6708121f94105896f17220aac7e590071b4123be23793888ccb1204076837904a6095412383e107c60f6c33288ef0fa628447f5842b0812334c48ac013244628ca477c3e101da091c240866522d2094c12a837f07c6052c73987e70dda44548fb8715896a37b4826945d1e59199612383db07c20f8c3488db1096a28cc8b4837904a6091c782448187c632041ed83e307c203b412a866506fe091c12983790e2a120441e845489034d8c29a85711cee00542a5854d0a8e06a4067827311de120415b8fc68e2b11bc1f186e3270519961f080ed04aa0f8c129824706fe0f6c332866712123202215cff708561a5c38a49099ce615c2333c45529ae384434b8ce48ccb0954129824706fe0f6c1f18f650d22320400a94d71c221c4c42582ee81db03b41c0896122d22de42a8c3e31075129e64c8f430e1e515c48443bd9cda1c3a0dacecf1da6122c6b140a9896a12bc02b809b01520ef46ee80dd28ae3a820c1d33b09c103b62a881830e9e11bc0768ab512c20f6c20483e107c606d4374852116ce129a0dacdb70bae52e4105892f1f1e02620c1c0ed156a15444b083db07c20f8c10594b90bae36dc1838099008a42ec7c780c7125e1a2c7a140ed956a15441bd896107b610241f083e316e604ec09a820b2972060c0da80ed1ffd06d63e192c321763e3c26f80c501923bcc2218567028e1fc2076c2a90e9e52e410580990ad215943c08667018624548f4945d028e4afc076879f14c1060ea5c820b22d210243e58deb03063bfc3e192c321760ae47c784df018a3bcc2b484b5028e19940da8a430c2e32145b64a438b6a290a77fc20b1dfd)) (q (ReplayFast.packedGroup 6 0x47bc2e9835d23420c8417f435d9bc234940bd94b91dad0916090879b01da04841ed800b0552007c20483e107c6174c12287c306420e043be835f1e86035c17a80e31c7227ca190cf8f11d1091607681210ba6002c00f83e107c60f6c12283810efa0d7c2534245821613c447441219caa002e00f80ed07b60f841f1800b06fe095412982450dda04842288457005610848f78feb0812057c4b787c323e2137a090c3db07c6007c0058255048a03b437691ef1fd6102409082b70172102c23f412187b60f8c00f800b04aa091407686ed23de3fac204826f19a61f64090426f9eba3d3c7da847e82430f6c00f800b04aa048437680ed07c60f8412291ef1fd6094c2048cd3002619bc039944902be047c0b085f500563454a744121848a002c1bc825304aa091c00f83db08120f841f1842b0fa63fac09082b7017302e41378fc482430f6c204800b07c2091c00f842b04aa094c1bc82450fa60f8c7f58cd30fb20f6c204800b07c2091c00f842b04aa094c1bc82450fa60f8c076837f0dda47bc7f58cd30cde1694009822f00e63fac21584092892057c08f8161024217d406b8f430d02319c350888b213a554a15ecdd702f63b32122c00b04aa007c076812ba5a61bb2054c015121215cc2e98492801703b41f083e301521ba4005812b07021dfc1af83610c3a114412287c3009242bc70884de848b0f6c1f180a901da47bc09583810efe18747f584090579074e52b8f4309a612bc25a838a825703b4054801f00161ba41f1812b036336dc497412b87b647bc9ee84090ba60cdc643803b02e9018637483e107b64b4c0d884508077541403083ec801703b405491ef0dd2007c1ed840907c20f8c005874f00760e04031877f06c23fac3cd824102be074c3e182b1025603f485e8675242652646ab801d09c617d423f87f1048a12049c68439064104ae1c0836102be018c7f5840906ba27fc190812b1d1a05b4757435d87020d840af80631fd61024190843d1b4a3b32190c74f0d6e0bfe79781691dad074e01d838106c203b405491ef02be0f6c1f180631fd610244b7403b801603b405491ef07b60f841f192d300761f0c961915506ba074a01dc3db07c60f8400f80a901da47bc9698feb08123d4c01d86750f3502e682b8dd7091a417201dc3db081203b405491ef07c64b4c7f594b91ffd002e07680a923de1ba400f83db08120f841f182910df2002c1c080630efe0d4c3be835f1fd61e6c7a185a5018e035ca2b820701c602e43e18e39007619bc2fa8a0513fe0bfc18ac45d1f2d0bfe21e841f147e28c43118a2e80773fac20480d7018e081c71c82ff09c619ec309831500760c843ae845d13fe107e21e841e88bb05e4766403b9c7200ec4e289211d8a05e47c3403b9d9a3f9c737803b2045107e51b8a3f141a13ba18aca6f14ce28ec9408a46817332644e082ba801703b405491ef003e0f6c20483e107c60dec9698feb001602e496181d3a2aa011433d813f21760464a9393d6817302e49619155008a08443e1829109c619ec15c92bd202a074c385872709da260a05cc04519c242ea005d1ef1fd610247a9800b01721c44401822b062a0aea05ccc990a021a64272400b881247bc7f58f53001613ec05c86990f363c9433a91bb1ffd02e638780b9100614e408382ba81731c3c401865c80171c140058c988153007c07683db08120f841f180a9017211bc249874f0a422d9c376841f07021dfc1af83610482409c214845d0f86012415c8e0b1c2224842229555138511763a78521090a1172214c44f18ad107e3a7852107c20f8c0298429083e1f0c25592c309be51f2255d15500a62df4210867f0cf6114c25586350bb5107e3a785211bc2121420f90b120ce123483b867503023e8a20fcbad083e11ec7988452890b0d445be8bac885315a419b9077030e378205cc3e107b610a434580b907021dfc1af83611df502e6214868b017209d61f1897280171ca40058275045910a600f86ec8363340c49740b9803e02e43769559015f113c2238e0b070202b62b387808153007c1ed840907c602b4054846f0e9e14845b3905f0dda1ac43be868d070202bc833946f11b102be24384831bc24b0c83940ad803e0f6c1f08063027604d405484930dda362c35840a9803e3d6c376401f8dc6395400f846f0dc60f8c1ed80af04aa094c21481b10152121422b40a987c60f84371801f015e10a40d88253006e02bc07686e307b6007c2378b67081216cc3ec83db081203b400f86e308de2d9c05785b308520f841bc825304aa0dfc24983e30982170405487db0a5e02b22e0d01d032625ba260c4fb21ca1304262852f00562ac405645b399a64d0c87287db09c618d422f867a885302bc15b83db07c603b4371801f07c2124c057837f048e094c412856d002a11bc5b384090852136433a80730b375124794442987b61b8c00f83e1092602bc1bf88250ada11bc5b384090852166c4b7442987b60f8c07686e3003e0f8424980af06fe091c12a825306f220942d98015204a10a4a6b84df1186117c843442986fe20942b685a504a6091c00a843304aa08bc1f183db0fce057c214814b126516ce00a856d204a11bc5b3840916fa108470887db105a05bc2cd87f7033a1ad433d91811271166ea248395257d05be2108b7d02de3ed4262449388de03340678754890b) (q (ReplayFast.packedGroup 6 0x11ce4ff860d17c111866018be488bf2aac38a445d8ebe10ae28787f8881722cc71686390af6100c3e88cf0875b53ac623438b87c6002c237840b085641841c58603075a2d6a215c40b109a002c237841f862a4292205c3e310760f8c8fb846f07b6002c7ac854912c20fdc25a84f9170a0fb41f180731d4a2de4aaa84330b4a0e04014822f1b621e6434088cf111a1a8c72243ed8a9204e4a9340718a923f8c7ac86911d960d7c695807087172ebc2a48d0886bb051c03594e918a50cde3ed8d20864b1ccc3e485ea86431ccc2f543158c722ebc62087ae86234b0c04c42ff8a9e2d2215ed41d139d0aa63e58eca81cb36747c98fc31f0a3ec47d480e5090e0c4213cd007140d09be6cb8fa5092223f2122ccd90c1a29c20eac6130e2e2bfa0e9c569036106d60b788c309be03dc84341858a7202a2090cdf3191641fa08dc82d102d045629684e31c6e230a073c18d1a5d02e61a88ff7010b00b466e4073a8e609f201dc1d31ac60604757400b80161bac039800b0dce061404283e107c602e4296803b0f860124496403b801600ec3738185017214b47fc83db07c204840398e550236021420483e3022a0bd46ab85bb09be108422b801b0032094c147838105761dfc3be8e2101ce11ca08acdf926ea176c2c7893481730f6c0908073001600ec3738e55023610241f1820b1eda0452039c00b0dd60214005803b0dce0614225814b024201cc8128ff90a5a2dc44128e0b0f020e04110869b1b2a1c1426f82b708be24d2039c08500760614225814b00e64a7c15b80c11c160e02039c3db0242002c01d86e71caa0214219807307c6082c2048931104a15b42ee80ed0172164426c81b503a705ec0bc8d92830b0214219803b0242002c1ed840907c61bac3738e551106535c2288073104a061481281d3009247c43df929f08aa19ec25b93d683a7409413c41858076021400586e707b60f8409086eb0866395403983e3241e102410580b98b3603b2042c00b0dce1bac1ed83e1024202e472a811b07c6002c01d81850812074c3e182b714fe0e0404283611d9a0c544058da483a7395408d840903a614b4a8483511bb9074e72a811b08120af4042c0851ca9046e08d87d7087a01ca0c2c40904163db47f58115999a3b540bc8f9e817300ec1ed840907c6018413e846f0116022406080cb16ce23e41038e388077002c37583e30076002c37381b101720cdc005812100761b9c05c837b07b615a472a8433081201cc08a91790a5a19fc4038174822b04d4029883d08aa3fe401740b980760f8c0d8803b00a60dec090800b026a159c05c91f1217603041a2876d16a2507205cc3e307b60f84090803b06fe002c05c9179022a1d943b584d305763c1c23082270e1e23ba08ac4331caa01cc2b48115081205d208ac409086601cc10587f501b2195c4b3818524e102e6498813500a634ac708844319ba3e62039d50516ce1f5c7268b930b964e3a01dc00b0dd6074c1f1803b1b6e04841ed840907c2395403987c3008a45549618211022a19ec81c8feb1bbd01ce1ed800b1caa074c1f1803b060e36dc09084091fd601cc2ed847d017101ce1ed837f0dce39541bd83e103aa1a6c12280731bba2b9c0ba42458226201c8f6941f0cf107567fb80b91bba1d943b5866f05761184147870f01ae1dec74841d387c600ec005812107b60f846db84091eda1bac7f58e5518aa3fdc05c92c3091d00ee09a81d3127e057c09092d307b60f8c0058e550276102401d846f16ce0aa40ba893f04de01cc6ee403b83a604ec09a837b0076455496190bb0cfe03042b28b50807704840e9893f25a60f6c1f1800b06fe395409d813506f610241f0803b03aa15ac05c854b1fed07562d2856503aa1e04570808d0f9500ee0af8e55048a1f2c3c0854b0aca3fdc01d42459eb23fe44fd41d38276048400581d3048a0aa696182b9284242ea122c3db00161bac0e9846f06fe0f841f1840916ce0aa472a820b02760dec09081d5048a1db40098f9909c214a499e8fff0bba1f9498742458ed64e542718f9883ab1d9c0ea82bb064a089c14741d380161bac1f183e103a609147c79382848b002c37583db03a62d9c154837f1caa04ec09a837b024210241f083e312621f2c12242a98b4a48ac29141d387c20f8c0e98f8f1941074e1ed800b0dd60dfc72a85cb027604d41bd812108120f841f189310f96074c122c1d515c21c34401835105761dac6ee41d58eca37747478ae720d9074e09d813507c60f6c49887cb0242002c375837f0dce39542e5940b11aa22745c9820b06f60f84a8287d70d06074c570870d10060d4415d876b0176030ca0f85dc83a71c5c3b395470d790486370800a81db03b40bc816d1d1903b675781691df102a654282070cfd01860318571048e094c739401f8276400a005c3db081203b400f800b055202a409086e900c21d3c63581d31dae47bc17f41d3a3de1d3c63583e107c60f6c1bf80530216074c228892f1d12075473a41d3866e0d72085c5d318e901863cd806123de1ba42e9845102160e0412987d282170f841f183db0efe1df41af81d281530f6c00580ed07c20f8c090824506fe091c12980a90f3647bc08542ff86ba05a48d08f2e82170adc154840912de51240af8395023e17d4085424580160f8409083db0552007c076840907c609143cd874f18d6) (ReplayFast.packedGroup 6 0x2e43a2813505691d162cb85ee856b084c15680b9048e0c941298e7307621fb43cc822b064a084c117824704a602e4739800301fe01cc21987970ada17742968d950e6e0b4c15a8717119e2334446909d0d4e307c5ff8b6b17e10ad602c84bb002102e619280ff0426000c11580b905691866a1380a6856b1e5c001825306b61f4c2ed8617048e0f8c15a46178a5a43bc58142b5856e0ad415687970bb616b41c1875b0c321cdc3b282d3017643bc30b865311a5186648a8d948abb49ec0928619073d03fe1ed8213048e094c07f8745000503fe115832504261f6c22c83db01fd1166129824706b63b841ce83990d2e055c04387e681ff084c1bf83250006084c3ed822f04561e5c1f180b90b5a03fc00188f70f2e091c1f185db04a6116415b855d0f2e000c12383e30bb616b412984590cba2aac3f887f50e1d15763b2855c8feb0f8c1ad8011073a0fa40c985f50c26237464647f1a6c641a477582f5073e30ec4ff8edf167627d23a2c37f12121154a6b87448fb70ab410947d988aa535c7088cdc8faf2aac6474459a3f611643a2ce1519b903fe6468e93119e22346338f3f01fd10e621c843d1445084e192800304560d6c72783e304261d143e8813b026a13e4442808d0112023c570876509bd1f461ad83e307b6393c18386b304221f5c3b283070fa2023c3828ab912e6012c27147d784f61c3c38887550a6214b470c80b91eda05649414745842608ac1ad83db1c9e0c943a2813b026a165c2f787cb04ee30d23e7c2bb0f86137a3a2c21304560d6c1f183db1c9e0c9400186b30f9e1d1438287650fa3137c26d804b0fa51d1627887450ea91f3e6db873589e24c0a109c22b1c9e0d6c1f1800306de084c39a813b026a48d43e580c10196081c47847358456084c1ad83e307b60c94359873513f51ace1ad83e3073a469c35947358a9e09ec25d839b0326407464042cf9c9e04d409d87cb06b60f8c1ed85491fc634ac13b822d05030b3c39a42138456393c109813502760c942cb87cb06b60a0413b952c8e6b12ec1cc42818456393c109813502760c942cb83e307b600bc7bd89fa842708ac1ad83e307b6393c1928003060e36dc108898104260064022943b04f61cd43b2870f0e220a043dfc77b097651a40c9875d938e17d239ac7970eaa30e42ed855d817623a2109c22b1c9e0f6c1ad83e3060e08446db8325000604fc2ae821305021d94388421382260e743cb87550e6a176c1098c808eab0abc3b6455d8456393c1ad83e3027e044c08c83db060e084419280030aba1d943879469073a09ec25d455d8456393c1f1813f2a1a044c1ed8325000615741cf81f709f915761158e4f07c604fc08c83db2a1a184c089830704220c943cb827b097651a438787170b5a15723a2c52d14651ca6013845728e517be3e58ccf005d157684f8c8c8423200c775945504220e7a25dd32528ca17d2235c02f09760fc2192c00304560d6c1ed90050e6645c40ca87ab080a0c9412382531b2a18743f08f4d07c6535c1bf801519010c96001917104560f6c1ad8e4f07c60c941cbc13b026a1362192c195080a1ccc3d59171200a0c1c16991c10a0a037471089cf0eda18fc7b6820b25860e5c04c422b87b611bc001800b0e660c946ca8253048e45c4115846b1bc60dfc3d6857129d642b48e0446b800611bc192822b00161ccc6ca825322e21e5c2ae83e3255a14b439585310026082c3f384571caa02e485b8f6d217e154c23581a702ee41822aec22b0642002a115c37f0016073c6a487c91a861ccc6ca825322e20f8c68d865d29ba25442f791c1209608aa192c003001611bc8b8873307b6350c1c083e3064a04ec09a8ae10f96200c386855d067a1d0c1a293950ed6138c2b480a923ed0cf640187330e860cf4a2a802d0e511d0e3b692c3057515763999171027604d43e5870d15c20f6c7bd8d1b097234ac32682cf1c4203743e7876c864b11bc39987430f5a42fc19287ab05ee101c2ae81b11f1d1d0e23787970e5a0c842ed81b11c0628ca396d4b922e21ccc6a48d1b04161764326864b1c420c443b6472b8e6614b429481952a721eaa394d4ad097a1ec406c92b08e2b009c385c69b24691ade2e58a0a8b2f032c043955902ba51a21c5c25307161e044b58de2871743e40bf401f826a04ec017883d003d05fe156943a80070e2c1ad8e7d04fe0e74001839903e61a443c08c350b2e1b5c3a0874502fd1ace1ad83991c9e0f6c8cd863e8d471d2c34d9458871319541c44693880646222cac59506d919e608c946c8cbb091c5558f370fcd195e51986499c5a218a31fc39d0423084415d461d8f9600bc689870d0e261d2416945eb8f0215c4212869a8247048ca0945c1886639322ddc4f90d3600bc3c0856728e516ce9eb80a88b37209400a878121f2231229cc5491d9613ec9a7952689f73d647658e7721f2385a27cc4431a2600da276c33f1d963c1c27b8277269d13663e587812a5a09dc6f142a99eb20aa2260c7992146233c4468f3f1a2217fc66a40ff997e17fc07f44b7a2fe3ba2255ce9d202d0eb61ad84f1096a0e041238db10ef638fc6f68193075a51a2253c6811b61124e88c8082891b123440e8315190512361ad848d0af62ebc18a8717186a245c133848f8d061af2246ca5919023cfc2788cee890f143427244858f0a428a240c6912a91)))) (q (q (ReplayFast.packedGroup 6 0xe0412a82ad09ee008ca6b827c82570e0415b812b0fe21bac3cd85d703ce1fd638a89348fe3000c9c0412b87020adc12a83e10256082c3f8879b148a24d2092c38104a6091c1f08825024a18723f8c003194504ae190812a8fdb4654aae88f9126e38944954441872a0b12000ce3b2a020002147c28f0882296a3d9cd490e5e176c585472f8c72355c7548cb50be6292ca4c47158ce2219a368cafd140e2f5c64d8be88d8739dc31c882d068519e685382650f5916ee69e8cff114e3932276c7fb23fa18f406c914883cf53740b081e71c8510de8c28f5a83b30b4c77580d701b61d2454887b28173069c0f781f10f5d02be775831f080e00b4529400387c2000a00fd01f0f55000e00186dd0006095400f835b1c9e0f6c1f180af01722dcc0ec84370d621dec34684530d6609ec25d839b0326044c3df901d10750766001825501722dcc057801f06b60f8c1ed8e4f0d2610dc37386b125de0d345c3868d0c7e0ac446f845308161e5c0ec85db04160262229cd150096004c05384db01924c6a21bc01f000602e40e0c2551c9e2dcc1f186a912e502e60018255003e0f6c05780b925de1ac43bd81c11c9e0d6c1f184370d6609ec136842f09763bc221bc68d139a23d4695426d9eae2f2a0e0c0af0006095400f83db0172393c1ad86930dce2e1c20281c110560f8c4fd41d98ef60764427422b8ef6044ca3681d98bbe1b446f791e5290102e600f835b000620f412a8e4f00a6114c2b386a90f0102be0018255003e393c1f18f5b0d1602b45b98972815b0d6c12a8e4f00f33d6c3458838803f0f8c001846f2a9a3d6c00f8445089a382c12a8b730d1625cc1c0401f87b6007a01ec4471a5500d60a88bf6803f000c237868b04aa3d6caa6800b07c6007c01a803d210602b201ec0530d16553499790ed04da40ca01ac3810efe202452b8f73247d007e001825508de1a2c7ad954d015e000c12a846f1eb6002c99790ed003e0e0402984371c220b4c3a48df6803f11bc00182551eb64cbc40890ed0dce1a2c3bf903300a6012479282bb02c6515c01e400380061b841ed80b904560d6c001801f00f200d40ec80250e2907661f1835b03b204ec09a85bb258613b429cc02f0fce09dc29c45bb83b204d409d81b507c60d6c19284ed805a14aa192c35b005e09dc1cc8325073907660a583b0836b0f8c1ad90052a8627bc19f8f33261e03747108f4d09be136c3e1809b088600bc3f381d8806b000c11580b9003e01e40da83e31ff214b41ad803509da074c6db83070d4629320dac3e300f2000c00f80b904563db40da803586b616ec72783b109da094c760883d006916ee6db830703621a8c33c8d15009604fa276c35b07623b0416a43b19c9e3ccc3f3426b86b64014aa189ef10124c3c16a8f4d036b005c394410f9e9a136a03cc003003e02e4115810f07c601e42d290710a5a16dc6fc8a8509da081a03cc003003e08ac08783e3017216ec29685b709da02a403c813b03a6121453f407984560f8c001852d017216dc2768ff91c9e01cc1178d95086606d438b8fad0eb20bd49ba8abb076201e40eb8d391a6e09ac67d45bb803e08ac08783e30f2e082c2ee85bb002e008c06080cb21761ade0ae80988b770d6c73281350b76185613b943a8b7704ec5098d2a8b6f0f8c1ad85ab04ee14ac1568e4e8a5704ec09a85ba821f4fb4001801f01721e5c2ed810f0a5a0c7427683e301510c761f18b471a69043e1f1822b017214ac1d88799119e22343cb85db0006007c30a831d14662074508822f245a1d2c0878e4f086611f41338f8f017614e63b582ba8a5708ac05c835b07c604a42d58267021f043c46a889d119e223418e881d14b248cc3978a0d08ca18246584115890a0454276c3450579121605380f905790e2e306843d1c9a29b2087c799221e1e1c67986051965007e115835b021e007c7258960864b056427e42b58d0236b200fc01f021e16941f1896b064a091c1298de3056a15b2192c01f0456043c2d283e31c9e0ad648e86b6803f02e400f83e307621e6446a889d119e223456183b10b6e28545e9860f117a29b200fc10f003e0f8c4c48ca0803f08ac05c835b021e16ac13b82b507161694115827706b6393c4b5801e856b08ac1ad80b90b5609dc08783e3056a14e44fd42b584560d6c05c85ab04ce043c1f18e4f026a13b44b081291752170c3cc88cf11aa223444e82b50c1e18049f28a4e856b287451284650e5d043e1f1810f01720ad411783250b4a32044eb8c37064b289c6418485122d043e1f1810f076202e415a822f0f2e16b451390a31905043e1f1832507c604a43cb810f10a2169a087c22b01720ad4295810e8b5713dc260d0f91869043e1178c8109821e1c3c2810f0bfe32ca260c4c118cd14ae7898c80856b0ad41158e4f06b60f8c05c852b0d6609dc4268219a8b24d3c10c452b8006114405c82b50456393c1f18797190216ac6db85ad0bb611f447487ed093e549c46486b3002e011413d80bb0a6614ac06e863b1e0516ae36193eb11d216fc30185aa8d870ec45138a2d0d861e623f6ca27122e4ba464647db810e2aac25d42b587c60ad4192c80910990ad6115835b1c9e0f8c05c8797060e310c6db85db00321a6c3c08559168e3202109c69b260502e61ed8213064a08ac05c80ff855a116205cc0ff0426094c12383250456) (q (ReplayFast.packedGroup 6 0x1ac7614073851e1fb2035c1c1000a01ac51c85db068901ae0e080050a5a3fe43738003025201cc0e7863913162d1c62992bf0686169417a8d5703ca38f4a4b806b093e388438b84e3070210cc1178c1d08b616ea039c00500e60dfc09d83450ad229fc0b7802d0c390d162968d3501521ccc1a289ce82df293453f8733272a273c05340739ff214b45bc80730702091c6ca85b30e6603140b788c283830f840e0422b957200bc2f7934f084a00da0e0c00509da070411586430cba0fdc3a5916507760ec232ec6430c9b000c45f46438006190c0e0422b838213b4002825516e6170c72788091b6e08ac22986b0845736dc2268973045604fa0e0c9110dda00140018b73008613b41ad80050b86393c5b98db70816431c3c081c108a5190e4c4833f271118ce26290d11f6918763e1939500960aec80880a68b6720945bc814b02c2069c3fb44ed8dda0014001825516e616cc2e184ed0085170e12a8b731eb61a2caa68445089a40542f583808b67001412a8b730b66170a2f5c77d1c16113435845c38006010a2d9c00504aa2dcc2ed8003168e22fa00fc6791ae2007a2cdc17d23fa18f439f840703d24dd229cc5db144112768b886990c3912366dd87b0800b0f8c00243258a421d3c702817103023d14a428fc2862751ec3a9412188a204a429a8ccd0bbe0482002c3db000901865319526800b27ec002800b06b60c940308313076e0ae413d833d8a9e1e6c25d87e507350186002800b064a1ba44fd835b00c20cf40ee848d04a6310a246c9fb000a002c192835b00c20cf40ee86eb0dd21acc13b827b0f36310c6db85d700321a6c3c081e701d652144a28459938e390a19ec00b06b6393c1238253055a0cf41ce8781032610ba030c005064a27ec030837f059e002c375835b07c21acc13d80ad0ef612ec1cd81130f7d0b3e00585491eb23f8c09a87e7059d0186002800b06b60c9437486eb1c9e018411782ad07320fa477244558f1a1e2c67c44378f8e05dc53543bb86b60c1c10c43b780160d6ca2c854f1c9e091c12a836f1e664d3caaa436f801645947278253048e0d6c22c8b3904f6055c3ed839a86bb11944af433d9556021ca07432580062364189c31313f6001409a813b064a002c1ad81dc864b3d64005865d059d0c4e4fd8549000a002c72780610ae2095408d42b980160dfc35942b780160c949618538847b0d6c727824704aa094c2cd40358dd20d6c1838034842f16cc33b421386b650ea108c00b1222393a0f3d3f728ca390c20640ad84ee09ec7a1406180160f840568e4f048e094c03087d90ccd076612385ea800b076464081d9000a000c7b341d9800600148f7898911b1007e399801f032901e63eb802e80631c4c386874920d1001600289fb03b20d6c789803103ba47fc4fd800503b23c4c03c41dd939a344c7834031800a07641ad803083b327ec00281d903ce1bac3cd81dd0bae2734783837b1a25079e001938303b227ec002872f1616176c3978c530c724afc1ae814703de1d943d841d993f600140ec86e90dd61e6c0ee85d71cee08dca7189b283bb18e410841d980064e0c4fd800513161cbc1c08b0b04aa1b0c2ed418b8736271c3d7412b933223e449b890f12f6062c4c640319c9e0954018407980064e0a034c2b7126900d66db821280630ab42d54005806200141f08d43006a262c03491ff0dd901a600186e9270500d67ef8031800a0d841ad815f06be1dfc018898b1fc63d64105837906f6018c0178049126900c6002837b000a0d7c3be877f07c207641bc8a570e1e018c3a3923e800b0a441f0803500d201e4095951d060e36dc4c081e70dd61e6c65385d7101a18e474e835d0af6405448087af0e2e00c41298eeb042238b461a8949055e175c71686390cbe04a42f0879d06de0014287867503ba29741dd926d12a907763af88b71172223444d8c83091a245c3c888bd1c9a10f463e40059e96353c6e981dd127a05ac317887f0ffe001411e8b01042e370a108c7151c69079e095837f00d200d403c812b0dda1ecc2ec85a722e20c1c1f0951d0006346c396864b0c9a08447108e59160a182c583412b80d200d41c0824704a604ac3cd85d7101a3a74559412b80d20e041f0936300061b4203cc2551eb651f41c04069806a01a409a813b055101a603480350a923f8c1c08e7704a61152034c03500061ba412a86e71eb602b41c0856929722d1c1058c2f0a4614d4319909504f23ef201ac3e10256547403c83071b6e431c1908437130200d40ec87810d021fc43cd8ca70bae38b44a4839d04ce0ab415882af0252175c51485c300d2143c33787ab0e2e1d7c90688b91136245c50e87910d7901a60348f4b1a9e26fa034c0c30626355c25e4035825601e46db843713020f84190800329724e043cd8ca70bae04a438a8035056e030c3378e34806b01e40958db7218e000c1f0951d060e0c8421b94b927021e04340828f03b21e6c2eb87150b4a04a4653898106de38d43218641023a52b438890c9076e01a415c81e705da0cf401a8b64867b127423941e795da2f247648b5480f304ac0018135027601e426c81e70f36174c4bb41e791f2183c4bd4079825604ec09a80790f3615942e987810f96032caae8d2880f304ac1bf812b026a04ec0018f490f960f8403c873312460cf438640798dda01e4095d0a50256) (ReplayFast.packedGroup 6 0xc1f1885280d30f8c005800300d228e445f40698016207c001885280c3001470f88d70f02091c85440458dba001201ac5490c5a3d649cb8d2a800b0f8c1ed8045000a0184005835b00d200d415c827b23de0cf45194069808a445401a400580c2002c1ad83e1008a00d437591ef0dd200140398e4f048e094c799916904550186022803523de44544048a32806b0f6c1f1812300d20184058803502a902c6022835b07c21ba4002813502de50ea030c035008a01a43758123000a45a411e8154806b048c022806907c20d6c4ae86eb0dd200143cd85a50ba602c43a78179024e00d408583070572018415782b1055a310c29f804b09c6138433a849f01c231ac5758d4f03023dfc7c682df1f29038613381b51e7a28240e0878d17ca03845f141c1887a1584437889124660e2a0dac267183e306460b845501c105e6022835b0dd2393c15684c102fd02c602286e900d21bac3cd85d306b6048c2d5840b055a00d47274069808a1e6c05885d7008a048c00586eb141e02c43cd86e9000a18e433780690216310c6db804b19a101a6091800b008a1bac507879b148a1c540588069008a002c3cd866f0c8218e400283e10dd20e041af81791d7a0a3c00e9187014e03e415d4179a1a219bc2bc40b18246002c022879b036a05e4022879b0aca1ba40e9813b000a0f8496986eb1f1e0dfc1bd852b0f0213e411384530cca0aec20c80c701623eea0dac0cb1aa60b120bcc005008a1ba45bc882503b1048e091817902ab47fc0224123800a05e402281230dd60d6c8b48397008a048c375800502f245a41f08d0302aa393c12382530fce117c8fb4179800a048c1f080450dd61e6c2e983ad10990556022879b02aa175c0aa804502461bac1ad800522d20e5c02281230dd600140aa916906b6393c41282ad073a064c71f91f682ab001402292d3062a2132092d0471ace31ba091c3e1000a340c091877f0efa0dec52b808f096a2de44264123808a1bac00286e90246005ca39916925a6115a091c0450f361bac00281250bae048c09a813b0aca3acc3c04123808a002c3cd820b02450496022800b000a1ba49698315024a0dfc1758307218e18747c7828f0f02138427182bb0e0a2122092c00b008a1e6c38a8123948a01a41c0404587b6011208ace0909bd03fe53a86091a6101161f1804480d72aac25885f90be64ffc0df945d09bd0116002806b00160f841ad80450246045407f86e7024a091c1298f330e5208aa092c00b06b6001472786b304ee08646218db7042903fe035800b022a048c02283e1000a170c07f87d0822b045409180450006049402183e102aa0012092c6e7008904560928123000a0114035800b07c2000c72786e704a604540214125824604940028003036905562ed81b11c0504960918005008a01ac005835b07c2000c72786e7048e094c3e987290bde176c30b845f0416176c2d6865303fa3bb40bc8fc08247011403581250246055409d8135000a002c0e783e106b614ac27c8025056d0556091813b026a0014035800b008a0d6c00184d9059e3fe44c685fd1325048e092806b00160d6c0018e4f076e366c123812312ca2312092c15506fe01ac0058155024a0ab40028247039e052c34d819586b630d20aac12500d6002c1f081951c9d0496035800b07c20114002835b0006049409a813b059e165c3a287cb048e09dc11681550e864e543b584e30ad2085c10585230ca607f413c8fc082ab1d9438487670f9d0496002806b00160d6c727824704a639cc0928e3f055a064c1ce412580d6002c727824704a639cc2b6800507c201141ad87450bba14b4156855d02aa13f41cc404580d6002c1ad8003000a07040228211024a091c12a86a3117d08560298a64824b01ac022800b04221acc13d800303820d6c290874f117e153c25d839b03261f9480e820b199a09e47e1404580d60844092800303820f8410a85210e9e0c1c2d685db05b229dc81d86fb048a01141924245827e2324a8695270c26127c122860d225229ca10ac64d0423001437681cf84aa2dca0e0c0050b861bb2039c00b06b6393c1b7824704a63b843bd870710be01cc0d341b589e222fa092c06b042101ce0aa8e4680d70f8400281c100d60d6c3498073024a27bcaa181df036a073c13541b5800a0d6c34989ef2a86077c91a813b06fe13e45b9869b004a06d20efc73322e23d34697412580e601ac1ad8693000a07040928195039e310c00c80530096062c27184e1080a14c470c41cf8dce07020cac35b000a04d41bf943b16e605be13b852a824b0d6c349873322e206542028f4d0eaa02e64a4839c80e701ac1ad8693000a070472786e7048e094c05c807313de0494799822b004e1c2c39441258e6645c47a68d948173073c3a584fb0d361ca4559407380d6393c12981c10dce0d6c00280b9024a01cc0b785d50fa604a410a8cc30026345468984e082df14e400240738dce0d6c0018129042a01cc11e8089130a23e44cb827303bd0496399816e80e71b9c72780050a5a16dc3998d9480d7000c00281c100d6166c02181c100d6550c002833f0a8e01cc09a813b06f613e43c092e3093a114c2b493e880e70704035833f017200142cd820b0dce151c0018e5b024a01cc0ecc1d9070101ce1af807316f1049639991711a8604942c787aa82df1cac6ca406b8006))) (q (ReplayFast.packedGroup 6 0xc0a987810a9608446f285c71869084608e800506b6054c3c084230d61054e0028153023907f6095811d000a0d6c034811f168e4cac211868906fe1ac20e7d54d1bca16e208fc11f0bb9061601280270d350556001916e82a7000c7b7411f800a0d6c08e85650006047c99586f6823f04740018135000a38b40ae856506b6119a08ec3db07c2047c08e82110ef6073c002835b0006054c8028923063a055491b9117030a55dc202828303b60864765874b0db2097c97f804d09c1055600282110ef6054c802835b000607f20a9c0030dee084408f815303b609140348153039e08443bd811f2a7605545194245a2d207fa0b2c0d7080a2e1a0a9c211023a047c0028b471c5a0db432081cf0ef601a4a9d8e272aee04ac0aa81530046009c2ac41539c120454322867e823f0f8408f815302ca32020c2c739246e142436b4165823a08440018b4702c9054e0028211023e04743bd8e4f06b6000c61a91f300aa15ca08fc11f190208440a9854d0a96001408f820b023a1dec0018e4f1bca0304065913f128a148c6b6411f823e04745a3884c823f047c36c834b023a08442a5854d03b637940608184823f0014108877b06b6000c08f900503fb07f40ed411f823e002a0fed02f1869047e108877b000a0d6c00181db049a30d412388bb023e062a0b2c1db1e3e3ada08ec5dd07c209140ed821103fa04742ed80031e3e1dec0e785490ac654ec52686f6823b076c00181fd034a3c7c1228211039e001408e85592a7a3c4a08ec1db000a38b400181fd04221dec4a2824506960d6c2a48563236a0c2c09486f7246e19c408e816483fb09140e7824b03fa00140e7824504963c4c0ed85db11ea37fa125c741124909160ed8211048a176a123c77b06b6000c61a884505110916002835b0006153437986f5049a4014144943a845b19bc70484030f5d08ae2d3820b14f625f453c8f7d1f160b7c7c9421187c20844002822b03b60d6c00181a509ee08b4161818a847b11e4094422d86b61e04364839c8433086432a8347019e37f2115c21103b60f84002835b000606943779005205e50ea05bc003016d08660628fa0816f02dca0a4211800a0d6c1088780842f505410ad4390f59084635581da83fb05542ed41db9c9e00120ecc0cf0ea5073e1f083db000a0d6c4018679039e1dec61a41cfa9d653dc3a487ac812726e455f8093150107067e48db905263732002c3db000904263b281090e7906d6a22940282f32f5c61584a1180d018610f82c680871d243a380dc800b0f8c002401f876a000c97c4005800a018400f8003222e48dc3288407063e1cc402141238f2609a43da92d080c3048c00f8005000611bc348874102f21b5c37b89251bee01840da831f217e101a0dac4750e82399c3488e2f0b261e0470d82590bd505e63a094d12a7d018623a8741295d007e002833f23ee007c002898900c222fa00fc003000a01844c4801e800b0f8400240739162183c64e401f81c20eac4f140058006500c237800500e6007c3984073800a1d04039812b80061bda039c3371bed01168488610800b0f84022800500e6000c6a186ee80e70014039837902550556738824a82570d841af877d0efe000c358844d088a384470590d50dea022c0658ff90bf23172039c00506f201cc0028155025505be210807082573154237877d0d6210a47ac812a82ab000c6a186f480e700144c589fa800b0014039883a800b001403981550006500c1f6846f096a32820aac07323ed048e001940280e701cc057c0030de501ce002800300e60dfc5b9830700862dcc001868b0b7236c426986f50bb619fc54280a90e663fcc4e74073808a001434580691a9201cc49180af240e53cc1bf85b8824317f44d840e1935a180c3068ac08163181c6564073803e4702038cfd5097d00c656a8609137100161c08003000a01c40398043034a02c425a95550ef600c2058c62d190101ce0018073062a010a039c003214a4f1473b40718702000c0398005016201c46408043096a3b9a058c381000a28e43578e7680e7005c06080cb232a081c89f8934800b00148fb4071849a096483d406980061bd2002c005008b000c021c46f280500160018381000a1a2c34c825f00aa01340058a7f0641002e00186ee800b000c1c086f506421cac491902120d1000e1ed80050dc60f8c0058043008a000c4b2800506b609fc1ce81570dba0f84001878900d21acc13f863f073a0564349864f0dc203740d890b5020e0d34a40812080d304ec7284043800a0114005835b04fe0e740ac83e100060f8c727824704a61e2476c80c111f2243c49b8999040e3ab2005c00b008a010c1f1880880870f8c038800300d2010a038c00b008a000c4c480b080d3002c02280031312048a030d1fd203a07bc4214045800a1b8c1f1800301c20f8c1f0807300d218b4039854900e209047ac804500d204d409d83ed00c2382c3a581da80e301cc03480710009048e1f1938881c301a4021407387c6000c9c4806981c201cc002806906b609fc1cc839d07d2000c61a94530ef61a0434883e3297617e42fa849f0c261b8453b8c2b0f4e1c6c67340e180e6000c058c3e3117d01ce034835b000a09fc1ce839903e61b7400183e3032601cc76585491eb24afc348842f297617e44a4827d29e2135c27e8c1d186630bc9b68c2a80e7) (q (ReplayFast.packedGroup 6 0x18043038a4880db12d46ae806d09ca143406c8cf080e312d46ae84e519c2140446140458326465c0a3401f87c20f8c00f403d8112023472c890a803f007c01e8045048a393a022c3db0f2e000c02286b10d1a16e401e80711ea202a43cb8005107629fc2968a4d090a00643f94071808a1ac401e80a900e2213c0c9882b04d901c6054803d015e01142dc879700061ac4a4f868d0bbe01c403b826c8153011400f80030d623dbc08440458152007c02280e5007a0d6c3cb8005017211142268109027e0464a3680bb0bbd02e600190ed02de09b42a795548153007c02280e50f2e00f42ed80b90f2e001400180a910750426727801e81cb527c05740bb889a14b424286a909be516431940a98a5a37e405482f521fa0af2022c03d008a007a057c03d015d02e6a3e8e4e815f000c64b404583fa393a01ec03d290e04ec09a85b916e61ac46c583db1eb223d201ec3db007a007c3448b7306b620e4727403d803e111c5b9803d1c9e27344fd403d803e000c5b980b706b61e5c002954d0d1648d437a8e4f0ace15a401e80af0e2e1d941da80030f2e01146368a92808b000c84f86130cee0112057c925015e2b1414040af9bee02bc3b6944b247d02de3cb800500060ed455440af8eca42b46fb40759c122e0a034c08901824fd2002c3e3000900d629882d480174dd465a400587b6002c404800500ea28ca002c00500d200d4005835b0d9248d203ac069006a002c366817c80d30f84034800b000a0d6c01a807527b248dc39c80b70ef61a240aa805100aa02bc66685df246e1ce405b86890ef6055402a804d0252000c8da93d9200a0d6c96380e5026202ea057d1d10add01d6095800b006a01a403a800506b609643448167202a022c04480c10196081c0578ccd0bbe23cc47640af800a00d4005868906b61924a0f839c80eb00141ad8003195e151c0aa813b00e901a61f080af00d2001401a800b06b6000c0ed8307017227bc802954327b248dc39c82d30c8e1cc49878129199a177c8c181b1258e043c05d951d0ed6039205cc00300d21bda05bd01b0b261b5a057c0050016262401a835b246a1a549e081db1a5645fc8fb4069801600141ad8035195e1a2410881da806b000c01a8069043622eca0a87ac80d301a401a800303b60c1c10b4069800600d4005800506b648d42a38227016e085201ac03506fe00d405780b9000a002c0349543200a27bc1ad810910124c3c087c35b073a055c09f801700a6043a084c0af006a042464040e5841636fc4be80e48213002c00289ef028e407442640af87c202bc002800b01720cfc01a813b026a0d6c91a8b7311ea362a05cc005001601a401a835b0006361c8b880b903fa1bca05cc35b246a1a64695403587c200d400580b9101228cc0028649001502e608481db001600d400180b91e3e177c002835b02fa1ccc76d8060817300d42ef800b1012076c005810902fa1ccc00280b91ff223d2084c005006a002c08488090cad042600186ef03b60014084800a81730d6c7af80b9082904261ad8399073a100c2c78157283e1eac7af868b03b100d61f080348173217c0ab81a7080a0e8201ac00b0a8e00141ad92350006076c110803504be01d60a693c6806b002c2a3800506b648d4356857080170f6c08e837f000a002c802811d06b6000c01a8db7060e01d414491170db2101436486cf0f0240548c185db0252431c00b8b47190225cc7a680ba80eb0f84109811d006a0c1c002835b023e00142ec811d06b6000c8c1822b233a02e201ac0050016401408e835b000604d409d807516e60f8427c84f70316101408480af246e00d410c410987c200141ad84f900063fe401782830de501d608e800500160d6c03a81dd02121c840ca82831a560f8447a4109823a00141ad800b00ea077409a9005000606541448025005a444c2b2856707c21a3ca8e823d0416091c20282190f56460c3b38108848f0d6c0c5423da00a000c7168f1723060db43f0823c832b00141ad811d026a50ea03ac13b026a0aa41f08320801704741bf83e1001620ec0058a39023a001403a835b0016065412382451b6e431c3c081b108a5091e6db86910e69084e0028213023901d61f0800b190200141ad819500ea200ca9e811d001636dc78990c7050d01d61f08074848b1a24108c9730d6101d6002811d00160c1c1ad80030692047c10885d9045601d41ce411f85a63bac08f421386b6084671680b8823f047c1d041fd8d1625cc2dc4195800a0474005830706b6000c0ca82892872035c4a4839a832b0474001800506b6065408c811308cd0656109800480170f840054153811a022406080cd1a8d047e06b89488017047409d800506b6000c08f81fd02a6002c10882470ef63404002835b023a002c39081fd042200d40ca8245023e091c2b3877b0c4e51cc6954195800a047408f81fd00160844123877b2a76200c0ca4247800a0d6c2b593971e290846002835b023a002c0fe811f04221dec2b38ccb050630d2122d0a705ae099455e80d71b5d084600581fd000a047409d813506b625dc70e400b8016054e00281fd0416047c08e813506b608440a987210d1209146f28c3501960aac35b4245823a04d4002835b023e08440a9932b0ace39aa108d51b115625e465b4153823a04ec09a800506b6054c15481dc82a7047409a800506b6) (ReplayFast.packedGroup 6 0x39fc0ec82df0592503216fcb811cfe31fc6b287fb045a2e0a164c7970f065454951414b8556052a15ac60124e90aae2e592c884cb409439285cd045601dc285888482971e5c1cb8149131250343c1893f0866409409987250b9a04545c7837b110a00b410a8cd724ea18044344149872e1e5c0a48faf0bfe21a451c8faf0bfe21a43cb860b24ea16b408a8b8f281a0de49f188cf02960f7c45187970b5a04545c78b0f04ca07641bd8685058210cc38182c9093e54244e8426590da22343cb85ad022a501425a826503af1a440148db08297157c1a341498f2e09ac2ad8115171e06b41cb865f0f2e05241ef814b24ea0ecc58b8b0f0f0e1fbc467888d106e228c1db81d906f61a1416092c9086a1c0c38084f30e2e128c3d685e70785052e716860110d215ec0b7871713a24b24906876f12b105261ef8115171e4f8c46782df162e1e5c4668873213a0de4a069405029621a467e854316d623742c0871707d20524a34839f04fe200c3879352829704545c793e3119e0b7c587879703ae49d4451888d06f250342ad81ad072e197ca0285e10a9236640a581d906f61a1416092c9086a1c0c1558700829707b40a5831f096a37b471f83e904a60ad4a299469073e14b405642df911a1e5ca02823907723cfc3bf854d1e8e09fca1d41d787be180408a8b8f27c6233c434854907722c3c1cb81ed11aa1f1441b888d06f21e5c9518797280a10ec0eb9227117a1a043ba8f4704fe1b844a289d1073e145c1f4876305be0efa1dcc88d07ea4e1493f43b787be045468b80431e8e14bc2e09110876308b46bf43978b3a20042ce8345072e151c08a8b8f0b3a1e5ca02869d0c0e17f493a88691702366428192c90b8a0eb41d884b706ca1b2c34986ed1e8e03747a68785013a138c219837a876304543cb859d0c0e49d42fe8869075a076496485c50a8e2e3ca02940d07be3a4c46788cd114642741d58b0f1fd20b047a382c90dc227421d6c5471b3238fc18f819911090eae44683f524fe049c219928d1cb50e5e2ce8797102a16741a2859d072e17f443443978f2e16743039275280a00a42a48d990bba0bca1c9c3e3130d0c6e818831a868f1e64467888d10da0d1a132c26507260e5c58f4393872610f41a3c3470d4d0e8618f828e872f167c58a439397c64eb4577438b97b617fc5f6437b8f32233c4468bab24fe2c821bcc78326a10dbe58d836d8c0a2c521a3c3470d3d0d7e30492aa869b1a7457143478ee608e41ba856115dd036641f80d8868b18147d7422d9c5a08b206cc40d28ca0364435411587c2045215cc35b0046032c0438eaa822b04549504261804a005c130411581460f9408a406b80d600ba140c43d08762f1a08ac0030f2e1a7495188330da6172c14086e104fe00a44e88f9b068a0454a0693e3119e23543e2833b03b20ae41a0c60d1f5d0cee38d845c85731e5c95185cb0d221204a9687170efe427c3098ded076633f208ad52b069638b471382551a7e0ce406e8e09013e045427182fd0bda108497f85490af6262c74d428180061e5c95185cb0d3a1bb47848f4706821a0c134834505721c5c19d940d1d26447484f88cf11aa0fa4309888d113a4dcc9ba86bd0bb6099c1cf940f219a52142b8828105750cee3cb86d3200a3c5c19d8e2d049619140ec811514fe127c3ea434580061e5c41986090b390cfe06d832725e90cf648f85fd12350cde22192ad096624ea11fcde3005e2d4422192ad096641b411f433587fa4b52192c08d10c900a601483650c29039e10182050392137c04784af01cd0ad626d82b509be1c34389809d12990c7e4ce8d02863b121c386431b97ba17f45ef42fb8a92285c71542f98006153ca9a41dba7de076a179c21518990bc638d8ef519ee0b6621588e0859f12bc28084da81e303c484442c78c960cd2161c2bb253e461c27042bd8c062a6a0eac2392951052e88e81d511b901760a585491cee053402e42b98a5a4ce20cecff90a5a12d487784df009e027c17c82f30eda0fcc1f8819d03190ade2a48c4f21dd0aae27984a28553152425a82f12aaa10cc01484a70d3d0a3e25a8536850310cc74b412195961824090427da2f252c213dc0a307cd09a61348f9b000609ce1da8a9484db100c13d87ad06360aea135c5cb2545010e71680430f561eb43208ebe84d309a4001860f1ec509a63cb8f8884cb2ef458893ad15d509563a0827f0901092e716873322e2092a129c6911c25092e8028cc10f55091e341895a848b24040248e76847b427498441238d06048a115c5cd08e108a611483d2844f00ac80440e58d2a0392110c5fd108d086e37389e684331dec5bf42158a96258a109c05114bd084604588da840304cc1dc41fd818236120aac1552249077634582fa83b738c461e411b855a2062079cce9268d02be2a480af023603ca08ed4590a9e04720ecc3b3164106c6305927483471eac100867a832b3d642a4857b116618e40c585f30806141c465418b8af622cc6298403040105be74e86391ad1059e31b84b90685016e23291090b0a151402d41318c1e49d2095c5b90d16113c2238e0709b215343c0411f88ca39ea08ec3930b4504663bd8c450ae1043e3bd900c8213151c223946d089e111c58440f3815e39da072c3650c4d02ee81287250a8e1734079946d027902e6a7481a2815f03cc4e640a9943e))))) (q (q (q (ReplayFast.packedGroup 6 0xf40018c2f0e361a142a38149254604f490692750d960bca042c01100ea1c9481285cd0006029437080a30176089c1ef88850a160212052c01100ea24fc2198003131250342e6803d185e029461286830f161c7c726888b213a225c849930924b6123c1f486130cc5029601e800300ea004439290250a8e17340a4825304ca085415a8c0680eb004403a8363014a38b41fe83dd0f5a0e6ca29894520560f62052c075007a000c008940d014a02bc0a78003185630945fc8167180e180c0f841678e461e3400189070c261e84471889b26fe4a8a0a7c0030d3a0f7c41986030c1e301c93a852d056d02be03a8003281a0dd4052c03d17f21e341b1827f25f64de4a9683e907f625243bd86910ae230ac21980a50dc230ba052c71b05961e8a03ac03d00062fe4008869d014a38b40148075184a02bc0b390051e2e03740a78c070c061804419927504d635520a7ce2d0a9205bc0a78f1282cf30ac6128ba7185e039c603860310660f949518c7915f9039e0ca840a815f1e44716803d0086031c06480af185e092c0b381df064102be02180c9018e1a0c7168003007a02bc60386030c02150c419927505e638242d291111afe4a8c21986131c9a21d488440af800615242bd8d7b0e2e0cfa03ac03d04aa30ac34280af0af601d439c8c2e815f38b41a58e2701ba000c60386030c0220cc93a8e09013a3af203ace2704fe38b400185490af622cca5d871728a60de41ce927500ea0f52052c03d00062fe4008940d014a30940738c2b0e460dd40578c070c4618049af927511c214b43fc40af800630ac39186830f1a2e9c34e854904fa2bf41f292a3015e4dfc296837284fb0b0438088a5164a0d5c35240e78d06000ca06878d007a2e9c1788c2f02ce301c31186030c02150c41992750a5a039c951867f0b4a21ec1ab8b2482cf000c2a4816704fa14b425a819d03860f9a13ec5490d06000c34e92750c1e20cc45481ed1c424a8c232843b117a222c45388970b4a166435f856d0ad61c5c133827d0e850bc6001940d007a0bc4603862309de119495142f18006503438f868305e20cfe19f927485e31524a068ded2546184c23284ee814b1b8401e8003014a30ac342802904fe2fe4a06878d185e1c6c1bc927505e2301c31186030a861e8441988e105e623042d283530f490bc6001940d007a30ac617827f17f21e342a483a107d20bc21d0d3f9073e514c3ae437980060cfe90692a2814b00a413f80030d2254b437e877f067e301c3018601106649d46cc82530bde110c25980a4867f09fc348952d0efe0cfc06b863b09763c642fa433f8d2209fc4a2839f284e10346e784d111a20cfa0eac5ff180d004601e942d06f200f40ea801118490e5e0e5801486f710ec2d788bc802300f40018c130c0e18242fe92751066301c1bd8b810a06004480287c9038a552c7a680dd1856127c38b87d522210046001803d1826181c93a837b0c1220cc2fe8c070a923664a06878b072e30ac3918b250742226447085110f464d7c13383e90c2600442f984b11c190e861d583e515f90e5e05183ac86f7000c01e8c130c1220cc30392750bba00a4179437983aa0dd634e86ec85e70854626844b026e15ca0eac03d285a1b840ea41f187be20ca0eac1f100064a8c2a38003007a0754365854705e6304c76186070bfa49d425b8c0683ab00f40018c2f281a2c94001803d18263b0c28d86070bfa49d460383e5075a2bf40ea8c2a85e7304c76186071b3249d20f8c6e1007a50b4001803d0bba148c014827f06ea378c2b6814903e204f20a4c367022605220f8c2f31bd249d4651853503e2423c67684cf1d050dd600c8e810efe50ea1b9c7f911310b7e16f8892868f223443686a706ea158219ec52d07410b261648ba2863f0134009431d97de393444988711116225c34185410b521e4412387bb0ac20dcc5a64311a9122e7216fc8710ac10b269cd8926857b146c30d950a84e7108452b42698a3652a20f8c5191a62145463b40599bda357402c8e3f1de607c44a6425f80060f9a04bc7b9012d088e2a487b6822b05340aa405d9bda12d418e403d8d3a1e5c08a805d004a005c011822304be00f4a0282219f06393a01ec05d04461a743cb803d04420f8c1348ff90ded0886921805c807b1a7408a805d002e0094111825f0442393c1f1945b04d251cc2b485c90079088602e8f590441088e02e879700061b4a110c3b30679052613f839c816f181420840a9896a36c204bc0a90442325202ec14900060b247b183b518d2052400182c9076a3d8c16f805d204a04d413282bc80bb04540a48003076a0b247b182df016e1e0c54c87ef119e23543078603111a22741398a9b0a9201745518097026a04ec1118a9326fe2a8216fc14900060b247b18609076a2a72164c3e302910aa61fe80b484d714cca3f4149872e0524135879710665014307860d24ea3ebc2e68725204a02ec10a813d1c0e51aa135c797029220cc1cb9405022a1a74307860d0c0649d47d788690a92053c13583790f2e50342a48b8f280a1e6446788d5111a228c44e83b9162e01740ec90a325924dfc7a386e10b1a274202ec5490d3a0aa46f68e3f00ba0adca29866f0ce60c420a7d54f1c5a262c65e83150af652ec42081930e72053c1ce414b873a044ca1d414982963ebc0a483970f2e182c2ff927510d2) (q (ReplayFast.packedGroup 6 0x2c8421e812d04d503ee5fb8be718462f040a78c2881672fac613827d164d00e6008803900d71bac371817c8073004401c806a810b1dec3bf8c3480d71bac37181d5029100e600880430dc61bac01480030d3a00e4042806b182a30345dc8bef181e091c050c899113622e419d406b8c121a7400186eb005200e43718085014202cc07d8bb513f2146c03540fb8e361e3430d877905b2312a059cc2117ea0af45df40a1985a2fec5e282c9184d01ae273806a8073152460886070c122f5450282f31b3201ac25284430072381c0cc93ef18b207d4111406b9cee15246cc813300d5010e00880a10dc6010c88a91ef0636191c1fb81c50f5e2e341a8811c80871a740508011000603ec059804325a61e6c7ef884d045a02741ef83e5040a4444681830d08ae073400c81aa8167059c00880a101f64b4c0ef869d02521e6c2bd87170c72010c06480c7083e35fc287822d050202ca0b3c0fb00224b4c3718be302ce17fc6004167814203ec31c80030022028437180fb25a62f8c02180c9018e1e6c2d2860b0c1a07c45e883b113a903ee00880a102ce03ec3cd85d70d3a04a42d280030387070c58d8683044e47dc44583e51e7e08e457a41c3838610cc00185fd163208f634191f717da0f7c1f2879117362bcc1ab82391e1e2e2c29241c38d06000c726888b112621cc42c81c3044e2cf45a1879108ca150c2c18498844f2fbc5fe91f70f22150c1ef83108387076c2fe8bec81f7059c00880a10f36175c0ef86e3194e00a434e81290b4a03ec113843303863282113ce4d112621641138bcd280e2fba113c60703b62f220b3c69d014200443718c0d00ea059c07dc79b0bae15243718ca700521bac00180fb1c7e1294225844328a608fc703839d03320ac420d41df80221b8c3cd85a50dd6000c611868317ee1e440ef92d317ce08ac12540fb838603ea0efc0110dd602843cd85a50d3a04a401486e3194e308c2eb8c110bfa30146088609140a070c21981db015e32420edc4650f223934445889310e6216424b84990cc2075e0b8858481f72e94877922301f60aca0e1ce77026e04cc3e58078815f0f9417d40a180221bac05091ef0aea02bc88a81c303ae35040cec43d0bfe06743418e4d1116427444b8605182a1e2c38f84a921264c2435e85130a3a254c4a781e3061e4eca0e1cbb317c62fac5f3871f0d0648345ef8bc70a36542c17f831a815f1b8c00840a180221bac0018029015e077c3cd86e30b4a089c129823d03862c5c305860d0bfe076c7268433087a2ec459480a11395076e4458897048e2c420e1c60b0b4a156c09681db176a2f2421e84a90bfe099479e850f17da14fc25a81c283b704b42d285410c1a17fc1328433087a2ec45db89f3014343bc911866f0142076a11ec6830ab61a7413e8b2d168210f42a087911c9a182c43088930c3e08f459a427d825a2f145fd843d04d71504132c2df1c99094e3418c3104562cfc3c5824b8c162ccc2a08b2b087a1a0c2ad869d0bfe393430f8b45112608f61a984b510b23f4416a422b825a2f045fb843d0a8219ac2b042278b4a156c34e81f10c1a17fc59889d518020f941ef84b51a0636c4147877b0cde37b20f8c12d17e62ef42a0860d087a28042b083e510de2be4448927e83bf02bc00886eb0dc60756001819d03ae18140ea8bb883af181460841d5887a0c720cec605181902be00886eb00060a44057879b0dc6174c5d98be317d61e2c4a38b1512862f9c5ed871f08ca091c1ae84ef113a226c11c862b11ca22e4849875f060a1d82057c0110dc61bac0a480af02fb05bc711817d033a2ff46088bef08ca188c277419d82fa17f45f682bd180905f660485fd182905be60681678bfa30020a4cbb317c62f9c5ed8beb057a2f7a057c0110dc61bac34e8059010b01d40428bb10c0e2ee2042c0850c0e22f444688b7182a52946084085979a2f545ec82bd179101d6606860717a101662a480591bda38fc3be8ef328a60acc1cd82b722090046001803d002201d45f48085029202bc61581d502fa1c5c001816e815f02bc5f44149810a00f4001807517d20044a0681491856059c61287230339059e01e801100ea2fa404286e102cd052601e807517d2075401e801100ea2fa4042814902cf000ca06803d185e059c615871b007a000c615819d83aa05be3428077093e1bfc452888f24664a8a0b3c03d000602be0ea8e7f0361021601e807517d2004405d803d000602bc6128bf900ea2fa4a06808518564a8c0a7c79124663c9c9bf4085807a01d45f481d5007a004403a8be9010a052634e80030c16183493a8833033a0cf2057c6e1010b00f403a8be90022021405780bb94720752057c03d000630bca068c2517d22fe42a092a30b5a10f41238b25068e2262042c03d185e01d4008827f010a30ac01e800317d22fe495185db2466222c2ff909d180e2d1ca06878d015e3bd2042c0850d2209fc1b18c34815f0fa4052d40f0741021601e800300ea2fa430585ff24ea183460384b510660f940eb40758022000c01e869d00ea40940428c2b0456301c05286e1015e2e9c9b083df071d02be0018989281a00f46128723127e10cc05d8c61265a487c93a82c1093e14b457d8afc814b00f40018075002202141158c0718562624a06893f08661c9481285cd185e02946128e4d2442222c2f1823c814b) (ReplayFast.packedGroup 6 0x1e6c008817b0d3a09740bf9115194e1a7409485a515322a843c88f3f06f60d74232888b152a1c5c43987ab1042184c0eb8daa82ff004488a86df0f3616940bd8aa915062a4c54c8aa10f1a186c79f84651116225443988310b0a15fc0b4837680b300440358059030602760bd8605152d0166008817b0d3a01ac02c8129013a093c28d869d04ba05fa04ec059002205ec008824f0d3a04a428d86f10f3616941a4825d14f22a0c2fe8a9b046e0b1c2a486cb0772221c45b875f0e2e1eb43d583fd08063bac30980dd0c12181c33689a7152a06046cc809d00f6353a02cc06b222a01640088183849e1a740bd825d016e146c0bfc24f06920ebc0378add065a3f8483a8da680b30044127817b0d3a2aa454982690bfa2a8c3038a9b00b22a520bdca9d075e2c6a0b7c3af139102de1d78b1080d70044117806b0f361b7c0b78e4f07c604d42e780b7130e08d457a40b7930e08d405b413586b61e6c2eb80d581aa04d42139113287501ae03583e302df00441a6406b82de1e6c0088349045e1a7409486f100d60d6c1ed8e4f2306074c390817b0bae0c1c0be88090d8e193c20284031dd654f4987817f01ba3ac429a4173860e035606a9439029503561cd839901aa25220b7c011045e1a740b78173036d05be008822f0d3a05bc0b9c35b1c9e1e6c0e986f10e4205ec2eb817d02e60d540c184e31901060e0c1853482ff082c092826f053e25f20bec39b07321b24a0f417b9a56109c365416f8d3a0d7a050c0a11b1a05c477b41679a0a0e7a0b2cfe5054a36ca0a4cd8d054a3de208dcfdb054a36a2033c09700cd02ce7bb829d1b1902860b681811ae5019e63280671b45025e14f8295054636d2035c69d06be06da008c00300221b4c3758011019e033406580c1011e02240138023002e009404580030d3a01ac8f7879b0dc6491485d923b0ba6115c04b875301420f7408d80b1010a103495885f9025219c40c880c281431a74008806b0dc6000c3758025004e008c00b92450f36174c04b8185018242ec8f780cd1a16098c15d80a11d3a2e1c2ac83908143004400b806b0dd6000c01286e3004e008c922879b0ba6025c2d291ef0141025e34e8017004e115c01181430182033406580cf23de48ec85d808d1c9213240b3896902d235ba035c6e30166004406586eb019e03340138023002e009404580030d3a025c034879b1d4612940a19245132a0e2403540978022033437580cf01661d4c06080270046005c001869d027a025c3cd87ab1aa60acc81c90bb029204a204bc6eb012e0042035c011019e032c7ac806b0cb21e52059c011011e1bac06780cd0046023400180b307ba3d941f287110e261d5c3be816504f613da0b2c2ad055e0c92059c6e300221bac06580c1041e033c066808f0112009c01180170116000c34e816504be01a43cd8ea3094a050c2708ff7217614ec0599115025225240614165819e0334047808d2ab605920a4c45711d605220b3c0c1002e42ec0668023011a3924264814912d1025e8b48e99012d05963ab8710829f0d9ca3141499ad6318a08ec4b51bda17dc3bd877f28a631041cd40fb9d7605ec6cf40b38eae3c3425e802d0d2e3d0a058d3f925ad020e69686071955016e1b28277043e449c44440579a4e181c6544043816234c201cc23906b90046008803923de010c37586e300ae445418d86472a96105c0e240578022010c01c86e323de15d43759115065e0c6c2a7805700b635045d9405b863606745f58be317ca016c28d8bde80b71a0ca858fd92619015e608860517cd00e601c801100b64b4c34e81290dc61e6c2d2804305521bac00180830166015c426811d07ca03ec44c8927071503ee44688a32466118202bc0110dd6010c01c879b0b4a1b8c02d92d301661a0c653869d025200a41548d3f0af618e4459818b08161c5ca3d93ef07d219d4102800d09564a5488588c70be606240dc81bb0efe49ec0bf826702360ac4157805701de10cc74a869f1a9e222c41a8897091e1dc43c883c115d102ce00181491841020e34e812917ee2f9c611879108ca17fc21e868304561a7c5a2888b0af6225c38b86ba80eb226c493405b802200e43cd85d70dc61a7409485a50006016c0e1816e80b70044021803901f61bac3cd85a50dc61a740948ca70bae00a41548d3f0006152420c861300ea02cc02d8b1b05922c5a02dc05b17de18245d189f9116e0f941dc8af080b71c643c882c9124e11941ae833312a6226444f823b046222d4451887901061d8438e90810a3a0c0402d40b38d061e6c2d28bf5181e076c303860908662f4c0598a0280eb152434e812900ea3034304851b18421a145008b1f17420f946cc8af918a23ff411c82e91fa6149417390af02f637d207dc6eb0f361694371869d0252329c2eb802900062fdc6088c230c0e18242fe81db0d062f545028433016608f45a240b388ca1e440b2879b0b4a152420c8e771b32184c4a48133005e12c421885f9291606fc13384dd0d7e143c44f885910f2441a01cc04300221bac00180390f361b8c2d285d3014302cc07d811d029202845ed8bb51e7a48cc44583e507be228457882711731028634280a10c1a053c4f98b1107ca0f7c0968aeb1a8a2e52050c71b0d0a2ecc906824701422f1a0a4cbe3177a2fcc58f843d025a48cc2a082de823b2f946108bf5177e))) (q (ReplayFast.packedGroup 6 0x175c2fe86090c0e06ec0cc854914aa055c3c08e07223637ec0d5411580221ba408a911520f10456374801102a6306c60586e302ce1e6c2eb80110dd2302c08a860702ca0bec5e741b782f606763028185833a2a5a0abc6a90231036600c802b02ae154c06c8ade82cf305c5f88bbb059230620b2cc0b0bfa2ffa0a9c0110dd61b943f5411d8c12066208dc18514f1045637480b38022302c0088e3280e71a441de4065824a0a7c152893c80b302cc14a82a31b1d01560b282a3053e3752022d41f073500f6222844d1c0d004601e805912ca01941f1806507c201cc08e811500ca0d6c02c8011007a1a740e683db2782011408d8153009a01540ef854f0c6a40740c988230b45054e1ad926102aa054c1ce411b80ca0d6c01e80590d22516445f4045807a0164032835b022a047403981cd2782393c08d81670096014c0ef835b07b61f3431a9459203a05fc36a804482cf0474032835b022a01cc0e68e4f060e360c09f816702ae522a08dc69d0022019408a811d00e607347278307007a01641ad8afd27820f6c00286911db2516480d890112e6012c5678153046a2fa41cd81b7289e2f5c21f811a839b0d6c2f2407380ca0f8c03283e100b200f4032811d022a0d6c008869d00e62fa40e681a5287600248f9804d036e076a0efcbe91a2a076e3058bd6839b00f402c801100ca1a741ad8e4f0296059c025805311b206de53f86f682cf019472786c9202901ce02c803d0022059c08e806506b61a741ed895d036e069478f8589287600248f9804d1a2a01ca0dbc35b1c9e03940b7c7211a55059e34e801100b201941ad811d0d2230d4142828307c20f6c16987310ded054e3bd835b02b2507c2ca411d80221a7402c86f2822b01941f18059007a3b0a05bc547022a4f1a047c18f222501a6850939280cb0044a02805980b2008c00b802500221a74032806924be0882034d2d31eb24454012835b019e03340658023057250ec32a94ef0f55019602c8011002e009c34e806500d21e6c2e98457023a02dc21e808f1ff207c2047c2610182005c89f80cd02a60d3c0c288fb023501a6032869d0022016413080c1002e44fc06580890046022c0478143041e01a40b781b30546352a08ec3af1231023e88a801100b23d640dd80650d3a09840608017227e033c06680cb004a48ec32a808f0dbe0a24087816724f6019c65d87672561023e13080cd0182023c044808d02a6093c1a7818511f63a1c1968e570bd23f92032c059002223fa02cc0110d3a01648f7879b0ba6073403281b702421b7c0ed83e107c60f6c34e860d214a26f44f58a05023a08d419682e71405076e02c81cd23de1a74008879b0ba606dc09086df00ca2f9c1f0869d07c60f6c5cb8aef046a0cb49aa82e7023a2f920dbc06500b21e6c2e98011033a06dc03280590f36174c0ce80b7087a076c36f85a523de0614902889310b20ebc037816d162e119424c41db80ca01643cd85d300221a74378819d016e10f40ed83e503bd07c61d78fce83bf01643cd80650ba60674306816e83b7004434e824f04ba06141a48235065a48147ed888d248e22dc0338da70d9e3f742458762823b1d2c08e406580b21e6c2e9801100ca0f8c64b41d78d8a1b3461a406580b21e6c2e9801100ca2a5c0dbc60d036d019602c879b0022174c2d291ef152e2a4c21e834d0d4e224c4388a83153204b4032411d823a19bc14741cd80b21e6c2e981cd07c621320e6c011039a07562ff81ba839b01643cd81cd0ba606720e6c01100b21e6c2e980e107c606ec2ff8a9682430f8409041c38e8234820cec3af1629016602c83e1033a00440bd41bb95360ebc58c41b787ca06620d5ca95075e41120cec0110c1206641f28058833305bc4d3418395520ebc593416d875e2c7a090c35b07c605cc1c0809d834a01aea1d88bb205e0e6c06b815c80b301ac02c809d02da04842a8417f87b61f92090c12100221a7488a81830f36169436f8bb9181a2fbc60a806f1e7e1194445889310e6216463d849917fa10cc0bf416d80b2154402c83e302da204a0c1c6df06b640140c181a5205e13da0b6c09d222a01641f1806b02421e6c2d286df002201bc0b68199298607ec5008f3f08ca224c3348859093506661f1820b0d3a0664650416d836e16940d5843b08661a7479f888b10e62dd40dd94c1298653140b6878b033906ee10581bb20ea36342c491f68377138c26d80f5299609ba0d5c6a71126216424c81ab08ca06de3048a00835718244fc419d88ca16120ccd005222a1b7c0cc813510421d942988529126a46343d641998dbe4454653879b06b604d44108381022a158c1374121802204841c9418b87c6269a090d11507c61b7c008869d024216240c1c1351c9d05fe09a8e76813b01642a8801100d6016404e83e302fe1a741a48af518222ee44fe938b00de183c5e691f70b1220846d3417f802202741f1881307c60d6c037817f0306182450241838a360cb43b188b71172223440786a1054e1a04133952c82ff18244de409d87c62a7430489a680b301ac008817b00b205fc04e83af06d905fe36f801102f644540bf8183194e1a74094825d075e01bc58b8b1f06f6119458988211b5506161d78adc830700440bd80110d3a097405b83af00de2c9c58b8b1f0f1a0dec1ae846516261c5c9a992ad104211f46d5417f8dbe) (q (ReplayFast.packedGroup 6 0x1e201ec0070f2e00443ee804726d2001c4e880070f2e501400887dd00ba1b747a3803d24ea503438f878300624a8c4ac85bf00ee3eba01ec0070f2e503401e8e93119a427446a889d119e228c01880110fba017402d8faf171e5014148838326264c240f1805703b239fc03c405d808e001c3cb80110fba4da4003879700ba49d4a0682ab1d2623543e289d1259200443ee8797280a52940e5405d808e001c00887dd0f2e4da400389d10f2e00443ee82ab280a01747d785db0dba01c403cc5ff10d101c60038b8f13a200443ee8797281a3a4c466909d11aa1f1444e88cf114600c4023940505220e0c7a3871f26264c244c887610c26078c287832b07be4fbc02b92e7199219f46c581d90492081425a80ad0585017600380110fba00c415580470f2e50343c1940502ce112408c92ef1bf6095c36e8e0f1e8e017409980790402092425981d8808f001c3cb88330262001c3cb80110fba501402386e713a1011e01e800700221f743cb8833281a1e0ca0286030c1a21a47d78449008e076403c81ca807b001c00887dd0f2e50142d281671f5e16fc95140078062001ca0292d3030a00f430580e8807b00f40188007280a1e6c05d822d00e218e4629947b037a4ebc4654071800e00c4a0292d303aa061201ec0070062042405d8071000e00c4a02818302361e6c96986e50b4a1b6c0c28349049e31cc04a80eb022a188c0dd80a50a1e145c01e80e8814b1c7c3c584cb0ebe0fa445c80a51136067208aca99075e2c5a01ed4050f36169496981850dca093c63986db012a03ac309803d0cf503ae38f930911c6239443b87c524f24e8454c403da80a4b9c03d86db00ba0f7c372824f012a1c7c63992d3030a080c08a8761024a22d401e86a9213a1e044a2909307d203aa08ac71f0f160cb454c8a83151e17fc2a0846506ae06ec31081c90d0e137c25a8aa2821347bca0240e9952a0ebc58940bb800e00c4a02819925a602a63068184812b05b45504071800e00443f5400781521b74003803101521ba40388e2d131247f462f840317d2020e0d8863d1c1209eca408d7f040a072407884de80e302a4373803101521ba4003807124ea01dc3058be880ef1734084893e80e330bc612940d0e3e2bf402d8be90c1a20cc2ff8c071bb639fc80e80771912153c5d382410e9e30ac0c484b10d0e0b0412483c5164a0dc47eb405b8b9a0252003c0a90dce02a436e800701521ba45924007806202a4374800700b602ec5f4405b81521ba4003940d17f230bc5f48c250e3e17fc60392a30bb616b423281b100ba04b402d405da9963d3c041405ba11a3b8c3a7868b096a01742728b77059d001e05486e700624b4c0038b24808700a40748042800f02a436e803125a630bc05492a3184a2fe43c88465000e00a457e807107be2e9c1ab80e924ea145c02d92d3184a1e440ca8c2b02f2301c34382c10a8631c202dc03101524b4c9518bf90b6a04ac02d822f04ae1abc7078c07024e150c234882f1052215c4398583093503a60b38449045a138c976839680e302a4021c3e705520cd4156812a800f00c49698c2501524a8c617940d0e3e2fe46ad807100862f5c3008517294a301c0ab8631117215240f6861307d2226c9f780e902ba001a021c1ad25a6156c32f84c7089204649778dfb04ae383c6f181330492104c19b8c2b26fe010c44c86290c46228c251921c80e330946178d5b281a20cc301860f180e49d40388c2b26fe010c44c861311464e941a140a9806202a48f781aa815304dc08a81ab002200c437586e317e200a45f08541037e1f1c60f83df0c1617fc5ff8b1d0af61c5c0088c17179e1e4423280a8837f15040088c1b0c1617fc5ff8b1d00221e345dd8c17179e119438f83df01532e7c1ab86210d021a1c0548c18826f04540088472822b004401892d3183903fe2ed881b0b5a050407f40718d1601c207fc5210e9e3bba02bc5112102015c901909a80f31e6446a87c50925015e1389081057e0fba018c031022a4a8a018c07900621b9c02b403180221f74018405780ae27440184083a7ba136a018c083026e00c2021c78d26be4cd49bf403180ae0454008804315b62b5c9b480308087004408a805703b618143048043022a004460e93691065010e69d80ff0086338c52a844903e2290473b8e0d0962147c0df920883b71ef468f93691a1901e608a940480b71524345825500b63b2c4bf8d7d06ce0d8c703827300f1073666685df0416206c0a082791d7104de08a813682cb01447a841378522501202bc13700ae167209bc057010704546094057822a501428d81150bfa1824302860700ae17140b28083039a3ebc08a92751b121124419813725de12dc43441cda81a4ccc0e5c6dd1e8d0596303811524ea072c02b811503e21b7441d85c50c0a146c3ad8f090f32233c46a88a30f8a1d7c38b831b07be059423041cb80ae020e00887dc80af0454008860900ae3074303927503be50b46c48833026604dc0e5851f1611015e0e686dd0c0a181c08a81cd03b607d40f8805701060b2464941f59972337c1648cd883e317740b341db822a17f4304860703b5077e2fe8c0683b7281ca168c0705f62f5a0e6c1150357004460e419d84ce03a20b3c21511563fd4a8d41658d1635720abc71f0a79045608a817b02ae44540ce4157822a00443f5817b0f36) (ReplayFast.packedGroup 6 0x11a008c00700121b4c36d80070da6054c004954d019e033406580c1011201fc0138023002e0234012808b00221d4c00a9239227e02541a7824f003e47bc0bd820f0a7631cc922851b005e1c6459083af120500be8459019206e38047ba90531d0a3efc02f846306120a740e882e12299007e00386d302a600540608017227e033c06580cd24720024aa68753004648ec0588085021e32ec206879b0f56354c0a181b70ce224d200ac00700121ba43694009800e00444ab4007802a0024003835b003e1b643448caf082a393c36d8275006d007e00f8007002a004400180310dbe00248f7835b27820f8c1f08b890416069488a879b236a2eec97f86c702fa09bc29a802f073a05fca0f869100e2387a017c3db0006498436486cd00e6013417c8d14803f001c00a8011000600c436f800923de0d6c1ed8e4f07c639a45c4820b0f36460c5dd82eb0d8e05f402b826f06461b2436691e92036161c9584015800e000c00a8009008a007c01e86e5000a0f6c02c835b230600bc1ce839902b2466c0338aa6805f001c0048015008a0f6c01e86e5000a036402c800323060f8400f8afd07c60d6c562802f060e04fc144943900960c5c1cd8d4f0486061c72c402f80b20d6c0018547246a04ec889802e808b0164001805100b500f600380030dea001c1f183db001200541f08003069201641ad91ef222a1e6c10591831b6e00f40a7839d00ce04fca0f85910fca25f4029868b08a614d413789a8807b001c004801500b20f8c88a8db7060e000c8c1879b23de0f6c1f0834906b6085c1449439018e036c022839b0a7611ec354858f0fca00f402a8065143218345d9403d841625f4137803c80b70934017841480b30d6c0018381049a09640178ab8802b001c0018011002a00c43cd918300b60f84004800706b60e742c5814f0006015c78f86b880af0024003835b073a0044001803123de0f8c5c4820b02fe016402b405b800e00240088003002a00c488a835b05d61e6c1f0800700064ee4008800700062eec8c18009006247bc1ad83e31b6e2e241058307042e0a24a0a943901b60c5c1cd847b0b1e05fc4ba8d0f00ae052402a829f05461e7c6e44057936a180c56640158012001c1ad800300220f8c1ed838107c200c405b8f1f23de1e6c10591b525fe00541ce81930b1616440aa804d00d90056008800700060d6c1c091b507c6002401891ef04161e6c1ed9261117601341cd81930b2201b2004c01500ae1b6400440578022001c001801500121b7c018403780063d42004c00706b6005401b814b00120a0c36d86892656045c663827507c6000c0b2813e806f002400a80070db600140048015000e0d6c3448c350f020e0412c824d1bc60f8c852835b070209641ed83e30d120f84357807300ae10b401b405786b60e043c081ff04b20f6c1f183e11bca345430c80568013001c1f18011000e000c018801506b6016c3cd81d70012052c03487210d92175c3c0857b218d002602d8011000e000c018801506b6075c3d6840302521eac1ed879b07020f840d2917b05de3c7ca1d800924c21b24367804d0f020864270898f00d64b4c2bd855880d72e24105826e80b7004402d847300d30054003835b02960a0c0b7405b8022001c0018031002a0d6c1ed838107c23c7c0d2879b28761b24367917b050a49840048781009a016c2eb855900d2079c1cd815d252a1162034c4e309c219d42f8806c80b70044018917b0b1201a400892d30d9e2e24105865301f6252c21b4015800e0f8c035800706fe01ac003805b00f2005400f88d907c2547400f800302762dbc03d86b10ad24f74041809300ea16d45fc409380ea3094a3b8bf881072adc56c8ac9012631b408f4079800e016c0358b7306b601de001817280eb33145e1401580b6001c0358003002a0d6c0b9406b80b6001c1ad800307021aac0358c351176015a00ac00325a604d41ad8381049a096400a8f690f3501c60268d1480b7016c003406d93fe05dc5dd405d80061bc202dc0030022003c018ca9f1839003e1ad8003024203541ad800307020f8404e4007801e501400383e500624b4c00780a9033100c600383e50061011e18987aa800300043bb8483008706bc7aa81af1c823a9a01ecaad0bfe2aba014c029071900c6007811d02f500be3bd868d1c0e3dc401740299ba6122c248907c801f001c051800f0dce00f2007c00707ca00f4021800707ca00c401e86e9000e4a8c1288833008e16b42ed814100b638b41ee8b471cc200a40d386410672003c69f82fd013e461c13680dc801f38b434581dd128a23cc42d800e80b720cc36e805b068203fa02dc6dd0d1601b44b888be80af403c3c0404780621ba44ed80070dba015c12885a10892059c9478dfb043616943be804707d2016ca068e2d07ba08b407384e309b602fc26285050cf5011e05a804680b7424c98988e317f201d461540579e8e3092023c39907360abc0898213027900f600383e5002200c43f192d308e500c600383e5006200f4021c6e91f2100f60188011165d00c605986e90bba059c0e683450b39001e0038797006200f47168043131247f462f8faf0806020a021c031000e00443ee82ab007a1e5ca0286e713a24a8c0219275008e1b74784404792b21c5c300857b10d1010e0038797006200443ee803d280a010c7d785db168e)))) (q (q (ReplayFast.packedGroup 6 0xd42fb81e50f5e0f2c16240358c721eac31c8507006a031402c82c507b61ba405640359d3a18e400687ae805b001c9f783df032d00ae079804080470dfc0a24017802e0f741ed83df0056008c12e402b802e0f6c1ee8035096a022c1688057005a274c015403587ba005c1ed86e7006a0da402492e5296229fa01ac3dd002e0f6c373802d006a00e4370957700c101261ee83db002e3144049403987ba1b9c00b83db005a3144015c02b25fe136a01ac01707ba0f6c373802d04b6241c85983cb0f5e00ac37080c080574bfc18f84e0802f005c373801707b6008e3729404802f0f6c01a808b014e00ac258825b0d6a55dc00b802306c64dec1fc82870c49008e12d9577280a1b7c94b401787ba029c00b83db00d9005e0038039006a022c01583db04b612b400b80a7004614b47a687650ed60ca41ff865b280a44540494023804600e401a808b00560f6c12d84b10d6a12b424f83df002e029c271804b21c60f6403f836b00a6012402794050ece438c38b86df00f2191c0b18067120a2a3422d8a8a80f30bd43ac404fa3da24d2025c02309c600d4045802b07b6096c25886b508de00e4abb84ad07be005c053876d0156012caa5804f018e040c3d683c70f0201e423b81b3010e1b7c87c81631269021e4ec89e9074626e2027d3d301b9012e3b680a707ba012c9ef944c8097008c271876d007200d4045802b07b6096c25886b507be005c053807f00a6013c081804a809f50143cd8209009706cc0cc4023806a022c01583db04b612c435a83dd09aa012c011804f0eda03e48f1801923d9013e87183d906d647b2025c02b09aa00d404583db04b612c435a84ad002e0d8c9bd83fd1d6a02fc04d80f901ca2acc362876c80470f741ef87c30072008c07c9395040e24d2011c3dd006a022c1ef87c30056135401c83db04b612c435a9577095a005c053876d21c60f6403f809b009603740a6873b126a0834338901d2016021c5da8023025e3a2a01cc0350116029c01583db04b612c435a81f726f655dc06b83d9247a0da43be83dd002e01fc8ce863b01260914017c06727f500ae01a8017005e00e429880d7033e032c01585f68073029c01c83db017500e60178f4d0a5a4f4ca2f83cf07ba00d4053802f0a5a3d349e9945f07be1d943b583cb0652001c14592970036152400987d309c100be01a80a707ba0f7c26f88c3018e03e43b680cd0e7200e40178289044a0ff43d7808f07b100e61ee803507be0f6c26f88c301ee03e4066876d0e72314c0e2871709b6013c3e180a7011a033c3d483cf01aa036403380390c122b4201cc0390c122a1a01cc60914fa00e456340d981b2267c4da89af134200e63c88039025103664e483a30732277206aca0101aa2c7c1d1839916c103563048ad2819b137c1ee803501160f7c46180f90eda030436680cd019f17cc92b81fc819b137c26d804f006a0f7404583df118603e43b680c10d9a02340d0818f079e379a045c4b511ee0fcc0e387110116067c39b818d1e9a312200bc0171eb21ca2065c19f26e242e2060c4df118602fe07c9420814f1bac02c4035806a12d425880a72aee0f3405f86e10f02449c34d40bf87b60f3401a84b5014e55dc1ee84b12a460b343c0869b01771b7ca0240a787b6096a01ac3d10bf2152401a84df0a5a024a01ac3dd07be0f441e48035014e230c00d852d0a521d942fc877b0bee35743d6925501ae482a01ac3d10bf215241e68034816f001c5ab40b5800e2d52059c007212d01ce1d289c90c1a2c5202cc07300b100b6016801d04c502c61f08348815b3b449fd83a9161901e603c840f255202b203cc79b00f102b60f480988153232c052c63928f215ea051c3db0281027e0298f831a0d02763be856912e502563d5901f0f59024e41d83e301260e941b74093800e2d5c3028b5c811b17e492b8aaa811706842354073800601ca011c02314f500ae27f8dc0801300249ee847d1e9e00ac0af8c3e807f00fc5888007074a2d4a044c71f0f1e427444b9093070e123a01fc007000600fc549408792da3fbc24a84891b5502166a88e5f0916398a041c0071da101fe6f883d880f300141d3407587c60f848274073800e06d2038c00703f201a48c180ec80db0d344a08b1d04662bda034c07d00f6031400c815a80cb05840af80c523b500de1c2803680b700141f183db00b6019440480690f3647bc035c051083501a603d801718b628ca032c3e3000a016c36d812907c20f6c3cd838100a2175c1b08715131606a449a918720ea491c410807b253619ec000801d038643444fa805f899a05a4176405b800a0f6c3cd806325a60144923841a80a30e5402887ae80b3001c6af4057843a098c00192c080ab031c062840680a307cc22040238046014402a8293038215dc6ba40559b5615dc6b940519f920a8414d8ffa809b07a40f587ae8047008c2bb8f0b052e35da022cfb7063203141a7403da82e2aa201bc7ad05ee1eaa018c00307c21622017d2cf070a1db2012c46d01ae0092013d1e903220b12012c103069d008e0e08fdc803f0a34a5b87ac802b2a240a88a98802326dc4d289b1133e26ac78d89a2801311fc23e80c90839001e0038011000600244b283b511fd002600a86db001100561ad8003000e0024aa680cf019a032c060802324720e6404380050f3613dc372839d0b1e) (q (ReplayFast.packedGroup 6 0x4e400682991ac10036002800d0b9e003c00986db0252146c003802d0052000400e93b51a3a009a00fc025003d00b6001917b2306016a012c003253a16c40128d8103023c02011caa507522d92009c0010006004c378401f803e0a6414e8d76803f35d41528f10803b37440b88f2080270f8c0038029001a004c3be8019041624d41be809d0d6100660018017a48e45ec3584013800a000c003801f001a00041f083490026175c653801707b60e045b991830ad214d403380331525005e00080050d5e093412c86ab0f02152c2a68de321aa073c6a9804680270014017800c801f001c007401180060f6c01b400f800634ca006c79b00090006009917b001a143c00280130dbe00b400b83db001e3a7c001806901ea4acc0119247230601ec03e83e30702006400e80c5019201541f088210efe08a4071847b2696000402295550752004200bc003002d00b60018217003601ea014c0050f360f6c028401387c60014372879b00620f6c009802d0052001401883db0f36024c2b4806a80270014372803107b61e6c2e885cf002500c61ed800d0a1e00143cd80230062001c02880c30e2a00ce003879b00a200d2018c0050dbe1e6c65387c10b2211ec2e885cf1b6e106a014cc9f02161fd2009d1f9000a1e6c04f800700d5003e3b387ad06320252006c00d000a1d943d5879b0f5a07dc37286df000645cc83a800f072a004c1f181d31269003e001835b001e161c2c78466802700143cd800d000641d43b287ab0f5a07dc8b9866f0dbe3d74011801f072a004c1d480310052034a018c00307c625f2009c00d000a1e6c3b287ab072a000c36f801f20ea1eb40fb91730cde3d743b586e5004624d45af80d1087a02dc1f1911503220f84018806712fa004a006c0050dbe1e6c011800d00663d740038395007218f4021804080930f8c1054043806600e432380050f36003436f8007072a000c00f92b3230601ec03e80f5017a0f6c00c801d018e01541f18e9f07c2208471484c305ae010c00883a9008b017c4ef4039800a008c3cd800d0dbe00cc00383950006007c37280452566460c03d807d01ea46d405e83db0032007406380c900aa0f8c1c08e9f07c22084a6f82d70efe018c25f80432aaa004401c8f3502d23b72022c00500461e6c00686df00663d740038395008219c4061404187c600d610580c28067001c1ed8003000a1b7c3d7800d00460154162804d03e600d488a8032806b001401186df001a1ebc02a82c5009a07cc01a8092807310e44e28a35141a27840918a36806b001400191ef006701f465380c2801b001437280350f5e0f6c00382c5009a07cc00692d326ea1142006c005006a1b7c41386e50f3600cc8fc85d7013e4a1c0064035800e0014372879b0006491c1ca803323f2027c0774033800a1e6c00192470ad203ba017c5cf0125004e53c820b297204ec1bf80990ad2030c069876b002602840b88d4d05ca3642016c6df001d00ae0038cea805305c47b540238dca04a200bd1b52306393a006d0290701002e02c800700160d2c74e8c5b004602a44c5830b0af61d3400680dd01fa18e43d785fb002e2d2c67a86db07b61b343718e9b0252155401492ff005d00a66e593fa80473a74005834b0af61d3400686392a321ebc6298e09196a008c1e5802a8047002c2bd800d1d3a1d346298e09069618e4a8c802d1969005e081810718a5003600586390f5e48dc7168401001a1b8c022400d801601347d3800d0dc641d2006c00b0c721ebc0f794bb0aae38b45a5857b001a005c1f18fb91cda1b340174017801618e43d795190af62d2c20081ef297617dc0268fa7246e44cc00681f30e9a0504011830700060f8436682db00ce0244486400d83e6013449a400b9d3a18e40068c53005215ec3d7947b002e1da42998dfd03de002a00bc0590c7200346298029008e005c74e947b0f5e00d406e81010066316c4a28934806b07bc68c94e8806700346298029175e00ca014c5010af5005e31c800d18a6543400b80291a360c5401a80391b6e050409f8053039e017201cc0b9257d00d600b80350a92028a01ac029175e005c6844029801a314c31c802926ea149c019c0a50ea615ea014c00d18a615ec2808cb5001a18e43d780a50af607bc1088752802f18e43d7801703de066c00382c4802f18e43d783df002e001c02a40178c7217dc2bd800d014a314c280800b034612d47a0400b8c723524005400d9d3a18e40068017040a06e42fb80a501e202a200bc00d002e016431c8b4b009a028c1624017931618e4006950d1c5a2d1c9a281470cea1fcc95f8077028100360038639001a352490d87af009a0b1400b83cb19690036459803500723a7431c879d0cbe07a400680c901be081408280fd01ee01544c5934902b601645a58c5b0af6329c023812911ce1be418a8baf07ba11443c081251ade00a437883db052200cc1eb87090bed00ce0f085e1006617c43938041009205ac2758d6b1cf2371c17089ba80931c9c317887d110244f43ef83011ec202140868ec68083078427a857d0c5e4ecc43f830122c2371c274848b1b8500ce04087e90c5e21fc43e888122ea21743ef830306021b040428dc70ea20fac019902d02223712006c1e91d3a18e42bd800d064e141c20392db040d00e631c8103007222cc1ee90508073336c24640358c72) (ReplayFast.packedGroup 4 0x174c00383e3212d00260038009000a18241f189dc8013001c5ae4005800a0164375803f0026002400583a51646244c0028059000e146c3748b1d0c0a2c540068b270f3644543718b17194e327c58f8151059211945908f39001e3bf42fe81fb163202bc4e4400d8a36004400640138012002c1d2903e80231c7c044939c8013001400583a500b22c6c8f780070dd21b8c01f8011163a2c5c2da846502a2002458a807300420d641ef8b0e8013174c64380091e75004600583a500b200363718b1e8017003402c800b000e020c3718b60801b0164008800d035a4b4c059401180160034304802a801b003400383df13b9003602c800b001a001400386e916be00fc8f78007169e2d641ab92d300422d5a006c005000e277402c86eb007e002c003802b12522d9404986070bfa445405a8b5b16b20f9417d82c916c5002e0038b0c800b001c0564001800e004c1bf83e10006004c8c1801100020d24033800d00060014969800b07c60382009c005001a47bc64f879b0002000c1ed87150026016c1c086f10efa006449a4013800a00343cd83db0e2a47bc64f917b1269003e0269172801b003c001800d0c12062a006c003000202c40008007000a004c014802d0022003c36d81290006008c28d801f012e0f6c03783a902d22d7c30489dd0126))) (q (ReplayFast.packedGroup 3 0x3b2009c15f29720d841c0401180b2001c1ed80010812005c8f780110ba6321c01081748023001c1ed80010006004402c8017000e0f6c000840923de0cc41f180590006005c00383db000210248f794b90012004c17a8003060e000420483e1003a44341698e5d14f1005e00180f5000e00041ed8409236a460c03d807d248e0f841c0801b018e2084031877d05a6005c008800905ba0b8c53c402387b6008600380010006004200fd11500b1003e2fa800e803b000c03a401980122a72009c03d1ffd0046004803c801f00140018009153500360048a9700060012004c3a90011002e00090488013001402c80090f36) (q (ReplayFast.packedGroup 2 0x8c0088003001a00642de83e312fa082c7cf80171ffe51242c583950bfa003a005c00b002a008c00194b90036004a00ac0090006005401180110006007403880491df10076011801102ea25bc7ff820b0272175a008c023000e0004824800700b200448f7800306fe006e00d80651ab200ea00dc96f206a) (ReplayFast.packedGroup 0 0x14003800107b61024005801f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38392 : (runProg 6 (evenMask 217) (s38392,get4 s38392 0) p38392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h64 h76 h94 h96 h100 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have good : Claims4 f s38392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7597,(R u1 Z4 1)⟩,⟨(R Z782 u32 32),(R (R Z4986 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1595,(R (R Z5627 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6877,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,Z7809,(R u7 (R u1 Z195 1) 7)⟩,⟨Z956,Z5071,Z956,Z956⟩,⟨Z1817,Z5710,Z1817,Z1817⟩,⟨Z2507,Z7024,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z367 71),(R Z4144 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z5258,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z5815,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7197,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4580,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5470,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2212,Z6759,Z2212,Z2212⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7414,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,Z7639,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6898,Z2412,Z2412⟩⟩,⟨⟨Z291,Z3801,Z291,Z291⟩,⟨Z982,(R (R Z5122 u32 32) u96 96),Z982,Z982⟩,⟨Z1879,Z5732,Z1879,Z1879⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7060,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z4292,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R (R Z5348 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z5842,Z2053,Z2053⟩,⟨Z2831,Z7243,Z2831,Z2831⟩⟩,⟨⟨Z644,Z4905,Z644,Z644⟩,⟨(R Z1393 u123 123),(R (R Z5516 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2240 u123 123),Z6792,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7458,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3610,Z7701,(R u1 Z43 1)⟩,⟨Z887,Z5021,Z887,Z887⟩,⟨Z1735,(R Z5663 u100 100),Z1735,Z1735⟩,⟨Z2435,Z6927,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z318 71),Z3835,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,Z5149,Z1032,Z1032⟩,⟨Z1921,Z5765,Z1921,Z1921⟩,⟨(R Z2638 u52 52),Z7091,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4428 u32 32) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1221,Z5389,Z1221,Z1221⟩,⟨(R u57 Z2086 57),Z5868,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2862,Z7280,Z2862,Z2862⟩⟩,⟨⟨(R u94 Z684 94),Z4927,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5595 u32 32) u96 96) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2257 12),Z6818,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3326,Z7483,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3666,Z7776,(R u71 (R u65 Z115 65) 71)⟩,⟨Z914,Z5041,Z914,Z914⟩,⟨Z1768,(R Z5689 u100 100),Z1768,Z1768⟩,⟨(R u46 Z2456 46),Z6976,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u7 Z335 7),Z3882,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5201,Z1079,Z1079⟩,⟨(R (R Z1975 u110 110) u118 118),Z5785,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u116 Z2699 116),Z7153,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4460 u32 32) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2160 u58 58),Z6735,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7336,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5611 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2295,Z6855,Z2295,Z2295⟩,⟨Z3388,Z7517,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,Z7602,(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R (R Z4990 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1601 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6885,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,Z7824,(R u71 (R u65 Z221 65) 71)⟩,⟨Z966,(R (R Z5089 u32 32) u96 96),Z966,Z966⟩,⟨Z1823,Z5714,Z1823,Z1823⟩,⟨(R u121 Z2535 121),Z7038,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z386,(R (R Z4201 u32 32) u96 96),Z386,Z386⟩,⟨(R u7 Z1141 7),Z5290,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z5822,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2761,Z7203,Z2761,Z2761⟩⟩,⟨⟨Z599,Z4638,Z599,Z599⟩,⟨(R u28 Z1347 28),Z5482,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2217,Z6764,Z2217,Z2217⟩,⟨(R u57 Z3022 57),Z7428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z7661,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5009,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z5647 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2418,Z6905,Z2418,Z2418⟩⟩,⟨⟨Z295,Z3818,Z295,Z295⟩,⟨Z997,(R (R Z5126 u32 32) u96 96),Z997,Z997⟩,⟨Z1897,Z5745,Z1897,Z1897⟩,⟨(R u116 Z2589 116),Z7064,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4320 u32 32) u96 96),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1177,(R Z5355 u100 100),Z1177,Z1177⟩,⟨Z2059,Z5846,Z2059,Z2059⟩,⟨Z2848,Z7260,Z2848,Z2848⟩⟩,⟨⟨Z650,(R Z4909 u100 100),Z650,Z650⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5536,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2244,Z6798,Z2244,Z2244⟩,⟨Z3257,Z7464,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7712,(R u65 Z65 65)⟩,⟨Z894,Z5029,Z894,Z894⟩,⟨Z1755,(R Z5669 u100 100),Z1755,Z1755⟩,⟨Z2440,Z6937,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z322 71),Z3841,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,Z5163,Z1049,Z1049⟩,⟨Z1925,Z5770,Z1925,Z1925⟩,⟨(R u116 Z2643 116),Z7112,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z493,(R (R Z4434 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1230 u96 96),Z5397,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2866,Z7294,Z2866,Z2866⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4939 u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1475 94),(R (R Z5599 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u12 Z2261 12),Z6830,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3352,Z7494,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3691,Z7782,Z141⟩,⟨Z926,Z5045,Z926,Z926⟩,⟨Z1787,(R Z5697 u100 100),Z1787,Z1787⟩,⟨(R u46 Z2469 46),Z6986,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3927 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5226,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5789,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2707 116),Z7160,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4472 u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1279 121),(R (R Z5442 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6742,Z2177,Z2177⟩,⟨Z2914,Z7364,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z739 71),Z4964,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,(R (R Z5615 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2310,Z6859,Z2310,Z2310⟩,⟨Z3425,Z7533,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,Z7613,(R u1 Z17 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4994 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1605,(R (R Z5635 u32 32) u96 96),Z1605,Z1605⟩,⟨(R u46 Z2370 46),Z6889,(R u46 Z2370 46),(R u46 Z2370 46)⟩⟩,⟨⟨Z247,Z3780,Z7834,Z247⟩,⟨Z970,Z5111,Z970,Z970⟩,⟨Z1831,Z5722,Z1831,Z1831⟩,⟨(R u121 Z2544 121),Z7046,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z410,(R (R Z4262 u32 32) u96 96),Z410,Z410⟩,⟨(R u7 Z1148 7),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2033,Z5828,Z2033,Z2033⟩,⟨(R (R Z2769 u118 118) u125 125),Z7216,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z621,Z4650,Z621,Z621⟩,⟨Z1378,Z5492,Z1378,Z1378⟩,⟨Z2224,Z6782,Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z7438,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z7673,Z35⟩,⟨Z873,Z5013,Z873,Z873⟩,⟨Z1706,(R (R Z5651 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2426,Z6912,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 Z1006 116),(R Z5131 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1902,Z5754,Z1902,Z1902⟩,⟨(R (R Z2611 u118 118) u122 122),Z7074,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z465,Z4392,Z465,Z465⟩,⟨(R Z1203 u32 32),Z5368,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,Z5850,Z2072,Z2072⟩,⟨Z2852,Z7265,Z2852,Z2852⟩⟩,⟨⟨Z654,Z4913,Z654,Z654⟩,⟨(R u28 Z1409 28),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u12 Z2249 12),Z6802,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7470,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7720,(R u65 Z69 65)⟩,⟨Z903,Z5033,Z903,Z903⟩,⟨(R Z1759 u100 100),(R Z5673 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2446,Z6941,Z2446,Z2446⟩⟩,⟨⟨(R u71 Z327 71),Z3860,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1067,Z5172,Z1067,Z1067⟩,⟨Z1937,Z5776,Z1937,Z1937⟩,⟨Z2651,Z7139,Z2651,Z2651⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4442 u32 32) u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1234 u96 96),Z5427,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2123 121),Z6719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2873,Z7300,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z707 7),Z4945,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1481 94),(R (R Z5603 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2274,Z6834,Z2274,Z2274⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z164,Z3713,Z7788,Z164⟩,⟨Z942,Z5049,Z942,Z942⟩,⟨Z1791,(R Z5702 u100 100),Z1791,Z1791⟩,⟨Z2487,Z7003,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z343 7),Z4080,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,(R (R Z5238 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7173,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4488 u100 100),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1290 28),Z5456,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6749,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2941 57),Z7385,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4973,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1575 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2339,Z6865,Z2339,Z2339⟩,⟨Z3445,Z7548,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7626,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5001 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R (R Z5639 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2405,Z6894,Z2405,Z2405⟩⟩,⟨⟨Z270,Z3786,Z270,Z270⟩,⟨(R u28 Z975 28),(R (R Z5118 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1842 u52 52),Z5727,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2551 121),Z7054,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4276,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5344 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,Z5835,Z2044,Z2044⟩,⟨Z2826,Z7227,Z2826,Z2826⟩⟩,⟨⟨Z632,Z4716,Z632,Z632⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z5512 u32 32) u96 96),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2233,Z6787,Z2233,Z2233⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7454,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,Z7682,(R u1 Z39 1)⟩,⟨Z882,Z5017,Z882,Z882⟩,⟨Z1723,(R Z5658 u100 100),Z1723,Z1723⟩,⟨Z2430,Z6923,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z314 7),Z3828,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 Z1015 116),Z5138,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1911,Z5759,Z1911,Z1911⟩,⟨Z2633,Z7078,Z2633,Z2633⟩⟩,⟨⟨Z485,Z4420,Z485,Z485⟩,⟨Z1209,Z5380,Z1209,Z1209⟩,⟨(R Z2079 u100 100),Z5859,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2856,Z7273,Z2856,Z2856⟩⟩,⟨⟨Z679,Z4919,Z679,Z679⟩,⟨Z1447,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨Z2253,Z6811,Z2253,Z2253⟩,⟨Z3319,Z7476,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,Z7770,(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z5037,Z910,Z910⟩,⟨Z1763,(R Z5680 u100 100),Z1763,Z1763⟩,⟨Z2451,Z6955,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1074,Z5185,Z1074,Z1074⟩,⟨Z1963,Z5781,Z1963,Z1963⟩,⟨(R u116 Z2693 116),Z7145,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z538,(R (R Z4450 u32 32) u96 96),Z538,Z538⟩,⟨(R u57 Z1248 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,Z6726,Z2131,Z2131⟩,⟨Z2877,Z7308,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z716 7),Z4950,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),(R (R Z5607 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2291 u76 76),Z6849,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3382,Z7513,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3722,Z7798,(R Z190 u100 100)⟩,⟨Z947,(R (R Z5060 u32 32) u96 96),Z947,Z947⟩,⟨(R Z1813 u100 100),(R Z5706 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7017,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4116,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1116 94),(R (R Z5242 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1997 7),Z5802,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2719,Z7193,Z2719,Z2719⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4528,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u94 Z1319 94),Z5466,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2200,Z6755,Z2200,Z2200⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7400,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z758,(R (R Z4982 u32 32) u96 96),Z758,Z758⟩,⟨Z1590,(R (R Z5623 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R Z2346 u110 110) u125 125),Z6871,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3469,Z7572,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7598,(R u1 Z5 1)⟩,⟨Z788,(R (R Z4987 u32 32) u96 96),Z788,Z788⟩,⟨Z1597,(R (R Z5628 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6878,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,Z7818,(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R (R Z5075 u32 32) u96 96),Z958,Z958⟩,⟨Z1819,Z5711,Z1819,Z1819⟩,⟨(R u57 Z2509 57),Z7027,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4168,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z5260,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z5816,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7198,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z564 12),Z4598,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨Z2213,Z6760,Z2213,Z2213⟩,⟨(R u57 Z3019 57),Z7417,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,Z7652,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z5006,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z6900,Z2413,Z2413⟩⟩,⟨⟨Z292,Z3803,Z292,Z292⟩,⟨(R u28 Z984 28),(R (R Z5123 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R (R Z2584 u52 52) u58 58),Z7061,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z4302,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R (R Z5349 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,Z5843,Z2054,Z2054⟩,⟨Z2836,Z7257,Z2836,Z2836⟩⟩,⟨⟨Z646,Z4906,Z646,Z646⟩,⟨(R u28 Z1396 28),(R (R Z5517 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2241 u123 123),Z6793,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7460,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3611,Z7705,(R u65 Z62 65)⟩,⟨Z888,Z5022,Z888,Z888⟩,⟨Z1743,(R Z5664 u100 100),Z1743,Z1743⟩,⟨Z2437,Z6928,Z2437,Z2437⟩⟩,⟨⟨(R u71 Z319 71),Z3837,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z5150,Z1044,Z1044⟩,⟨Z1922,Z5766,Z1922,Z1922⟩,⟨Z2639,Z7101,Z2639,Z2639⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4429 u32 32) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1224,Z5390,Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z5869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2863,Z7283,Z2863,Z2863⟩⟩,⟨⟨(R u94 Z686 94),Z4929,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5596 u32 32) u96 96) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),Z6821,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3328,Z7485,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,Z7777,(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z5042,Z915,Z915⟩,⟨Z1771,(R Z5691 u100 100),Z1771,Z1771⟩,⟨Z2459,Z6977,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z336 7),Z3883,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,(R (R Z5209 u32 32) u96 96),Z1082,Z1082⟩,⟨(R (R Z1976 u110 110) u118 118),Z5786,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 Z2701 116),Z7154,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z545,(R (R Z4462 u32 32) u96 96),Z545,Z545⟩,⟨(R u121 Z1274 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z6739,Z2164,Z2164⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7337,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4958,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5612 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u46 Z2297 46),Z6856,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3390,Z7518,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,Z7605,(R u1 Z13 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4991 u100 100),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1602 u96 96),(R (R Z5632 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6886,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,Z7826,(R u71 (R u65 Z231 65) 71)⟩,⟨Z967,Z5096,Z967,Z967⟩,⟨Z1825,Z5715,Z1825,Z1825⟩,⟨(R u121 Z2538 121),Z7039,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z387,(R (R Z4204 u32 32) u96 96),Z387,Z387⟩,⟨(R u7 Z1143 7),Z5292,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z5824,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2764,Z7204,Z2764,Z2764⟩⟩,⟨⟨Z609,Z4640,Z609,Z609⟩,⟨(R u28 Z1349 28),Z5484,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2219,Z6773,Z2219,Z2219⟩,⟨(R u57 Z3029 57),Z7430,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7662,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5010,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2420,Z6906,Z2420,Z2420⟩⟩,⟨⟨Z296,Z3821,Z296,Z296⟩,⟨Z999,(R Z5127 u100 100),Z999,Z999⟩,⟨Z1898,Z5748,Z1898,Z1898⟩,⟨(R u116 Z2590 116),Z7068,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u12 Z453 12),Z4364,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1182,(R Z5360 u100 100),Z1182,Z1182⟩,⟨Z2064,Z5847,Z2064,Z2064⟩,⟨Z2849,Z7261,Z2849,Z2849⟩⟩,⟨⟨Z651,Z4910,Z651,Z651⟩,⟨(R u28 Z1403 28),Z5543,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2245,Z6799,Z2245,Z2245⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7467,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z7713,(R u65 Z66 65)⟩,⟨Z897,Z5030,Z897,Z897⟩,⟨Z1756,(R Z5670 u100 100),Z1756,Z1756⟩,⟨Z2441,Z6938,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z324 71),Z3854,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1058,Z5165,Z1058,Z1058⟩,⟨Z1928,Z5771,Z1928,Z1928⟩,⟨(R u116 Z2645 116),Z7122,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4438 u32 32) u96 96),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1231,Z5398,Z1231,Z1231⟩,⟨(R u121 Z2117 121),Z6715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2868,Z7295,Z2868,Z2868⟩⟩,⟨⟨(R u94 Z695 94),(R Z4940 u100 100),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u94 Z1476 94),(R (R Z5600 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u12 Z2262 12),Z6831,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3353,Z7495,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3696,Z7783,(R u12 Z158 12)⟩,⟨Z938,Z5046,Z938,Z938⟩,⟨Z1788,(R Z5698 u100 100),Z1788,Z1788⟩,⟨Z2472,Z6987,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z340 7),Z4060,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,(R (R (R Z5235 u32 32) u96 96) u100 100),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2710 116),Z7162,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4480 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1280 121),(R Z5444 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6743,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u116 Z2923 116),Z7366,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4966 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1565,(R (R Z5616 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2332,Z6860,Z2332,Z2332⟩,⟨Z3427,Z7535,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,Z7618,(R u1 Z18 1)⟩,⟨Z811,(R Z4995 u100 100),Z811,Z811⟩,⟨Z1659,(R (R Z5636 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2401,Z6890,Z2401,Z2401⟩⟩,⟨⟨Z267,Z3782,Z7841,Z267⟩,⟨Z971,(R (R (R Z5115 u32 32) u96 96) u100 100),Z971,Z971⟩,⟨Z1833,Z5723,Z1833,Z1833⟩,⟨(R u121 Z2547 121),Z7047,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4264 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R (R Z5341 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2036,Z5829,Z2036,Z2036⟩,⟨(R (R Z2770 u118 118) u125 125),Z7221,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z623,Z4668,Z623,Z623⟩,⟨Z1379,Z5502,Z1379,Z1379⟩,⟨Z2226,Z6784,Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z7440,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,Z7674,(R u1 Z36 1)⟩,⟨Z875,Z5014,Z875,Z875⟩,⟨Z1712,(R (R Z5652 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2427,Z6918,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z306 7),Z3825,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1008,(R Z5132 u100 100),Z1008,Z1008⟩,⟨Z1903,Z5756,Z1903,Z1903⟩,⟨Z2613,Z7075,Z2613,Z2613⟩⟩,⟨⟨Z473,Z4396,Z473,Z473⟩,⟨(R Z1204 u32 32),Z5370,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2076,Z5851,Z2076,Z2076⟩,⟨Z2853,Z7266,Z2853,Z2853⟩⟩,⟨⟨Z657,Z4914,Z657,Z657⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2250,Z6803,Z2250,Z2250⟩,⟨(R (R Z3263 u123 123) u125 125),Z7473,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z7726,(R u65 Z70 65)⟩,⟨Z904,Z5034,Z904,Z904⟩,⟨(R Z1760 u100 100),(R Z5676 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2448,Z6942,Z2448,Z2448⟩⟩,⟨⟨(R u71 Z328 71),Z3861,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,Z5173,Z1070,Z1070⟩,⟨Z1951,Z5777,Z1951,Z1951⟩,⟨Z2652,Z7140,Z2652,Z2652⟩⟩,⟨⟨Z519,(R (R Z4443 u32 32) u96 96),Z519,Z519⟩,⟨Z1235,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2874,Z7301,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z710 7),Z4946,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,(R (R Z5604 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2280,Z6835,Z2280,Z2280⟩,⟨Z3373,Z7507,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z179,Z3716,Z7790,Z179⟩,⟨Z943,Z5052,Z943,Z943⟩,⟨Z1802,(R Z5703 u100 100),Z1802,Z1802⟩,⟨Z2489,Z7005,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z344 7),Z4084,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1110 94),(R (R Z5239 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1993 7),Z5797,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7179,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4500 u100 100),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 Z1291 28),Z5458,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6750,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2945 57),Z7387,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1577 u32 32),(R (R Z5620 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6866,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3446,Z7552,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,Z7627,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5002,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),(R (R Z5640 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2407,Z6895,Z2407,Z2407⟩⟩,⟨⟨Z286,Z3787,Z286,Z286⟩,⟨Z976,(R (R Z5119 u32 32) u96 96),Z976,Z976⟩,⟨(R Z1843 u52 52),Z5729,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2556,Z7055,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z424 65),Z4284,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R (R Z5345 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z5837,Z2047,Z2047⟩,⟨Z2827,Z7232,Z2827,Z2827⟩⟩,⟨⟨Z635,Z4724,Z635,Z635⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5513 u32 32) u96 96),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R Z2236 u123 123),Z6788,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7455,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3606,Z7684,(R u1 Z40 1)⟩,⟨Z884,Z5018,Z884,Z884⟩,⟨Z1724,(R Z5659 u100 100),Z1724,Z1724⟩,⟨Z2431,Z6924,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z315 7),Z3829,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1017 u92 92),Z5141,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1914,Z5761,Z1914,Z1914⟩,⟨(R Z2634 u52 52),Z7079,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z486,(R (R (R Z4422 u32 32) u96 96) u100 100),Z486,Z486⟩,⟨Z1212,Z5381,Z1212,Z1212⟩,⟨(R Z2081 u100 100),Z5860,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2858,Z7274,Z2858,Z2858⟩⟩,⟨⟨Z680,Z4921,Z680,Z680⟩,⟨Z1458,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1458,Z1458⟩,⟨Z2254,Z6812,Z2254,Z2254⟩,⟨Z3321,Z7478,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,Z7771,(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z5038,Z911,Z911⟩,⟨(R Z1764 u100 100),(R Z5683 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2452,Z6965,Z2452,Z2452⟩⟩,⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1075,Z5190,Z1075,Z1075⟩,⟨(R (R Z1971 u110 110) u118 118),Z5782,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u116 Z2694 116),Z7146,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4454 u32 32) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1265 121),(R (R Z5435 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨Z2878,Z7309,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z719 7),Z4951,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5608 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6850,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3384,Z7514,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3742,Z7799,(R (R Z191 u76 76) u100 100)⟩,⟨Z948,Z5063,Z948,Z948⟩,⟨(R Z1814 u100 100),(R Z5707 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7018,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4128,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1119 94),(R (R Z5244 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2007 71),Z5806,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2735,Z7194,Z2735,Z2735⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4548,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u94 Z1320 94),Z5467,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2206,Z6756,Z2206,Z2206⟩,⟨(R u121 Z2961 121),Z7405,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4983 u32 32) u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1591,(R (R Z5624 u32 32) u96 96),Z1591,Z1591⟩,⟨(R Z2347 u125 125),Z6873,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,Z7581,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,Z7599,(R u1 Z6 1)⟩,⟨Z799,(R (R Z4988 u32 32) u96 96),Z799,Z799⟩,⟨Z1598,(R (R Z5629 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6880,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,Z7820,(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,(R Z5076 u100 100),Z961,Z961⟩,⟨Z1820,Z5712,Z1820,Z1820⟩,⟨(R u57 Z2512 57),Z7030,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4172,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2757,Z7199,Z2757,Z2757⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4616,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1343 28),Z5476,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2214,Z6761,Z2214,Z2214⟩,⟨(R u57 Z3020 57),Z7419,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,Z7654,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5007,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,Z6901,Z2415,Z2415⟩⟩,⟨⟨Z293,Z3805,Z293,Z293⟩,⟨(R u28 Z987 28),(R (R Z5124 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨(R (R Z2585 u54 54) u58 58),Z7062,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z436,Z4306,Z436,Z436⟩,⟨(R u71 Z1174 71),(R (R Z5350 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z5844,Z2055,Z2055⟩,⟨Z2839,Z7258,Z2839,Z2839⟩⟩,⟨⟨Z647,Z4907,Z647,Z647⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5518 u32 32) u96 96),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2242,Z6794,Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),Z7461,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7706,(R u65 Z63 65)⟩,⟨Z890,Z5023,Z890,Z890⟩,⟨Z1744,(R Z5665 u100 100),Z1744,Z1744⟩,⟨Z2438,Z6932,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z320 71),Z3839,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z5151,Z1046,Z1046⟩,⟨Z1923,Z5768,Z1923,Z1923⟩,⟨(R u116 Z2640 116),Z7109,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z491,(R (R Z4430 u32 32) u96 96),Z491,Z491⟩,⟨Z1227,Z5394,Z1227,Z1227⟩,⟨(R u57 Z2097 57),Z5871,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2864,Z7289,Z2864,Z2864⟩⟩,⟨⟨Z689,Z4931,Z689,Z689⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5597 u32 32) u96 96) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,Z6823,Z2259,Z2259⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,Z7778,(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z5043,Z916,Z916⟩,⟨Z1773,(R Z5692 u100 100),Z1773,Z1773⟩,⟨Z2461,Z6978,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z337 7),Z3884,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z5220,Z1088,Z1088⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨(R u116 Z2703 116),Z7158,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4464 u32 32) u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u121 Z1276 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6740,Z2166,Z2166⟩,⟨(R u116 Z2910 116),Z7347,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z733 71),Z4960,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5613 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u46 Z2299 46),Z6857,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3410,Z7519,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,Z7607,(R u1 Z14 1)⟩,⟨(R Z808 u96 96),(R Z4992 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1603 u96 96),(R (R Z5633 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6887,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,Z7829,(R u71 (R u65 Z232 65) 71)⟩,⟨Z968,Z5098,Z968,Z968⟩,⟨Z1827,Z5716,Z1827,Z1827⟩,⟨(R u121 Z2541 121),Z7044,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4208 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R Z5314 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z5826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7206,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨Z1355,Z5485,Z1355,Z1355⟩,⟨Z2220,Z6779,Z2220,Z2220⟩,⟨(R u57 Z3030 57),Z7433,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7667,(R u65 Z33 65)⟩,⟨Z859,Z5011,Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R Z5649 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z6909,Z2423,Z2423⟩⟩,⟨⟨Z297,Z3822,Z297,Z297⟩,⟨(R u116 Z1000 116),(R Z5128 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1899,Z5750,Z1899,Z1899⟩,⟨Z2596,Z7070,Z2596,Z2596⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4372 u32 32) u96 96),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1195,(R Z5362 u100 100),Z1195,Z1195⟩,⟨Z2070,Z5848,Z2070,Z2070⟩,⟨Z2850,Z7262,Z2850,Z2850⟩⟩,⟨⟨Z652,Z4911,Z652,Z652⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5549,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u12 Z2246 12),Z6800,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7468,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,Z7718,(R u65 Z67 65)⟩,⟨Z899,Z5031,Z899,Z899⟩,⟨Z1757,(R Z5671 u100 100),Z1757,Z1757⟩,⟨Z2443,Z6939,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z325 71),Z3858,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1060,Z5166,Z1060,Z1060⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R u116 Z2646 116),Z7137,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4440 u32 32) u96 96),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1232 u96 96),Z5402,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2119 121),Z6716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2869,Z7298,Z2869,Z2869⟩⟩,⟨⟨(R Z700 u110 110),Z4941,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1478 94),(R (R Z5601 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2269,Z6832,Z2269,Z2269⟩,⟨Z3357,Z7497,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3708,Z7784,(R u12 Z159 12)⟩,⟨Z940,Z5047,Z940,Z940⟩,⟨Z1789,(R Z5699 u100 100),Z1789,Z1789⟩,⟨(R Z2479 u64 64),Z6988,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4072 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1104 94),(R (R Z5236 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1987 7),Z5794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7167,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4484 u100 100),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1282,(R Z5447 u100 100),Z1282,Z1282⟩,⟨(R (R Z2185 u110 110) u122 122),Z6744,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7383,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4969,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1566,(R (R Z5617 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2334,Z6863,Z2334,Z2334⟩,⟨Z3428,Z7538,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7619,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4998 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5637 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6892,Z2402,Z2402⟩⟩,⟨⟨Z268,Z3783,Z268,Z268⟩,⟨(R u28 Z972 28),(R (R Z5116 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1836,Z5725,Z1836,Z1836⟩,⟨(R u121 Z2548 121),Z7048,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R (R Z5342 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z5830,Z2041,Z2041⟩,⟨(R Z2771 u125 125),Z7223,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z625,Z4690,Z625,Z625⟩,⟨Z1381,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1381,Z1381⟩,⟨Z2228,Z6785,Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z7443,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7675,(R u1 Z37 1)⟩,⟨Z877,Z5015,Z877,Z877⟩,⟨Z1715,(R Z5653 u100 100),Z1715,Z1715⟩,⟨Z2428,Z6919,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z309 7),Z3826,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 Z1009 116),(R Z5134 u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1905,Z5757,Z1905,Z1905⟩,⟨Z2629,Z7076,Z2629,Z2629⟩⟩,⟨⟨Z476,Z4408,Z476,Z476⟩,⟨Z1205,Z5372,Z1205,Z1205⟩,⟨(R Z2077 u100 100),Z5852,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2854,Z7267,Z2854,Z2854⟩⟩,⟨⟨(R u46 Z661 46),Z4915,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u12 Z2251 12),Z6807,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3317,Z7474,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,Z7727,(R u65 Z71 65)⟩,⟨Z905,Z5035,Z905,Z905⟩,⟨(R Z1761 u100 100),(R Z5678 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2449,Z6950,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z329 71),Z3862,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,Z5176,Z1072,Z1072⟩,⟨Z1954,Z5779,Z1954,Z1954⟩,⟨Z2655,Z7141,Z2655,Z2655⟩⟩,⟨⟨Z531,(R (R Z4446 u32 32) u96 96),Z531,Z531⟩,⟨(R u57 Z1239 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2875,Z7302,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z713 7),Z4947,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,(R (R Z5605 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2289 u100 100),Z6836,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3375,Z7508,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3718,Z7791,(R Z188 u76 76)⟩,⟨Z944,Z5054,Z944,Z944⟩,⟨Z1805,(R Z5704 u100 100),Z1805,Z1805⟩,⟨Z2498,Z7008,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z361 71),Z4092,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1113 94),(R (R Z5240 u32 32) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1995 7),Z5799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7182,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4516,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1302 28),Z5464,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,Z6751,Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z7391,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4980 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1578 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6869,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3447,Z7556,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,Z7634,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5003,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),(R (R Z5641 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2408,Z6896,Z2408,Z2408⟩⟩,⟨⟨Z288,Z3789,Z288,Z288⟩,⟨(R u28 Z978 28),(R (R Z5120 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1844 u52 52),Z5730,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2560,Z7056,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z427 65),Z4286,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R (R Z5346 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2049,Z5839,Z2049,Z2049⟩,⟨Z2828,Z7239,Z2828,Z2828⟩⟩,⟨⟨Z638,Z4732,Z638,Z638⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z5514 u32 32) u96 96),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2238 u123 123),Z6789,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3211,Z7456,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3608,Z7697,(R u1 Z41 1)⟩,⟨Z885,Z5019,Z885,Z885⟩,⟨Z1726,(R Z5660 u100 100),Z1726,Z1726⟩,⟨Z2433,Z6925,Z2433,Z2433⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,Z5142,Z1023,Z1023⟩,⟨Z1919,Z5762,Z1919,Z1919⟩,⟨(R Z2635 u52 52),Z7088,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4423 u32 32) u96 96) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1215,Z5383,Z1215,Z1215⟩,⟨(R Z2082 u100 100),Z5864,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2859,Z7278,Z2859,Z2859⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4924 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1461,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1461,Z1461⟩,⟨(R u12 Z2255 12),Z6813,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3322,Z7479,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,Z7772,(R u7 (R u1 Z100 1) 7)⟩,⟨Z912,Z5039,Z912,Z912⟩,⟨Z1765,(R Z5685 u100 100),Z1765,Z1765⟩,⟨Z2453,Z6973,Z2453,Z2453⟩⟩,⟨⟨(R u71 Z333 71),Z3880,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,(R (R Z5195 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1973 u118 118),Z5783,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 Z2696 116),Z7147,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4456 u32 32) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1268 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2141 46),Z6732,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2888,Z7314,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4953 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5609 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6851,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3385,Z7515,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3752,Z7800,(R (R Z192 u76 76) u100 100)⟩,⟨Z950,Z5066,Z950,Z950⟩,⟨(R Z1815 u100 100),Z5708,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2505 u128 128),Z7022,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4138 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1125 u118 118),(R (R Z5245 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2010 71),Z5810,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2738,Z7195,Z2738,Z2738⟩⟩,⟨⟨(R u12 Z561 12),Z4564,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1322,Z5468,Z1322,Z1322⟩,⟨Z2207,Z6757,Z2207,Z2207⟩,⟨(R u121 Z2962 121),Z7407,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z773,(R (R Z4984 u32 32) u96 96),Z773,Z773⟩,⟨Z1592,(R (R Z5625 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6874,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,Z7601,(R u1 Z7 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z4989 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1600 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6884,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3759,Z7823,(R u7 (R u1 Z207 1) 7)⟩,⟨Z964,Z5081,Z964,Z964⟩,⟨Z1822,Z5713,Z1822,Z1822⟩,⟨(R u57 Z2518 57),Z7037,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4176,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2758,Z7202,Z2758,Z2758⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4624,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1346 28),Z5480,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2216,Z6763,Z2216,Z2216⟩,⟨(R u57 Z3021 57),Z7425,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,Z7659,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z5008,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,Z6903,Z2417,Z2417⟩⟩,⟨⟨Z294,Z3806,Z294,Z294⟩,⟨(R Z993 u52 52),(R (R Z5125 u32 32) u96 96),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1895,Z5742,Z1895,Z1895⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7063,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z440,(R (R Z4318 u32 32) u96 96),Z440,Z440⟩,⟨(R u71 Z1175 71),(R (R Z5351 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z5845,Z2058,Z2058⟩,⟨Z2842,Z7259,Z2842,Z2842⟩⟩,⟨⟨Z649,(R (R Z4908 u32 32) u96 96),Z649,Z649⟩,⟨(R u28 Z1398 28),(R (R Z5519 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2243,Z6795,Z2243,Z2243⟩,⟨(R (R Z3235 u61 61) u64 64),Z7463,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7707,(R u65 Z64 65)⟩,⟨Z892,Z5026,Z892,Z892⟩,⟨Z1746,(R Z5668 u100 100),Z1746,Z1746⟩,⟨Z2439,Z6934,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z321 71),Z3840,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,Z5158,Z1047,Z1047⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨(R u116 Z2642 116),Z7111,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4431 u32 32) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1229 u96 96),Z5396,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2112 121),Z5872,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2865,Z7293,Z2865,Z2865⟩⟩,⟨⟨(R u94 Z690 94),Z4937,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u94 Z1474 94),(R (R Z5598 u32 32) u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u12 Z2260 12),Z6824,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3351,Z7492,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,Z7781,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5044,Z917,Z917⟩,⟨Z1776,(R Z5696 u100 100),Z1776,Z1776⟩,⟨Z2463,Z6983,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z338 7),Z3885,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5222 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5788,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2705 116),Z7159,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4468 u32 32) u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 Z1277 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6741,Z2171,Z2171⟩,⟨(R u116 Z2911 116),Z7362,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z736 71),Z4963,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5614 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u46 Z2304 46),Z6858,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3415,Z7531,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3510,Z7612,(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z4993 u100 100),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1604 u96 96),(R (R Z5634 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6888,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,Z7833,(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R (R Z5102 u32 32) u96 96),Z969,Z969⟩,⟨Z1829,Z5717,Z1829,Z1829⟩,⟨(R u121 Z2542 121),Z7045,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R (R Z5327 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5827,Z2030,Z2030⟩,⟨(R (R Z2767 u118 118) u125 125),Z7209,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z620,Z4645,Z620,Z620⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨Z2222,Z6780,Z2222,Z2222⟩,⟨(R u57 Z3031 57),Z7435,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,Z7668,(R u65 Z34 65)⟩,⟨Z864,Z5012,Z864,Z864⟩,⟨(R u65 Z1704 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2425,Z6911,Z2425,Z2425⟩⟩,⟨⟨Z298,Z3823,Z298,Z298⟩,⟨(R u116 Z1003 116),(R Z5130 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1900,Z5753,Z1900,Z1900⟩,⟨(R u116 Z2602 116),Z7073,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z459,(R Z4376 u100 100),Z459,Z459⟩,⟨Z1198,Z5366,Z1198,Z1198⟩,⟨Z2071,Z5849,Z2071,Z2071⟩,⟨Z2851,Z7264,Z2851,Z2851⟩⟩,⟨⟨Z653,Z4912,Z653,Z653⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5576,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2247,Z6801,Z2247,Z2247⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7469,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7719,(R u65 Z68 65)⟩,⟨Z902,Z5032,Z902,Z902⟩,⟨Z1758,(R Z5672 u100 100),Z1758,Z1758⟩,⟨Z2444,Z6940,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z326 71),Z3859,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1062,Z5170,Z1062,Z1062⟩,⟨(R u46 Z1933 46),Z5773,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u116 Z2649 116),Z7138,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4441 u32 32) u96 96),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1233 u96 96),(R (R Z5418 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2121 121),Z6717,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2872,Z7299,Z2872,Z2872⟩⟩,⟨⟨Z705,Z4943,Z705,Z705⟩,⟨(R u94 Z1479 94),(R (R Z5602 u32 32) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2271,Z6833,Z2271,Z2271⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3712,Z7787,(R u12 Z161 12)⟩,⟨Z941,Z5048,Z941,Z941⟩,⟨Z1790,(R Z5701 u100 100),Z1790,Z1790⟩,⟨Z2485,Z7001,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z342 7),(R Z4076 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1107 94),(R (R Z5237 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1990 7),Z5795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2714 116),Z7169,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4487 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1288,(R Z5452 u100 100),Z1288,Z1288⟩,⟨(R Z2186 u122 122),Z6748,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2939 57),Z7384,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4971,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1574 u32 32),(R (R Z5618 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2336,Z6864,Z2336,Z2336⟩,⟨Z3443,Z7547,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,Z7620,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z5000 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R Z5638 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,Z6893,Z2404,Z2404⟩⟩,⟨⟨Z269,Z3784,Z269,Z269⟩,⟨Z973,(R (R Z5117 u32 32) u96 96),Z973,Z973⟩,⟨(R Z1839 u52 52),Z5726,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2550 121),Z7049,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4272,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z5343 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,Z5831,Z2042,Z2042⟩,⟨Z2825,Z7224,Z2825,Z2825⟩⟩,⟨⟨Z629,Z4704,Z629,Z629⟩,⟨Z1384,(R (R Z5511 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2230,Z6786,Z2230,Z2230⟩,⟨Z3071,Z7453,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7681,(R u1 Z38 1)⟩,⟨Z879,Z5016,Z879,Z879⟩,⟨Z1720,(R Z5655 u100 100),Z1720,Z1720⟩,⟨Z2429,Z6920,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z312 7),Z3827,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u116 Z1012 116),(R Z5136 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1908,Z5758,Z1908,Z1908⟩,⟨Z2632,Z7077,Z2632,Z2632⟩⟩,⟨⟨Z484,Z4416,Z484,Z484⟩,⟨(R Z1207 u32 32),Z5377,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2078 u100 100),Z5856,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2855,Z7268,Z2855,Z2855⟩⟩,⟨⟨Z663,Z4917,Z663,Z663⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R (R Z5590 u32 32) u96 96) u100 100),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u12 Z2252 12),Z6810,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3318,Z7475,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3656,Z7769,Z87⟩,⟨Z906,Z5036,Z906,Z906⟩,⟨(R Z1762 u100 100),(R Z5679 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2450,Z6953,Z2450,Z2450⟩⟩,⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1073,Z5181,Z1073,Z1073⟩,⟨Z1957,Z5780,Z1957,Z1957⟩,⟨(R Z2665 u123 123),Z7144,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z535,(R (R Z4448 u32 32) u96 96),Z535,Z535⟩,⟨(R u57 Z1242 57),(R (R Z5433 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2876,Z7303,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z714 7),Z4948,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,(R (R Z5606 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R Z2290 u76 76) u100 100),Z6848,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3378,Z7511,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3719,Z7793,(R (R Z189 u76 76) u100 100)⟩,⟨Z945,Z5056,Z945,Z945⟩,⟨Z1808,(R Z5705 u100 100),Z1808,Z1808⟩,⟨(R (R Z2501 u110 110) u128 128),Z7016,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4096,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R (R Z5241 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7188,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u12 Z557 12),Z4524,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5465,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2198,Z6753,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z7398,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4981 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1579,(R (R Z5622 u32 32) u96 96),Z1579,Z1579⟩,⟨(R (R Z2345 u110 110) u125 125),Z6870,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3449,Z7557,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7637,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5004,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,Z6897,Z2409,Z2409⟩⟩,⟨⟨Z289,Z3791,Z289,Z289⟩,⟨(R u28 Z981 28),(R (R Z5121 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1871,Z5731,Z1871,Z1871⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7059,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),Z4288,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R (R Z5347 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z5841,Z2052,Z2052⟩,⟨Z2830,Z7242,Z2830,Z2830⟩⟩,⟨⟨Z641,Z4904,Z641,Z641⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z5515 u32 32) u96 96),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R Z2239 u123 123),Z6790,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3231,Z7457,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3609,Z7699,(R u1 Z42 1)⟩,⟨Z886,Z5020,Z886,Z886⟩,⟨Z1729,(R Z5661 u100 100),Z1729,Z1729⟩,⟨Z2434,Z6926,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z317 7),Z3833,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1027,Z5146,Z1027,Z1027⟩,⟨Z1920,Z5763,Z1920,Z1920⟩,⟨(R Z2637 u52 52),Z7089,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4424 u32 32) u96 96) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1220,Z5387,Z1220,Z1220⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨Z2860,Z7279,Z2860,Z2860⟩⟩,⟨⟨Z683,Z4926,Z683,Z683⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,Z6814,Z2256,Z2256⟩,⟨Z3325,Z7482,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,Z7775,(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z5040,Z913,Z913⟩,⟨Z1766,(R Z5686 u100 100),Z1766,Z1766⟩,⟨Z2454,Z6975,Z2454,Z2454⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨Z1077,Z5198,Z1077,Z1077⟩,⟨(R (R Z1974 u110 110) u118 118),Z5784,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u116 Z2697 116),Z7148,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4458 u32 32) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1270 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2154 46),Z6733,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7326,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4955,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5610 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6852,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3386,Z7516,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z194,Z3753,Z7808,Z194⟩,⟨Z952,Z5069,Z952,Z952⟩,⟨(R Z1816 u100 100),Z5709,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7023,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4140 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R (R Z5246 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5812,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7196,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4578,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u94 Z1331 94),Z5469,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2210,Z6758,Z2210,Z2210⟩,⟨(R u121 Z2963 121),Z7410,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4985 u32 32) u96 96),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1594,(R (R Z5626 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6875,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3491,Z7584,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38392 ok38392)
