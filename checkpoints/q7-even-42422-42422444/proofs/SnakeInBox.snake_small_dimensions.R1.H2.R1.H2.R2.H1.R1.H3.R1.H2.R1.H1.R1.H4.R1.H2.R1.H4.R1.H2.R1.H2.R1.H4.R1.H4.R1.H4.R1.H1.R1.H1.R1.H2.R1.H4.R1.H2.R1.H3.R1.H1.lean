import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s35263 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 855785095276511268) (lf 90117)) (node (lf 56628540137507) (lf 9371909843336049639448) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465223) (lf 9150666024534118629430) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 104465953628222) (lf 7315742797) (lf 7315742797))) (node (node (lf 10268844169) (lf 13691347020) (lf 10268844169) (lf 10268844169)) (node (lf 131953275027600) (lf 15704342592) (lf 131953275027600) (lf 131953275027600)) (node (lf 117112149942421) (lf 1117004865827602496) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 7305577262904345001996) (lf 958549) (lf 958549))) (node (node (lf 5570224147) (lf 123154631229498) (lf 5570224147) (lf 5570224147)) (node (lf 34638576148527) (lf 1053942375476805676) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 9371972922318135263308) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 855771900063236116) (lf 3326217) (lf 3326217))) (node (node (lf 12416393353) (lf 1117019160485757030) (lf 12416393353) (lf 12416393353)) (node (lf 15503909063) (lf 1080990361923141676) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304280644) (lf 9150612001129799385178) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 7453223280784909303834) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3424633) (lf 1044936279760633894) (lf 1204359)) (node (lf 58827831877675) (lf 9150666008041444212760) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843434573) (lf 1026932871938015290) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734767) (lf 720657313366704136) (lf 17114734767) (lf 17114734767))) (node (node (lf 79174300680324) (lf 15435874315) (lf 79174300680324) (lf 79174300680324)) (node (lf 12013838485) (lf 123159530176596) (lf 12013838485) (lf 12013838485)) (node (lf 16577650887) (lf 1026940568519524416) (lf 16577650887) (lf 16577650887)) (node (lf 17114783975) (lf 8559982881516640485388) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876933) (lf 131950724382784) (lf 10268876933) (lf 10268876933)) (node (lf 21475369008) (lf 117653516058668) (lf 21475369008) (lf 21475369008)) (node (lf 105785658223678075989245982) (lf 9150566961834990714964) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 7453340371076686266388) (lf 3293463) (lf 3293463))) (node (node (lf 156136825372684) (lf 117657945423896) (lf 156136825372684) (lf 156136825372684)) (node (lf 1908945) (lf 1080963973643714614) (lf 1908945) (lf 1908945)) (node (lf 65427854647335) (lf 9150666047623862812768) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 8560199061995336056858) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 8191264189316566958122) (lf 4630618117)) (node (lf 26941055082509) (lf 12214288438) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 1144031961552699450) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 909815094786473992) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1695889) (lf 9328607276) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 125358956118106) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040023) (lf 1080992560946430016) (lf 2040023) (lf 2040023)) (node (lf 1007707) (lf 7674593209172499939340) (lf 1007707) (lf 1007707))) (node (node (lf 100615985488019) (lf 1026937272333533268) (lf 100615985488019) (lf 100615985488019)) (node (lf 55531042086981) (lf 1080976068271767596) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371950412022486253726) (lf 9150666041026793046100) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195173) (lf 999887088273571862) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 8412535036313332006936) (lf 12819095703) (lf 12819095703)) (node (lf 129207314784459) (lf 9150503894947532996662) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755045) (lf 9372063010803357253738) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 792727003643379754) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 1008889888475185176) (lf 1044939579503476798) (lf 73735)) (node (lf 12819243183) (lf 14362001466) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1117018059967332410) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 1044936277747367944) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 954863185621057590) (lf 5435957257) (lf 5435957257)) (node (lf 136351858475160) (lf 139653278580836) (lf 136351858475160) (lf 136351858475160)) (node (lf 52232909840411) (lf 8412697194487219961932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 8191210129628363997196) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 1053962168901124186) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747289221) (lf 1026940568519524396) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 8855473100950141190230) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 1044936278686892054) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 7896125281440327368728) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140365) (lf 8634058111277509328950) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117024664621465828) (lf 96767761670192) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440993) (lf 909831589071503422) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 7453367401470543560740) (lf 155659)) (node (lf 10847144912192639614982) (lf 9150566928849641881624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989319) (lf 116553870213178) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 111063023444042) (lf 7584194605) (lf 7584194605))) (node (node (lf 221195) (lf 14362402902) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 1026937269984591936) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 8559955859918876213260) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 131950724382778) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833775) (lf 4295442476) (lf 140200551833775) (lf 140200551833775)) (node (lf 761941) (lf 9371981929517390020684) (lf 761941) (lf 761941)) (node (lf 3293453) (lf 936836693356052500) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 1117021359509012586) (lf 6107389979) (lf 6107389979)) (node (lf 1630405) (lf 1144042956669141036) (lf 1630405) (lf 1630405)) (node (lf 128108474425541) (lf 9150639022727563657306) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473729) (lf 7010528444612839030810) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3539321) (lf 828759099868315690) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 524332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 1117004865827602490) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114685647) (lf 7305586267904576503816) (lf 17114685647) (lf 17114685647))) (node (node (lf 139275) (lf 16107044871) (lf 139275) (lf 139275)) (node (lf 1351829) (lf 131955623329876) (lf 1351829) (lf 1351829)) (node (lf 118211661586583) (lf 1026943867054456896) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 101165808320524) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 981896878281670732) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 126450682822700) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 9150593983432754987092) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490073) (lf 7453376399873705295892) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 126454038577176) (lf 4228112411) (lf 4228112411)) (node (lf 1044949476048404616) (lf 954863182198341686) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16577798375) (lf 9150621013826612281444) (lf 16577798375) (lf 16577798375)) (node (lf 3342667) (lf 101166076919844) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 83571943604235) (lf 909828291610361904) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 117659958689846) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206673) (lf 1053962166686400570) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792527921200) (lf 6493992579054663139336) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1302663) (lf 117653515894795) (lf 1302663) (lf 1302663)) (node (lf 135802505322663) (lf 136354072559706) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950549) (lf 8043735291414593568844) (lf 16711950549) (lf 16711950549)) (node (lf 958573) (lf 7453250294686092181516) (lf 958573) (lf 958573))) (node (node (lf 7895918115861830975622) (lf 1080980468130512980) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14295802051) (lf 1026937269984591916) (lf 14295802051) (lf 14295802051)) (node (lf 193520556818512) (lf 8486484176279750525014) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227943) (lf 7453223278585886048278) (lf 3227943) (lf 3227943))) (node (node (lf 123705863905425) (lf 918817891968040984) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634058124478226456714) (lf 8412670160794827784246) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1621361844068098150) (lf 909801899774525448) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3424599) (lf 855780696961564720) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122439) (lf 1143997877296545816) (lf 1044943977549987910) (lf 1122439)) (node (lf 1433771) (lf 15435874362) (lf 1433771) (lf 1433771)) (node (lf 14698569923) (lf 1144040757645852730) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 7453376393276635529224) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 139653412798566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 9150566957436944203852) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3252619) (lf 8191264172823892541452) (lf 3252619) (lf 3252619))) (node (node (lf 10805780631) (lf 1053965467436007520) (lf 10805780631) (lf 10805780631)) (node (lf 1630279) (lf 1144034160575987756) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 9150639020528540401750) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7453376400973216923670) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 8855355973274968883224) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114897932) (lf 8855446061760190873654) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 58830516477995) (lf 111061412782154) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375461) (lf 909835987118014534) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 828759099599880230) (lf 548883)) (node (lf 127005875298467) (lf 9371954879332323426328) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712335) (lf 125351036977210) (lf 1712335) (lf 1712335)) (node (lf 16175161575) (lf 5460866824533992112136) (lf 16175161575) (lf 16175161575))) (node (node (lf 1269899) (lf 15033491552) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 125358016593996) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 981902372551442496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523800631) (lf 6493929530858903093260) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 112159514787904) (lf 12013756563) (lf 12013756563)) (node (lf 139650796011678) (lf 119852807700524) (lf 139650796011678) (lf 139650796011678)) (node (lf 69825498701915) (lf 9150666036628746534988) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 7453232284685629177876) (lf 3260687) (lf 3260687))) (node (node (lf 86871821664394) (lf 1144050653854679160) (lf 86871821664394) (lf 86871821664394)) (node (lf 14027382921) (lf 100059853570102) (lf 14027382921) (lf 14027382921)) (node (lf 127558718603460) (lf 9372063002007264231514) (lf 127558718603460) (lf 127558718603460)) (node (lf 3178821) (lf 855785094605422618) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 855785095679164458) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 14630469676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448525) (lf 1026937269984591930) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262452797646) (lf 738678308946083848) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 253963) (lf 16644104312) (lf 253963) (lf 253963)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1035953265466703936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583272) (lf 936836692819181580) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832447000599) (lf 1080976070084001868) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235326147) (lf 139646432968748) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 9150611997831264501844) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 828747003898052630) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 1026920777310011446) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504007367) (lf 9150666049822886068324) (lf 15504007367) (lf 15504007367)) (node (lf 3178833) (lf 936838893184614436) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 10200743947) (lf 7453376415266868084784) (lf 10000375941)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1026943867054456890) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 6494019600652427411464) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695903) (lf 125353654517804) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 128657893703776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711852185) (lf 8634031101774372962380) (lf 16711852185) (lf 16711852185)) (node (lf 1720444884832141406) (lf 7453277316283856453644) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1253401) (lf 1026938371845161046) (lf 1253401) (lf 1253401)) (node (lf 125908377182403) (lf 1117009263874179116) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 8486511197877514797142) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 7453250300183650320406) (lf 3162411) (lf 3162411))) (node (node (lf 123156108132496) (lf 1053925882802421784) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535388921925) (lf 9371900852629469298742) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257893) (lf 87970326470668) (lf 15638257893) (lf 15638257893)) (node (lf 3391835) (lf 999895885037682736) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13745036271621) (lf 12214255627) (lf 1044949475108126800) (lf 13745036271621)) (node (lf 1450033) (lf 17046683706) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1144046255204073530) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 720657313635139596) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1080963975187660854) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 8634085144969901506636) (lf 122060489244826) (lf 122060489244826)) (node (lf 3482023) (lf 7453160227091591118868) (lf 3482023) (lf 3482023))) (node (node (lf 88520954912905) (lf 1080989262411497479) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630687948871) (lf 1117015860944044076) (lf 56630687948871) (lf 56630687948871)) (node (lf 8634112179769926238370) (lf 8412724223781565628506) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 747685509408800794) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 9150539907251877609496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 8634103147273783115830) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288167125515646877738) (lf 127554087247976) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 828753601907441700) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 891813892429758502) (lf 1138821)) (node (lf 1035927981061849222) (lf 9371972893730832941080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 139646432968762) (lf 14966972615) (lf 14966972615)) (node (lf 17114734823) (lf 6493884492663606050824) (lf 17114734823) (lf 17114734823))) (node (node (lf 42334217707533) (lf 15301640203) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416606373) (lf 136353133035596) (lf 12416606373) (lf 12416606373)) (node (lf 14430134423) (lf 1080981565829988416) (lf 14430134423) (lf 14430134423)) (node (lf 17114800375) (lf 8559964867118130970636) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704458261) (lf 123154631229504) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 136347495383084) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001951) (lf 8265123246295321624660) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 855785094202769428) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 10201022488) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1712325) (lf 981884780365168694) (lf 1712325) (lf 1712325)) (node (lf 127558718357668) (lf 9371972933313251541088) (lf 127558718357668) (lf 127558718357668)) (node (lf 3211591) (lf 7453340374375221149722) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 7453340383171314171946) (lf 2483101701)) (node (lf 26941055131685) (lf 15704342572) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 1144030862041055290) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262184165550) (lf 101165808287752) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 1187979) (lf 17046683659) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 131955757547606) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150809) (lf 1144039658134208576) (lf 14430150809) (lf 14430150809)) (node (lf 16712016057) (lf 7674584201973245181964) (lf 16712016057) (lf 16712016057))) (node (node (lf 87421443301523) (lf 963886877550231636) (lf 87421443301523) (lf 87421443301523)) (node (lf 14161633475) (lf 1008918473160097836) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 9150621005030519259220) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391773) (lf 101165808402454) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 1026904284635430936) (lf 14966595743) (lf 14966595743)) (node (lf 113813212455107) (lf 1144014369366474806) (lf 113813212455107) (lf 113813212455107)) (node (lf 15503777959) (lf 9150666050922397696102) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 101166211137574) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 83571943882776) (lf 891817192172601406) (lf 13221666949)) (node (lf 4228243499) (lf 139650191573046) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1144037459110920250) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 882806691161735176) (lf 958563) (lf 958563))) (node (node (lf 1140957193) (lf 136348770959404) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 126459138850916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2039961) (lf 8043744298613848326220) (lf 2039961) (lf 2039961)) (node (lf 17114783935) (lf 936849886958714892) (lf 17114783935) (lf 17114783935))) (node (node (lf 153933305790472) (lf 1117010364661170262) (lf 153933305790472) (lf 153933305790472)) (node (lf 15369674949) (lf 1035945568885194796) (lf 15369674949) (lf 15369674949)) (node (lf 6913040483) (lf 8855464093750886432854) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 882806692101259286) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 963853888912883736) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 9150548930943806783542) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 87970997559318) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539291) (lf 111063023747146) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188963496369373188) (lf 524295) (lf 8560199081786545356862) (lf 1188963496369373188)) (node (lf 11215908654132681342992) (lf 14630469696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726246480931749908) (lf 1008918473160097856) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1144014369970962486) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 918834384642424876) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321755) (lf 8486529206778466173004) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 747685509006147604) (lf 3211529) (lf 3211529))) (node (node (lf 10268876937) (lf 1117018060974129252) (lf 10268876937) (lf 10268876937)) (node (lf 12027736550504854511622) (lf 1080989262411497516) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 59930162520133) (lf 9150593986731289870426) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522875) (lf 855771900465889306) (lf 3522875) (lf 3522875))) (node (node (lf 15369281699) (lf 8486466127796380549144) (lf 15369281699) (lf 15369281699)) (node (lf 112713499443340) (lf 8855473083357955145782) (lf 112713499443340) (lf 112713499443340)) (node (lf 129207851638955) (lf 101166881873968) (lf 129207851638955) (lf 129207851638955)) (node (lf 3309929) (lf 7453250307880231714852) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 909828290805055524) (lf 155653)) (node (lf 56628540203047) (lf 8265123213309972791320) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 9372026953419035902006) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 104465953677374) (lf 7315742765) (lf 7315742765))) (node (node (lf 684626317392527492) (lf 14228185172) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131953275027600) (lf 16107044928) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295802005) (lf 1144026463994478656) (lf 14295802005) (lf 14295802005)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 125353654517818) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 1080963973643681836) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 8634112166567665778764) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 882793497827508244) (lf 3178765) (lf 3178765))) (node (node (lf 6789122479188201341064) (lf 1144040758518464614) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127008023044291) (lf 1117019159478976556) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 9371972930014716657754) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 828753601236353050) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3449251) (lf 7453340380972290916390) (lf 1597575)) (node (lf 58827831894059) (lf 9372062965723380514840) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192783) (lf 1035940071326974010) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114685671) (lf 7453151213295266594824) (lf 17114685671) (lf 17114685671))) (node (node (lf 918813498284261508) (lf 15436177510) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515685) (lf 125358553464916) (lf 1515685) (lf 1515685)) (node (lf 14430036119) (lf 1080983764853276736) (lf 14430036119) (lf 14430036119)) (node (lf 17114783959) (lf 738678309214519308) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295441557) (lf 136348770959424) (lf 14295441557) (lf 14295441557)) (node (lf 1597507) (lf 119852807749676) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 9371927890719907987540) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326231) (lf 8191210134026410508308) (lf 3326231) (lf 3326231))) (node (node (lf 156136825323532) (lf 119856968712216) (lf 156136825323532) (lf 156136825323532)) (node (lf 1712265) (lf 1116992771199549494) (lf 1712265) (lf 1712265)) (node (lf 13208400238713586335814) (lf 9372026976508780085344) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3162443) (lf 747687708834709540) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 8560199070791429079082) (lf 2483200005)) (node (lf 59926672416781) (lf 12214337590) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556881) (lf 1008926169741606970) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 999887087334047752) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302667) (lf 9328656428) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761433) (lf 1117021358502264896) (lf 1761433) (lf 1761433)) (node (lf 1007675) (lf 6494019602851450667020) (lf 1007675) (lf 1007675))) (node (node (lf 118209782145171) (lf 1026937272601968724) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042021381) (lf 1117004865827602476) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 9372026969911710318676) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 1044923084547358742) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 8855256894083166552088) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 9371864823832450269238) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642343) (lf 9372063014101892137072) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539285) (lf 101166479573034) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 891820490707484740) (lf 188423)) (node (lf 1450159) (lf 14630469690) (lf 1450159) (lf 1450159)) (node (lf 14698602707) (lf 1144039658134208570) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 7453340364479616499720) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 963870384875814966) (lf 5436219409) (lf 5436219409)) (node (lf 34638576115755) (lf 128658296356966) (lf 34638576115755) (lf 34638576115755)) (node (lf 50033349713947) (lf 8486484170782192386124) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 1117012563684425818) (lf 10268893333) (lf 10268893333)) (node (lf 125907840311429) (lf 1053962166686400556) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 9150621006130030886998) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 7453340372176197894166) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 8043699234030272217112) (lf 12013838499) (lf 12013838499)) (node (lf 59928551661581) (lf 8855419040162426601526) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 12349341813) (lf 1925227) (lf 1925227)) (node (lf 3473761) (lf 999903581619077182) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 7453376408669798318116) (lf 286731)) (node (lf 10847144912193109417990) (lf 9371927857734559154200) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448523) (lf 117653516058682) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 127555697860712) (lf 7315693645) (lf 7315693645))) (node (node (lf 352267) (lf 14362001419) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 1053958868151468096) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147447) (lf 720658413146783756) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 136348502523962) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 112155286781996) (lf 140200551833759) (lf 140200551833759)) (node (lf 761933) (lf 8855491109851092566092) (lf 761933) (lf 761933)) (node (lf 3162383) (lf 1044923084413141012) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 1117021359777448042) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637995717) (lf 1117024657037197356) (lf 15637995717) (lf 15637995717)) (node (lf 128108474425509) (lf 9371999951612480929882) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 7453250302382673575962) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7010555475006696325162) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 13690830892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716465226540220432) (lf 1144026463994478650) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17114685615) (lf 7453160220494521352200) (lf 17114685615) (lf 17114685615))) (node (node (lf 253969) (lf 16107233392) (lf 253969) (lf 253969)) (node (lf 101167016476820) (lf 136353669906516) (lf 101167016476820) (lf 101167016476820)) (node (lf 122609976533143) (lf 1053965465221333056) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 855771899526365196) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238247673875) (lf 1008918476045942860) (lf 30238247673875) (lf 30238247673875)) (node (lf 13356277955) (lf 128649974513708) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 9371954912317672259668) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522841) (lf 7674755343157132083220) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 128653061865496) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 963870381587300406) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 8855491123045232099428) (lf 15638257863) (lf 15638257863)) (node (lf 3375437) (lf 882795697656070180) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 1105931) (lf 936849889374634032) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 119858981978166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16174948497) (lf 1080983764853276730) (lf 16174948497) (lf 16174948497)) (node (lf 13577312604388730732592) (lf 7453223270889304653832) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1433735) (lf 119856096297004) (lf 1433735) (lf 1433735)) (node (lf 135802505322647) (lf 139652607492186) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101239449) (lf 8265096220299510841420) (lf 15101239449) (lf 15101239449)) (node (lf 893021) (lf 7674611223571009454092) (lf 893021) (lf 893021))) (node (node (lf 7896026202252887867526) (lf 1117009264881107028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15369543875) (lf 1035944469373550636) (lf 15369543875) (lf 15369543875)) (node (lf 193520556802128) (lf 8855419057754612645974) (lf 193520556802128) (lf 193520556802128)) (node (lf 3260711) (lf 828753600967917590) (lf 3260711) (lf 3260711))) (node (node (lf 88521290481808) (lf 963853888912834584) (lf 88521290481808) (lf 88521290481808)) (node (lf 8634058123378647646346) (lf 8486457137089800208438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1621361844068098148) (lf 666609718516678668) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490135) (lf 891809493980594224) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 1105964) (lf 936859785516154954) (lf 1237127)) (node (lf 12819226791) (lf 15704342586) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1117021358502264890) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 7674755336560062316552) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 1026920779659116598) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 131957099724906) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066955) (lf 9371927886321861476428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 8560226075896518934540) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 1080987065200279648) (lf 101715094462601) (lf 101715094462601)) (node (lf 47834057990211) (lf 1026943867054456876) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007331) (lf 9150666042126304673878) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 7674755344256643710998) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 9150503878454858579992) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 9150593966940080570422) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355992207901063921738) (lf 111061412831306) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3391845) (lf 936857584882286662) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 7453277330577507614758) (lf 548899)) (node (lf 127005875364007) (lf 8634103130781108699160) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 126450682822714) (lf 13893198023) (lf 13893198023)) (node (lf 17114734827) (lf 720652915320127496) (lf 17114734827) (lf 17114734827))) (node (node (lf 1400971) (lf 15033171979) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 1026938369496236096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 116557561364544) (lf 14161240211) (lf 14161240211)) (node (lf 139650795946142) (lf 125351036928044) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332690034719) (lf 8486466160781729382484) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293455) (lf 828755799856988180) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 1144050654123114616) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1908935) (lf 918834384642457654) (lf 1908935) (lf 1908935)) (node (lf 127558718603428) (lf 8634103170363527299168) (lf 127558718603428) (lf 127558718603428)) (node (lf 3195205) (lf 909828290133966874) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3416479) (lf 909828291207708714) (lf 1089541)) (node (lf 128654538793098) (lf 15033172012) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085573325) (lf 1053958868151468090) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262452797614) (lf 747685508200841224) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 647199) (lf 16643981323) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 125358687682646) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101255893) (lf 1053967664244621376) (lf 15101255893) (lf 15101255893)) (node (lf 1693419988264583272) (lf 1044923083876270092) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84022336846697872777953286) (lf 1117004866834595916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 954875276826345516) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 9371972926716181774420) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277083) (lf 7453178242589612261398) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 83567179038744) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 1035927976698970166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007335) (lf 9372063007504822370404) (lf 15504007335) (lf 15504007335)) (node (lf 3211601) (lf 999889287967916068) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 10201686040) (lf 8191264192615101841456) (lf 11074117765)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1053965465221333050) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 7453250292487068925960) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695919) (lf 126453166161964) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040033) (lf 8855392030659290234956) (lf 2040033) (lf 2040033)) (node (lf 1720444884832141374) (lf 8560081960708442816524) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 13745439023113) (lf 1026938372113596502) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295867589) (lf 1144030862041055276) (lf 14295867589) (lf 14295867589)) (node (lf 15101206689) (lf 8855446079352376918102) (lf 15101206689) (lf 15101206689)) (node (lf 3195179) (lf 8560054944608236683286) (lf 3195179) (lf 3195179))) (node (node (lf 1008894837821472912) (lf 1080947480969297944) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928820162635) (lf 8412679167994082541622) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803303) (lf 855760903269236748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440987) (lf 1044931881311469616) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9739988966106397196292) (lf 12214951990) (lf 7453367415764194721854) (lf 9739988966106397196292)) (node (lf 35737416622125) (lf 13690830912) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 1144050653250650170) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1080963975456096310) (lf 14027071633) (lf 14027071633)) (node (lf 35738356244535) (lf 139654620758136) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489179290) (lf 8855446073854818779212) (lf 122060489179290) (lf 122060489179290)) (node (lf 3514795) (lf 720660612706942996) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349909) (lf 1080989263955099748) (lf 101715631349909) (lf 101715631349909)) (node (lf 12027664488512300269574) (lf 1144037459110920236) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 8486511200076538052698) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 765699907918315546) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 8043744270026546003992) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 8855464076158700388406) (lf 114362968260804) (lf 114362968260804)) (node (lf 15772442827) (lf 101166210834470) (lf 15772442827) (lf 15772442827)) (node (lf 3539301) (lf 7453232293481722200100) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 909828290939273254) (lf 1204357)) (node (lf 1035927981531652230) (lf 9150620972045170425880) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695943) (lf 954875276826345530) (lf 1695943) (lf 1695943)) (node (lf 16175128783) (lf 7231754255613330292744) (lf 16175128783) (lf 16175128783))) (node (node (lf 5167751181) (lf 15301959780) (lf 5167751181) (lf 5167751181)) (node (lf 12416606357) (lf 139651667968076) (lf 12416606357) (lf 12416606357)) (node (lf 14967038151) (lf 1117010363385823296) (lf 14967038151) (lf 14967038151)) (node (lf 16712130791) (lf 720660612170072076) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 125353654517824) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 21475369022) (lf 139646432919596) (lf 21475369022) (lf 21475369022)) (node (lf 52232909938767) (lf 8412697198885266473044) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 909828289731313684) (lf 3211543) (lf 3211543))) (node (node (lf 1812111373) (lf 10201071640) (lf 1812111373) (lf 1812111373)) (node (lf 14027366537) (lf 1008906378532044854) (lf 14027366537) (lf 14027366537)) (node (lf 1892455) (lf 9150621011627589025888) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 8191210137324945391642) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 7453367404769078444074) (lf 4630585349)) (node (lf 26941055131661) (lf 16107044908) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 981902372551442490) (lf 15101206733) (lf 15101206733)) (node (lf 1144042963649282222) (lf 855771899257929736) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 1187975) (lf 17046790270) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 136353804124246) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843415) (lf 1080990361923141696) (lf 1843415) (lf 1843415)) (node (lf 136905708339384) (lf 8560027917512914272268) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 100615582834835) (lf 963886877818667092) (lf 100615582834835) (lf 100615582834835)) (node (lf 15235375299) (lf 1026932871938015276) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161194654) (lf 9371981933915436531796) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3440925) (lf 855771900197453846) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 1053925882802307096) (lf 10671579287) (lf 10671579287)) (node (lf 120410416455883) (lf 7822338321638029361206) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076843046387410583718) (lf 9372063008604333998182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391829) (lf 891803996422455334) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 83571943931928) (lf 909831590682116158) (lf 13221798021)) (node (lf 4228243495) (lf 524346) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1035953265466703930) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 891813890416492552) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 139646432804875) (lf 3288473613) (lf 3288473613)) (node (lf 12416639129) (lf 128658162139236) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867253227672) (lf 8855401037858544992332) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204310257855) (lf 1044936278015803404) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 153933305774088) (lf 1144031962157006934) (lf 153933305774088) (lf 153933305774088)) (node (lf 14295801989) (lf 1080981565829988396) (lf 14295801989) (lf 14295801989)) (node (lf 7181475939) (lf 9150611998930776129622) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 891813891356016662) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 981868287690801176) (lf 2885984291) (lf 2885984291)) (node (lf 59928551710733) (lf 9371909859828724056118) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145189) (lf 101165137092630) (lf 16175145189) (lf 16175145189)) (node (lf 3277151) (lf 114361558630480) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1188963496839159814) (lf 1105984) (lf 7674755370644922777670) (lf 1188963496839159814)) (node (lf 11216124826914795126800) (lf 15033172032) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308438262509764628) (lf 1026932871938015296) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135255098540210) (lf 828743704692031500) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675923) (lf 9328656442) (lf 1543675923) (lf 1543675923)) (node (lf 35738356211743) (lf 981884780365135916) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241869909) (lf 8634103159368411021388) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 765699907515662356) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349897) (lf 1117018061242564708) (lf 101715631349897) (lf 101715631349897)) (node (lf 98531217821735768159698950) (lf 1117018059967332396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930430971973) (lf 9371954915616207143002) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211583) (lf 891800697484918810) (lf 3211583) (lf 3211583))) (node (node (lf 15369281669) (lf 8634040080386325397528) (lf 15369281669) (lf 15369281669)) (node (lf 114362968211596) (lf 9150620988537844842550) (lf 114362968211596) (lf 114362968211596)) (node (lf 129207784521898) (lf 101166881923120) (lf 129207784521898) (lf 129207784521898)) (node (lf 3342697) (lf 8560054952304818077732) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 936849888569327652) (lf 286725)) (node (lf 10846928735012479320070) (lf 8412697165899917639704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 9372062982216054931510) (lf 5302214727) (lf 5302214727)) (node (lf 7584194661) (lf 107764488560708) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 14227767307) (lf 1138699) (lf 1138699)) (node (lf 131953275027600) (lf 16643981376) (lf 131953275027600) (lf 131953275027600)) (node (lf 117112082825364) (lf 981901273039798336) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523817079) (lf 7674512144379207122956) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 126453166161978) (lf 10403094675) (lf 10403094675)) (node (lf 96111964126363120197550110) (lf 1116992771199516716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794717) (lf 8855473095452583051340) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 891800697082265620) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1080992562489983082) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 1080992560946429996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 9150621008329054142554) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 7453232287984164061210) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3473785) (lf 7674755353052736733222) (lf 1204363)) (node (lf 58827831861283) (lf 12214255660) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192781) (lf 1053954470104891450) (lf 62128917192781) (lf 62128917192781)) (node (lf 15772475599) (lf 720658412878348296) (lf 15772475599) (lf 15772475599))) (node (node (lf 112159850864778) (lf 15704580202) (lf 112159850864778) (lf 112159850864778)) (node (lf 1515669) (lf 126458065109076) (lf 1515669) (lf 1515669)) (node (lf 16577650839) (lf 1117012562409111616) (lf 16577650839) (lf 16577650839)) (node (lf 17114783927) (lf 747685508469276684) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295408773) (lf 139647305891904) (lf 14295408773) (lf 14295408773)) (node (lf 4765294659) (lf 123151745286188) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 8412724220483030745172) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408153) (lf 7453367392674450538516) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (node (lf 15638077577) (lf 1144014369366425654) (lf 15638077577) (lf 15638077577)) (node (lf 13208400238713586335782) (lf 9372063005305799114848) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3195211) (lf 765702107344224292) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 8560226092389193351210) (lf 4630683653)) (node (lf 59926403915789) (lf 112162400469046) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178579089) (lf 1026940568519524410) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 1044923083607834632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433739) (lf 116553870049291) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 128657491050586) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711868569) (lf 1117024657037197376) (lf 16711868569) (lf 16711868569)) (node (lf 1007725) (lf 828755799320117260) (lf 1007725) (lf 1007725))) (node (node (lf 118209782210711) (lf 1035944471588290644) (lf 118209782210711) (lf 118209782210711)) (node (lf 11953868503918561476612) (lf 1144026463994478636) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457348688) (lf 8265123247394833252438) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 6272631657866327261206) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 9150404799263056248856) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 8043735279319965663286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642341) (lf 87970058035208) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359063) (lf 909820593955225642) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 1080947482781679640) (lf 936856486981271620) (lf 319495)) (node (lf 11745452199) (lf 15033172026) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1080990361923141690) (lf 14430134467) (lf 14430134467)) (node (lf 1007715) (lf 7453367386077380771848) (lf 1007715) (lf 1007715))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 131956831289446) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 8634058123372137234508) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 7453376395475658784780) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 1026943869671735392) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377182341) (lf 1080983764853276716) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 9371981935014948159574) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 7453367393773962166294) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 8412634115505134338072) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947140) (lf 9371927874227233570870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930565173291) (lf 12349341819) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490145) (lf 1044939577892864062) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3506545) (lf 828755801064947750) (lf 548875)) (node (lf 88859811120685952352403462) (lf 8412724187497681911832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 119852807749690) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 999903578733396030) (lf 7315693613) (lf 7315693613))) (node (node (lf 614411) (lf 14362435670) (lf 614411) (lf 614411)) (node (lf 1499315) (lf 119860458373196) (lf 1499315) (lf 1499315)) (node (lf 52232641372183) (lf 1117009263874179136) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 6051207673089068548108) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 136348770959418) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 116553870164012) (lf 105015575691422) (lf 105015575691422)) (node (lf 1826911) (lf 9150639015030982262860) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 7453223277486374420500) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 1144042957541720170) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277897) (lf 1144046255204073516) (lf 13356277897) (lf 13356277897)) (node (lf 125909316706469) (lf 9150666044325327929434) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 828759098794573850) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3219847) (lf 7453277332776530870314) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 14227767340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078771728) (lf 981901273039798330) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114652879) (lf 720660611901636616) (lf 17114652879) (lf 17114652879))) (node (node (lf 385041) (lf 16107044875) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 1117015860944044096) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957162926262) (lf 891800696545394700) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30238650343447) (lf 1026932874555457612) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624713411) (lf 131948912050220) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862815) (lf 8634103163766457532500) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162395) (lf 8191264177221939052564) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 131951596797976) (lf 4228112407) (lf 4228112407)) (node (lf 58829174317131) (lf 981884780365217846) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257831) (lf 9150639028225121796196) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 891802896910827556) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 117656804573195) (lf 1044936280431722544) (lf 11074084997)) (node (lf 11068532859376786243596) (lf 123157516910646) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353681) (lf 1117012562409111610) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145169) (lf 828753600028393480) (lf 16175145169) (lf 16175145169))) (node (node (lf 1695879) (lf 123151745122315) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 125359358771296) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040021) (lf 8412670172889455689804) (lf 2040021) (lf 2040021)) (node (lf 1711434936395595868) (lf 8560054939110678544396) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7896026205551489900678) (lf 1117009265149542484) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 117111747289283) (lf 1053958868151468076) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321425) (lf 9150566962934502342742) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 7453232285785140805654) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821472912) (lf 981868287690752024) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478159274122) (lf 8855392018564662329398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404901) (lf 666609718919331852) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539287) (lf 909823892490108976) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1368199) (lf 1138732) (lf 1044946176573243466) (lf 1368199)) (node (lf 1433767) (lf 16107044922) (lf 1433767) (lf 1433767)) (node (lf 8043744303020015894674) (lf 1144042956669141050) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 5534689831825006821388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715081) (lf 1026920779927552054) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957843482) (lf 136355146301546) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245001371) (lf 8412724216084984234060) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 720658413683654676) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 1053967666190827620) (lf 10268893321) (lf 10268893321)) (node (lf 56630151012419) (lf 1053965465221333036) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442819) (lf 9372026971011221946454) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 8191264178321450680342) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 9371864807339775852568) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 9371954895824997842998) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355992207901063921706) (lf 114359947714640) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3424613) (lf 936859783905542218) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 855785095410728998) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 8855464059666025971736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 128649974513722) (lf 14966972619) (lf 14966972619)) (node (lf 16175161551) (lf 6051162634893771505672) (lf 16175161551) (lf 16175161551))) (node (node (lf 1663115) (lf 15033524320) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 128656551526476) (lf 12282388627) (lf 12282388627)) (node (lf 14967038163) (lf 1035945568885194816) (lf 14967038163) (lf 14967038163)) (node (lf 7986798647) (lf 7453160222693544607756) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 117656804573248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019320927797406) (lf 128649974464556) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690001999) (lf 8855401042256591503444) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326223) (lf 7453250299084138692628) (lf 3326223) (lf 3326223))) (node (node (lf 119857371897994) (lf 10200907800) (lf 119857371897994) (lf 119857371897994)) (node (lf 1630345) (lf 954863182198292534) (lf 1630345) (lf 1630345)) (node (lf 1044961022799544484) (lf 8855464099248444571744) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227973) (lf 936849887898239002) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3441021) (lf 936849888971980842) (lf 872488965)) (node (lf 128654337392778) (lf 15301640236) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101206735) (lf 1080980466318344250) (lf 15101206735) (lf 15101206735)) (node (lf 1080992568866095278) (lf 765699906710355976) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 647215) (lf 16644137080) (lf 647215) (lf 647215)) (node (lf 11437512784544503578646) (lf 126458199326806) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761493) (lf 1080989262411497536) (lf 1761493) (lf 1761493)) (node (lf 206716307161204) (lf 7010501415318493364236) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517438318590189256710) (lf 1117004867103031372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 963882476215304236) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 8634112170965712289876) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293467) (lf 747685509140365334) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 918817891967926296) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 1080963973643763766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 8855491124144743727206) (lf 16577781959) (lf 16577781959)) (node (lf 3244369) (lf 1044925284241702948) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 83565836697611) (lf 8560226095687728234544) (lf 13221601413)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1080987063388209210) (lf 6107603027) (lf 6107603027)) (node (lf 132506722107568) (lf 7453277314084833198088) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 7600842271574581133446) (lf 128652189450284) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 136354475212896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843353) (lf 9150539935839179931724) (lf 1843353) (lf 1843353)) (node (lf 14093884496544902398014) (lf 855785093665898508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 153933305790484) (lf 1080981567373705302) (lf 153933305790484) (lf 153933305790484)) (node (lf 15369609413) (lf 981902372551442476) (lf 15369609413) (lf 15369609413)) (node (lf 123709957996704) (lf 9150593984532266614870) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244331) (lf 7453277321781414592534) (lf 3244331) (lf 3244331))) (node (node (lf 123156108083344) (lf 1116976278525132824) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388921869) (lf 8486466144289054965814) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145191) (lf 1044912087619141644) (lf 16175145191) (lf 16175145191)) (node (lf 3473755) (lf 104465953980478) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9739988966106397196292) (lf 475147) (lf 7453376422963449479230) (lf 9739988966106397196292)) (node (lf 35737416605713) (lf 14227767360) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308438262509879316) (lf 954875276826345536) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 1116992772206690358) (lf 14027202705) (lf 14027202705)) (node (lf 35738356244527) (lf 100059450884140) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410617757850) (lf 9150593979034708475980) (lf 120410617757850) (lf 120410617757850)) (node (lf 3383707) (lf 7453178241490100633620) (lf 3383707) (lf 3383707))) (node (node (lf 10805780629) (lf 1080989262411497483) (lf 10805780629) (lf 10805780629)) (node (lf 12027736546106338197510) (lf 1035953265466703916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930430972003) (lf 8634085152666482901082) (lf 59930430972003) (lf 59930430972003)) (node (lf 3473723) (lf 792721505682587674) (lf 3473723) (lf 3473723))) (node (node (lf 1315075282931302404) (lf 8265105198911463276568) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 936861435992506508) (lf 9150611981338590085174) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772442795) (lf 909818392448942118) (lf 15772442795) (lf 15772442795)) (node (lf 3457383) (lf 828755800930730020) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 936849888703545382) (lf 1335429)) (node (lf 8486322024707295297670) (lf 8855491081263790243864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1827023) (lf 981896874993221690) (lf 1827023) (lf 1827023)) (node (lf 16175128751) (lf 7453115184498247565320) (lf 16175128751) (lf 16175128751))) (node (node (lf 81000834017446539126980612) (lf 15435874311) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466533) (lf 117661971955796) (lf 1466533) (lf 1466533)) (node (lf 16577716439) (lf 1144031961552699456) (lf 16577716439) (lf 16577716439)) (node (lf 16712130775) (lf 6272586616372495335436) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876947) (lf 126453166161984) (lf 10268876947) (lf 10268876947)) (node (lf 175926223028272) (lf 112155286831148) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451415) (lf 8486484175180238897236) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 936849887495585812) (lf 3227927) (lf 3227927))) (node (node (lf 6241345549) (lf 112160387203096) (lf 6241345549) (lf 6241345549)) (node (lf 1908933) (lf 1026920777309962294) (lf 1908933) (lf 1908933)) (node (lf 57731273252903) (lf 9371981940512506298464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 7453376403172240179226) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 7453376411968333201450) (lf 1409392645)) (node (lf 59926672416811) (lf 16643981356) (lf 59926672416811) (lf 59926672416811)) (node (lf 16174948557) (lf 1080981565829988410) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 882793497022201864) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 100064886702124) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 139652339056726) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950551) (lf 1117019159478976576) (lf 16711950551) (lf 16711950551)) (node (lf 1040507) (lf 828753600296828940) (lf 1040507) (lf 1040507))) (node (node (lf 100615985504407) (lf 981901276328181844) (lf 100615985504407) (lf 100615985504407)) (node (lf 1613893) (lf 1035940071326973996) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 8855491114249139077204) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490077) (lf 891800697216483350) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 1080947480969183256) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 8043699250522946633782) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908841) (lf 9150666053121420951658) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 909818394931970086) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 954846692946640920) (lf 936853188446388286) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 13690830906) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1053967664244621370) (lf 14698586323) (lf 14698586323)) (node (lf 1007735) (lf 909828288926007304) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 139647305891884) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 131956697071716) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 9150548943038434689100) (lf 1794139) (lf 1794139)) (node (lf 17114587327) (lf 7453340366678639755276) (lf 17114587327) (lf 17114587327))) (node (node (lf 88520954929301) (lf 1008926172627337306) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369543813) (lf 1117010363385823276) (lf 15369543813) (lf 15369543813)) (node (lf 7181492323) (lf 9371972927815693402198) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 909828289865531414) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 1026904284635594776) (lf 2886000675) (lf 2886000675)) (node (lf 59928820162629) (lf 8265123229802647207990) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016101) (lf 91270203531302) (lf 16712016101) (lf 16712016101)) (node (lf 3318163) (lf 122058140024926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907717) (lf 524299) (lf 8191264204709729747014) (lf 9731907717)) (node (lf 11879694480) (lf 15301640256) (lf 11879694480) (lf 11879694480)) (node (lf 14295916741) (lf 1035940071326974016) (lf 14295916741) (lf 14295916741)) (node (lf 991349) (lf 7010429357724455305228) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 112159514787898) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 1008906378532012076) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869901) (lf 8855464088253328293964) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 792721505279934484) (lf 3260681) (lf 3260681))) (node (node (lf 10805780617) (lf 1144039659006836836) (lf 10805780617) (lf 10805780617)) (node (lf 15503777987) (lf 1144039658134208556) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 8486529214475047567450) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 909815095994433562) (lf 3277119) (lf 3277119))) (node (node (lf 125355399856260) (lf 8855401009271242670104) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 9371981917422762115126) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 855780694075883568) (lf 7584194667) (lf 7584194667)) (node (lf 3359083) (lf 7010555471708161441828) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 7453340379872779288612) (lf 548869)) (node (lf 10847144907794593103878) (lf 8855419023669752184856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 112155286831162) (lf 6375989323) (lf 6375989323)) (node (lf 7584194637) (lf 111063023394890) (lf 7584194637) (lf 7584194637))) (node (node (lf 106507) (lf 14228217940) (lf 106507) (lf 106507)) (node (lf 16107577488) (lf 17046683712) (lf 16107577488) (lf 16107577488)) (node (lf 1761367) (lf 1008922871206674496) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 128652189450298) (lf 12013707411) (lf 12013707411)) (node (lf 96114251522628260181950494) (lf 1144014369366392876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241820749) (lf 9150621000632472748108) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 909815095591780372) (lf 3244301) (lf 3244301))) (node (node (lf 3959676955) (lf 1080992562758418538) (lf 3959676955) (lf 3959676955)) (node (lf 14027382981) (lf 1117021358502264876) (lf 14027382981) (lf 14027382981)) (node (lf 107598678076773038304034852) (lf 8855491117547673960538) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 6494019610548032061466) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3506553) (lf 8191264187117543702566) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 475180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192721) (lf 1080976068271767610) (lf 62128917192721) (lf 62128917192721)) (node (lf 15772475567) (lf 828744803935240200) (lf 15772475567) (lf 15772475567))) (node (node (lf 112159649513604) (lf 15704612970) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416491669) (lf 128657088397396) (lf 12416491669) (lf 12416491669)) (node (lf 122609976631447) (lf 1144034160575987776) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 765699906978791436) (lf 16577781975) (lf 16577781975))) (node (node (lf 954846693886673028) (lf 954875280517398604) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033730115) (lf 125351036977196) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862875) (lf 8634085149367948017748) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424537) (lf 7674728321559367811092) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 125354526933016) (lf 2080595991) (lf 2080595991)) (node (lf 1908873) (lf 918834384642506806) (lf 1908873) (lf 1908873)) (node (lf 15638257891) (lf 8855473108646722584676) (lf 15638257891) (lf 15638257891)) (node (lf 3244363) (lf 792723705108496420) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 855785096081817648) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 116560447045686) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16175079633) (lf 1035947767908483130) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792527921232) (lf 6272631650169745866760) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1695883) (lf 116557561364524) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 131956025983066) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843413) (lf 1144050653250650176) (lf 1843413) (lf 1843413)) (node (lf 1007709) (lf 7010528436916257636364) (lf 1007709) (lf 1007709))) (node (node (lf 6715326495144419672198) (lf 1080980467862077524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11953940561512599404548) (lf 981901273039798316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 193520556818524) (lf 8412697199984778100822) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211559) (lf 6493992586751244533782) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627843104918) (lf 83567179153432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634004080183119200394) (lf 8265096208204882935862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621357445551800420) (lf 909801899371872264) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408215) (lf 101166882226224) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 1116976279532273688) (lf 936857586492899398) (lf 581639)) (node (lf 12819226795) (lf 15301640250) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 1117019159478976570) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 7674728314962298044424) (lf 1007699) (lf 1007699))) (node (node (lf 10805715085) (lf 1008906381149601846) (lf 10805715085) (lf 10805715085)) (node (lf 32439015923739) (lf 136354877866086) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 8855419052257054507084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 7674755338759085572108) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349911) (lf 1035951068926492768) (lf 101715631349911) (lf 101715631349911)) (node (lf 8412670172895966150788) (lf 1117012562409111596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772475619) (lf 8855491115348650704982) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 7674728322658879438870) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 8633995044390051610648) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 8412724203990356328502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564976683) (lf 108862389575750) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 909834887606386756) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 7453250308979743342630) (lf 286739)) (node (lf 100617059360931) (lf 8855446045267516456984) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966989007) (lf 123151745286202) (lf 14966989007) (lf 14966989007)) (node (lf 7315497005) (lf 1044939575409836094) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155211) (lf 14630871130) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 123158993305676) (lf 1466531) (lf 1466531)) (node (lf 65427317907479) (lf 1144030862041055296) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800663) (lf 6272568601973985820684) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 139647305891898) (lf 14161207443) (lf 14161207443)) (node (lf 139650796011694) (lf 117653516009516) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332690034775) (lf 9371999943915899535436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 828753600833699860) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 1144046256076603504) (lf 120407194820755) (lf 120407194820755)) (node (lf 1712327) (lf 1144050653250650156) (lf 1712327) (lf 1712327)) (node (lf 128108474179749) (lf 9372026973210245202010) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 7453277323980437848090) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3375485) (lf 8560081977201117233194) (lf 1597603)) (node (lf 95668988559498) (lf 14362001452) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396716473473078755344) (lf 1008922871206674490) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114652847) (lf 7453178234893030866952) (lf 17114652847) (lf 17114652847))) (node (node (lf 647185) (lf 16107266160) (lf 647185) (lf 647185)) (node (lf 34638307680295) (lf 119861129461846) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 1144037459110920256) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 909815095054909452) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 1053954472319729740) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161584323) (lf 136347495432236) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612375) (lf 8855464092651374805076) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195163) (lf 720660612841160726) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (node (lf 58829040083011) (lf 1008906378532094006) (lf 58829040083011) (lf 58829040083011)) (node (lf 128108608413863) (lf 9371999957110039068772) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490125) (lf 909817295420342308) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 10201653272) (lf 7453340386469849055280) (lf 13221568645)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 1144034160575987770) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175145137) (lf 7453232278088559411208) (lf 16175145137) (lf 16175145137))) (node (node (lf 1433759) (lf 123154631229484) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 126458870415456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745049) (lf 8486457149184428113996) (lf 1745049) (lf 1745049)) (node (lf 2089087) (lf 7010555458514021908492) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551422750854) (lf 1008923973335646294) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840311491) (lf 1080980466318344236) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321377) (lf 8412724221582542372950) (lf 15101321377) (lf 15101321377)) (node (lf 3326247) (lf 6494019608349008805910) (lf 3326247) (lf 3326247))) (node (node (lf 123156108132504) (lf 1026904284635545624) (lf 123156108132504) (lf 123156108132504)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 87970326421516) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 936845490254381104) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 999913478834339920) (lf 1630343)) (node (lf 1564847) (lf 16643981370) (lf 1564847) (lf 1564847)) (node (lf 1744981) (lf 1117024657037197370) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 1035927978913873974) (lf 11879456905) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 136355548954736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244874) (lf 8486511192379956658252) (lf 122060489244874) (lf 122060489244874)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251))) (node (node (lf 12416393367) (lf 1053967666459263076) (lf 12416393367) (lf 12416393367)) (node (lf 56630687883331) (lf 1080987063388209196) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442787) (lf 9372062999808240975958) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 738678310154043418) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 8043735262827291246616) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 8486529194683838267446) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992207901063725098) (lf 127554087198824) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3457381) (lf 999910178688843850) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 882806693175001126) (lf 1106053)) (node (lf 1035923583015338118) (lf 9150611964845915668504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 136347495432250) (lf 1695947) (lf 1695947)) (node (lf 16175161519) (lf 6272523563778688778248) (lf 16175161519) (lf 16175161519))) (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 131955086458956) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 1053959967663112256) (lf 14430134471) (lf 14430134471)) (node (lf 7986667575) (lf 7674521151578461880332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 119856096297024) (lf 1220629) (lf 1220629)) (node (lf 1144019320927797406) (lf 131948912001068) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701911) (lf 9150548947436481200212) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 7453277320681902964756) (lf 3195157) (lf 3195157))) (node (node (lf 119857170497674) (lf 100065759117336) (lf 119857170497674) (lf 119857170497674)) (node (lf 15637995657) (lf 963870381587251254) (lf 15637995657) (lf 15637995657)) (node (lf 125909249589412) (lf 9150612004428334268512) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162439) (lf 1044936278955327514) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1044936280029069354) (lf 1409359877)) (node (lf 1053937981793255562) (lf 15435874348) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174948559) (lf 1117009263874179130) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262452601006) (lf 792721504474628104) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 81605370723245044590002182) (lf 17046757502) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 128657222615126) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711868629) (lf 1117018059967332416) (lf 16711868629) (lf 16711868629)) (node (lf 206716307144808) (lf 7453223273088327909388) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 84023517546408279781031942) (lf 1144026464867303500) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235342531) (lf 981896874993221676) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194702) (lf 8855473099850629562452) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3375389) (lf 792721505414152214) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 1008889885857513496) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385788735498) (lf 1116992771199598646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 9150639029324633423974) (lf 16577781927) (lf 16577781927)) (node (lf 3342673) (lf 765703206855852070) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 819738704125280280) (lf 882809992917844030) (lf 11074183301)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 1117015860944044090) (lf 5704933443) (lf 5704933443)) (node (lf 974965) (lf 855785093397463048) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 131950724382764) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950489) (lf 9371900864724097204300) (lf 16711950489) (lf 16711950489)) (node (lf 17114783967) (lf 909828289194442764) (lf 17114783967) (lf 17114783967))) (node (node (lf 1261021641035644936) (lf 1117010364392734806) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13758931077) (lf 1026938369496236076) (lf 13758931077) (lf 13758931077)) (node (lf 1859683) (lf 8486529212276024311894) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 855785094336987158) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 918817891968090136) (lf 1335331) (lf 1335331)) (node (lf 59928551710789) (lf 8855401025763917086774) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016103) (lf 87970997510166) (lf 16712016103) (lf 16712016103)) (node (lf 3490139) (lf 108864000491590) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188959098322862084) (lf 1138746) (lf 7674755366246876266558) (lf 1188959098322862084)) (node (lf 62126769446957) (lf 14362001472) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 981896874993221696) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 1116992772475125814) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823350956091) (lf 100059853537324) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 9371954907919625748556) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 738678309751390228) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 1080989264223535204) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736550504384708614) (lf 1053967664244621356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731139264581) (lf 8855446081551400173658) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506491) (lf 101165808435226) (lf 3506491) (lf 3506491))) (node (node (lf 10773348923200854310916) (lf 8412679151501408124952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362968260748) (lf 9371972910223507357750) (lf 114362968260748) (lf 114362968260748)) (node (lf 15772246187) (lf 855777395541000234) (lf 15772246187) (lf 15772246187)) (node (lf 3178857) (lf 7010528450110397169700) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 999900283486847014) (lf 1597573)) (node (lf 1400875) (lf 9150638986443679940632) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1008918473160097850) (lf 1712209) (lf 1712209)) (node (lf 17114734799) (lf 7674476113383164837896) (lf 17114734799) (lf 17114734799))) (node (node (lf 112709673787525) (lf 15436144742) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466517) (lf 119860995244116) (lf 1466517) (lf 1466517)) (node (lf 14967038103) (lf 1008926169741606976) (lf 14967038103) (lf 14967038103)) (node (lf 16712130743) (lf 7453178237092054122508) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 128652189450304) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028272) (lf 116553870213164) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451407) (lf 8855419056655101018196) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 1044936278552674324) (lf 3277079) (lf 3277079))) (node (node (lf 156136825372692) (lf 116558433779736) (lf 156136825372692) (lf 156136825372692)) (node (lf 1613961) (lf 1035927976698921014) (lf 1613961) (lf 1613961)) (node (lf 56631493189671) (lf 9150639026026098540640) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 7674755346455666966554) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 7674755355251759988778) (lf 2483134469)) (node (lf 24741897609229) (lf 17046683692) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 1117010363385823290) (lf 14027432081) (lf 14027432081)) (node (lf 62129722695761) (lf 891800696276959240) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1433745) (lf 3892674571) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255833) (lf 1144040757645852736) (lf 15101255833) (lf 15101255833)) (node (lf 1007723) (lf 7453232280287582666764) (lf 1007723) (lf 1007723))) (node (node (lf 118209782161559) (lf 1008922874092453972) (lf 118209782161559) (lf 118209782161559)) (node (lf 55531042021443) (lf 1053954470104891436) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371954918370892693662) (lf 9150639019429028773972) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178789) (lf 909815095725998102) (lf 3178789) (lf 3178789))) (node (node (lf 14966579355) (lf 1116976278525018136) (lf 14966579355) (lf 14966579355)) (node (lf 129206375243971) (lf 8486421108292781178934) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243941) (lf 9372026982006338224234) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473749) (lf 1044926383753330726) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 963853892201398296) (lf 999903583229689918) (lf 1105927)) (node (lf 11879702695) (lf 14227767354) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1080989262411497530) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 936849886690279432) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 3288473609) (lf 3288473609)) (node (lf 16711622809) (lf 136354743648356) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 8265123241897275113548) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204243140798) (lf 7674701295563557027852) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84122774184073) (lf 1026940571136852058) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377247941) (lf 1144031961552699436) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 8634112172065223917654) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 936849887629803542) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 1116976278525181976) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 8412697182392592056374) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081641) (lf 96767761621040) (lf 16712081641) (lf 16712081641)) (node (lf 3408225) (lf 127555698163816) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10268778629) (lf 1138752) (lf 8191291228506517274698) (lf 10268778629)) (node (lf 16107577518) (lf 15435874368) (lf 16107577518) (lf 16107577518)) (node (lf 14295916693) (lf 1053954470104891456) (lf 14295916693) (lf 14295916693)) (node (lf 958565) (lf 7231790286609372577804) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 119856096297018) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956079) (lf 1026920777309929516) (lf 69823350956079) (lf 69823350956079)) (node (lf 761947) (lf 9150611993433217990732) (lf 761947) (lf 761947)) (node (lf 3293449) (lf 101165808386068) (lf 3293449) (lf 3293449))) (node (node (lf 12416458905) (lf 1053968765970890854) (lf 12416458905) (lf 12416458905)) (node (lf 15503843527) (lf 1053968763756265516) (lf 15503843527) (lf 15503843527)) (node (lf 59930162274341) (lf 8855464095949909688410) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 936836693758705690) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 8855491097756464660534) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 1044931878828441648) (lf 7315742821) (lf 7315742821)) (node (lf 3391851) (lf 8560081973902582349860) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p35263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e643d2c82d0f494796049825d01a90f2604a83c8a3c703a406a51e180c202dc385882b0dee01dc0029126a2a702dc8a98134a3bf0b1c18b43cd812a0f328eec06d04be03528ecc1a9011247628edc2b1001d476607f82b122f1475e01a809ca3ab45ec3aa46e981be101437451d387fe01841948374a3a3037c204859d0dd11c3e38780b6a39f1ec4215470f8e1e47368bd80768e2b1c5405b51cba2f61ed2374c0610dd1472638580b6a24f449c10351c1a38202da408c833102219b2520c2f71481471e030803900e51d968bd8764a38b0b6c169513380c200ec03a400f80c2456c3ee874d040a003c0029132a2b7018437f872122b545468a8820aa3870bdc5cc51c18e221df6402877c8ca7194c1405137802a02dc89b86e4a37f1f743ac4237812608da8dec2630c7546ee03581c3093e05223cac81b0f2946e608191868f431e043d051b78c9e0a1239ac7dd0e6946d638680b6a15b02dc21490ad0e1546ce8ce8320a28b077c8a251b1a2f61c1a8d7c0ff0265089e1728226a35b13e422c850f09cd46ae2878d98a23b01b488e51a98116089a8cac67d2329469e17b8318a34b21043b8c8330ee1468e4028756a34303a413e519f811e03a48b5519d90421e1a8cdc25f04291ace35991998d9a207c41988308d6b19f422a84fb0d691bce37987c0a23b097c88e5197a1b6151a8cac6850d65443642087d190661f42868d1550ea91dbe3b7883f2219208641188208f971c4c05b47bb8f961f9c422475190661eea13cc75121a209e28c9c1dd22d345a489246f586321bd43b746d58d1e145c36a51918b82427a8c7c0e7229520f641f883d2211463607681650105462e20880d4a313107429e46ed81ca1bb288fc0bd0186447a8c3c06b03820af40a3417b82f6461607681caa22705ec8895183816e44dc3a9518190561d428bfc0e5010545f640d8748a2f7206c37d517180ca45c28bcc063016e454c09b5177907e1dba8bac0f322e7154c0e951598ea6456413d5171806e01ca382c82d0e09448e891827aa14b19b436690a5101d45be89686d4a2db19f4884912d8d9a429441e47e98cda44b43f4516b80a602828afc08b00ca07748af91698452459e3a39165905a1d4a8a8d1510e914536032915e8ddb023c02480a08dc71d143a686e30dda1bdc3cf914c8f371c3c05b46e9816e1c2c38786e30dd21bdc3cd914da29a01da8b1c81b0f3545863a687dd0f3d457e0ee8206a2bb0ca4246837aa2b701cc0018132a2b320b43b15157881603528a7d14f016d455640d871ca2a71c748a8c81b0e1d453e38890cb02651d9e3768766a29b001c1ba514b811e447a8a4c82b0e31451e0a88082a24302dc89086f6a28b09ac03682bb0429450e4028732a25f44bc3a25141834e04ca89fc82b0e8944f603480828e5f20b4397423783c208da3cbc82b0f2d44ee2008067035602dc385870f0dc61ba43d8879b0852143c1b95139816e1cbc89bc82d0e1906560488194a26b02f413e474b8206051a38fc71f100a1d2a899c13300e644c638c912f90561bda38bc82d0e2d44b641f880ea18b0254862512b8dda1d32894c04901051ffe41987fea24f1d3405b86ed0e2544960ee8204a24702dc3b0912190561c2a88fc051014144760ef8214a2370b7435d511980da09ac0ef821690131924378c6f11011445e34286d3222b4244358511381da020a849c41f07e50666048819886231a14849430f8622033c187511183d207ac33d46b588ea1f0435a86f38de6209a887c5050a8d44363c1831aa21706240cf51098d0a43f2879d0f30edd1bbe41086ef0f0e0c62883d0c700611bd637a8782a20b1a4436a42b586360ad4881c7830ed320fc3b451018a8a43fe3dd88330fbd43f635e86d4a1f719f435a50f982620ad2409c8130cd91cee39d87bd90461ef287bc7cf107e1cda394c6f30e511dde3eb87e70eed43d641f87cea1e720fc40e50f181e209f2877c6ef0eda0ad2876c4e70cda1f4c41188128f8b20fc3e250eb805600b42b850e98d2e04c424950e784ce08ba872c2650461438e1af83f2a1c30d1400a879110561b8286fc3c107e543762a290db9042208c3f050d983c208ba86ac41921a9435e03480ef010542ae19990aaa1ab126c85c50d3812a104c19983cc99f333e486985bf0b8a341a869cd110b82341267cccff19fa170c67c50d190561d82867c0c101a20732866c79d2197201438f50c98d9a1fb44118834a18f078c0f2867aa18b10541e650c381da06d40b281caa183195413190bf883a035285ec10908d942ee20790b9837214e285bc2a10cf542d607681b502ca0732859c0ed00d205ec04141d5817603240e841cf83aa02f40e750b1819e0742857c4290f2e42b641587b0a157025420983c48a77025419690aa8a6f14ec0688536a1570fac20583c4a1531b3418c883110661e12853c1fb03f200c2852c83f105d428e1348232a143079c117509f8cfa1acc2c1909d903e1fae41987eaa1371b343ae880b106d426636084fd076213a284bc5b92105425627c84e6889310d422480d4a1271acc3699091903a423e41f883ca11b19f434486b48327044c0c9508b8cfa1a2c35a508988be118401850879476180c575464b8c1209dc32550858d860a2c17982e8a107079c132821ca10313e4360850f08b213921f2c6070a060f92358c67d0d61) (ReplayFast.packedGroup 6 0x1d5440d86fb00ca390406f90b3806e01da7aec08b04aa0e1c1b68f5d03ba1d340a8816702ba42cc40d8755045a0b947c950b38df6397478d907981be45c2829c06523993d761b6874d0ef7059c80d474d836a01ac389c713028d1d160da81ca8e27039c00d80a1811e02821c3c36d0e263e3c1c38ed10e7e3f340b2c06b036a05940a3473f8206066c78b4387870e4122389c36d0e261d1439f8fc48e8b1cfc3a28f7d0e9a3f623b1c1030ec33abc0cd8f068e9b07743a6823b1d5d1d3612a808b05ca08b43aa881b0e863abc0cd8f07054e459c7d74745870e3f6239fc06b036a05948fa471d847608e475b4713a1863ef21c3c04900d645fa1b6c3870e26408c8278f9920723d8c7f081dd01fe069c044825300ca1c7476e80db047608a43a9882d0e1a02dc1b69007009a0e5e859905a86db094c04481dd047608a43a9882d0ec61d5440d87430dce036c032803f22be09ec00a81f706da16fc83a839720f11c7603480492226416a389c7131f1e404c8168f55011206a417280ff00ca096c0ee82b1045a147c3aa8753103620b438e877b1bea04dc18381510a3a3f3482980ed0e911c4e12a86ed01061cfc7c58f511d9202240d480ff056210847fc8fc5009a456a210c0db00ca0764120803f040a1d343a287dd10561c4c37587090e421d8405b8015013a04dc13d836b084240f41c8903e8e7f095404581dd0e7e3ccc74a82e5045a1d5440d87431eba3cfc11d81dd23ee3d248b3c03f03e91cfe15881dd0116019412a873f1d3e08ec8b44f699ed201347c0473f85620774045806504aa0b9439f408380d23e1475f819b1f7a3c44076804b02e2020a8add0b32065451e02480e500d2451a85dc0491ed301a48898f929beb06a403282b1235d1c2e2a890ba870f1c2c1c39023209e3e6481c8e631ec6416c7f080e71bea054c8a58f209beb037c0ee808904a637d4114875510361bec8b891c71e420a9c8034df581ce1cce047823922d6401a28fc08922cd0e1e38583872026403c7278f851e9a022c17281a901fe1ccc0c6851f1f791f3e1538ff28a3f13fc06f8061011609546fa809701ce456c3aa881b0df61c747b490270a3e04d422c84e50f9e20fc39b8075006e068a7b4c753105a1c3406f806104aa3da40a8920aa2b7022c047822d03b645ac7f94f698eaa1d4c40d882d0e3a1c3490381348e670b9404582550e6620143ab822d03b63fcc7de875980a61c6604780e7014101ce07f81a901be0184172808b04aa3da40c6851b204e01cc7de80e70a3d01ce0d480df00c20b9412a91af0e3220ac37b80610116456c3ee875900e608b228fc1510e91146e28d9179026e147c390877f060d146e28e851b23820c1a7b4c0610e62206c38e91af02a63ef45f0d18f1e210e1e385806504b62f8490282b11e663d547158f51011206a417281dd045a1d543a9881b105a1bec38683871eda3cfc06f80e70372072c0a8817322e23bc21c3c0df016e47ec2048f6b1ed20e1c7b2803b00ed2f8612d8be11c5e3e3c79980df035a003c7be8153224b463c77a4be184b6019404491250352096c8168f511ca6037c7e2800f02a6463c78a47498372153c0e6470ba3461c2c9028be12026403c7278f851d7e095404582e5035208ec1158753105a1c340cd8fbd1e2205cc3a4920b80c209548fd90252327154c0e74be18562482c799470ba346464c8d18be1011206a43859013201e393c7a68ebf04aa0b9403080ff047608ac3aa8753103620b438e877b235e04dc18381510a3a3ef43a4d211204d1c2e0d4808900ca096c3858e55205a3d5476882e503ba03fc06c8035045a1d543a9881b105a1b9c38e87490e1a005409b820d016e0c8c1b684870b360ff4828d051070b01bc1c2470b84b60194044870b224b0b940ee873f845a1d5440d874922491c2e12d81a909ba3d447298ec901be3f1400781510e1606e42a7841d03a6435429c80f3207a121c81f840123b11c2e0d4825b01be003c0a98f1502a240cc7e2803500ca022482081cf0aa640fc8fd870b054e20ac7fc873f03b209040fa52078a3602da8d1d023209e3e6481c8e631dba0194129808903ba037c01a823b239a08a25f0d20f17c2464e7c28f8f1d3e3e2c032825b010e08ec8c94be1a41e02240d4920d0352022412d8be1205a3d5417281dd01fe459e0c691a304592f865f0825b0352459c07f92071ca63f1406f800f24270544908c54f039d482623184f4a40f096c03281a901120b94904516784b601940448f511d2a0b94892823b22ce08aa5f0d20709e62f845d6861317c609dc57d520fa41e3e141588f32a41f02240d4920b241b404c8078f4d1d7e095417280ff0476063411591a3a3461cca905c08900ca096c1588f551c563d4474a80df05ca077401a822d239b47343aa477f8fba1dfa904d125031a1cd639a874ca40f13cc5d691c317c9481680d82b11eb92d5628b8b548f531e043d450d7809a435a8f9c04b23e5480e21e83f28e5b20ac3965201805a0d9a8ffc1b501a947f60ef81fca307460c11650a38126428a271c4e309be42928fdc0e3080602da8fcc04921651c4638880b6a2ff05ac8bf51f7809a42ca206c0f5081a03528fac147003646328f9c15f010547c65148a2705ee28fa8f7c08b22f147b63cb86f680e700140395151a2a202da8f5c257224947a628590a4a3cf)) (q (ReplayFast.packedGroup 6 0x47360ed803922db08a48ea8074a2d3022c11c81db04f13fce7f98ebf22d2406c75f916d0f9d47268ea8076a2db08ec128803f22d946e636683318f1a0c6a197c331065e19ea8d7c1ab0f4546b603a913121b13fce2108e4f22de1d647f9519b81ce46360db81caa2df094401c823922db076c114904f8eaa1d0c0fa4421a3f2406a05bc7430ea901ce05b807308423e3c816904f03ba0964172916b855a45028b3c0ed02e2445e025913c8843108488b8fc4a20b20d43f285448e670a9c7d74421816e01cc88b8f8b0e663b2421090c31ca64414819515da24241e2882c03501b6441412982ad040a07648ae8ff8a2bf45ec03b515d83360a9c78a4421a0720b3c7a882ad01b6094c0d4808901fe1084729800f02a63c5401a913b2225108612991f708423fe288bc07303ba094c39980b7055a445c74f823b04521d548be90e4a22f07741299117045a08a4172823b1db91cce03980b7055a1ccc8278f8f205a454612c82e503ba450611691178eaa45f410247338dda01cc05b87331ca6445c7e2513b83b245aa894c0eb0141445e156911703b21d647fc51278a9e154c8208403207d445e8c78f15006e037c1299113840a441689586ff00ed1cce03980b70e663f840ee8253055a43943a39165045a0b947be473383ba094c15680e7220a43943a391650e6608a2882c2ad01ce077412990e50e8e4594116822905ca08e416bcf8100a60282167c2cf0ce60b5a115c20b010745841ba40739f0a408c807901305ca09640398ebf0476036c115875522f6020c727877b806a01da039d023201e404c05b82ad0dda393c7de8f8500e63d343bd8f8500e63d340da80e70395146e0d8851aa1cf022489d427984a209e284ac065224d20fe032915090771af48b746e9811a1ba241cc25323a11b8e03386e2844f022c113483781c210a2419c25b23b120c6203915c905b1af48b643118d7a0c42415c0ef22511036037840c9047021c8eb481b84ae457a409c6bd222d202e35e910480ef018403b407980c201e203ac06100e901ee030807a8bdf1afc2f745f18d7e17c22f6c6bf0bd917ae35f85ea89cb1b0427245858cfe1612102c06504090276043809c8453022c114418d811206321bbc06706ed0dd60338374876b02341da437380ce0dca1bdc06706f50de6033837884130194104420d80ca0832103c065040d082e032820a826f018c09b413580c604d2099c06302650ece04683b287cb10941f244778d0211da23dc68108f511e6340847888eb1a0423a422d811608b21dbc08d076d1b4635e86d085d31b0c17444e98d8213a2273c6c109cd2016360909485df1b0c17742ed8d860bb2175c6c305d51ade33e86b688e71a0423946d38d7a1b4a115c08b0455161e33f85868b0319fc2c045838cfe160a401c06b23e51ff641188128f93208c3e4476d90461db2393c8230e4d1fb641187ec8fcf20cc418473990661ce2373c81b0dcd1d0e40d87428f4720ac8e446e190561b823c7c82b0f451e363c7878c8ef31e3c3bc475f8f1e1d7a395c78f0e551f963f387e48faf1f9c3eb47c18fce1f023d7c7e70f5d1cf63f3873c8ff7202c40147f590161fd23d6c80b0f591fbe40587ee8dd720fc37547f9907e1ff23c0c7810ff51ede3c087b68fbb1f743fc47db900a1f6a372c82d0dc91e4e41687928e8320b43a046cd90761b3241ac8390d9920c641886cc905f20bc3664819906e1b3240bc8350d9919b640c866c902b205c336480f902a19b2375c80f0cd9005637580148dcf1b9c00a46e58dca0052370c6e100290c1617281a904b20c12872c06523d5436607f806322814356072804922794286036919aa12f1b048d646d58d7a1b520bdc1b702f5420e04990e4a0a7024c8734f5d8a9e4352772c09321b10f1604a83c4814f023c053475380da425a10ac06d04290f1e04a83c6879702541e5421d80da087210cc06d0431085e0368216843701b410d422f812608ba118c093046108ce04982328e9b024c8504235812608d20a3c06b028d0536035814c829f01ac0a740a3811e028a052c08f0149052e035814a829301ac0a441938122064a0c8c0910321065e04881968e7f05848dc470d80da420a1b6c26f231502de1b680b70e1a3f8213cc27904511c367cc874b1e421c340cd8edc8e1b1d340b3905a870f01ac024918c816f0db41c38f5d016e3e3c768873f20923f3437dc06b036a059c0a340b7a0a63df47de8fc500ca06a4044825500d60b940ee91130ec608b40a3814b0eaa1d4c0e1881b105a1bec3868e4101be02dc06f8065235e3ba420484a31dc9414e8298f8b22ce403c72981a9011206d412a806b029a40cc251849f207a41048e891c1a08642ce35c82e0a0a71d2c12a808b21663bd47c28e2f1d3e00dc0ee80df0476414c11450b38e9645fc12a808b05ca0774116875510361bec03291a301be42cc74191af806a01da8d1ce23033638728bfcebf22d3066c788474b836a01ac0ae874a9ebb0db47ae90491f9a1c4e03581b502ce1c4a7aec36d1eba45a47e251718ada00c28b5c2a71ff145a63a6916782ce40ca8adc4090e1d1d76405875c9ebb0e1c1b68f5d22b63ef47be911383ba022c12a82e5222608b43aa881b0df6459c0b08fd8a2cf01940a88e2301be01ea8adcfbd1efa01ac8898f070206447c0a3511384aa022c0ee82e5045a) (q (ReplayFast.packedGroup 6 0x456612b81dd05ca08b43aa91551bea430c8b38ef0a17f01a40b5882a82bb06d40ae81caa0f3414483c915904ae077437690bf1db941e683c905104ae0774045806522ba398c70e82e50352023c116875522ca45548da8df507fa38ac8b0c06b23fd4576828825703ba1bb476e82e5045a1d548aa8df521863a528adc1a9034e3d8a8acd2051c39449e0d48fe0a17f1d841728803045a3a543aa91551be941e61318014a0a300547de904f81e24126131827ca08306dc0bf81caa0271d547e6d17b00f110867c284211f7a459c8bf442188423ef272ac1c51ca902de0ed8229016e07da7c7c5670bf53d5619283728c2b185406a407384c209f200ac073002a41221b6c1c100d60db200ac073002a40ca78bc01306e9395613790be86df15842fd419da2c20de20b9c5670b75005603980151f2501ce039819d06de404c7e6902d1f1e3b440bd8e5501b200d40cd8f1702e606dc12b81cb017e371c7f9477b8b1619ea384d1d121c90dbe1b78253033a01cc3848f8b1d3e3df40ee823b01b608a43aa917b02f61dec717470986de094c032819d00e6022400a8ec91f8a036c0db817b1ca61c240a88f551ea20af40a6849f0946410481e81ab107247027aac1510112069c76480351eaa1c3a7f9c6f700ed3d5689381ce8e1305ec72980db04a61c247a8873f03363c52384c03500ea1bdc0db808900ca069c8d687a3055a1c2481f80f303363c540b9912703a51c2620191d720810dbe7c28ff3201d067603986ed033a404c72a836f1f990a6614c867a86df3e3c816900b231e3d5478b8153006e02240d380ff036e095c0ee806500f21bdc8a4913f1b8e1b8409a914d01a60c8c243836f0b3641420cec6ed00e606748078e530e123c548c78fc48e133f14384903f01d600dc7c580df0112094c032808f036e402c7a881a702a646b483c82ad0dee1e8c1fe826f01aa0c5403786dd207a102482047099f8a037c7c5808904a6019404780e70e12402c7a881a702a64572805c0e7036e3ba60b381ca8e131c24200806f207906760ce80e71dd13ebe3d187150dee1e847d74ee9802a3df20cecee902a21bb400a819d1c5d0b5e86381fc833b067416b50098eaa400e8bd807a9f5f01dc786c00706e53ba60398015231a3df26f5c48d026d1c262018709038a41026f4c7a3239d1c261fe826f01a905de0bb913c86570af418642798dba0c3a0fac173039500567f981dd04a2022c03982f1002a037c0fa832b1bd237ac757823b045209e48ac91bf0e12208c3038e698a1646e2195c1f5002a3fcc039832b017e03cc06f81dd04a239a476b823b006a47241144e699cd206dc06f82510e7e371c37b877b036e01940458ee71d2a069c189830d055a439489587cb08061b747744e69836e037c1288dc70dee39a47418eb7806e01da734c6f701be1dea725c075006a3b5a6e3c1dd0e6744fc38ed1d104090cae0fa801501be3fcc0ee825100e60cac8c6815102e63b5c11d803522d90cae0fa80151fe61c740a8817f06551c768c68072865707741288ed71e3608ec83c91d5045107d600a80df1fe60774128808b00e607d438e8dc71e0e3f6473480bf017a03ac7f6832b055a43943a391651c950cae39f8f3f034e1ccc0ee806504a2022c1149165236a0cac18a4e6983ea01cc04582511fe6005406f871d1b8e452c7834e4b84521cce11c87329b8f0544032803702a63cfc7ec82bd03820534251849f1fd23fbc0d5915a8e3b07d400a871d1b8e3f62703c3251fd13726243859b0709371e0ce87328e3b07d400a819d1f5e014c06f8ff303ba0194128808b00e63c1c83c86f7227e4604102822d055a061c05087a3017e02f407583171fda0cae20186dd1fdd07d600a8ff300e639a48cd8759033a400c0ce80e701be07740328251011605cc0b38f0d1e9203f483c8037034e028437b86e10f46007c02a9149227e0ff48048135229a0c94243859b070a402a0cec0df04a208e48e640159fe60774128808b00e60bc400a81f5033a37a46f58eaf0476036c195419d833a038c06d8e1d1dce0e6c7718ed703ba09448fb871d1d6e08a4023904e833b0774128808b05e2381c70e8dc71b9208ec13c91592346067472e82a71c95381e0a882f101da05ec7039147809a44f2704c6dd0625381e0ee825122d21c748ac8e071c123b5c0ce900283eb00540fa91471c8147662008fe89cd3039c0db81510395388e137830c83eb00547f9914703e90056039801501b6388c7578e1d01b605ec76b4e23802a038c7118e4107463fb2711cff30dda07d63ac81f486e315440e841f583ba07d48c78e2283eb0944725823903ea08a200acff303ba0944045807305e2476400a8de91bd63abc11d832b84f245640ce8faf0ec20a9c7ec401583ba0194128808b2416387411d881b0452166c3aa91bf22aa45f410282ad23461d2c71581a701fe04d43e5848706e20ff4734838506460cac00a80411cc9067611487550e8600fc0ce81f70c0a46e290ac78d0d99483e2238654a41b106c06a520b81da06dc903c17d039545a6045916904f208ec75b51d9a3b248163768e40a3f710f432a515984a2456411451f58c0a1f9a8ecc0730dda476472e51f3a2fa1ed28f5c7b1085147660bf919aa3af1b74137831483eb1d543a181f4a1b3439438f90d883eb010c0fa51d1855a0c327f9cff31f79) (ReplayFast.packedGroup 6 0x37d47ec8763065637d412b81dd00ca3f84172822d0eaa45ec71581c31d6e0774032881a9c57449c7f080ad07fa03d46fa806b1c56066c757808f200d38ae8938fe1015a0ff41728df502a238ac40dc38f103538ae2a691bb093e14e407c84dd0a3d1d8e03281dd1fb237d41958df5224e3f84056876303861f3e7f684031fdd1d8e1fe8df500d61d8c0cd8eaf011e03a4803476387fa37d403581510f9e46ec131802523c61d8a3e7c7cf1e5537d679f81531e0d371e0db880297c315c433d481b9e423cb479481a9081202b2401c0f103951f3e2018f2c8ec33dac2018f6c8e97033c0e540a9873602a4720471f84c603d4329c651050902a600a80a9010510860a89116815310840a880a888433df4206c15100d220ac3b043a581e2072c0e780cf1c550e6e00a808302a20e4607881cb019e09f20aec15d1f790cd619b83350cf505762108e4f010600540ae80e101b2409475f8be101e205440a98f4d036a45ca0aec15d20350e1e0458259015a1c54009836b8f420dca0aec08302ba40940c3c151232505762108e4f002a020c0a88f8500c2057478880f1231a03c481187cf0352076c0568403039606e4813415d81e2054c80d8ee91e9902b6045825905ca460a054c0ef222d020e00a9051030e035c05680a90106394c07080d91f8a40fc764918f1f1605748cf8ff882bb3c5401b808f03b2057413081b7081a40f41b5865320850dae2ce807902e344bc103415d83b240e40ae8f511dd240ca0aec2b11bea1c7c102408381523f140548187015e02b4828801502ba3b2406e903f06d605c486b839b07220e947fc903b207a410c0ec859d064a020c103436b81523e2c804815d815247e481940a9830e02ac05680d720a200540ae80d901523df474f9125006e0dac13081b7070d0dae7cc81f51e663ba47c941f5856203ec872871f026502a60c3815d01b202b406b9051002a02a4757836b0e963b740fa8ed68e970774172822d0eaa45548be8df51d2a1d2c15690e486d73a0c1b58edd036e098401b83879b8e1bdc03c436b83ba0b94116875522aa37d41b540a98152061c06b914a8153061c00a8387030e057482881dd015a02a47f08f0705ca00dc40d40a9830e05740569051002a02a478d80371c5e416a054c0d71dd202a2389c1dd05ca45ac38940a9815a200c07e80371c5e3d8c05480ab015a035c725801f00aa41cc0ee806500f21bdc8a4913f0dc209f409a914d064a034c24390749c97035c0504e2f83ba0b9440dd0130459200e7908e4b1de105760c3905102ba38bc3768e9f01ba3e7c7be8f9323ee3e041c883a5047e3e747d0859d103505760c38015070e05721cbceaf01ba3fb21c3c26101ae09f20aec387022e41440c380ad01ae00540ae8803072e38740bb8ed6872f41440c380d7015a0e1c08b920502bb05741cb8e631cb90e1e8288187015a035c1c380149c57111c142438783ba0e1c3b08fe105ca08b43aa91551bea3cfc72090bf1fb10e1e0ae8e631c563b5c1c38e5c9c5741e47154e6383ba3ba471591f91dba3bd474a4e2b83ba398c7158ef585ca37d4868822c9c970ac486c4187802a061c72590331dea3c547e280f103eb06dc0fa4ef59f163bd407490411f89392e0c39033030e414472580151f1640e40d4825b23b63d448b3916d1d9144d60679134a2db066c78a8fc502c203c43a25167a072096c7c581a923b6459c7a85169a25e08128b3c0e91dd23f128aec0ef04f9456e0cd8f1522ce3f120cec19d0411392e00a81871ca640cc7c581771c96402678a8ef583363b22725c069030220aa0c3d051002a3bd40c38e4b2012456c74f465381ea194a8adc03500ea1bdc12b8261226a371a725d0091c96456c7ec4e4ba012456c1308257036e371c37b8e4aa2b7095c130832b04fa02f46e3830d0dee0ab403a90d9006a3a52827c06b03820352804c2612341061e00a8187209e3df27b4c03500e93d26351852b0dbd061e77a9051002a061c0788f691fc10dae1b58ee91e923b5a774c1b51dd10dae74a819b1de1061e77a905104ae07741b581a920123b7401a8186a01306a4893825703ba463c7908037030f01d437b9181030e08b21b5c01520a23bd41b5825703ba456c804822d05ca3b7401a80750dee44fc87282ad03363c843a58fe0a2b700548288ef506d63da47f0808f00d6095c0458065036a463c790803700ea1bdc3d183fd200f098c06a4f6984ae0774172900904593d260cd8f1a86d7095c0ee836b1ec60b94116875522f6471c03a8f49006a3da21b5d15b04ae003c1588fe104ae456c00782b120b603fc1b590070eb23b740cd82a71e410dae12b800f0562077404580650072471c37b9149227e1e8c3708135229a0ff4191848706d641d62cd838520e93da68cf8e949deb00547b48ef482ef03bc0bb4f699ed201ca861c5610b210cae0e08261065505de0258176a177069c79f471d84ae077404580650f3645f438e50798dda3b5a77ac0151dea3da607780f11c813bd682890791f3238bc7be90bb1d3e3bd48618f329deb0ac40d68f6922ce3bd27b4c25703ba03ec099871b22ca08a411f8f68a0f3414483c815d1007025c12b81dd0ec239047f082e5045a1d548aa8df510063cfa8acc263236d057604b825703ba066c1cb8e6323460b94116875522aa37d40ae8e2a872f4564790804b072d)))) (q (q (ReplayFast.packedGroup 6 0x115423a44c5812a024426249938d2e43e2491c55b04420ec42f844c588ba13d215ad22d05623cba0b0c923056a21dc01280c3028e053c062830d245e058426245a78b4e19ea262c4c50516025404889930ef20bac0c4920912c5264e04888471326258c0c48f90932702540488463243613dc4c9850d101548be01280c3028e053c26288f682c3059c0b08f0092470ad443b80250186051c0a784c5124548b60488f70924723dc1798922a457180c11082ef0bda1dd63fd87749013202440c52299032489e3f78580a44b024c0488f72a4471fec2f6522185e6237a291c4050a45487e6fa85eca25b44b4369521d925e0dbc496521b812a0244231852f09ed486690c89870c12235290cc5fd0c06235a90bc5c5115d482e36191c0a3ff47fc30285ff130d47fe4b785fd12ed3c0604780911d573aac7bc42b590ee030c0128147056a05bc0b4920a856b0094061814f23fe0ad2755cf0103363aaa15ac87711ca04a415a89168ed71dc43b550efa1de210a905c18901223dda902c51109cd47fe04a8091241146c601a80752362208a15ac68b05160bcc15a51f98de611d2778cef1102d47de7de8472a3c719f4358881f23ab1fac3f386650b05474613281e7042d44c689991310265473e12f919aa39b1af430191c98fce21048b651c18c060884417917705d107be0f681ef0cf546de840850f0fa246b63ef8546a347022c12887caa337077c10b51998a9e14fa8c6c06503b21b828c1cff9079945fe04684070f4545ce12d81b10f3545c62f18230a2db1a34369516b81e2459e0db80d4a2b703c48a9c1b901a9454612e8ee4a28f06dc828514181da451a89dc605201d20f641e881ca24f427435851258ab61612889c3d507a239fa886c67d21b3466484550d184ee42a285fc64921771bc4412507fa21a139a83ec0f301ce3a1283dc5b9043941e60db8e22a0ef472c21550758fca20d2839c0fb01fe39ba828c2610619410637286f8a07f02fc186503d80c6454a81dc05b006140ce2b490278d5219ea812c25103b608e411450238376042c0a75013837a099c186428781d2028a13fc287017e09fa807c5590b05402e2298474a0131f9442250078d3e176435d4ff988c613c27f7c2691dc93fa6075844e9fcf1fb440047ab8f560f9a7f0c0eb01453f6633785929f8b176440d4fbd8f8220d27d0c5111f3f13e42a34f9d878205da7c9c7510fd6160433484729f1711742424f8585ee0bb27c0c5db0b213cfe34283c11e7e13ba7b6c35909093d8e22e835f090917be301882f0ff217ba7a8c6ab09613d3635582d29e7f14343684f3390321fec2f84f2d851a0aaa794c35f0b2d3c860828190827f1aac09f82d29deb3bd423a47738f7a1dca78dc3c109dd3c5639e88348f571fe43d54f118fbe1512783c56500613bd63e0882721f53bc63de84749dd31a1487d4edd8f261eca76bc7df0fc21d4475fc82108ea198487d4eb78aca158c01847cf8a0a1f3a74fc45d09dd398e0de81908e7f13ec39f4e5d8c420352729c6891c9f43ec725d19d0635092613b82489c8309bc31a4e2fa33243ea715c33d07e5381e0de80709beb1fec40c4831a2ee1cda415c6cd0cba43ea40dc5610b25203e41088008f9f022404381a08f9b425c3e98763904243ea3b0c55b0be11d5e20b86348e7f1154274471f80ca1e7c8b1912b0f36002c103471d811e039c06a45a58b4a1fd4407471380aa028a183c2e5060d1b9e1e483cd065a0fea1b8c0f306e1148e194842186ea47b403b440d80c6123441890cd026d0e9601d839b81be01da1cbc0db07b2010404e40498092028a0b2c10b02c90c160dd810b0321061e088819082ef118c29184ee82bb0414054c1b30321020e06e804107be0272038c191032a044c2774015802a020c038900f1f8a40cc0548e5302ba05dc06c918f1d9105de07881771dd23d420bbc0a91ca605748c78ec9006a03c40a8913b02ee463481c417784b60ac4889415d8152394c78a81531ea203c477440a99f8a3e2c81991f922b63b22038c083002a057405480d702ee038403880d9030e3fb47578fd904ae0774032914b06090cae12b81dd05ca0ac48a043059efa37d4783830506563f82182c0fd01160b9411687550dce028402a838f1c0e3f9a0c3c1871dce41ac1828f6b02a6463c79543059f3e095c805871320ed05de1828f7d060a020c00a839702ee397405480d70842020a0bbc1771c810e5e2068e40860b0c14041801502a20e92182c0a90106054400a839b1c820e5c034882a81530e6c7be801501060574054839b0e3e0c12329c56f22e1146e1318652860b0c1428d80bd00e5146e18287630a361c7439f8fd88e3b42ec13087cf0e39146e18282611c110c163b191270a360c1408181c31fc207740328151015a4544156814b09461d5c201840920f51d5e83f840120f90c163b1851b224e077403282711fc2071c056850d060916d601681070212147e1c284918b6216d433d430583ba095c172822d0eae1df43aa91551fda3cfc20080ff0562147c09b8305060e1a3c22c849106421e343e6451b82a2146c0818147055a45447f0451ba24e095c0ee806501163f8417280ad10361d8407f82b10a3e146c7f7481b83ba3f848938065015a077412b82e5045a1d5c3be83fd1fda3cfc20080ff05623fa428f83070936137436785408ec7) (ReplayFast.packedGroup 6 0x77c10c480f901e43ea979c42104114bc633b85baa5df037c94052ed8cf20b52975c0eb01494ba620b82690bee18d2940c421250114f620e81c50dba14f2915c1dd24553fe62978ff8a5cf1d4423a4c5b8b8a170c62d512586824492972cb4d0c1234f2971c6930d121a3c6dd49ef89fe27ba970cd390682341a024c0e500914b7e22e84f0a5bb06fc790510b89fe442a96dc56b0061445634291150da14b6619383d10765420e0f39082a5af011c2be83468c671054276853c8c6318c40698632a5ab097c10b52d380aa0282968c60b0b01499e343855924ce1ac23a1c7070e8607da967c4fb08aa11ca966c6d1212243ea8d4c6ef0d6d41d683a854aa34746a48df91a2a5970ab480952c988da19ea963c3210a961f943c552bd82a24af2962c1af091a04d2961c27706414b060d68e42a57f03240108190a57b032405d81caa577164495cc67509094ade1af92aea56b01bc03686a70b754ace85d8646a563090404e52af8abe1642956c8250d6d4aae0ec8204a53b0884842529b80de01ac33a866f09612136204805f035e1234426929581be094c3d1903d0dee000c03a529383ba42528a6c2572299492641e91949cd739ac1ec8e1e9f2313ec7c851db8bee08c28ebc483024d442635886eb103900263ce916321961e6c0048134a1ff156c2ff85829ef7157c2c94f418abe165a756c4ed0331390e12d91da929f3dec0cd8eac91cf1a1436848e185ee4422434c32907652186710885b9c26066c7164549a52a4a7c2a486b9098221bc06480bb02a2074c0358f39026222222a4c4c1099a21a442d894f026221840a98549083e01bc03483a9067a239c721929f11c1390e22984770ea21f7c71d48e7a53e239a71dc5010a8d253e430885b10d2054c2a4841f00de01a44a784cd075224e419e85010a8e43fc23d486990c2032405d885b02a2074c434854891df1a5c229924908ed21a607080cd019201bc036806b1e823d0c79e8f350a7e10042ce86e3084221a4103442180260014210486984b61b7479d4861819202ec42d815103a601ac0348e25019202ec42d815103a601b40348861055a4a7471982b123ae38ea430c0c90176216c0a881d3019a01a4721929b0a7e01a4722806f1c7e01b4719859d02a201ac43085bb0cee1b7416c928c90c34a7c477485b90c246b494980c901960c5406684c109b2216c29f886910ae0bf482f51ad8d321aea430c2df0a92107c037806910c2130426683a910be217419e84530a0211cc3a891aca55300ec03a83470f261be2953c3430dc944de096812b226d4a9637b879706e54a8e302923ea543114c239529f8d3e0b7494447658eca09ea94dc0cd01921a7494d529d819202ec034815103a6390a94dc6990a7d4a66035924f00d238e294bc021002e049a927ceff02a63ce22a4d29502a2152406680c90176130429f924f03a601ac94c8f40a49f03242a480cd098214fc94b924ea533054416e928ca52f1ae41d0906ea52b1364427529381960324036806b06260b3a948c2fd10160c64945c78d108d3f961588fe48a934a2c26c84c1099a213c44488911106114c2a487e10f9243a416e886e90b30bcc42c5101a20211ca945c4d90d321aec1d0928aa51f01bc7eb528d909e2224098886ea517032405d81d31fb54a26036806b051a0b52943c06f00da4a162af85baa49f21ec4448891019a032c06486bb0d3e1a6443788b7062a14fc17e924ea5071bf43ce8373000e01d2940c6e3040d440e881831aa4ff10a48afd15f0f69477e13591dea4fb0fbc93dc32d078949e68888214a4ef13840c65275834e03fc09b527380c606bc3e5527188ca49be19d867aa457095c10644a9821e12a40a751c19c961ada6b0c7bd0f0d1dd625d87749a3f105c2f9833b078d345627f85091a3d1dd634386890d0635849158d4b0a4e1b7c1788623187a359c8e086cb0eea11742848d148eeb198c32f84f109de06141d582eb0eea17aa8e0c6890cc6197433e91c116b549b640c87fb0bd548ae344865f0cc61a1c6b08623245630f23eac7fb0fa948ae6b3818924562d6a935c06b0292009406a526980da085c01380d4a4cf207c3f58580a1db13fc360828b031243b287bd0f70341495604d9254a4cb1a1c358526388b64986355867a8b0b156c2c044718cd211c42c2525f9fde0dba92ec3c107f149162af9244a4b71ebc3f843e98c1e026c40c87ad07d149662ae85eaa4af0d2c1ae8030a4ab068c39d8478a403006c900525385fa0c6a928c055014d3e3e04a80931f1d493e28b905ea49b170c451417182e201da925c6bd0d7e243c3098906a4931ee43e28492a48f142408c900aa48b17442c852438d2a15748524f6784823b12491c60112453a5e2ac867f21493a4e7b38e9707a23a4a7b3c3d507b23d9a920c425220948fe83a8546902b20543e08472a47b141c71750f98c1e43e291dc50d105948e621d83f6a46f0254049860b0c0223441b788d4a46b142c27f8928856b3bec78082e505690c4633e8303062148ce44d85c111450ad604882b51e0148c63078e2e9ffb08fc11c8ece9d6b3ad411d8ffca45f0254047844107ed48b62ad8582a44b088477d521d812a024429384f29df7024c912921d03363bea90ec08f01263a9a75fc5011d7d48262de85929d7f19f441a88170f823afa87cc0950126180c306921c9f23)) (q (ReplayFast.packedGroup 6 0x352a5aac51116a95016288851713e5500e2ad85ec8fe71afc86485848ebf092c3af87f2a803201c32452239032156c91145318a620eec27947c98f92124a29cc4150a714ffe20b926f07994c9e2189326a41b01bc9065373805e11b2892d125102d33ee9b98cfaa7fb195486b83a8a7f70cd41c253f98cfe4d4a93cc26d24f14fde060853ea7eb43ec9f9d0910da54fc637887888f9b1a243e653ef88ca429a9f6c41d0a714fae13b8a74a1270eac84953e990821fd29f3c4650cf538ae1d58e2a901309dc40447f58d1e1fd2406c7e510194f9617891a4a1d3116428790e8a7c7495c2c853e184ee19229efca3304ee29ea9eec7e70da3210436853db8d7a1afc6e05339882a0f1a85dd3c121764ce29ecc26d04294f1e0f093c6a1bb157c2ca4cdf8a1a1b7a665ccdf19951eb63d687be9a33437487d4cd199a2183c3008b4c99a333443018b329997332c28184f91991332e66584fd1a31409e2af90269b171afc6c5520588aa48125b6cb6d0c02180c59c4b6d99e2183c5b652e5a5ca17f43018b4e97971a2c3438bcaa7af140427d8d78a7ab103c1dd83f2a7a7105429f53d189f234829e7c6850d161a1c5fe53cd8aba17b29e5c67d1c5d4f26060853893c7140c27c89e2905720a44155347a68e0fe29e3c25d046149062819240a78b0cb41e34d0f9a1e18043018b449a1f2e243078d0e970b2e1430185fd17192cfe59f92b38c02180c2fe8b409b0f4acc8ca4b6396c6361c3018b6496c717f43048b629a17342c30185fd17154f0e9e186010c062d0a9e1cb870c1e34329a4c5172692239a85fd0bf23294f062e18646a77f145c88a53bd84da18da6c5c6bd0d82362a9ddc6c127094ee63f3878506414ede37683a89b7f0cec2c84d0b9b7a18245c34b859b7e18245c44b3f8fa6342c3078b848fa7181c3048b3e8f931f243e94dab9b5618243028b769b5736ac3068b84a76b14140cf52678c1a499a9a2c51126894ece17e86d4a76315746d453afa75e13f427c8cf4a75f35e42818ce8a75b1aa49d5c56b0cf54ea628e85111aa94e9e28284ff1af133ae9d384f90a0633aa9d3ccf709fa35ea63cd3a718f213f464f53a789f2140c63b46b38cfa1aca9d2c51d1a9d4e8e8cb90faa743026c0d0539f8a0a32b29cec55f0b9a16426cec6871b394e6e353867aa70317fc9c053998a16141467a4ced8a0a33b29cbc5050a1631e2676c50b19d94e56282850b19ed4e4e22e805b00ae121268ec2fd2151333e68e84fd199d4e4627f85051a311bbe37786b0a71f43748ca51278bfe449c2c2538d8c1a1f9a9c5c4552713114c6a650a589f6141c67045778aee42929c3c60b068247da9c2c45523ed4e0e1a08f9299bf13ec283850119bd4e063018b26a6c3123474351918fba1e7a3f8d3610fe11fd628b86d08b471fd42d14f078ab21a1c8c843638b32164c1b18f06a6ff098c32a51bda37a19529bec6a905a938ee28b8e3aa3ef1a048fb525b888215522e9c5d30d751cae3e1872b02a90f9e1f3925b0b094d6e343935aa6f7105c1e3537980a6029a937c33924dd4dce2ff9372a24b1fb4892537784e24dd620f865499f733ec306860b167d33ee5bb860f19f54dce301860116754dc684d824a8f5f026c41a87af07cd4dbe2ed8592a6db1424282850b19954dae2858cd4a6d3142c63a536785fa46e29b2c01f01454d8e30085ff19fd4d863e0847aa6bf157c2e68592a6bb102c1e3535b8b821ac2994c60126513ef67de847aa6b3145c91f53578666104c1e353558662211a9a9c6bf0ab617fc9a8d0c90b054d3e35f855b0bfe49b29a6c6a30cf54d2e287923ea69340242a25347879a102c1fd53458a2e351a3b1c6850ec54d0e1799310a6830bf4988533f8eee0bba99ec6891c5d4cc63029330a64f10fc06a52fda36643ea3b0c5ff0ec143d634882fd0da511e623c8f338f821fc232dc41704d24c9a2f8cf330cb2196c2f887d509d13cce4178f3321ea4bf299dc33b065a1642993c231005e0f32407c687101e4c1a987c5c3264e4c3c42153398b86499299bc35524894cd63f2854aa66710ec2aa53318b8a4cbe3f3881f0d6d49c693883cca65b3c540d1532b8f8211e2994c55d1e654c9e34686d0a64b42f433d532388ce19ea6a8c51d1aa14c8623381431ea14c7e28e905ea63b038c6f4531b82321ad286dc0cf03a520f686d854a900320f487d47fd8ffa20042f853198a2e151a71dc6d5201238ea98bc5df23f54c561aa8596a62710fc1ab83fa9ac3358498153119c96422a987c82123294c360d980d49e671afc799530b8d7a1f9c40f9194a613207c3585283873e060a8d2c6990dbd2616071912292e74694369496d92da17f42ff897292db25b43028984a4ab142492a527f81c249fa1f4c50b07d102b60d480aca4cf17049334ffd81c24a0a75acffd1d6945ce0329172881b06bc206430784b20c1a0fac1ad03e916d620d85b4a24b17fc89252b1807e4ac293bc1ab24ed45ae130916aa33306e48cc422784b2089a96cc3ff25b118ce0df86329d5b06fc75651df8382477a983c5fd24b144ee2df913aa0f709b483d530585fa202a981c50120150dc60dc837090470364411530184ce3b9291bc60f246d492e361924a8e9b09943a652ff87920f1c22e832d09094bf633484e8a5f709a406a46f38de6423297cc1df04294bde12f91a0a5eb) (q (ReplayFast.packedGroup 6 0x15a41c185baaa1f19fc8f1865f0cba4d42a86c4970751542e34286bd2795542633a84f109ea0cec99c53778f861d443c687df06424ddc2a55507882a0f12a82c5c30621540e1e184eeaa0313fc3f354ff8cfa142c98554fd851614140d082f30e6e45dc175532f8cfa142c9974fe980b6520a3bbc3ed1fd1139e3bb84e6a4471f9c91f87850a1a4f9418d47ad8cfe488a1f2c50707ca1eb495054e1a9c23ba2977c25325dd53ee3058d0ca2af06cc04880f322ad1c3e030870e846709a42fb8232a5af0f4496b54f9880a0ca41b94ead82163ab26f5c1af1bd5337e1788cdea9ef1ae47a147958f2a0d1a877c68f21de1b52a7ad28b28d553ce7ab848d20b153c628187e6922b245417e88e2a9df17dc1e350978312425a080c10101f611d2a76c3591f0123e6471851711f1432686492d0a74714049d151378406080489b54eb8d4601bc03584630a5e12c2a74c1531c89539e036806b0cee19bc16a518d807246347f9509da01e42749325041a08201daa72d1f90d61538e28392a0a9c3207c3a892a0a9bf01bc036806b0d52528c33b82d8a867157c037806d2865537695c8596a9b70cf420f83a8a9b30d6492254d784d207bc11854d58b72511a7fec4011ff946de27c91b6860f06a418354258bfe50929c8c5092721196e2fb865a8b0b17fc2c252b181b64ac2a69c6bd293931b635e8c6ca26f018c89b52438d7e490a271c6c109c50e1e0d48386a54719fc951514f80c6453a2f7c6bf0bdd00260318008a71b19fc9c64fbd8d023ef28eac67f23a9534627e8816a99f14b42aa54cd8dba1552a65c0f32315532616f81caa98f41e436f4e4b9c961ac218ec2770639397630f8e5ca853170ca1454c589fe115408c84750e76442aa61c26322b553062938554a97f52fc6de86071a1952fe2fe86011a2152f6288880aa97702fc0608636a973033c0688636a96f023c04a83f8a96b024404a84f4a967512c99154b182760b52a57c6710ce60452a56c56306a2164263acc7518ee141c64254ab89f6141c49453bb89f64eeaa54c6770cde0b4aa53c5b70cf552960e28312a9471aa42dd54418a06506a86dc0bf21b506660d98198a7534ea4a208d78a8e351c466353e78aca4dba971c6ab27cd35969718d64a9430a3481942478442091a63ac4fb09fa31d2927d24f1c71527e11c831898db1b0c35f8c6ca93b1b043618c4e9fef0d4422f8484983f3fdc62184fd183d50fe307860318493fde27c850318393fd633190fc98ff183c3018c7e9e231f9c2868f109ecf06dca2b81d29d8f3b1c694850319a93b1e280850719e93ad68148f671fe934ae75a902b1d8e09047fb4cf7a87e34ac2838cf6a9070254a414af585fa0bdc57a549b85ee0baaa4cd44b24c1525e52e850714bd5256207853ea92702e4062827ca4c3118c930548981a65222a48c25d045d06ee0dd8148a91f411c76a82412001523602d8590a917515c0395049a89a4122a44c0c104f948c633e9230a90f06ec0858146a90b0ce42365483865a00c2a40c50d249151fe07d8134a8fb0ce41e2547b85aa0b440e08148a8f3519c9f7d32327dd507605e941ca8ef0b440b782d8a8eb09ac10b53d3a7a613d2a39c26f0c755156a2a8b8ea8e331cc1798c04a8df034c189546d8cfa4cbaa35c2f7063551a62b085fb03c2514aa33c28d24c15196110824aa71342649c48d20a8c7183c54d54438d52512c33d5439a872510aa30d4510cf5517e12d8de8a8bb1fe42f6544994b229c41798a86948351245208a42a8b70b54a2cc10f0cf5515e05f80bd062551566e0822118e502de01c80b6a6471aac99154538bf6185c1175451851e0a44018544f8cfa4f3c717544b8526512a252c4a5093219eaa26c0bf018218eaa25c2950061512617e830314b5511e1368216a7eb1a149fa52cd8d0a4b3294ac065252951163308472a887305c1818bb6a883145c6a6543f8a02140c66b543d8d56119c14a867aa877143488a54058cf20b425cbc2f712e60bb2505c2f705fa2e5a4fad405140614744fa4a019416143c5004ba998120c0c5d4543985fa0bdc5d14145828a3d4261dc453187550de606851d181550d608381090cf550863429420a867173c34d85baa86306e429f542f836e0c4aa16c1dd015945b617b916ca8571a2455e54298c0e1aca6b2c6871ac948f633e923c8dcf11a41e3428184c60a021dcc3f70dce0ee486254278d0a1a2c60154258ab617aaa11c2610629324622a845319214cc633f9330a8431a3c3488bd8a83f4a2c369535585fa4d5487a541d818215029a9d13b1979426622a84591a2d110e2df93528867110c21980d48fab1f5484c541b8cfa4cf296dc56925b5480e1a99202a75b4eb4018434d869a1212a0cc68f02624c143ddc7bb092520063428800a55b4ab42c147638daa1d8c42154138bfe504a3e4c4590f91505e30685ff170d503e306940e8ddf171413b86eea55b1fbc9565403a3f21ada9a9c60d0cfe1f9c4179353100e1fe43248239280548b691686b6a34709448d154158b822b3a892c67f0d7e44925a6c60d0bfe2d32a09c6b1245b427491647c98d2e04c428787c8a8230eac3b047c98f92139a83fc68f08b2147483f90fca81f19fc868540d951e13f455f540b8fda44eaa04c50d1075174e34f82dd0ba5501e21290749b5736ac2fe86030bfe2de26a5c5110a2e) (ReplayFast.packedGroup 6 0x9dc04c922120550266110902d1f0e3d3c761902b075a069c07f809905ea0bcc8a748d7929224c4490890911e6261c46b850712cb0a2c179920a928702e406282832b1617bc047809305b624b44988e5111ae026c762492d8bde0b6c049887f114e21b413b8877044240a2453d58b114d15164a1892d0a0e493436187431f1e1a7433e93290fce1f7c4c789650a0e025404884f309ea1434228854523ee10941a08976931f1d0c7c7869d0cfa0254048921d131e13cc34282f72811434604a808f012248d444784f508a213cc2868e191286434491c896592ca1a72912c689247925ae2819406920f1b0c35f890692cb25ac2e289649df710942a545ef9df64c7c2f74efb9df621dc2b9934f110d486e11086f584ee1bd2443c86d244a226a2f7cefb110e17ba77dc887242d3bce22a8e9b823211d24c1ce511df5250e34e89490b8a250a3a1c7430d39241634e86130c22260c34289050da5221e74d94ab10a621dc34e934f1de613144434ef3a63e131435780c50186023c04881191de60b947558313243a486c26d54aba69e3a6c98f8efaa1e7422c879908491f7247c48b89111efa23ea74dd1ff246a3a6c757924b0d3a19f487c88190ff621b444094ab12be240c7be896ea957223c453892310ed3df61108e9c9d5f184491949058d3a24142e0890305ee246a482c90505ee247274dd58b246a4d3ca55934f012a024474d8a2b11aa23041d881891ef93a6e9a78095011e5324acf809b1d36241c1d88eae9d374d3c047809103123a6aacfc8fd044224baa64c09301223a7447e81891ee53a7604a808f0126024404d8ec91d3a0ec40c48906a957023c04989291196026c4b08ea6a20310f48805235812a023c21e83f6a3ff257426289698a12142c2828927245e24fa4aec50509fe48d4917895c9137229cac5889a92cf1a744b4958b0c2225942e0896693071a744c185c112f93e3e7c791fea8bb0d7ca5b492d8d3a24c42e2892ca7731b0436188fea46f48dc49584f9125148de27e850312b948ce919869ca1f343e491b8a2aa69f030c05c81caa6531a7448d85c51241493634e89030b8a242249ed4ab127a13f4493498f8d3a263c2e2897c8bdf562c34e867d111e229c457887710da0884926933711020ec427e85eea42f226c90b869ca63f13140128019024d446ead1890ca2030254047835507e943462808095011e0fdca5b841f067a4402780c67f269d3bde11093288eb7091c110945d0eb51e0601a85cb2aa61e043804ea38c124342724d177210922360a98f188d3b22d488d869c90e73a8c7b7819b1ded1a7643b869d10e621fc06280c305e60c344468e49054e3c02724c0c301725322446c0c501860c3443f887305e602e413e8d2b10d91a762de91ad0d761a74acf80c3018e1504062831510fe21cc45d8877111e2234179931e931b141436193b8921f243c110898c9c330d54a5b496191fe08844b04e1783363a924a7c94f1e09385670b8e491c2a08e470c4e49847608fc72455a58a0a41d2695c08f012634aaad1c22111b14bc633992f0ab4339cc2be8e7eab3f0254048867109e9446e34f85bd22355676453886d044221da728c8d7130e08844844e47818a030c1864e179c2e391c1208e50ab370314061831289ef118c27b5599887a0d542ed83fb0b32467c8fd52b986be4ae479455978d7e180428587e6a7571a849d554f7a9ee3ce2acac5050a1230baac9c02d08d254f627a953d09dd321e2828c86ab2313fc2848c2cab1f13fc2828c429af714146bd558d8a0a13fc64f558b812602541b74d758a0a13fc6ba55898d7e17f49e5541f85ee507ca3555878a0a1f9aac2c0fb035e04d2ac1c4ed217147b68f694f8a6b746749ad47e98fd21602857c401215e53e2ac0c1ad28fd55fe0709132aafb07847f4557b85ee20b23f9c5ff0fe5392e3458e4aaaf316fc69c4d37828e00ac10e4a119a5e170469b4a01889619524fac9f514022842abbc6a905b155d699d83c6a00f0b74803557385e655c636190a8aadf13dc18284b0aadb175c8d6556b86160522ab4c33909d60f32ab3d43500614b7627a92dd09dd3e4e7c99308aacb014405354b3a96600c2a61c41d2985558e35185350dbd558626383669c53018403180671c513f3e0708fceaabf144447347bb8d1e1eec87e4fe180a63f82aaec30305160ba27bbcf771d51556e082810909e1556622083f2aaaf024c13494caaaab41642ce9014a80b096c1054cbf8ce25012115c59d04b608aa5d9ccbf18260c0c5d9555381b201daaa8c6310c6a107436f46f5a10a0bcc37a528ba516494aaa7c6812a9b14243f341738c6e05cc31c4f7783363ddaaa5d54b15be2bbc2df8ae6aa97552c56e85c315b1552e2e085c515c91d0e92688ae807f00fc1208743256155261378636aa8f03fc09a41ef83de08baaa2c41524f5550e194840506e94f1620593c4aa830eac277553f85160baaa9ec1bf032154ee0e1814caa73022c0448e9caa6f27ac66e8131178154d60f38265042906ee08581baaa6703b40e9553188260ccc1c2552f8e3e0dd4a96c00d00264252a95d50909ea13c42ca9529865a4ce2a93c3c109e9549629384f0aa47040c0a5552184da086aa8fc1c10299547628493ca8ecb037c3b280769f3f143c7cf551b87fe10aaa8cc5092a2f046423d551585ba544e34f86baaa23))))) (q (q (q (ReplayFast.packedGroup 6 0x100c7408e831d0e0254a9894c3006639e20b7c16f1cf5261e20886dd0a9a14fa4bfd12f00f525f60b491ba92ef0cbc81d496f9cf6259e15f8e6c91ab019c73c80e3007201dc37b8797227e235473a825303b20814156841d082e3a1c741917f29f206bc0d584871cda408c73748d59cf2038c01c80770dee1e5c1fe89670b36107420b8e871d060234a7c8487091a39b40b48d3703760b1c7378e7d035223524b3d1d3082e3a0a4a9c0ed20fa3844372c039127908ce0a78e6c81ff05f43a44047864a100404280ff0afa39e407186450466167473a826d008e0dcc37284171d06229c76e92d68dcb03b4034916101aa39b40dc9360808f15f402383250f321e4c96b8e830f421c043cf87dd127a384407f84171cf2191437285c6927b038403b46e58b3a39d4136806d0f421c048b180850802019c07183a512a6384407680d5034a06dc3cd82551cf908ce49e837481ff0e7c73f817d21ae39cc0238069010a530c74383250802019c40181b3036a39bc736808901fe12341b987990f261b9496b81db1d0608cc73b496181c61914216495d873e39fa4a9c08d1d06022c73b859d1cea25262fb908292870afc73d493da322171a49bc4152ad124c609e82d2925f0aec73d492d80ca1c5484a87a900260eda495c08b252524a61d38e108303060473d492587d64f12490c1b91d0d247627690d292330ab418a49138216398a254ce850b36094c0b891e10802100c7408e87006639c20b8c001001605c2019c1b9083201bc2d58e89010a244c06a85ab1d1203b470885b91cea166c0dc89191cfa00cc7368389056239fca02912f074900ce1be8381010a16c42cd806f09520ab4a02913f0dee01ec03b815100660524087944292330e0420c89178dba4662489c5ab1d1216e473a82530b3609a431786271cee022c0ee914d212a1d3c3db81b908320e0429f85430aa23a1432283ff085e3a0c1e793568953053c254810d092124464888e7d035206b47378ead1cd924460d28e08921f39ec484ce710df6042c73781a920f239f22d4c2791cf9169e2d485a691bf1afc46f49058c1a182c5a249039eee3bfa480cbb318d20bcc5fe48ff97ee32e41798c62894312845d883031821128617e82f7173902665d982fd0131125e25084970cf523f647d8af716120c0c59848fb95ea2c1c1798b1a91e750e4a3848ed975e0c0c60741c7839e065c0e348e991d208fc11c8e9091d33a3411d8f4691cf100c6f448e5895e19ea46fc6c10d86312246ed1131e4d235e46b8f2b07b23a1246bc3df07a23a0a46ac2550e1d234e070915f114d232e01781eb26de0d9a460c41b29aa16e40178384917b4b846d448bb81b246c2453c3d12a35228e0df811491371414963488fa07a0024440c01106e51d0e7a18fe51f7d1a7617b82fd173517be0a981f489bf1534079817f0372074a176cbd118720bcc647424798822f6c1798c9c81330bdc5cf408590ee21b4042824705da562c04c86c109be247c48e8603273a0cf43a193850bdd137e436869d010a091c17680990ae6031406180950126024444d88a30c06088430c88bb06260bdc81c8f8909be138441645ef923a536448942ed8d3a091c2b9889b013202148808881076218042ae87430d8219f4936424b88b64e6a123c87f0132021434e82470e8617042f786c10cfa48cc308882f22ee21dcace824b03120bb23a1c4dd12b917be2ff860d11aa184446943718cfa42a2141c78d234d091e042809909ba17bc34e867d120648cc308896f1236092c12388ed12ba240c145920b11a1091e48184dd05b60a344ae81890c32246c48180c501860c4c4be813f05ee41fc4a94085a42e0264ac58247079e0212123d58b048e24bc99b888e848f091c49893370e85091e04c83710d3a230445385c32b164864360867d018a02e42de8283117a09dc417881910ee45dc3ae8221048e42140f988c3125a237a461c3550b31230626e8e191279229e34e85c3114e234a45ec911266e2472453d3371455223e34e89870b8625fa2a2c09b1da10dc6a2e958b0132021626e85ef02a2031406180b9012a02444a18283061a0584453887705ea021451588bd07620bcc0c48f9885eb23ec4614085812a024c1108085126223cc1d882f32071026604c84c5111d092e91982f70c3222ea04cc0b9018a09f486890f90132492c34e896905ea0dc412580950122232c460921d11ba13cc17b923a86e3245c4898911243a2494342923c8497026417a896921a243e4925869d0cfa025404885bd0fce21042a2824b243a13cc28688d701360dc4473890e91af23f4abd893686e3023c0498ea706e21952125d0d11252026c12548cf85b63cb22a2d58b1209092e47f8099249625a434e867d10321d7441791770bde023c049854512c2421412588e503e6235a17ac2f503e602644b490d121f2492c34e867d105e45dc2f7808f012621b4467891912ce2404110908511d2235e16d8eb4919f434404c896921f21a742de924b11ad0bd6868809912d2492c87c869d0cfa1f9c3ef85bd05ea233c9ba854a85eb434404c8969249643e434e867d10321d742de82f511af4dd433e90748a8b562c75742f59256259c480809b28c90266868888f0bde054434e867d018a030c05c85452b160a0c4a1830d02c2235c453887710fe21b4042c221012a023c04280930122) (ReplayFast.packedGroup 6 0x1c543ed912b0f52148424383b704621c2473b43b78bc6159c1db8c6906523a02173c5f320510b2e36c82cb062d0ace159841b1d010ace7488e751e560acc73b81dd07fa01940858e6f011207dc07c8dcb1b9a107420b8e871d0606ac27083290e221e6c38a90952286458c3d4859f0b4249dca7c83b707660b9c24485e723d10ace1578e7d056639ec15e890885670ff47488e7500ca042c737808903ee1c543d483fd0056106c20e84171d023a1c74184e106521892157ce911cea01940858e6f011207dc07c802b03523cac7469143055e0ff420d841d082e1c547408e871d061ea4270927706520b9476183b6855f3a348a18f2b021639bc0d48e911cea0224087810d03ee00ac0c082af0b36124474084af1cee08c415985e30bee3a1c741840909c224b2257c1a903ee03e401681dd05ca24ac8a6818d080a1d1c26e8e8322ca0f342f1822c856708c42fa85f70cf613d481642af804a00840c080d51d1a450c795810b1cde06a47488e75021e043407c802d0056113425782af1d063e6411890c51cee13743a042af805a12bc2558e811e56042c737808903ee06a47488e7500ca043408780250042060406a844d0e2a1ea43e591bf1d1a1df48a180f90056372c1948ed1046218ec73b86cf0dae07741728307044e19ec056818d05660abc2ab860309c53b4603281810bc60edc26e902d0cf617d4768502d8dae12b42a044af9e56042c737808903ee06a47488e7500ca00b4086810f004a00840c080d5089a1c543d48e8d228603e40158e87205a3a0c270927705ca39dc11885f50bc619ec1db83291d0212bc634502d9cde3e64814c4f107993e6603285e30bee3b46a168e76889b11347438409080e3a0474188e598d23b44472444d830212ac74084011d0a11342028e82889b3e64222844d2672347c309867b095a14fa255c4ab18d13a36795810b1cde06a47488e7500ca0224087810d03ee1c447468e87205210041ff8e811d0612ac815c4912a6140a60858e6f035202240fb8e911cea01947958711004a00840c083fd1fcb146c06a4f998c6a18e42f986d70cf53a3620184091d193cae01080250302035c75380d508223a12761c5e3046239da748c9431d8518968b883b683ef093c0158f2b03ee085228dd07d1ce107de28d8e8103ee3cac05a80f903020ab414a8f990b3616cc31186251e8e4c8c087846b1cda15047438e911bd53e66795824f0056085a7c7c02d005641ec2dc85f3052a3e6228dcf2b1f1e146c14a81f71e5600b412c8e770b7217d47ccd32318d13e3e795824f1d8700ac10a42cd9d8604da0fbcf2b049e03e401581f70836107420b8e811d0e3a0c7c7821d055a0b34736848d1bd63b0e86694f8859b00ac795824f1f1e087408782cd058e39f4a6b8ec29f1f07dc316859b082e3a0c20e8e8708363a04795824f01f200ac0c082311cee096473e831723be0ab47c4c40d1cd907de795824f00420094015818101aa08c473b82591cfa085c0fb8b9a9eef085c7a3c5b3294d3cae73a825b1cfa095c73b802b20a53b4620b85f32305125e0d88909057a39f20f4ced103d207ac24b4ed1805e31a2761c2591ced3ab60a881d29243098c8c5419d811608e4891400980120dca0c0c19d1d0a06042018eac830339c40ce8e851d4e24840c08e75034a011c0d981b71c2239bc73e808904b64782753c0e11da124864908e811d4e0e547084ea79d4e06047618e749d4f166c4908e81034a034406783891cfe00ec387808b011a022473b8e831cde54c42fb81bd2ac618ea490cea7124239b2793c03b1cfd3a9e7538e70968b16745a24ea7833a3a1420081811cea011c0d981b9036e38447378e871cfa03842468832833b0674115c3a11d1106760c08e751d4e39c40da8e6d03723a1c0db8e7d1ca20ac42ce848d0456004c0ce4ec384b63b0c73e4ea79d4e3a1c2048e509dff476c7414edd81be3b4673880471c213b1606f91c69d8706dc7384181830224860da8e708a3724bc73e43798b5e085a0c0ce6d019e060410a94d5055a3a0473881b3037206dc73790731d0e39f41bc8dea830302f400e81811c2239c449081df1ce600e40f38e770116069405e8e71036606dc7378e7d05ca096438d851b1d0a3ad607084030e1d1c6e73b8e731cf208e451343798e361c8c8b287a106f2075c0ef81e71ce639dc113823921e239e21bcc21729aa166c740840906f13abe8a88e769d5b3a1c753c1b91ce13a4639187a106f13a365cf8e809ca30e3c7404379891a0de269bd535011639da64ec2ad0429323e070870e8303060489e4c6988360e12624cbaf1cf131062ce92f2981f054403d4bfd82fe39c24aec1ad131d229e1ff832707691d9e32288a6808f0e9c744817d0746450474283951ce63a04023895c8e830b940c643eb9cda09ee1638e7c83ef07dc70880ed1ce107de0ed81f30b723a042d68e890b36035c060803900ee148c37b86f90dfe3a0c8c08baf0e821d9c73c8251047240940fb827b0bc65684322832d1d0a0fac1e34bd1821a51625d9c5b91ce92ebe0788e7091ab051c7364233890e12341194165835e06ac7368e6f1ce2059446a8e108e1b1e5c49787530e1a3a042cd8378973f0e3c7424b9b9cf645147394b45874e3a2257bc59b0b3a18e43278e8895eb01a407780d4931f022c12c879a806702bc059840107fe)) (q (ReplayFast.packedGroup 6 0x7dc031879b22fa458c1838e75015e08347404317862e022c1348e76862f0c1c73a80651cda018c0fb879b22fa09a48728e76860f09b40b38e6f022604440158f7685cb107448b42c9882a560a132c5430851082e01080250302035c75380d5081e3a120c5c02b041639d4132826b193a082c73a826504d6019473681af015e3a0424681671cde044c08881f701f200ac6f587230f42062c8bc808b011a003473b8e8306f6166c841821d0bf20b2433d418b8056062a132c20b1cea00ac17282651dba39e412f818b8316166c10b42659cfa02bc74080f900ca39b41728deb22aa082c73a81af091a018c0fb9179131e39dc13282ae85cb082c73a82ad00564f62105c20b1cf2019473681af015e3a0424681f701f206041318f2b055e45e41568306855f00ac045808d1dfe39da105cedd00ca39b40d780af1d0212340fb802b02d61674744820b0116023473b8e83045b09a48ed420b80ca39b40fb81af1cf602bc740848d01f240f48bc8151055a42ca0b5c71f2a5a0dea0b3c167004200940c082631e560abc0328e6d034e02240578e8100c607dc1fe8417083a1c547418e870f420ca4246837282cf39e40328e6d02d639d410582b11cfa0ab40b383b6841739e40b38edd045a02bc7408021004a060410541679dba05ac73a80651cda069c0578e8103ee03e4016818101a609bc1348e7d1cee0ac41728167045a06342048405080213747438e831d0a0f34315854d23110c1e158830d1cf9083678b820c831702bc74080651cda03e401080250302035c75380d51d0a103c2058e87081a3a0a0b5c02b031605ac76e92d51cf105ae0c58307005605ac1164307815e3a04010802503021004742826d299639c20c5c02b031609ac4978214845b02bc74080651cda02240d380f903ee45e42468e87229e05449088e70831739f40578e81004200940c0826d0316082e1fe84011fc9062e03280af04da3cac2d9859b1cda069c0448e8100c607dc07c802d00360084012802b03021f2c38a87110efe1e84865820b1bd649d47438487083a0dd41948e8303161b3c2a0846b288608520c5c307129239da057c3951c22062c2cd80af055a019473681f7062e39d41588e7d045a02ac0d3812d1cde404c73b81dd12fe081a133c6f700f508b60328e6d015e0c5c73a82b11cfa08b40c5859b055a07dc0c0826706190ede0c0830c84cf09841338e791cee3b7449543178b72062a116c3fd015e0ab40328e6d071e3a141ff84031d063a1c1168e75056216a2165c49b1d0d062e05782ad00ca39b40c0818b1cea0ac47118e7c831700ac10c40af883602ba09bd1751ce102be09b90cb0dfa0e5470880af1cea062c73c8389074a39fa159cedd00f508b6032802b08063a1c83d8f8f052a2474ab48114831700ac12f822c815f0e54708813721961bf4390912b03ee09741598e79015e062a159c1f702e305c403b425d873605c60028204826f0194736802d026e06bc0d38e871cde0444089849b0a3d04de0328e6d03ee03e40168021026e121c1c2859b072a38441c78e711d0a00cc7538bb302e220fa0c5c0651cda018c0fb80f9005a0acc12f826104ba39d473e8e77035a022c0c5879b1d4e2e7a159c021004a0604157cbaf01a908b62dc8216841700ac64e418ba2aa45f409b8dc9245505ae156821882cf1cc48be81dd05620812032c1f701f200b4085810d021e39bc044818b0416098c137826904da39e473e8e771cea3b7417280650566059c74084ab1d0e23947419277080e44e20b3ce7b02d6059c738416b831609b473a82af04d239dc87282ad030205340c5826d1cea0abc1348e7703ba07dc00d82631cf2081c2ce8e8900ca042c737826f1cfa0b9476e810d0416022408780f900561c6c0b5818d22861c442048e8703fa12b43bd416b8036062c05f826d1cea098c73c8e7b03ee05ac70880651dba082c0858e6f0112137411686f9236a10142008e831d0a0e6c29d8f26845b13740c5826304de042c1348e6f1cfa39dc172801b017e09b473a871b055e39ec0ee81f7040e1674744816b1c22034c016802b22ca1e4c11685e303fa0f342b9858f1d0639fc19483b100760d1a0b5c16b22790abe0c5826d1cea01940858e6f04de39f41348e7705ca07741318e791dba082c069808903ee03e4016874722fa4594397879b045a063420285e3055d0ace0c5826d1cea09a473b81dd04c639e476e826f1cfa034c0858e6f021e04340fb859b09223a042578735040d0abe26e83cd1d05082e0c580bf021639bc0108025035606a47438e551cf9062e012802103020acc06a80d7055e39f47488e7500ca042c7378089021e04340fb802d09c6082c2f184451d061484165844d0cf617d418b8e77055a050c0ee90e50e8e45f48b287a50f3608b40c583b68597060415782cb1cf914860c0810d021e0abc73e820b088a3a0c2cd84910a423a02222c5f3059619ea105c4e3004a00840c082b301aa035c1578e7d1d2239d4087810d021607dc01694730c6e166c248863d1d0214847419029078e0f3c22282791d0a0ab4200842b23e6082a290c0250042060415980d501ae3a4473a81f7080a39c402392811c21138e012802103020acc06a80d7055e39f47488e7500ca042c7378089021e04340fb802d00561b3c36c86dd0cf63a1c0d582e71d06101c27087110f96) (q (ReplayFast.packedGroup 6 0x1ec739803b03d2431c4bb8e7e800f094c0238e1100061024738907d127a0974003836b0e9d02be00180d7008e3844030816b02ce02bc742416580ca06040b78943028d02be7d780011279008e03281810315000e0118e8102e2000c20c81651d0d000e0118e8102e2000c73681ad1cfa069c737809100de06bc72a8e86800708cc0118e8100de000c73a80650302053c0a482ad02a202bc37b913f21ca39dc04992fa815f011c70882b3015d08ce0b880231d0208cc73681af059508ce01181ff89463a020b8c2331cee024c0b880231d0201bc05780031cea094c0238e111dba01840c081ff0f360234741841325f508ce0b880af000639d412980471c223b74030808b0f3607fe0238e1103fe3a148bd821d1cfe008c115c3891d01087601d893c83ff008c72841e980ca06040a88147057239ea0b8c0231d0205c47438403173d05c60118e8109362e7c0238e110166008c74080af000639d41ff8e83055e54c2011c1710166008a0c5c16f029105c60018e7502e23a140b380af04a6011c7088edd250104b615680650302054409688d4825f05440328181090e04bc0f441678b3a08aa011c0af000639d412980471c223b7473d80230b364a042048e871ce205c426f8e84804705c474280af000639d412980471c2209c40c0822b0b7a167445086e910723a0c7438e71004639dc8a6913f0dee0e940b34023aaae4ba42fb802323f64ce20b8c369015e000c73a8253008e384476e818102e210040c58e77012609a406a806b1cda07fc425820b80c21e8c3cd870f1f5e1bdc8be800500f604c410241ff835a082c73e418b800602bc1b4817100ca062c73e826f03fe082c736904f012239bc0d58e8712fa39c2105c26f0302069c7378091257e03520ffc0031cea07740458401008e384405782531dba018403281810f461e6c7d786f722fa121c03d820502a204c40f4418b800639d40ee808b0802011c70880af04a63b7403080650302062c3d1879b1f5e1bdc8be848700f608140a882b103d30524736418b8802011c70880af000639d41298edd00ca06040d68e6d031608143a7913f0dee0e6c03d800702a20524243836a831706b473682ad121d000e13680031d0a01b41158181010a462a0b2c18b1cf5000e03680af008e38440c081e91d12021406a820b08363a040b2841d082e08747438e83055a0fac4b7848d059a53e400181fe84173a24105837f1d01082e2cd83fd008e38440578edd0302105c74191d322c61e843da870112c201ec2a18ead1ce107a62d681e91d0202bc0c0821702ca49a20f4c5af03d102be0578e788317125c0d78e6c826f00ec46940af815e456474440af808e38440328181010a02bc2cd81371cea10348e7818b1ce600e41058e8100ee105c20e86f71d063a1c3cb94f91cf612344b382328417097c1bc4137815e02140c0859d1d02098c90640af815e227c057813704f60604105427b8d5201bc03685bd25e201ac5fe82d4826f02bc09b80cb03020c5430c8284826f011c708806d1cea01bc740806b031639b40c08e7d04b606b49408e430802054409b8e8483ff1e84380893c83cf444410b40af810a011c7088181015e098c74280d51d4e106c20b8e811d06474c3cf912b03ce148c01c8e73239e39d48a68eae83cf060404280af1d0a011c70884171d06106c74091d30f421c043cf912b22c6023420e8e8707fa3a9c131862d03ce39d42db81ff1279082e4018e7083ff011c7088065000600ec01c8e7f1ce644740ef8977055a0b147c441e7808e38440c091731882246473e404f809e44f20cec41704c62bd2023c0471ce105c67408e7504a6019c75383fd00ca060420b841d1d063a1c046832902e254bc3e587a30f36167489586f722c63a241b98233055a0dea0b8c065030206bc7388e6d008e082c70894f90f3e1e84895870100f605c40a8830682cb09c420b8e83083a3a1c194808d03ae019c75383fd00ca06046e58dcd03fe077c0f38e731cee094411c8165033a1f2c3cd91a30c8a46fc8b1902506e60dd42f482330916122424685a51cda0b8c13d416581a606040b283eb835e06c41f54379883611120f4c1e906f111165d7818124d110360c08baf23b9101e15d830c876f00e418bc0d700ed0c1e1568146855f107c76e84a8841b15842cb420b80ca060424381f782d205220c5ce71031605fc73d418b9d4e3a140c0813682cf0e6473f40f58f46069c7318e6e815f03d44904065805a02bc74081671cde0444089806507fa102420284011d0e3a0c74284ed079a0f142f9867b0dae10ec31940659ce20c5c157818b1d0e082c10683071cea02bc74080651cda018c0fb8021004a011ca618e111cf23ebc1db879f0f4244ac380825d025a01ea1dbc0af1d02062c74380471c22019473681f700c6083418b820b055e3ebca7c89111d050c5e18b820d060e39d40328e6d03ee03e413782691cfa39dc0d682b123dd0c5e76e8316841b062c743820d1dba082c18bc2631cf108360328e6d090e062c743820d035a39c41728e7c841b101c73e826f041a0ab420383b71cf908362038e7d015e3a0424383071cea062c7438021004a060418b82af083a261c17286dd1caa083457b8b4501ed101e0578e8100ca39b41838e7500c607dc1588317055e1e6c8bd917d041a1674744837b82e224a2106c0651cda) (ReplayFast.packedGroup 6 0x20ae33e882a88871afc221497d8d0a35924b7c4fb2409027e04f93128e27039c389420789da081a4b3c057220d254e0d39546929313b4862494384d217dc11b492f8ce24bb2496c43b12570d541f9479f8ab217043cf49298cfe2632490c50306823e4a48ed46b233a3ba248cc5031df5245e2ac81650b7e3ccc171491185e6227a487c517276640248874909842e473c2b2859291d3176c50048e58d0e170430686b291ab465c84648d38d364a147bd826d25f11e7e3cf92a0840b06e41024831a50a09b4418489f8516264a41fc6811de120c620e86369023141c9c142af8d020aba3edc11929c91f2e33e930a8f5f182440b47a98822003a3cfcf330b011dfe28e92cc8efb142408c86f320151dee2ed86548eb74a2c98247538a0e53823a7c34108a6046492a474b88ba4e4c16b47478312363a3a0c5ff0c1a2caa038c07109e5093604d850b2136093239ac6a505a255ac16a4733888e136a398c60f2b0d1c861aa8f808e3f0f0496e846b024e0164028925c8e3717ec13486388e2b530c32a453b8a7623a474747118bb2164a0f3c2d305aa09ac0f3470d83120bcc88588312a7d1c2618282d28dfb04c46eb46fb87621f542f546e9831254fa336c28d28f118ce6f092148c4b0bc409f46178d860a2c40846158a5e118c78d45f9825a19d4a9345e980c601840ac45e7838614fa2dbc2f70da916be24f953a852719dc14a829327c516a62ac86930cd9169622e83c125ba121207ac561025a083492e81e100a603d22d0c5ad2a410ace20a82b28b3f399c1ea8e648a9b3a4c7b2453b812e23a47a282411e9d14e600e802b024d148e05f874a8a43039c052451f8d861f9a28dd44521f5138e2ed881a89bf1a8436f44af9c461b7a255cfa31d4a08fc7db44a988160f1224bc25b191d122e49e8401254912260db903f03a1113605c80c303a105be110816e888b205c3328580881b0a34a5093ac880f3c548854199820a0662051c05101450a6614c86ba87d711ac23490a6876f282c5d5437b8c1e182c5b04379a75236921bbc02f06eb09a4117436b8ade04b21b4c02b003607f21b0c6c327950c5e30890d2860f0bcc72542e58c2e1852171c34125a10b361b084848597199484f42c9851a0b6c09082aa827f0a3416d813e8583198432e85091de10ae61c09284856f0fec1fb82b3865a0f32157c50902323bc2142c095082a454a003c0071da63aec11c8ecc84f710ec1fd42679ebe3c740a98e5e84bf143c6b6425d9a92145c6b942339aee352c6c7422b836654ca103c1bf0a710816867853e83ff19c433c82d283d3033c10b41c59b9e3744996407780da01da0c5c60f0f5d0606307809b0a164dc20b7c5fd279905ae40d952a82cf0884aae416588a60d042838472825f071429f412d878217ea07ac0a1017e03ac86f8230816b14242828d2881634f5c9e88d28815f0fcc89483f880cb19dc33782d0808f18242ae875a8067100c0d887a2801f09bc8b3400b8b3a081a003c007205e08fc7ff4007848208ec7fd40058c6218e420b85fa80070fbc38940019ce2000400180f11cf2095473e82511cee094c73a80b5000e39b40028e8100161bdc3868487091a0b94743400b800603c473c800104aa39f41298e7512a62e6a002c00104aa39f41288e7704a639d449787528003000c5d7800102ce100c743841f000a3a0400180bb008e03dc24d8032800b000c200851a8003001473a8001000602fc0c084071cf500160c080051ce6076400180bf0002002c39986f68017001473980471c2200e40b54005800602ec0238e1100ca003c738907d00161bdc10e8e7f000a1d3c8be87a1015e022c0468e772afa3a0a057c0471c22000c738907d043a39fc06b80610f3604bc1c48e811e1a24f2002c003000e39b40238e11001e39c483e800b0dee087473f8005040a04b409880af045500160238e11000a24f2005c001008e38440038e6d0006035c0308065227e03d40458089001639dc73792cb0409003e00080071cda000c05f8181001e02c40d78e091d0d02c60b28002801f001c736800301ae011c708808b011202c473b8e6f2596003a0b2c0d7008e384403087a304cd00060018c490006035c0238e1100c2001c7368e7d035a05943cd917d0f461bdc0008e7505620972000c001008e38440b780391ce6077c00180bf042905be0038e6d1cfa06b40238e1100c2000c06b81650f461bdc0b741658002001c7368e7d02ca39d4158887082cb34dc000ce7d0002059473a41718a9e0b220b7c0471c2205ae18b800282cb05940448e6f00ca06040c84165800e39b40d6800301ae011c70880610f461bdc0b38165043a39fa0b3c51b000505960038e6d035a011c708800301ae02ec05c80651cf60adc16080771ce600e4387407783be25da011c6fd2265000615680071cda39f40d6800301ae011c7088e7120fa03c473c80231cfe0e24740820b0002002c8b4839a804700ec10e870f0dee002c89f8204800f000c5d7802303fe39e40b28e7504a6008c24380070dee1e5c89f807702ce081c009837680ef008c24380070dee1e5c73c81651cea094c0238003227e019474280f708020dcc0098205055a1bec73d4007808e384400180d700ca06040038c0f028d001e0238e111cf2059473a8023090e000c06b80bb0172019415686ab000e3a1c25383b700ee)))) (q (q (ReplayFast.packedGroup 6 0x60c18d8957022e358242bc06d00d60bc416788f505e6242a424c6db10f601b4035884911f224bc17882cf10b2215a497c8910976394c42f48f99092135444848499092539c035806d125e150c237831511f2519c26d48f99092150c26192890d0621349d148498a8621242618ef3109a23e2727c2f30635213636d887b00de01b4035806903aa3ce47eb8fb91c72213497e48499c9e150c43d86db019202ec037806d00d601a442481d310ae3ce47eb8fb91c721a2c84582b1274620a420481af0f1a4a5418f4e4f88a61404846881f0ea211d408b84870a8611bc18a80c9017601ac03484db03a2060a47ccef32745124e22c84928db7054436d92bd252e4a6236dc151019202ec0e5831510f60334064806d00d64a3c25a84c71e7223e44ab8131091a23d47ee82cf25121b6c29f48f980d6224479c928f00da3ee447c8f15059e4a2417886831c9d3c5677990fb104e1f94471848d221d23e61589310862b4a7c06483150d323c5428684ae862b0c542eb85df0196033431c43158196032405d806d00d646b418a84d3098222442a488f909b2074c7dc8fd505623ce278bc5fd0c8d3c5626985489e1b13fc28f4eff80da01ac170828d2aed3bee22e835309093bce344868b11c53bc633b86730cf249e42dd4eeb8bf609a40f74ee78b5e547c8d24edf86be4aea76ec3550b213b4e2b281df0b253b4618595629d9b0f544114ecb8b0a3b267f394249d633ac40cd8f08911f0244986400d8b2207f2004c88f001a0022762c4eb082a51f2761c67f0d0234c25edc68917b53b060458087011a3b2275dc5c515053ae684484849d234b8ca594e8f873e013474883a71d723a3c0ef804d00d24bd410b813b03fa031475b85909d730e9c7488eb925ea077ca3a839f009a07f416d94a90b213ae61cf804d1d1d3abe3548ea69d5b065408a4ea7851a4712752c67b1d3311ac23480309d27300466282f318dd0ce619c94a08a9b3a4c2a68e9507be3daa748c04d227a02fc8cd839f1d1f49148fe4e5f85460b4a639caef147a09dc542471b8bba39b2313c5610c4e1c6a57bc50715ed223635e86c318e51d9e3b381a7035a3de23b3cf2f03523cea38bc88d1cad1b8620b94ee875f038c3b34397811246ba113d3a51b310896343912683eb424487a414f80d2012cab341358a124daa08dc09b1d31044622e846b024d037e8228eeb0476415201ecf1d007a0c147ca80df02223cb206fc03d060a3e5478e80df021a0aac088ce8f03363b6206fc03d060a3e5478e819b1fb63b640da80e703a2051c25f814e807b0444825803d1fb63d7c3ac87190dda40141558f2d0036397c133867301523e5406f905d036e0c3c244854f095d037e76286f72302037c960901d0e9a40d40ed8239044d044601e8fdb1ebe3c748cf82ab1e5a0a3c376949104ce40d48a3905d03ea428480e403d9fb63c7476c803d05560a440548110807b3c7476c8fdb007a412c078819b1f2a02a41b4827f04fa176c9bf403d9fde00f2088c19b1f2900f676c8f1d1fb6066c7ca81b31d223a9c75287071fb63c740cd8f95036602a40888e91032a044c06d803d1ebe03ec72f80750dee1be48a48717023611bc11284ed20de06bc962813520ce121c8154225a06a08ec78e803d01b602741e7808701f6018c835839720ca48041b78a27147208941d786e09d4f3b648bd8ea71766397a753c1b31d4b03b49034e9182a246141334e8f80a602840738fda9d1b022c128879a9d1321a48f394f89d0f110432a83f701d23a0a742d3b50a0a3c523f8c50706821fc41714e8387ee4b4c1f94e819d0233fc3078b7a9d0318343058b429cff505c5bd86031b5939f6306860b14551bee22c81890df539ee20b927a9cf31a9429386de9cef1a3428890fc9ceb06246e74e738cfe181428f47f38cfe1fca402c7710fa20bac33588049ce311543618ef09cdf181440b476f85e61dbc6e74e6d86aa430a733c50d221d39962e88f7a9cc70bdc72143dd8a220f726f5c41707891f663ec87d70ef221146f54e5185e609aa721c31b233a465270fc6770cea050c08a44e789fe3032135c50903121154273953e83ff07fc135892e9c2314148dc4e0985e646e26f5cff529353746282851e9b9f0bcca9f4dcd8a5e3fe435186df07b6284a6e5cf0b29d23d0a643c509190d37265488605152d36961d183fa9b231a34a0f4d8f8b2e0834a8445b1888219521edc6ab08c614bc7fc86df07b60c2418584ef082e0c1419d8d1f0be606447a8802b0b6215c4acc86349aef32d42ff8cc091ff23fc50a85ff1439284e0de84ae91ff18142fe8a1284b7279430289e884b3096c12c900c9003347c27744a1a8ae07421eec2f710010f6e231852f1ff21a8c36f934d07af06f40c343d3894223fa05bc3d707ba0f8c77340158c1e182c300801507b60f4c7658edf1c3e3b0475c825b016d35b6339867929ad2f6e345868517b535969d48d909a9318249f048118c1620423d4c0f30f5134de27d8ef2993b0ef4ac94c498a0a0682434c40510d131061e888a6981f10047aa419d812a06720fbc1b503ed2ff606f8fce976703647b44baf806a554a5d5c6a72a211dde205877692fb1abc4be4b9f810e54e25cdc28d27dd2d1635e936695ef1a1ca144a018d024cf240ac681102917c636085f0870f019c1c34987852a516a4bfc60b2249) (ReplayFast.packedGroup 6 0x1f560c484590fa913a61d8845903124cfc27449578a0a1aca3e6c1890f9925561d891b6924743dc27447d58faa248a3e4c1890f91254635088eb0cf5252e282867d105656943c686450641251e08a82cd0061251613b8fd2928319ec9ff847d07e524e605f90b09267030406881ca8a6714cc06a492f89c23a22037c06f1cd60f441ef8e1c8a5b14b436f492185e6440c44f491581d20292004c0091d71223e004888e9217002475248f980123a6247ac0091d2123c600489668f5300243d4471580121c52149c00905250fae00483ea850b002414248eb80124b6a471c00928c11036004840c85cb002417248b7801225da458c0091fd1003e004800e91570024a2148a580123ada44bc0092995224600491569113002472e48838012530a43dc009290521be0048b9a90d70024a4c466d801219b2433c00928a110ce004843290c70024a25485f80124c9a1b1c00906c521760049256909f00248f2484d8012456a425c00922d51c76004871c9087002472a483980124302419c009214d035600480d4889300242244031801200c2408c0092111203628788d48f73149c78d46e78a4e549437384f28dd71ee414586ea8ee70d043cf457784ee26322bac5770aea15ec40a4743a3ee19849e5471990224c22371c1f30ca7045c796464b8a021aca321c1891a6e1dcca9f45bb85e638422cfc0550e3115e630b8579259d167634586b28a930a2c921453d87623b2a23bc02b26e51086315822e87370144242433f814e4944029820c863f0f0470384f285f3002474c95030061082629386750be613ba0eac0090ca505ce0e494c082b34b0c9f88d4881971b1c2a5880d0c950326081814881772f440a4406f8b3e386a036c65d0cce5392035c66725cd01a6229883e80bf115415740218bbe46b200bd13f0dee0e6a004c0cb0012032405d806f00da01a40108017039605cc24384c1096a049c02f898110ce252c08c8e211df23c142ce8f0b0e860e841ce89791e123c0c19f83430915017e0b984bb1122141443d84b5019202ec00481cb0196017c33e806b03aa1a1c97e90fb103e209c41487390fca1e343e7910f0a960c6c20180e304aa06c40ac93cb0c86448c3988de883ab218c08c894480d705cc25d88910a0a21ec0048021002e12d40938487019202ec0e5806f00da01ac0348eed1c423be478281d51dae443c2a5840901c20be497786e308424bf4345820885f31a1c2ce90fb2382207c4198739276907560b984b5110505ce0048021002e05cc09380c90176072c0ea889109a60024427888911621df444141d580120754035854309b60b74946884f11060464776417390f6131c4488009099a0754036806b111222c4170908d0a0a0a3441488d50f1a145c18d88b705e21a9416c415980de01b403580691bba379c6ec820b1b89033633c8484819701b403780cb109a002443d80cd02b205cc43389571312188c2b38991294623d417e90f510861db44c9828b121505ce037806d0d360be42dd415982b214f4a19889682b30334036806f03aa002443d80c9017601ac0b987250f0a210423b889103a614f42a482dd0a1a4a34437884f10962224a7b81591e6a3cf487a8519107222dc9f2831e8a7b032c45844778196134c45841738bfe19fc35f80cd00de032c426800900d21d440b9889109a6131c43389571296114c0b2893308760ea419e811908ed05ce06587e70a0222c42668882819b032c26088b0819721ec06585bd0baa22ac35b88250de2352443540cb90ba032c30c80cd256a4a6c28692cd116d03364ad93f505e2537c48a40cb80da01bc43d80cb0d4216ec2ab928710be254425a84bb29d64a6c4a088910a7a1434a6f93a30d1623aa065c06d00de033406581730d521a9c471934112b5217e2b9806d00de188c350896d0b76217c4aa84b5097653ac94d8947112214f428694df27461a2c478485f8b8a1adc40f88250fd61bc403780690b8a1604a6d864690bb075435780091dfe0bc4729887a909b175c45847438bba22c236dc2f3293e421217cc567114900260ea82db00110ac636094d080130024267888280f7156437d4009801221ec42f886f2366422a004c85f0db621bc43d868b02a20754035806900be13540bf908b1122207c41385010e721f943e7910f0e864c442a584030b7a0bec17c80e30f46002437b82b100f638923a1d08b104e1f94036806b2622152c45582f10c8a1d0a055c0ab00e918ce31983208db721bc43d86db1242213426184d510ba2242426c86f109a1a2c31e88f892432134437885f0c7a1a5447cc87b0a12017c26a908b1122207c413882927461ce43f2878d06360c843e7854b05f60be4201931c90bf1b6c458485d9302255c30c890f1321216666f9310909b1a0443781d510f60b7c458908b103e20a43c6959724a6229430988b6801321ec84588270fca01bc036806b1c964e8c97e854b1e6a3eec17d82f90812038c24680089093182c49046f38de6142495046db85be07522bbc57723ed0c5630585592191075636d81d51092217426386db03aa212442e84b5062a1b6c42488671122213442f484983aa212426a8891099e130c49c884d8d12423441387e5109a443a424c1d5062a133c4a541d58db60c54424886709aa075242bc559244d075618a889110f6212436d886710ae01ac03481d50986)) (q (ReplayFast.packedGroup 6 0x2eae96f84151059278e2e0850b1525251e2e08ae89153170455a482d88ba4b722b4c8110cf50c5e2ff8a38828b02f49fb41418d520b441698213028249aa03ec07d099e01f41218145062e18641468085024a047c47586a90ad11ea61858309086d186e1cc8484862f0514146807d0d52090c30c83170ad323042b4845b0cf515a62638536862f0214146807d028a159c2b484c70ad6090c30c84b50c36251a0a2c28d00fa1aa40428145024a047c475815e858b0a9416a414584860c5c21e85bd010a01f41468619028a0b143088cfb08960e64242845b0cea534c223841f05e219f41c783a329461ea41b682bb249e27d44549105105a2b5a454c9e328191206240867a862f090c30c81450b7a522c32a42c58d52117496f8e9f118212140de856706a651bc97f415f88fe19ea0a2c6a900fa0a3416288c1028a090c2de815f24060d4c1fd90d5062e0ea20afc07d058a12d41218145098e18642de86550d5201f414688c10486184467d8d8b1b4e09c487d88290f1a057c9e542c580fa12d414682c525be06ec2d99576858b01f41218619096a051426385671b1601f42b48da7048619f430d83cd240643ec40f88290f1a22a4138815f058922a612185bd0ca905161218619051a01f43548447087a184425a88a9028a230622e867a828b369c6c58cfb028a369c9e593f5183e0bdc63c48a980fa0e6404286750ad615a42f3cbd109090516675814482bf4e5460f91a718f104f616d85e7119d01f6121807d098618646d385bd027a0bc40af84d521f6207c3a888a911824fd455e8aad15ae140498192a1022e0cf446789939d1e0ea2454c24300fa186430e8d6082bf090c03e84c3027a0bc430c8da7088e10f49fa8611132504f616d828d0d52021475382d1027a084c21b88c111523a3c0af88ce915304ec14680850b7a0ea403b8163119d10de21b844b01a9179e747818282ff1aa4a3b412f82fe05a416a407d8486186c45486af09b60a34097807d092a3d1a097c07d1152090c5d585e70c3204ba2f3c28d0bcd33de18480d48bcf1aa430c85e705b12eae2de824307024bc430c861d093e5294abb407d91521abc03e84da932733dc0a241c786d211b20a2cc6d19f64f2a03ec2430c3616f41c0807d04861aa40a285b3010a084430c88a90c2223d493093ff038e2eac636867d19f6264c40f8ee921f62ab428a89b097570d5c1fa90d50751264e66582c599f61f9a0e3c07d04861aa41c081450b661864454861128ce12649308c6d087a332c0e38f4d05e233ec33e93f523722a1a0e3c07d04260214121844b01aa1aa41c081450b6622a4a33849924c24c8415d81c6828b19e416284b080fb090c45483812642186433e80850b7a18445d594a318da187433a88eb028a0354225807d07520cf41ab83c719f61954277939104e24f2c3f386610f0a47dc1908a749153264c28682430c22186425d8c6d259a2af44548a3f155a26c430682ae9327090c2238555048612ec30e90f10c2218642de85b1132511a6234846b078e02a42794da78d0a50aa4c9cc6d132635f6774908d1579358616d828d0d520b4416a81c106252f460928bd089eb14fc0df84f4928f19d429b853f038606fc4a395089a6f0c4c16c499399f6264a67cc5b101d20ee24c9c67d103e55345449597154d22b64788484915328643be8d3284871abc121954a8a2b046416042438a2a12ec28a86ab048617145698381115226b445684b5155122b6282867d02323b5c887850d115a1a141608af10bfe188c57548ad82324c6c87d8ac7104e118c3948993096122a626185148aeb1afc9e545158486171428a8575098e2aa22bac2430b8a15d455c877d135915d626a8514820b04140cb45198a1215d228ac6af2a96090c2e28cf915a62ae44d68ebb0d12141445688a90efa4234554881f104e20a446a880d25fa1ce43f2878d0a1a146428a8ac70a960c6c96f80e304aa061489193a11bd133e612185c515a62ae467c84cf155133e61218ebb0486171467c8af11c760bdc5364cf98d12090c2e28a6d0d86141433e86231b5638ba658c6c3271915d62298574973707240074b758a122e6a121c24309762dd2126c60f04992f4608f8030855f114c1574b7596ea2aca5cdd2fd0c824f2a5bac24316ea269c3be84c715452dd626a8242932704a40aa4989852a52c247cc211294518fe28b867d0c7d1b4647c840c8c7f1b4431f87e692eb1af435f8dae84872b341218add1326299c361898892e31afc708494b82060b52473c98728f518fe31f93488aef145c9664243848609d6570827394fa24745334243959a090c28286af0cfa188c5cd8cf904e6170c62d8607196215dc5ba427398be2de413a8da684872b34311850504e6317c6d38b79048609d63618687246109ce2e18c5b19622dd436186091295090e282897518be25c465a8d2f1b4e2de4361868727464bf49e590fb04e609d4121881f104e20a439c87e50f1a31242a5831b0352239a5cdc4b506a616945cd85c31afa20346ab4b9b98be35643e68d7e932717f456d49918d7e2b6a4c4c94b14f925e621283e8900b0c0ca5e851103122014420457988aa15e2405c303211e45dc4bc880a930304c487749798a1a25b4a9f49778eb61dbc286896d830a4b7a141c277050513a611084e892cf143c876495b813607123fec2210ff9) (q (ReplayFast.packedGroup 6 0x1e1c3b88751104243ec28d86630d0e02dc1758c229dff31fc51586011655304e415878d0ef20c6460993cb182b1b0c35f8c149827198c34382eb18253b7e2de808505261a949b785991cba19d40a182d90dba0e247a84ecb827a1a9403e80850b7a157c1c0943d250a084442e866d21b9394e2c6866c9b6b09b416c4435886a170c9598aea9a0b0d541fd4435886a36d43008d049afb19548cf83fa8c7f141431f4b75867a5382454c3a92a624fec1fa80c101411dfe2fe860916fd1d4e50e8603137910d62fe86071a0504f609e84c7086a35f44be88a900fa16f476b8e530efe430c19e835516ea170c5748ab50ea62a4a5bacaf115721d4c54b477f92fa2dd476585c315d22b0c3bf8ab49d972bc455c877f158d2dd676586bf010a0fac69d90fb103e1ffc5ba8af115ca421c96692590a1a5502729c07d0b7a206c4618ecb25661afca8e4d7d897604f221ac07d0abe1aa4146813d115202142de8f7b03f207ec4858e6b086a35f45568a9d0efe2a7a6bec8a900fa04f42de8f7b03f607e47358435266e1aa414680850abe242c2c8833d10621f044138d7c90634b3c55794e3151910d672986a90b7a0e044189285086a4ef276bcaa50b862aa275dc50b1511379e1538008827b01f409e83591d5e07ec0fc8085001201f409e835905523aba69dced71505278e2b189e29327164476f89398cde19dc33a81e70206052406781c11bcd04f669d82a300fa34ec0fd813d03f2264c73580850ac219b42de90c30d5e136c0fc8938932722a409e8d3b1d763a64454813d1d961afc03e899305e247c43018eed12fa4f2a776c28d010a1aac77682d89de70a3404286ab05aa3bb60a18cde9c5f16f47174ed78b8629fa765cecb15d538be71785909bd3217c6f483a893274fd44c94ecb8b862b8a1c2c3a901820e1275dc13d1a763ae60ef94469a7704f44548e9900fa3adc19e85bd103631b44618b3f2a1634ea75bc07d1d5f16f42cc4e999702170c712cacf0a022a925c0cad30a022aa24c9cae90b862bc20bfcdb50c062e0209ec07d29b21abc03e88a91d3220c426d807d1d72157c35485bd027a38942c9413d810a01f475c835d0696218c45486a9027a05fc250c2db131220ca1bfd463147d05fe2de86a9250a0dfc40d954902fd04f6354807d0abe3ae41ae834b010a0844018813b286a3adc2508eaf036e04f2418c55f0d5202142de8381250a08444c9885d1ca620c499049939326165275cc07d0abe16f42c84eb780fa3a962af92088c6f084c31b4e9980fa157c2de83990b211286419813b05b6047475384a103053a464998554915301f474885bd1152483c223937f04fa51342b0881b010a19b42de881b26fe09f407490f10aaa507415482a328d213b44814e9180fa16f4454920f088e4dfc13e90f1010a0a4c92286a926be157c1ae81f9121612eca0e85548a5314a42aa48ad8b7a52b404285910cea19bc4564e558d7e1f9cacb86031455394e2b0943c9a774f2c330868723ee34ea454c07d010a16f4454835929da52b433a85650bcd34dea4491bc91531abc03e88a91d2216f469b881b010a158433684da9c3b152c4d24d3780fa1abc4548e9109b616f403e88a90d5602141498e5503f607e473581431c3a4db46368b6d083e34dc0688e529cd702142de8e6a9cab1abc03e88a91d22136c03e88a91cba4f9c0a185bd0b2616641cc866f010a0a4c69b80d11ca93a4604285bd05b63a240fd81f91c5e164442e89398276047449c4e8985b616f42c982c91c5d39ae42e8d9d914a16425b6c67d16da343c83a8d9c96db3ba4a858827266a2db269bce6b01a6085c69b4e6b8b7a46f272ec0850b7a16649f3885c9b3b36749e54e558b7a166440d83992379379e2b2821700c924e69418de712724a0ca1782ce9ca7033c31d4e2f810a16f46c5813b114922a6357807d26be38bca6c88a909b538be03e861d248a0d2c9af86a9010a0b6c419811d02764a0ca178ea69c4b0e3474792849c3b16f470dc355218610f4461933703f60fec703d44d014137a6a9883f49bcf085c74789390305362e33b8d8a9bbb02142de88a5116e16426c5c66f1309337e41985630cd90d8e2cc834f06c5278e2b28bd0930b0b544c282d28a7f4f5429f49859da651d20e8c0c101a20742454c55f010a19b244ec14905a51eb687594348a5b1a94185852c8e5f114c9c343ada3ee344a139c0a701ed090e30685ff16fd068e87d88290f1a209c3f2881f0e72208433e8505221e152c97e831b0806038c0d88255224637a48da860f01364e8439783610562068c07e818c8447182ca78407d84460eb403e89a70976131c559877d154501f6121807d04460eb413989470c26170457189a90d7e17fc2e084bb098e22a41578aa4875b1354111c07d048609cc4a386130d4a088c56685bd14ce29f456c8adb0d861a1c97e827123f63772111c273128e18f433e85c1282a228444e8a6914fe2b8c36185ff1b16278c54987ad1e0246e466f923f20ea088c11083ad036226126eeca910a0618049e54dc58cfa263266fc6c3247e337c8544d8b8b7a47ec1388d8a84e735841394da7923a29f26c5c67d0b825054534898d14fd35862e08a69123a29fa68cc02f003e07f2675c5171a3131e62858ccc928f251c5704c1f983e2acc676941a983f1704a0a88a928822a4a113c2271ae1) (ReplayFast.packedGroup 6 0x2d662de807d16b2111c824865496b316f45ac8b6d00fa34149ca8c829a0b10f425a8353240631f61fd9531276d2fc653e85c114fd2db65ac85bd16da2f56a7683590cea1664456c8ad09092db603e8d6114fa01dc9a08c7d17e12d6603e85bd17aa2db4682936d190601f403b950b1dfe4d045ac4d059a0a343c4614b6d80fa107c21e936d18da2db25acc67d16b2290452991cd14492f56636807700fa4f3c4a38bd51c5d343e0298e06990701dc9e790fb103e31b433e8d0f0fcd0d6ea0a8acc86930d6c1a4886697872f0c64182f3185538be9e58bf11965335e284850b19ad2f1e284936886fb14242828bc680fb01f4717837d098e36ba1bec0850b7a10f41a9920307f61bb41d4837d21a611747c5812510ce1242717c07d0c32397471793f497ab321c9a08bd49cbb14245564bd58a122f526d7c50b0a0a2a3a3b1c2fd0ec501f66d793370c323974687807700fa31b472fcbdb279539766d780770c3201f45ed939d067a4cdca6c86bd00ee19f487d950b27ea207c77f8a0b1ca71d443f392a119a12fc69a0950b16032fc457f85ff16012fc6301860d17e132ce3a09381196538be03b8e2f289136be30c8c6d00ee19f47298a87147e29c46d791b905e62962729ce2f27e936be30686031b5d38be03b8a40977701dc5224b4d969a2d243018d2c8d4f14242858bba85731a9c15c4db58a1631ea692c5050a12349263ec0770a1214145ea84c717cd308e284850515412f5603b8a468ffb0a2c3fe4b7f8c4216c422090f104fa496ca608cf8967b1a243458bd4915b047c4564435967a2dfc21a4437813610da5bfc60f0c022dfa59ecd03167a2efa21ac435103e43ec32e8743179510d63a8867d0fce10d435f8d34977b13f42818d72967b2cf463e813d18452d665718a51146e29a409e8a7e956f19f487d8e55103d279e17e8ea2930b118441949318a1613fc67348018a4e2002454c775284d1d1e3a38c7090030f5c36f43e9945e0fa454546698a1613fc5de4663964e32cc1108c108a372c9c6598167182113a627f8ce0886f04640004435886a1d0a03ed35f03f24e7402d80850abe1a9c03e867b08ce22da1c1c383086b199c23943838e864a845178603156d0d3e14584e8866308848fb8669243d04f611090f280fb02142de8ef10706219a03bc07d027a01dc6da83590d4a021414681f903f6204433d85630bcd09ce36186bf1629072633a8527100106ee1a7859081030c2c4984077827a1a9403e80850b7a0a340408e5313ce020409e852d051a146c352807d0b7a072413980770b1a02ec72e4077810204f403e89e7039209cc28d81fb051a1a942de8591066219d40dd813d0a36020403e89e700ee072446f8d3b182607e433e82a3109610d49e582f10eea1a243438ea316b110d6a238064866310ec13d90d5115106ee14686a52a4a06ec72e427383f20a3435280850b7a0b6c139858d116e51644c2427383f638ba0e4c08100ee01f42de88c3086a04f428d8e8913ce19f475b833d0392237c4258817104210dc8468a9c83931a9429383990dbe155418489330c69020609e862300fa04f4352851b1d4a279c29680850c5e112403b827f0c5a035499b81fb051a409c1f5884b0abe020405d827305e22cfc0e44273851a1a9472f41c98662237c33e88171042198a040c081039209ca729c5611036430c33d81f906960d5445b83eb288e043c16c905306de2c8631483c493cf01f409e86a5051a1abc28d89e71642394c33d81fb03f216f4735810f1cbb0a8c4c24e5383f6163426d8e2f85b638ba590c51b0d5e01f44f38e8909b5279e09e862300fa0a34813808513ce2c8466583eb1d49325ea1a81269643394c178807713ce2cfc1988077010a146c03e828d204e279c59f8e531d4a0fac46f8b21103e0bc43314b218cfa1f9a331c67d21f642343318c971816482c5904e5380fa0a3409e90271d4a07ec0fc86a51cd6043c72f49e7a66e01f2425c5091d75128608782d2886f14243a140778a3604f4352807d0d5e02142de86190c3e0a344f381f903f6511c6ee802d0942212c04286190d4a187c9fd86210b7a1b7c7658077038649ac21b8e5311d1339614682a305a1279e09e808500fa187c30c851b0d5e16f474489e710971ea436e86551096155426d4c7594b6062453c49e7810a01f42de8599027a164c4618d1f1cba18642b29447067a3a24146861f0c42184c28d86a50dbe0b6411892510386042c935843711d209c457a950913ce31d42848a9d0d124bf24f3c8df13ce2a74668941a93cf237c3a180151456180ca1f8ce5298a279a03bc6a50b1a16f404282930cf6188430c86df1d96043c0e1814900ee51da765d19b05b1394e57a83a88a3712d428d4db58b7a362e1ac8598982705fc2e190868a37021403e851b1d96337c0a185bd0cda0a8c6c5477f8d0e05fe3bf817e8a3701f404285bd1d6e0d7428d8143114a164a28dcecb0a3616f403e881b09763a6446184351a76304c1788331866220aa609c085027a3b2c28d85bd00fa206c75b835d0696218c484c6a51b6a554228dcecb027a01f404285bd1da2188421b865512123b7c729807d027a188476585bd010a3b4421b86551212184c30f80d501d2341476f80ef04e20a4c2c883a90cea347c66f8ef31dda12ec25182a705e24db408a81851826334477f83190f0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35eea1f8b149aef486459f8f2913c7278c95c42cd8cf20b32165c65d0595232e0ef88ca85cf19d417348018ce620026b3c5db1b150ae62e882b89aa306f40ca4d4f88820fea0ddc563037534f633e8ec2869b117c1a64d278d7e487a222c67f0889125e01c8496880f1b0c20348d38d7a46e232bc0612081062e285818a8583195c160486f8cea21ba2e7c5cf11a516a633f85a885971b1416548cb803a232a173c33b05cd25fe283897e975720b41e380d11e422eaa678c06b11be332ca3648018cf22004a924c79865e01641b345698d4215a2632c3d30c1a23f2507ca0709f2283a2b4c8eb0ad1313e2828d26987b13fc6274c2589fe35ea60fc4ff0d652f1628484ff1789304e33c834d05992ffe2828d9297d313fc5ef4be389fe32825ebc4ff16212f3641286f11a912bae27f8c44859b0a3c5e882cd10cd2b8e13b91a6956f149ca6394c091d314142858cf0915b1b0c35f82731baa026c612451580d61adc40f87eb104219f4a3684451321068e51d85c3146d01ce63285c118bd01ae03b80730a2a01ac2e181a314a1145635f8a52834701dc03580730a2a170c0d188ad098e4cdc5238a450a0e12ec66448ad80ee01cc03585c314a2320c03b80730a2a4cdc03585c3034619f4526896b14891456039806b0b8a01dc52744b18cfa1454a8e4073915a12c4035807311d12a562828d4e941b141450649c38a0a3142474c5c50a0a2b32456c4c700e601ac25885c50a122a8a258c0730d1601ac2e2958915b501ce03994d909610e0e350890a80e712c4039838291534f6415c44b180d6170c57186bf034601cc567868b0a0a4f2a0d1c5fd15c64cdc2584073952a131c03585c300e6068c5758ae31dae1afc17dd54f05f5068e03981a30d1622a433386bf13562a9c08c8ef4915301cc88681a390964cdc2848ed680d701cc21a81a300d622a42678c78915319f454a8c1f0d7e01cc0d18ad30a0a436217dc81f2115068e26a806b834601ac1ac8eaf03f207ec0428811115901ae03b807305f622a40d18a95138623a476b85090232547403590fa91d3270c17d81a3152a4cdc039836d00ee22a487d882b156e207c3bc8d3d09761d4492388e8938701cc4d642fb83462a54039807705f62fa45e68bff13861afc08c8ebe952b01cc6099337167d0bee3458073152a0bec76b89ad211604649e5806b80d6207a17dc68b00e62a540d1933705f6422c55b93cb103e34f433387511d350bee3458073156e28720d1c073086a26b434582fb098e068c56945e989fe2f8a2baccb50b8232ea0d1d0fb104e1ca440f873900e614142f481a31aee15d466041a38f9e068a5eac02d078d0bee03b807305f622a4554850917a90bee03980770d5e19f454a81cf05c2552c5698a83086a307c845868b0d7e4c4497e881f104e4f2c12a82fb09b61ce4acb87290fca23fc1c087cf0bd2443c2a58fd708124c72575c4d5070523a65eb8d6719322d6c94e8c3c870701dc2de88e915d60e0a669d3eb1459332633e8817104242349e5868b14910e0e03988e907064cdc59f8a950cfa33243c388170d7e2a049618a38999301dc410908d211629221c1c8e90b7a01dc1c18aeb857208561368ed304290e0e03b8073070623a499b8a9500e62adc57548e9952a01dc63c85c515b623a45274c79952a01cc21a868b17ab307c35f8bd52795307e0398aea97ab01cc6d544e98a1613a25c0ca2d258629d25b6c33d0de52d66284850b09fe332254ac07326da3a645c093370b8a3492480c50b09fe2a321b6c50906d923a634595888fa714145f347658a162a42258c5fd0fa510d603b8a5487d30d0437943c99c823d221c1c6890d162f5a1b6c50b19a50d6e03b8bcd0b8a2f2217fc35307f509e62e0807c844f4d1411341398d0e2fba05bc2ff0ec902665b693f480fb0264480407380e6131c2de8bd500fa16f40398d0519f601dc35780b705c2073c6f284b5183d02de267807396b201cc25d835b0b7a483c30f844700fa31e49bf90f129820f2413e80e911be212c03b8b3d0cfa43ec09c93cb103e02dc72a8a94827301dc59e90fb103e1d449e5838319a101ce09c85bd16b20d6c63c807d00ee1abc26d8073017a112c47480ef04e21abc26d86a326da01dc2de84af0a5e126c46f83a9067a10d434393cb25fa3bfa039c0850b7a1a8c6a880730caa0db41cc838f04f2164433a84b0827316f41ad8c7926da01f403b813911d209c42618b3d21f620a43c68c8327960c8477f413980fa16f41ad8c7926da01dc2618b3d21f620a43c6813905e2320c9e5831b1dfd04e6042835b00ee2d642618e0700fa2cf487d881f0b7a31e49b6867d1afa195420f888902720cf46418e5307d135f65ac8085226a2222451cef91c2e3dc209cc5bd0b22166433a866f0aca07ec6ee86df027204744514d51aac62222641c6c30d7e29aa63cc43d11860d546be44fda14a333427e8d1a97972dfc9e54bbf8a1231e25ddcb3d27952dfe330868b0d0e2f2c6e28bbe86b701f45ac835b16fe33ec4258bba96ff16f45bf435b80fa0d6c2828d5119f62eee64186c300ee4f2c330868b0d0e2f2c5dd8dc5a70e2fba6a8c5bd23f609c403e807719062fc46a89343160135465f88c831b8a0d6a59ec6871679097612e85111aa1381e33b828f0522358642e8f809907299c2e08a6896db01dc1e985c10131) (ReplayFast.packedGroup 6 0x43fc89d8db693ff287c4ff8a0913aa285c4f587d5137d3b2e9c5883e9d930f0c4164c8b991634c2626c6c10d863132761c6090c0a26e45898b49298a2d82715ce2b1c5d3afe4de8b17169e53145b24ebb8d821b0c6224eb78d821b0c6254eaf9b3e145c6b44ea59b7a4fe46d84c6398c61aca5c3d1ab1b051bee6908c3719aa1bec68b474f970e36b46b48d3f0e9e343274dc3c32a7909ae6a08c011b1a09ac63749ef8a1227ba74cd425276217aa744c3bf0bf539766d58e55a96e0752720d3d309e1017e50d8d3900be36123f8cd111b6236e43f88d4099fb34447208db106823502631cd252826192a5bcc6c318c52d065a086090c0e181459d4b4196822de43078cfc9683182c3068b409ca738bc4de4e4f9a82363463794c5144139066a093bb1b193596304860d1b610de69d483791aca143c6b74e2f8c12183450a4e2b8c12183462f8d2f298a35fa38bc7171ead101e33f840691bb330457648d791ae237479243e781360ec41f34e179466375451e49398abe24e268dc9af1a36295a6f3cc8f0e1e036476c4577947a28cc5178577147d3716340824c9b4718241b04d7b80b2325a6a9c6d90d59352e59e86b2943b287430489ba9a8b00b400f812692d71a044b54d2d9d9243fa691c037006a000212fc1f903f6379a119c25f0465346e0988aba99df345c0988bce99a3547ca9d86de99832a641d88ac89967291c0988a9c99571d449234c9584422d42645cc6117ea09ac6c042339aa6368c28e823284bf352c12f8232990b16fc3f8c5590fe12ef6aac83cd218a24cc92d40eb81d64ae227ccbbd19c613e467740eb86be3fdc9a380530142030407583cd21c531fe27f8d2298bb142c59943e78bfe0f9a629c50b09fe2cda627c50b09fe30725bfc50b09fe31da5bbc52d0a4e01c420b83c70dce00b40c84b3589fe32122c2c7eb0ffe161471594249657142427f8d1a82e714b4316862f086605cc06a495f898a13fc4af4b1f831235fa48fc4ff157d23ee81988eb115522a634386891929216635286de8bcb0b0435942398d121aca09ec13d14a608e426a85e48cc713fc5ee45e58bca04f411c84cf06f9179609e806b0d7e51b43018a2485d32dfc35940cd819a0aaa09ec23909aa0ba409e82390bca23a41a6864b8a12313a2f2c13d0cc617921a6d45d069917962f2813d0472247c1748b2b00d61a2c6558c15069a322c32586092b3233021a6c1230699179609e868b00d6179435888290f1a21642ce8e4f1af5179609e868b00d62cac63f8b1e85d304f4345823900d619f42f286b1103e20a43b8878d05d222a45bb88fb18ba0bcc842851f047a0c6247dc509099634b2454c13d05d2179411c88a911f6132c2848aa691f704f403588590b390ba62f2813d15b61a2c03586b110521e3445482e91c9e141462948a980d618341838b1485d31a2c03586b110521e3440f877105d2475242cc6c314d5179609e8cb30d1608e403584cf1916142458f45798d6214d640f88210fd6111225cc7510af104f629a806b027a08e425c84bf0bca216447d8e4a90b31a8c519868b0d62209c3f288588bcb1a2c358881f0ee21afc2f2485990b2443a30bc5d111511796301929d2b2a167209ec13d09aa08e209ecd450a6a01ac2f2813d1b8a1a2c35f86b32b12180c9a19599162d04f603586bf027a17fc6e2859c8707157c1c145e59a8a14d435f868b00d64db4359868b00d61ac440f867d0c0618046688b351616114c87985e50c2d37961af8d7d83f207ec0044d45899e08e24e1c4c5246d04f609e860326862c4a09ec6bf0b3a270c35f867d027a0bcc7088b6a930b13fc6b845358472135429a434d86be278c1a68985090914d6345806b0a6933e635f8d7c86c733e441c41bb837620cc1b14b0189fe351236dc5db118514f61a0853c847308e452982390cc608e4540466380d60c1c53542e994721b6c535423985d201ac70b8de51c2e0ba411c806b0d6e207c33e95972b32291211cc06b16021adc414878d103e1ffc3f586bf0cfa28943318a4f2b2e156c95685850642291419e8239088250441f94e1785d2290a6f2c6b7104a1bc452a8d491449198e6ea8a4c85d30ba46f2806b0d161ac4414878d060e198a6f2c2e90bfa01ac34586b1103e1afc3b084c70d1614d63588535103d092e2af824a90cf04c45174761aa9e29d2331d2c3144d0ba603582e915060c1c53645358d7e19f453d8d7d14510ba635782e105d201ac2ed8535088e483c9bf90f11fbd14d635782e10bb6146e0e78fde85df0d4443342e98d1601ac29a86b1103e1dc43b082e9060e299a174cc110cc6146c14582e905de32e4178818503123284a9285271bbb19c436f47618a6a01ac34586b1103e19f43b08dd1a686299a3b0ccb31952374460845358d161afc03585ff0a6a422c893881f067a1ffc2ce87611b8a212c6ee95589b8b4d0caca4761898e1afc2ff853500d61a2c2ce908b103e1ffc893833d26863794ac745358bfe1a2c35f806b0d62207c3f587ff0b0a0cf46ea8a7b1c2e3714aac83ab0ec2553c29a4e178d161ac440f87eb0b0a0cf435f85ff0ffe51b427f8a791bcb3e2c4168ddd875650926eac50528d9371653a871914e5364e875934c963f305435947ad8f5a049a29acc0904422c7a299c5350a65362e0a6953b036a15526bec6032b0d278e794945d13c5)) (q (ReplayFast.packedGroup 6 0x13541ad8c090f71215e5a0936d0fcd14d635883c123c614d40f9833d21be4974894801d00a2215c1ba4719827a1c6430a8073a7221da403947758eea18143068b1680e701cc5d490fb2796207c5938bf915d501ce03986b728da207c5938bf90ee91da636086c31d7619a49ad8c468e3304f459e87190aeb19f487d881f0fa21da49c887e7164e2fe42ba877526862f7c84b8bd28ed31dc409e867d0ed21f9c5938bf90eea273c41ecdcf1b0642123bacb130c12317a3b4d595190e4d0c1be47198d8601cc3588e0b10521e3433483a1073a437a334c6c30d823adc58892c3181915d66ca860916d50d8659e857518ee2fbc1b08be28cc333b4334939681971b043618eb7162230746068c4300e61094065407398b601ca09ccb410cc233b441e882b0f1a3154361934302724f2a330c1cf168219f433090fb0e32207cac68b930fcd198634384f90cc11c6687d88290f1a1c64334cc531262313c4e386688aeb2cf487d88290f1a20743b4881f17621dd4ac6857527961b046064775967a1c6433e958f0a0a3c345808a0312222f721b0d0fb10521e343ba8c2706c22bae9a189cf95fe18245f9477595d64d0c5f44575967a19f43619331176a328c65d857519320a2c22c855922111c669e586c10d863adc9618b1085632cf435888210eea19f438c8c1b16660ac461647198e32307498d89c88eeb2d6459e86c31a650d6e3ba8b4106b630445ce8c5f16261a2c13b92fc86b71b0c5df835a8eeb04f418f8775139e2e746188c450d164c6a3bacba316561b0c1ad836517921dd476f4bc98c123afc57f870d16c10d6e9e5868b06b6270408c8bc8938f0bcc37747b996821a9c3dc86c30cba199c41590fb0f1a207c3a88c050b8a31ec4e34c05986a301423a4c7b98f6171438c87db13911ee69988c9e8d4f2f1c3539343292d0c7e29387b9063e3772604cc090eea32a4361866721f630d460291f89953302464fc7752795302609e85c5266220ac35b86c10d861974333878d0a6a0cf44e38c0918f74b0c5864c098b8a10ec86f87db1399271e4e387db181131de5938c770c12317c9a18bf298ef2c4c9a18afe97df04f4415878d18aa1b0c9e586870d16188c5f74bb1964e18143068bb098ab3044613cc5f25862c4a424cc2718aa30d4039884897f318149c68bb1962e4d0c5814ba98d0e1a2c5f786618cba1a1c345933117f10d6e357865d0cc20d6a5d1cba3191204644ee4ba3964e322465089dd05824c6a4dbc505136d0d961b28e52907b4e5c65a8ca9176231ec845842510792e4e3608c771946327c65084250b8a37c41d08dec86b751b49e5883f0d160d6a593cb270c12183465a4b27965a1814593489fa7864f6c5058b93113e36445fd4b93a6aa2e8a505c9d5137e271450f89eb051608842858df7241523b609e87cb1726499c5d484e7067a169244fc31b0ede1e143c381890ee2553c3b6955d0ada227c25989771a991a76505869d11d9370e58c89bf12422d726d9ca1717ea31844908d5a9b07087c0c285f89a6739f49e54d018c1e2c9a670d36329f5331e680860f16f930f61bd8ce097ef33fc6d98cb7187a1af47344b558d7a384235ad3cf0d621ad440f950b0ea22fdc5994b3b83aa230259cc43d05fd25ce1138b550c162ce20b3c13d176e059c348897293cf1af430482770fce469cac844439986110c5974283850636c46e1867f13cd0a0e479888d050636cc6638b8e8507279c33f8b3b18c22dec65b8283108d279e4798c95111a472435e8cbd1b722fec4f38b8288f30d0423c82e28d6b360c35a8d329d873c1c27c4ebf8c122d2408c83649d130164028827a9c5f37843f34e2b86f23f8a397c1350e5d385602c83a89ba736b46d88a171a62356c2fe82ae82cf04f46618bb7165e059c60b4db79a7e2d4461b8bcf253a32326b4c6ed073e09ea037c8d700de054c2a64cc7a81e331a6b2c2ed048e1bcc4794ca799ae3b645e34c3d996e2fd417e8db297cb14ec0a98e14928b28844ef8945137d139e27f84e7194e30f41798be489cf359417e830309cd35968e18bac995f285c6988d81298a3182602cc350232274a5c9d4ff1725288e6b78a230262301264acd65171618145bd48578cee0aaa3f9c81910ae1fca62cd55b26724b72603d487029616bc0a6802d021e13c406881b526660f125d3ce2b1d863afa4dcc5571da50d96717860513710bbe1b282ee85670cb449282b31d220f325c9cb9306060bf46034b9397260bdc5d34c0b98c208845bd4bed985232045e08b43253a34323f9c7f31b6d15b669f8c95186d11c640c8fbd23ee1fbc23843778ada0ddc7444a0b98b232bc1798bec876f02fc0608638848f091c1db83031416302a66cc6bd27b92fde7c8900b06f63362599cbf70c161834599435b86b62f3a666c18929f92fde5a4860f19992ea628482ec972b142427f8d20966b142459a4b3b98c232dc6d9916d1b5128462ce8bf6900b28446a042ed85da2ea417b82fd17291cbe69f8d0d0e5e35a22bfc6bd0d86374c615809b16350f8e30689050c162c2c57c8b39100a2cda1bac3750bf5091612283e30afe2cea776c20d10f63baa770c3790a6e3e6c791819b1dc13b7e6bf931b1a5d380e70193ca84f30f4c13c88f284b7096c303860b14293b6617e86a69daf30a45e08ce90e1a3202769c67f26a13a6e0168e9a9413) (q (ReplayFast.packedGroup 6 0x32da5eacc4317a91ba66378e9318021ba46c64c43a276310a2f8ccb70be2322a621cc6117ea39d46c0405f9a7a32546268b951c9e32bc02f940b102d26fe4df8c42943f0f348628e909247248c597452b98d6362469f94c5143d0c367a4852b0c420c340db925a96cf24cc5b346eb992a34f46268b95195e313c5db8cbd182e323464889bf18861a542ac86ea94370d4c64a84c717c62f7433f8a1b18be16946318443a73e110a631c1591245317e62693a70fce2f243ef8c9b195a3e7c6524b678a4618d24dfc9df02323232321cb0516322d4459789bf16ce0bcc321497fa5ba0f1c99c80d11e4213c23f9c67f0fe525ee332897a8e5f4f0c09a8bf9105e1cbc8bb8bed12fe36da606cd8f0b2e02444524c0b9ab634c49818d9697ab319c6c28e7517f517c663082f317e90ec667d8cff1b5a31846c0880503120ec42f84965996e36b46308bf512ca2dea402cc0b1b5911c66268d3d26da2d0423888051b2e36042878d5a83a307445ea48bd8d821b0c606480599fe31846d88d970d864902238ce811a7a20643f7880508e244ec45e48059d0233f2238cd3d10321fbc2c384712af22012614ccff18c22fd46cb8d8116f6026c6664c278bf630163158ee497a32eac937882c97632f8c670939917f22f4422141c5a7864ebc0e788df180a19fc4178bb10ff2071404d8d111a0e30a40b78d0c921b262c48688d9126a3df44b14bd197c6309c5e84c5b9c9220ba62aceeb019a18a493d497b8d821b0c3338ebb183a11e46164407921a24d44bd89630a16101a628cb210bf5119e2338d92989f46e45e48e92886f10dc4ef42b588c6347c96e416182c20ad247bc6811c210ad6723890d056a23da623c5af095d16a614587790b5131165e78d3f16a24a7461b4c439936402c6464bd5a172531a5d8cb5d16ce4d2c5b849239b862c123a7c61308d21ccca6044698a4e24cc23486e709de2f540544001826a00043a78d2116a2335461b90990762062404d8922800304640008bb101363b5a61ac0011c26054c7454bc198522f044908cdc96ff2cbc5db8c811936305c5bf8ca5069e330a618c54f298d10de5978c81086e32325e8cbd11441256e0e7939912b530be65b8bf51b021c346304c278cfe2f22498cdbd1a2230046b58b8b126236341a78c6e94372f8c2df8c67197a358c5fd892114351f1e0e78e8118361f1c6888b8b01363aca60dc1cf1bdd30465978c81194a305c0c4809b1d413026338952492ab330c6408c9b195a25546524c0599fe36046ad8dad12aa365a5fcc6c30d7e31aa221ccc5196e110c65e49d5965e2edc6618c811936329404d813107623a524e2c9d5144226fc4e289df2436287a5f7c0c517d3031c31a4be39b6632da1e4c3c91e9203447114bd197a231ba4adc95b165d285e5a18b8316a232145bd47c78f8e1b046528d7916ce33a413b889b884a226a3e3d3990fce2f8c3e389df176e326c65290e919591bf60e7867f1ab6285c37e8bf497c74e6436687e70f1a1f1c96189bf160a2d9c5ae90e916e12f766378a21198a2f4660089211ad52f2636691b90f1a4b0c58c82f31609256e4ad8c8097632cbc58c8b050e1a2d9a135ce9304d52ea6337801f003a18ac314822f078a17ea253c467094e461c36f41bd832a06f40df86de97472c643b78b04973b183c3048d1097273bf471b81531e6d27a6629946c937b2cfca3649b592fa181c30789bc92fb27a44da815913ad23a619792c88dc719e43398eeb065a20041e2954509f3034425743ad80ee14d440f86b124ca197434483ac89d351b427488e90dc613e20b2c6b1103e1d443f59413201e357c68181651a6925ce39983a891cb33ec9b68c630cbe1a243438ed31aad0196acd806484bb25f43598905222a097411388e512e524164828cc696d73b245e84b61993a15c49304b4f83aa2d2433d802f21792d260ea803124de10842fd4b47979a1ada59dd50f1d761acc34486871aad2bae2628b3a89fb2c7c575909d09f92c7ea878ebb28d92bae66784fb0a0e338a48ec91d103a423c41286f10a122baa363c6c70d6d203e78b9093101d1b8e34394128ca72d043a887d10dc62d1c3048d2f1afe2c7c3294b4796922d849678189067a1cfc1d580ae8dc71f443a886050c1a1ee45a78b650ca71cfc96783ab067a02ba29ac0770cfa1fac3f386650d861afc4c88583186607cc329806c858301dc33e853524ca1ac432f865d0d12205c6ab8d130fda160c37182c08a6b01dc33e881f104a1f9c37886c30cba2ccc29a8c1118be35245894b338cfa207c3f38b3310931974361884918bd2cce33e881f0fce1b0c41387e500ee0a34599806d022e0aac0f991d5184224646284b33985e246460d49e7966a1ebc68a89e71657142463f4b018a12322248ec5091a86247461a4aeb9a922c345a5916d16a5273e58f8609139d1ee6302860d03122d92363c6c7166a1ebc5e68d148f5f142427f8b468eaf1adc33e8b4116b21b1e41088170d821b0c75b8c0d179a2c42353ce790a5a149c184875700e10d6e3dc835a897304f433e86c70d4e0c7c4e386cb164e1dd45d490fb103e20a441087710f1a12e45018bf30f5e2bfa501d0f305e6373c18c823d139f06245b044b98c0a18345a78b6509722c0a4e3c13d0d4e0c7c4e39591178a4d0c59a49c797524f2a353cb410d4e2f2a363c6c50d8e) (ReplayFast.packedGroup 6 0x32546268c290cfe313a2f7c4d5000113e6054954b00022cf427c87690ade133c2ba456f9682198435944f9967a0004054954b0bc209fc26784f91a2a3adc2b78b27177515be75b8d150d621acc40f88290eea1dc43c6856f0c1a1ee46e78b028adf280c5f944f98cfa1ac440f84f9117a2cd459387e689f31ac440f877109f215bc3d786b30d821b0c588456f84ee37fc4e344f98eea18144e786091b9e2bfa171cb3d16b21ac4359881f0d8219943618ebb0fd630b41718c1c88732b545558a3d14de31cc340860913190c7e09e8561184e0eac21b8b3d0d62207c3e8831f15722b1c8408ad2886f16f4736431f967a4e44358881f10521f443c686690d6618245198a31145e425c513404795da2b9c51e8a6f18e6011a0acd36d0d62207c41487d10f1a19a4359880d0c12181c58e8af926862c2a054c2a3000200f405483551186165c1d0866f0ac624ac1e690c509f102a626a803d027a4e9c68588df16fe133c5c18681189d00f6106839d103500064ef800105c20aac0f9803d015205641b48d190296184c09e8be30dfa0c7c77d84da863f04f4397826b88ba54f430f83c682b30aac13580a98a4e05641b482f90882496c55b80a918110be6263874e82b3149c1f584ef2b32184c234874f25fe10e4a60403d85c20aac4ef8001007a15bc1b4814b05f20c7c0ac42f9a6f2131c69e8b412a96178425c8e0b026a313c21b403d85c20aac4ef803d04d71bac26d418f8782497a01ec2e10556277c00083eb2a4a408c01e8159827a27145b394c10746493a01ec2e10556277c00083eb2a4a408c0c2852709de07ec0fc92f50bc6158478d82f9078619ec9bc818f0d0618ac3708d53098e1124a60914102b200f421b8a6f0ede295a01ec5ef007a34ec97e90fb0c8a207c55489ad19562ae20acd4c122824de4a929023030a4bd42de839d04d604d421b8a2102b22e8a135c03d0d62207c39c826b136a25f428581a128da0f7c702426b8d6220a43c6881f0e721c5c425826a8bdf40dc78f8f61204239842f7906093bf024404780b90186072c1708902930b16f4861806a92ab2e745a1860717151f565b88d5518ae35e46cf87d519e924c628289848f932b2455d8a570f9229ba22ccc4d1aaa35e422c8930929b4e647618cec92632fac6cd8c571b2e1a541458e96901b24c43078b5b16ca20345b7493199e6339c8408cda865718243038a2a80030b84155800109b60b8436c832b0c261bac1b48197126225349014931839e4de448146eb83f207ec321c35900110cae36c81cf05c2190c195813d17f225546858931274e378c5e446d99fee3462321c1f31bca552c2f08c1b06c24e9c64a87ee86570b84195856faa96178428d42398a0a08e2195cb2124bd000617082ab000200bc0168d190ac63fdc1958d6109510cae00082e1055634647fb802d0296158c00f802f0bc60ddc3148b4924be49ec8618f8126f215bc1d3832a8adf09fc1708c4d0c862e5421b8e4f173a0d6e13b8df9189d0cae2de868316b20cac5fd89b50d650cae35b88290f1a207c39c8b5925ea0b8492785231dca1b6438b826b84d604640cf8f131dde0cac787426b97022aa2000c2e1055609ac26384a906b60004272c4e512c9000609e89ff26f20002272c39d17790d6e17082ab106656642ed844726f2483c9bf835b21e2044c48144a9827a2e0c68586810f810d6e32a8d8b226a3ab2135c2e10556131c13585610ade07f402d80530c261bac13d835a84d7131c17082ab13d609ac0fe836900b6014c236867b04f62ea2135c2e10556131c309883324be0eac1708a13218616f42548c07074e294c22886711862493c2aa89ef17f6143427289f104d6190c4ef86810c12313a272cb3d0d62207c3e884e5134512a621d84a894a7301c1d08115032a06cca674a1386aa2c824f5c1f90c2626fe25c86ea93730aac33d81f313711bd66d88b7b100a32dc63086f517e905ce90e81730c462dda350c6a114261f065ca8bf9106a1f044df8bf9172a313a386cc6b14a61c346c444df8c5a1a8426f481599022f044f546978d2e114c2ad8814942710ec55b44df8a4e1b9c50984de97f71b0436189cc97b3118c9a64bd58a1234fa510ca211ad6350408c819f0e76491a504cd391a7e15745044bcf99de27c2504cd411a7e17f469347ed9cfe205c75287ed141231846d48b7b1b5a09dc0234b83986e2f3c6468b511a8215b437a40b1989a02c476540818d4a02024b2c94d1d0d058614781611825256673f8d3d17f202d461b8bcf191a15b462d494d8c3e0f320b0c21902c1206662680b5102e30fc41a45f19b02356c2f8850f1b2d1fbe62688190d9a1fbc3bc8bd48f7b2564034894c8dd323a42cb45199a7a325440c87ef0a3232dc65e913b1989146669e8c9510321fbc3de86cd0ef21ba44b28b831b7235ac600900f0d260a2c28c4b83a2762fec5c182f304ee55c24b2cbf5107a25923decc6718c244ec63746e9988630da2dfcd3d192a206440b86cd0de21ef43c68779181616fc64d8cad260632322dfc6e9188616fc6b593031b4116fe5ec8d9b0b7e31125ecd30316ba2f64179831c988b35245b84c43979e20f46224c3f8f7a1f5c3748c3f1ce235349818d78987f345c69090971a511ba661b8c3f2606315a2d4cc4d1b7235ac6378d411b62300437484530b512f563748bd526a6)))) (q (q (ReplayFast.packedGroup 6 0x1cc09e8a852a96178414782350536056408b81232a460d3438641598ce630c40b040738536046c000828f0cee184c1bb83752a9602541e082cd1a7a0a749c88073189a32540ac8a84853b0004147829b0cee0dd41e08377012a0b3408d861309aa26fa14dc001053a0b8c18f84390c3e22f409e82910cf254f497f829b02460d8221cc717063f0a74171813d27322fe408d8cfb2a961bd433f87f3105e45dc5f683411b6e133c5d842e3853a046c00086790522184c171953d012a0c7c28c83e4863f10e45a0954b0bc22cf428c936d063d14661478b6b06923e2a21cc57505c10b8e14e86130236552c0658660853b0004400834f0002200408d828f0cee19cc33c8613084209fc2f0954b053a10e45428a3d0a320b8c36285a88a330a84ab280068873131c08d80010c26200437e42e3890a315436c805b2ac10a7608d80010c262d04aa5880105c2132c69e82e316b22a1462681598b52202451e411b8002046c14e815881d73d8c07541598cee4c5208dc001053a046c00081590871139609e872f16fd10e621c88bc89731ebc1704439827a19dc2cb82ef098a24320acc291051e19dc3398679041a0d74776411b82360a74000411b8002046c400834e823719dc371820c816301ac46f93910d62207c3a886b316c63e44972406d80d61b0c35f806d1865000608d8159125210e40ac80b10236000408b84b9016a0f942df86c314dd12e621c81590236146400081170e3212e221cc1590162046c28c80010872184cacc813d278602d408b8361024204745fc87bd114a4dbc0fc89588873045c21c813d0ed212e659e936d065611a687d93cb103e1b0c333875108ea297a195c32b1476183c54b41598236146400081232a4605640e78d1b1e710d8649181cf2aca205404d8ea882b3000428c811b016220340ac435b824a047c45294ec82b305642f0954b0246146a0acc27f098a047c0918159027a2fe46858bdd12460d6c64e883313c50d6e08b956512b64e641ad4159898a2dac0fc813986b20832058c11b016224a4058811b0002048c309813d09f102c608d85190002045c09c80b12a9634f40ac8719192a20620accd3d27222d044bd8d4b103102c609c811b0002045c1b0811d02b211a409e8d0b016111a6ac58377106615ba0acc1390236000408b815912aa02c60588aaa82b3046c09c800106c20474090813d167a1584ac58b4f08d207e46138e6b07560562234c5f11fb10d8609c811b09b504e608d8001024611a409c8361143504e6aa585e12aca04e43e34469800211a415489e288d300041ac85bb069d046e00084e50236131c26a85272ab61d3c74481268237135426384692a96178427280010a4e556ca91812700a2016413d84b90235139626a84e48dfb2d04aa582e289cb11a400084c71a8a26fc37e861309c91bf623484c70e2e26fa362c277209917be003886c88d31354234459595562a646398dc5147911a600084690552278c2b785950a4e556c093843b06aa01441fd45958db612a22b7c355041911a6000856f069e487429381c908d2556c26385551a8a0e841cc88330b2916ee154820c8adf0004154803c8a330a9400044f9935e4e9c3e48ad4869b346c51e8a6f04423d4a0c7c4ff0a122a7a08dcd1b1532046c51e40a9841a206c1aa85bd067a2cf4358881f0cfa4db42dd87b88003000405482ab0bde063c26789291a7a07cc2f0954b069a1c6464a80b50fde382c28c434daa9617841a683e595562bbc54c8ae715be245c55d434da6da2d0459e831f9c161aca065cb3d019615ba0c7c18f2b3217bc0c7831f0c2604f49e1813d09f228f218fc4cf0001063e2f780a9055600041f2834d063e07cc0238a85031e1bf218fc13d031e0c7a1f2c0a90bde0aac00084cf07ca25545778ad5153229bc55586c312d50f969b6867d027a2cf492f83ab07ca0cf486185bd0d62207c41387e50b76147c5328a5d123229b21f2cb3d26da1b1419587b90b862a4c5528acf07ca2ad23dcc6b10d66207c36186670ea211cc52f46c595521bcc55c45bb8d8a0cac5698a3b0e622a5a023c04715dd02a600084d50f7202a4309813d1cfe2fe42678d3d0b7613e609e80b517f213e454245bb960a2c6459785bb16e1215e56f8abb14de2a6455584530d864e1a054c0010152215c3dc4959914a358242bc4d510ae0d34494c613117b04f46418aed150a28f405a860309f1215e26a880d15aa2a1452b8a3d14de2a6436182f30c1e1dbc708831b030a1a043c58aab0fca399c96f480d8c2604f23dcc00109aa1ee42bac575192a21222bac80d2a962cf42f0827f099e15d43618dff14da296c13b8a26901b2d04406884995aa2b7c5428a6f18e624a2406d54b167a1ac440f867d1682133c9b688570a3e212452e8a6714be29a448b8a608f73000426a86830f5f04f426784388ed30d5407a4439950a10e45774683854600f22f8c39d041902a600080a90d0617bc309813d099e34f42f8895927161cbc6528bb7197a326c60b8cad0d2a15644b3472f827a1bf238bc613069f04f451e8ac909fe0d3a341c0a92b321a0a37ecac915aa2aec28786648d0717bc0548613027a4e9c51e834f95922bb455d8a5714de0d3c54c466595922aac52b8e5114dd13e65768aab14ae29bc110868118b502a600080a909f217bc54284cf087216a2330ca85274e) (ReplayFast.packedGroup 6 0x18b430c805506ae36ac0fe8c8307ce0a6c03b8a6f15562bb4284833085370f9c13f833d0536001c2cf94c087cf28b451789950efa28f202ac0010d4a0a3419781c92ac20f1c02a854500d61d5a104c12907ce0d5c26d8399073a0cf4000852d002a0a34352867b041247ec7438613100653049ff42098aae552c14d82090d4d0a6e69e818f053632bc64a8c4d24510a6e0c786b70536207c32987eb0ea216042ba43e782520e7400086a5051a0cbc26d80150cf60724ab09201003a0c1c2b882f116b2184caa587570a9904a600086a50252444414682b286e302f49e443078d4a0b64135d1bb0dbd04a6263801500020a34352867b090a186c19e839d06a604a42b383e70c3209fa094c001090a1a94146832f067a005433d837121d60f9c138827f226a09ac0a482d905e2237c6d7830700d604a21f3ccfb0caa21246d7851486e3073c309954b168236bc2df8df128d90ace7a39446825333ec1b88a7d145229cc53c83e715010056000828d0d4a19ec2b29027288e00547b684da81d7243487c946c802b000414686a50cf61584813801516ee5664353401580020a34352867b0ac6409c1fc80150b1a1214075873318d24ff2075c001051a0054352867b01d60c242c6848503e614b42b088df0ac6409c1518735008e00942248129143e0fca094c18f00d626f2075c6a519c900561fc80010a5a065414686a50cf6158c2b08557070a166419e839f056603ac4b29251098e1ccc5ac920f06ba524c40188a50aaa045428686dd0252005403b852b27124f0c37d84730f7e1fec46e85ea802b2d6446f845528da005435b881d0f8a2a2c5468689092503ae2cc833d11be0e1413f834d00d61adc40f875101d6230c9288831000e28b2075c06b04fe16640758d7724a2001c9978a2a87f300042968195051a1a9433d85630ac20e142de85890b1653742ed83a1143e24b40b0cb59167e237c0acd46d0699046e5a0811b02c21b0c9988158870b428c0008665070a117426d852d0a4e17dc03843858002199434b8421003a00ac017846d08fa1a8c31184c70c261b641fc86ed014244a41c243f98cb60fe236cd54b168221245a086c59b5e1462351c6230d43184c2f04697980a1a5633a86698b2e0e742c946658d4a18ac0f7454d84fe31cc6ff81d0862b0c542a646619532026c51e4659935a10944ce42cd95da1afc166464d816a01a657686bf00d118d66cb8e7f196e25c46d645f18c9a03dc44445ed95da2aac5428ad50d7e23da2cacaed0d7e16522dfca9915de2a1456a8c731135074651e8aab15de074454245a992aa2a645558aef15922b542d486810d824902034caed15be2aac55d85ff00d116ee08e812100610b3657682cd15be17fc76945a995922aec2878ad48aeb2a8c9678ac08adb2aac51e8a9911ba2b7c04d83411dc5156e41a932b1411151613f88dd147a2a6463985448a93431c5f0428b827a3b1c5fc8a6f14ae2a6456f8abb15562bb414583410d2d0c3669e8c4d14ae29bc54c8aab15922b7c1868ae689131ffc3f386810cb234fc2b685ec88ab29bc51e88dd15da088482144379b5610dc56c428780a60a1a0b0cadd02c22a5a08dd497023510de343806b0d650c362ac84550d2a0a2c2444307a75e2b9c5378a9915be28f446e8aed0cfe3bda0d1cd3d03462b7a0e8c6811d45068e5738a9903a22aaa000c0011b9a068c30c8307034600042a48437061a22f221bc549060e04f49e184368a93184c0d144a9982e384462b448986821fa221bcbf915ce295c5378aed15562b2446e8a3d0d2a157434084550ff90f2635184630a5e1b7c13786350836105cab741a38792068c311813d15dd0f26244855b0347068c09e8aef0002068c1e4813d086d068e0d18aef03461226254843784fe28f456a8a5714de31cc542860905e61414ab88ddf091237f20d1c4a9034619f45418a6d15a6295436182f31c22392c21b832a834712a400081a30c1212d42a485c3098629a455289a909631b0c2584549984618242a44437886e552a183c4b50001068e0d18a29144a0c1c51344a98976000218fcbf51b0206243b78cb6862b054c46b429b85361a2453040018002186418f84a9062a22f22adc62302791526a36882b0d861e3451392c314b514f6304860514691466a36882b0f1a19a2254c31f0002135425444df8cea0fac2cb44a98c4604f46858b830d021a8426f87c0863f0c7c30c8000887329bc5648d1b03123cc218fc315063e133c21c4459898a157c17788c08873271452b8a6f15762484542434d84fe28f45768a6f18e62b2411081891f0d0c7e18a813c84732b3411c8ab2862b188c00042e395322b2456f8aed0a7a2aaa166c55b0aba2b6208dc11b14cd0a6e52f899905361f6a14ec13d297e04d455593890d0204f45768ae714ae1524537429b88aa30ea0e8c341062905865548ab90ee62b920acc6c315462b6456e8af71521046e52f8a6914c2046c3b98a5c8237182c6e440739582299c55987cd159900060008679053601cc0ac82cd000219cc08d829b00e6056414e813d1252074414f8160853b19e414e82cd993a52d416688bc853b04f437a867f17f239fc9d38ac908b220d43eb8a6f212e2aea0acc073027a0a6c000867310020564917829f1862304c92d8a850a1a19920acc001100201cc0ac84d50951056600088010236)) (q (ReplayFast.packedGroup 6 0x5423f867b090609fc092811f02521784aa582d7025a397472a80ef0142009c014857081df000435294d704fe435400382731c2d0286000801508fe04a4146811f024a09fc26385e12a961a9416b812d090619ec72a86a501de0524484830910be37a41d480a101824fea096cb412aca045c352812d29ae22b45e8800713d20712096cb410d4a19ec0ea8aeb13864ee4a3684068253000414686a5002a11fc33d8125023e15845f788a481df1a94067830b2aa101ee012802908d901be2ed920e80ab34640e34015802a015403784db08ba1864230819700020e143118315070a005402a806f09b6117430c81290c464cdc230819701de07cc03d834c8253005403784db08ba0154311812904f60002094c01500de136c22e805501de19d437594ed0c46021487c89c30a322432037c055000214b407781f3002a19d41c281291a320da403784c708da04b473c85270c320bc403883ab02b201dc5fc8aab0a1207420acc15917f207445ea8d2d1ba505666d591c1182a0564580922d150105666d5946c8253015499b806f80aa18641c2862300022ddc26386a5037a0c540b04055802a015426d846108fa117422f80ef03e619d4000828d02b204a446f806f04123414aa58c1b00f6110c9d387ec80f736ac28c8931245a35d2037c19703e64de41e58cfb00de07fc310919b060e0bc44a6819f00ee0ec403d87d4833f33ec46f8c1b033e18d46088e110fa907fe67d88df2a9613a460d844327321fb2094c001002a03bc02a84db08c21a94146862b0251056637594ed2b162fba02ac15901de0004352828d06d207fc73c911900a907fe0778159002a0da468c84c708d9056600a80ef00021a9433a852d017607e41518675051a239c0ff821681df005433a838500021a941468f2d0d2a03bc311815909b6117423e81bd11be0a6c31786191b5609ec13594b71282107c1c7885f29460c2c15f86df0a1a0c540e78c1b1b96269488293a72b1a26dc5a38a0e84f709ec03b85be85370004352801502b2136c22e867501de188c34a828d0b7a17541d0894104f716fc6d586c482b30e1400a8675000203bc31186951e5a1a94146852d0c5e18b405d829b098e18640c981591cf248742938c9d08d60aec06a807104f607c404f887a82b3188c30c81931ad210ec316862f0a5a1a940de82b70e3a0c5446f8dab1b9627bc0ac429b81de18b4000862f0a5a0e1400a86230d2a131c2ea839d0742064c13d833907e5064e5bb829a81df005400086950cea0e14352828d01de136c22f845d08fa11840c994b704123414aa5827f04d60b8c9a38941086210fc894801d05f20c2c67b42f9a88e0c1a171c4db1a0a1a940e78c690bf618ac1d4885f0eee0c2c00386df2376372c1b28945136e1462135d0d51b49082622e867500021a9414686a1074225020c9c01501de136c230847d08ba117c00086950cea0e14352828d18a233ec1e588df0db21884037861f27f609ac1d4841f0326021403b87a927320ec436f867f1e221f520c9c001002a1a5407784db08ba0e1433a846108be314436c862108fa0f2c037826b0d4a0a3430f93fb19f6073c0c9819f041227fa135c3a322ba1952104c6a50752372c3d4826a80df33ec2de83a1074e067c9cc83b113fe1f5454c806f10b20bc403d406fa3760dc4052806e80f719fc46f84a91c22326c65e8c81198601ec652419f91be33ec6d7946c8327237c8ff946d121903be00a80010d2a1a94146852d01de131c21d8331065e0e740c986130b62259440194c08327000400a86750a5a0e14aa5819f0d4e237c6d581930347063c0ac419f84fe552c1c2812d0bf618a493e820881df000435280150cea1a5414681a30c42187c17c93fb098e1ccc0cf920f04fa03bc1d4920111d1067e0d18001070a005435286750a5a02ec310828d0c3e1a5417c8193098e1ccca3e86130b7a0e741d382e308da00bc00f819e85c70004296801505f2064c352861f28fa19d41c286130c4202ec146802b0036067e10b80a705b20bc40cf82711b8e0b8a0cfc19f0ad9068e000852d002a1a541c285e12a9609fc26381a316ee487431586290892530438e8209800e0f9a0bdc0010d4a4444a234129a3360156151947a802b000414686a5002a08240bd401580aa000409484db0a5a005414686a50cf60cc42b3862f206618b413dc43b07e609ec50f871d29810cc621d80010a5a1a9414683f31ad209eca9883a90bc2188430f871d2982184c9ff417b8252136c00a8001051a1a9433d838503920cc400086a502f6431c09484db051a19ec0e480151a3215c430981a282f704a426d8001051a1a9433d81c9002a0e140bd83318ace186414dc6a5037a0a6c18ac07706990a6e0de8757069905ee0008f2d0252136c14686a50cf6072402a80150346187c399861327f643ac183831502f60ea42de829a82f705eca6643158a42533214dc001051a04a426d86a50cf600540e481a30c2643ac14d830685c715b48d4886113360c54539429b80aa04a400086a5051a136c00a867b0392068c30f93fb0e660ea4178852d0c2643ac0a483850c9e0b8c0cfcb59238222a4358881f0e720f9c63a899b17ca067a0d1cb592a961d5c62681a280ab0004352828d00aa082688882b280ab04a41cc839d067a136c00a8d3d00020a34352867b0aae0e1410485672756) (q (ReplayFast.packedGroup 6 0x233c164811d04fe064c0b082110e9a068c05886d08347001c2d68160832b1ef441f86b30d1224ea0b0c001002a0b6c467828d02c1064e000801505b61a941468081000e233c0ca82110246068c08e82c9169e39946d5874d1e42064a0d1c07b0565067e26a8014832b0004146801505b6001c467816182c64df2023c85f07f5001e00384c30029001e0238eb900020054023817b05b60a3404088cf1e42048c08b81612a9617848e886a502f2058c75381e7061251d4228802709aa001c298836b10be4fec1d4833d032a02d4712864b044a34920cacdab1a7a552c1d68bf90fe620142ad400784fe045caa585e1168255949b68007032a0b0459988ad24ca20fc5a54195942e1fc20bdc8cf02461a94a23847722210586023816103f2511a0b0c001002a011c46782c9023a19a40acc1eb114a031410b412f8d4a0a3416d805f82c60b52023c0010d4a0a3400a82db05aa058c0008015119e07cc014805f09aa04bc6d5954b008e308c641950f086d04be000801505b61a9414682d1010226240c888cf0052017c09784d506123b942fc8b4126da0b041f2412f802a0004467805f1a32552c2f0802905b60a3435282d1061207cc040898908da0b5c00c804d00a6016c0c784d51bd22d0459d847080bf005402f80ea820b229448540eb8002233c0fc85730d4a0a3416d8989025e0414075885c80bf00040ac828d0d4a005416d8989119e07e40fd805f0d4e02040c8858b12161134047890282b3000414686a5002a0b6c4c488cf0052027c0fc81fb00be04bc082858b074219ec26a846d24de24ac0a7cb3f19e216a2082c8cf03f607e42b9800d114a03ae4438876813f1634474405fab162d22014c4cf002b017c30c801500be000404f802901d61a94146855f0496325c6bd81fb0b2d027e0008029013e041402f409f8052000404f805f002a0a3481384630c46237c0a7886f0172030c04292190396260c25d9391266e243417a867d101221b20a7c5ad1ef504160758014813f017c30c801500be027c014800101d71a946e681bd0c46428c6d5819281630214075409f80be0ae400a405f80be3ae4000809f00be005435280b10c42085c29c91111e5a0aec24a88588163027c02f81050162552c000809f00be00540bd8f2d08c60aec7a481608163017c058862102234f9c10b40b1813e017c00a80b1020b14e4a2340b1a3a20004352817b1e5a19d4231846504da0aec98a8c512aa1027e02f801500020a34931845b03d60aca02fc05f0552017c01485391a8a041400080b1002a1a94146814f0f5a15c400c804b00b20144a33809f02b2073c08887a92a1904467688110829f00a402f80b100020054352828d054a0b540a1812700b204b62ed8598820b184c05840eb811e17ba058c05f0552000402f8015051a03ac058954b1b5600a46a28539046a15c4930810511be068a058c0eb002a0f2402f80eb0052005425d8539046a045c082812d118616f41a693910a321dfc058412d820a14e411a8b3f029d03ae000805f002a0a3407584b5097604b4930871f056904b6aa5816081d7005400086a5096a04a204fc6a5197e129c16c405f80be027c00a80eb1a320004352828d0c26152424c82a305a903ae04f801500be00a40968dcd000200540cf9391010a492cac5910101d504b600a800107b6027c00a805f0c260004014819f11be0214917896901d5027e00a80011b9a017c30f86210d4a0a3404f843d0c2649c415b83f323420e7432a409f8052027c00a80011b9a017c146861308ce0c1c17884bb19f617b467d8cf0813f00540008dcd00be0a349f3936f0bb604b42cc839910ba524c3bd405f813e07cc0148001002a0a340ca954b037612ec02f92610c2a07945b0405f974e017c9c88b1e8377027c0ca836903e600a40008015051a06ec930852f060e0c2c68f819109ed06ee5a0954b09fa017a0cac09f0002065400a419f851a337c096866c832b1a9414682a305a20b541848143094a337c2b08be8813f027caa580151b9a00a40ac8161a7222e9c28c884882b312ec00a409f802a00046e68f2d051a056498a8675025a159470c81bb114a027c17c839306120af42998f5082b300a433485610002005425d8dcd167e428c35281bd029f33c41a6412d8d4a387c0a1819506160b62077c58d090900a625a80158052188400a80ef0a7204b430c8216825b04b4077c0290c32005400086a500521884077821708fe4442088c64f0be103be000828d0d4a005408f82a528f500a600a82a90052136c0ac80ef02c2005401480010a5a3c840cf852d042614e46a286a5243a549408885b30b5a16e40a784331c29067e00a80010a5a3c84077828d0d4a00a40b081c5033e36ac0ac9083032507166a285670e3e4c92096c4db000204b400a41939a7a0d3403586c681df00a426d8001051a0584077874d0c4600540148192833f157c6bd859681df00040b0801500520a3431184db0d4a14e407781939a8a2ddc85e9027032503be117905301dd058600a80290a72511c0acc001002a00a426d812d8d4a0a3429680c9058903be07782d8825315846bd820c81df033c06440a1ab1620cc1064029800209fc00a8125023e1a94146848308fe19ec26380290ace4eac813856929ae07f40478095010a02841fa83a10bdd0286262827a8053131c000828d0d4a) (ReplayFast.packedGroup 6 0x1c1708439027a55943088bdb05c20c3ca698b4104fe02c4a478c53279502c65ed94d309ce4f2a02fc01500aa017c2e88fd880ab0054003807b1cca01cc02a80a990962f6c9e5809f8d7a01f2036c3d3048e0bb46b28a0106821af43618c2a80ab04f43088b408053171457840158052001c356801500aa01b4039800717b60c3c3568c792aca045c03482a520ae400476a884b048a11a204cc30f2aca052c29c82e100fe23cc040cd1b1ead01fe170830f00d2400476a83e7291e08fca48903080db001c3568015005200f431893e7020a007c02c84df12fd015609288c103aa2f42014c2ab00da00a402a8073826a215a02ac007055601b4014805505c22f6c03484d526da01cc48a92eb0caa16f44098905279601f63618a7080e70aac036800705c20c3c014806909aa4db42bf8bcb000e00a44828099000e0aac036802900d2204c482406987a6319447e807d05da09e403488ed06822f0a034c3d318ca01f412382ed194e1e7a02ac055026a0a0a02acb412a96178469e830f17b61ac440f80551c1e1f9c4098cd680ab329c08d4029855601b401488bd000e0c3c19f820d067a35942bf84e326da02a40e840478d060aaa00ac073002a01a40238117000e1ab403f808100aa048426d401580d2011c08b80070d5a017c00a80818a6e0c3c09e93c311e60de4706881880d301a402380070d5a01cc03f808102420d3c02ac1d500a9020608b80070d5a049c6a2804b00b242f433d855718d225cc2de8081185e2e549c48aab08f23b5a040cb5905621ad203fc00729a6552c5a0818f05d20c32039c047024a001c356834f03aa057a034c047000e1ab402f8015053a01bc22385db1a6d017e09288a50902165a023c197000e534c35682ab05c20c3c0148537008e0204034807300da332c145805f03aa01fc02e89150a424bac32a85bd04ba23cc71540818052001c356807b002a1392023c0290556001c356804700d201b414585f500a901ce187925100e623cc7704073a9a601cc1f18daf289d01a6aa580cb1b5e0a0a023c029000e1ab4034804700f70aac036c4cf05c101a615582e1000e1ab425c84cf0029017e33d94850bf5015633d846d08ee49bca294047802a4f9c11a40298556135417040278ea617f450e40158ac21ba2003c0150986001a006ca290c062a02003c0070c32000400a8007004e003401483690d4a0a3416d862123360b5402382d1010206443a5861f27f6058c0b681f700aa017c03485bd010a1ea41d4406983e601a405a82cc80d334f40f98069087a0fcc1d5806d00f634b4325950e80f72644692946c80db01b4932881f00f6183418b407b959a28d467c8ada80db090c56c406999f6239432e81651321017e68c805b073a0d9c8fd919f120501563098006808f149c3098b7703ee496a014c0010d4a00540038027119e0a3416d80811e4200a409181170c3e4fec006862102c605e416a81e7042e49a4228844b0c26015402f83a90b7a193403480471c4a192c69292650b0a207a034c6cb28062d3202fc001002a001c00686a5051a009c30f93fb119e045c09182db01023c84014817902c60b54310821724d2112c309805502ea34f41ce91fb25ee0fdc1d58fdf00ee2bb473f80b517f237d474c4055919633ec9b683a90b7a01a4023c06d28d900a630f85270c261b9c0ba925a804f0054003800d004e0004352828d1a320da43098549099e11b2013c001051a005416d86a5119e05ec02f400d802a001c310800d23360004352828d05b60b540b185db01d5003600380150c420444000812f119d001e00a84c3001a000414686a5000e027c058801523fa006402d805305b602040138029042605cc023936d00aa01dc42b405580021a9400a82db0162009c00680070c4600a40f9807a801b02c404f874d0002001c10880550d4a0054013802904fe05cc14690270abe07ec1c1862308a2021490c8907089a003408b81951c324db2006c9072432021404781fb001a260c19e835507324db48fb8927118e24fc21280de813f001c311809f1b56000435280150162009c0148d3d051a0b6c040898903220b440b981f31846320c41786dd0ff201ec279807707562b7ca128aec813f0004146801505b6020435289890322001c16880b1004e409c1f580950dba13ca02ac0070b5a0584000828d002a0b6c04080b106d206442de86a5000e009c014817303e60b4431186dd09e60eac02a807b9b5634f403d8bf909123a944038c730c9101ee6d58535103e1ac432f865d0d123b4c6ac8b571012324a02ac64b1a5a3492014c1230e9611647c5402781620aa40588027000e000400a828d1e8e133c02a8027000e0004146801501623a3c7a386a505b600a431184cf00f618b41098081013e04ec7538183112e1d645cd82b7029d00a601385ad000d009e01382a90161009e000801505b61a944c480b1000e0a340138029013e3464236819300320b5a0c9c001051a001c00a82db0d4a262401480b1004e027c68c846d2756188c6d588df03e6254445b8053268e063c2ca806b033e26e411c409f8abe027c2c840278162001c000828d0052064c013801900f6409c0fe4193800e0004146801505b61a944c480290c46237c2de80b102c234646d5846d09aa4eac4a89391116e014c4dc934704720ec20b0c5d1000d02c60038001002a))))) (q (q (q (ReplayFast.packedGroup 6 0x182c03e8047002a07cc3058daf2a1d01565b58f8a808f01b4023812900d5011e03686af000e2a6c00a81f3008e2d04a8786af000e1a142638bc7020a0db465386ee808f01b400a81f3027a1abc003804700aa3c1c3088d0880ab00540f991950f96207c3f5858705520cf402a84ff1f162a32036c60b00da01f62e285c1027a0474285812280db131c3578007109604ba021c2f110b10056015807d152200ac03e8765008601dc015807d0d5e001c03680150f96357434481430d65010e357801500fa00ac0a08bbf12be010a0a0c02b0d5e01f40038143005601f400a806d0d5e001c0ac8a01028202140218aa282831abc0038143028105666ae86bd221a2f4a0a7c3ab043e17ea00ac07d005601b400a8159029e12cc676415980fa00ac5df8015029f01dc3578007029d00563578007061e00ac03e83d3002a2344a498d2a829f1f2c57041418f962842036c14f00ee183c3578007028201f40158b7d1cc601b20a7c60f0d5e001c0a0807d00562bfc9a08b7c8297211c87a41438d7a2de20a0c02b00fa1abc0038cb90d0a1af46da814100ee34043594141805601f4357891b002901f6357800702822a6c03e814100ee29cc7318a5c828305046d7860b00fa01dc016c6af000e00b20a0c4c7028104be305812e828301f435780071096182c03b812f8f9604441a08c390d864cba090c6c3163501f609e807d024204a62e285c1152e1844549412180fa29143458a730d6220a43c686af0002494c54d407d8c1601f42e285c1027a142c015812102471abc0008123025e046c094413b899e26c2097c11b15e104a63088946824710d43088a50824304f408ecbf10c222a0a03ec50b0c161abc3e5800114b201f42ce411b8d7a0bf403441118cfa15e432f865d245104162848c5c8207105c17340df91822502069c35f13250336347863e81970a540a040b181a6189a054c1b325bd00a60148ae0814b28d42e28a3a80ff19f43e5807f0fcd02060a181e680ff1b045b4407388ba3e2c0ae8e4080d319f4342912c80cb083c002403d86b23d02016c7cb00fa51b2015ce650d5e001c015802d00ca19a2016c03d00e600b4034812d00fe020204cc9ab132a26a44d6816f133102063578007170a0202034c03d00e600b41aa80690d5e001c1bf80818d5e001c5568a71096226c2032c5650ac60b6c46782c9023a16ec0ac806480d31a14357800718da212c03486b280ff1abc0038c6d0cfa465440f881d211e01fc3f3891d0ec101fe843800d02fe45b42fe8a6a80f7098c8d0407386b23d041ac820d0d5e359c003863080d31abc003800d238247c43078a5d05ee29ca015c6af005600542b7813c8057562c09e4015802a00ac034406d9842183c5894069800e01a4036884b096636ba036c0472a1501a6482813d0cfa28fc5438a9b14b229c4285868b05e61b0c3598ea3128e1844578402d8b7a206c035402b805a00ac09e884b103616f43e584e3065500b6003802b19ae04f440d85bd14e21b0c52c837f0b3900ae09c813c802b00ac0168073005a01a4015801505220a24003807b2732132c036407b800e23cc7409421111a01b4265807b0cfe2fd46308cb712ee0c7a03dc6cd107612a43bc850d275225b4175406d91e60c3c0a582e1010100b6003802b00da04d40348015051e19dc03d8e0711e60c3c446827f18e600b46fe90a9067e059a03dc007111a1b249e189550b2e514c19e83ab1532062c51e406d802a19dc177859680d300ac02fc00715e500ae0158043008e001c02f884b0d7a001c5ed867d00da44b202fcaad15c22a6c1f48abc80ab212c3e540479cfa28d43078a908087133c01580150522001c09e80470162010c3088098808704f4003802b008e02c43088015051e19dc09e80070056011c058945305c20c3c148814b043201a4a98905900aa415c192807f200240540ec8f1900863d5c07d85210dda02949278e5701ae214432b4055a4a201fa023c015053e0b841a480cc80570054148828f027a2174106401580aa011c0398007002a006c053804700aa04d4446802b061e23cc016936f0ac2135445e402d84fe31cc4aa8dfd21523b3c597809b190100ae02f8103000e00ac7409201020900ae00382e1061e040c4798f571446006c05380cb021200b4015807b26be08d49bd8c5914160d8444f89d4808f0154003813d008e037c3088b410151037e02a80df022213549b64111800e015400a80470036029c18780690afe513c9fa8904808f005406f811d008e04f206fc055002a017c00d802b000e04f403d920101be029c03f407b8252206c2e886ac80bf0b841554055802a047c03d4015802a017c02a8e6500e5041669e830f05c223cc5fb90571eae54dc1a08bce80ab017c02a8015109604f400381171cca041435e86111682397a082ccd7120a2f6c33e90fb103e1d443f386c30cce11d461c40df800e04f4106861101630b845a080b11096542a058c30f17b6335c0368e0280bf0154ab28015000e048c0a5805f0162037c5798a6f1d02223418782e111e63b547ab8e012a6e026c2858b05101620ba065c30f05c209fc06540eb8c2204f206fc01500aa017c09288eb105a117409e8b6b1d363d1c37081f08163174405840cb98e623cc82340b1903643741a88baa80bf005402a81230296065c02f80b0816b13fc56540b18246) (ReplayFast.packedGroup 6 0x10a41ea83d11d7a405c074827b202109b61368ebd01cf039c7dc427981e6407406b8429079e42ac079901d01ae10b44b0863d204216ac68f953117b20eda136c0f3203a407c20180d7010e09e47a58063035e1e8c1364279810e03cc80e901f0806035c7dc80ed1c9a018413c839700663e0c489901484f725841c5902084f300d406b8ff284e7393401a80f3203a100c1ea927e84db1ec4214816387be0e2480b40c982c60322079c0f31f7109ae02c91d684c7127c7a540b1878202c20e9c20903a5058634f82dd098213640b041298d3e0b74094425d85ba094e2eb86ba822b24cc291888f22c20452125c03323d5091e35e8d1c848b4cdcaba423f8b5a3ae20ecc4ed2a0d06f66eb9222833b53d42db4185854600aa0a4c5fd00d642fa0a2c1bd14f9050e04a933b02860f2c1e280c101a20b920a1c2470caa4cec0a1861126f5050e0a48145047e44d499d819d060a06147908142833b430ca4483c682871634131819d21e20a8c0a1924f03b108fe18291cf048905ae69180748293347c2c941458292164c04a814507d613c20a4d33b0cea158499c84f0828f05244358146828b13b4762816b008e091c11f809526fe347c2c8832d00b6238c154883304fa52bc2568144808f091c32a937f082e347c2c8927b049613b402385548497091c68f86550b260a1c04a937f04961c5415482a31205092e8788554848f091c9ae89251b7d091e1cc90c2848b0a8c1674243950a29bc17b8af2847f184c9bd832d0676164411cc5d9000d089e12992aa83831a642d781c12349089616e8f2c841b08341138d5c844731a41d440698d7a01a210fc06b0d0a1aca058c36f01623b9210cc5170a021fd442287e50a8d07060e08c46842f2074847955e81b7036c7464065a3a20194a23421187fe0f4441b420fa2921e5c246840911024b12106c227170d08260db81b92349081619a8c6883ff2904a2441fd8a0a4a8a0f8ca2f144a28a44908a2683d714244cf41e98cfe1a0455141e7949a04c45584187817a061a0f2ca43026229da0ecc99713361dbc4cc41d580c2019c72d41d1882218e2075c67101d5071e80c8409203d071603b8812837f446c4c54081837e015c0fc80810cd906fe14682ab03f207ec04088f4837b28d413b8adc830726b44ca8277133505ee66c817a8287060c9418590823b0a3434f8161023a0a340a141bb9d623dfa040c6750ac602020c1c3a7030502063558863010200c20d1c4a10cf5067e89a94890a81065699b843b125a0d5463e419395de182451e417f8d622094378880e82f73704a2a8dbb0aba349a0b9d0870c1217f451c416f935e2aec1578aaa82db19fc111416785ee144401481890fb1048635e812082c30a34091814385560da4a3d911923360b4c06781488253177c35d411d823a047c23f911128f5048e29c811d823a51d44a5947a823b0b4c16881e90191046e35e93588153081405441118d861afc4e840eb8cea19e447340b58d26145c66c40a588ba390203fceaf1b8101b614680250186566c44e404781e2223a014c18912dd000602386af0ae604f400080eb00da17140148435150601fc56384ff02361834052407f8ae600a42e28435029629b2036c6af000201b405a816100fd02d6357800100da03ac33f94d30222047434586b1103e1dc40918605016a1f9a091cc710e8e373a08ec06d0d5e000452c41118d5e0004543407f8d5e000407586b1104a1bc440f8771008e04f4036807f02ce2a1a03fcc0317723524583406d824601b48ca881f0d7a1abc00080eb0ae60444188958f0eea047403f412380da4654414878d103e1a14357800101d619fc2b9812306221dd43e589e709ce2f5c92484b3286e13fc3778c4a824701b48ca881f0d0a03ac0918129028617a43778a2480db465440e908f027a1abc000804700da117423188131aca091c19e87f521be10ec34e4167907a29c20a1c6af000203ac17b816c825319fc5d68bb517221814786412381d604a2088c0eb028604a2075c11101d6170435780010ae62fc44a3934114a1044609e861102e61abc00093cf0d62207c0888123184a059c51f412382e61abc00093cf0d622074847811102f643d408881730d5e00049e786b1104e1f940b7812282f71af43578001279e1ac440e908f103e56349c68b2516522c8c47e8e7682e71abc00093cf0d62207c08884c729a605cc595938d147d05ce3578001098e4f3c358881d211e04442b9817321ea2f143e58c6527e505ce357800129a64f3c358881f166a4e345144167a9a64e3208ec12f2719044609e80470c2210f408e8047027a437c1e0833d0d5e00040a093cf0d622074847881f0ee23a0c05e817302ce20f487a8aad0a1204443068b1a82cf011c09e86af000205046438111008e04f43578001078215cc3068167166105ce3578001027a011c1e0857306fa05bc0888167160d05be35780010c1a29640af8a4c8283131c0a0414b907a1de40a5416da9a62e845d28b990c0a1a1460f416798ca52040384165830a549a0b0c68b14b1057e28287ca82b3038c85641438a0a198a0a0c3c108ba12d41a98e9f2a4e06fc29f412f8a0a247a094d195103e1af49c687cb0c0a2c0a091cafd1f422bea08ec4410782437c03ec39d1d0d01b6a1d8f1a808f1abc2b9800100da011c73e8a9b148a36bc08d8a7280db)) (q (ReplayFast.packedGroup 6 0x464c80e40139f72054400281cb0026054486a8fb9036a3d2c0098e4d02a6463c787401b84b23ad2009c013202e0e2475e8fb9008206cc7c181b9203e4064027803f1e96123402b901b0026405c72681531e1e120c02c81b70036030c04180d101ba054480a8f83024e14e46a28109205208b42f183872019013e009901702a20014027405787aa24ba020cfb902a200140e5403f9f72054400287448037004c80b80f7000a05440099017009e404400990171d7a021c20f8fb902a200147268035127a1c043a483890f6e071c4b08543039a06940db8de704aa4052009c01302a20e447dc4013802639348088ebd050600661ef87070f4e208c958823b1fe240340f0894304d208c480d85e3114d004e75e83df0082015c00c801b009a3fc41d390210afa02e480892b1007e1c1c0098794817302e41ca901881730f7c0208fb9064a0d1c3c888830f2e407c607848d090e02760fb8f4a80af054402b40838806220c80f4057800a44f2018d0d51d7900167dc8005018202f405f871d01e23af480880e700621c1c05e80bf01821c7475e80ed1c9a00d405d80f3203a035c0418ecd013a405c80d83cf24f500c60728f0f017a02fc060871d1d7a03b47268031203e00148b1917b1766054c7a5810d03ee02e4243901901b653e402b40e5817600c480f800503323e0c0d582a1017a02fc060871d1d7a021c0768e4d006a03c480880f3203a00c480f840301ae3fc45d78de704821be41288705201a3b3404e827d203502ee01880050cf213c40c380048173043425181f680af051c80d40319f72039400286770ce6030405e80ed1c9a015c80b803102a202ec7a581532332153c787848309b60e748d6403180ae405c05c80c1017e213480880bd0e3a3af40768e4d000a19cc33c80f3203a2ecc37b918102c60f3c1ea901b065a076499c8f830bc6066c787810700b200c447881ed1fe2409480640e78482039a0b1cbb30df21c1400280bf11764ac4073c23b1fe240340f1822e80af02e406080bf109a404405e871d1d7a03b472680050ce619e4079901d01ae0f7c0738f8302c622ec0cd82411e1e3fc4083805711e20b5c19185732551058e05e80bf01821c7475e80ed1c9a02e4426901101ca001433b867302a202ec7a581531e1e058c12082a11fe1058e079901d07be08da073c0bd017e030438e8ebd01e640741ef80b9109a40440768e4d01ca039c41187030f1e153c1b8820709ba07ba073c0050ce619e405f80e681cb03cc80e848701ca405c0b1828b1c9a55fc37b8797181e075a0f7d2d92035075e24d901882c705449088fb881cb03cc80e80e508020e2480c40e7847607bc80640e5890e0014079901d01ca126c24f90191e96058c1458e4d1ffa432c0734163873e05440028e4d02a63c3c083826a81cf254c1eb8f8281cb405405c80c1017e3ee4426901104aa039c75e80ed1c9a00d404380d7093e3d2c0d6870e800b0a2c0738ebd01e6407407290190802058c06080bf017239347dc884d2022001411482791f7203cc80e84010a1a035c6f9832503ae484c5d941d7806a1be438087930f6e0d1c21581fd085100160738e4d1d7a0a0c1e7816301ce3af4079901d07aa406c1ef90172a523b141f080b9018202fc7dc884d202214343da8005084a075c8cc8613073a46b455c88d515dd075e24e85f30cf500161e780e71d7a03cc80e816307aa406c76280e52032100406b80bf12c210b4810863d1a3e09f42d3867b0dae001207bc39d204103960b180f3203a0e2424d90170726408407b8ebd01ca03a47269011074a191437f81370fba406ca98859b0b8e172403b800081ef0a1c0b18389202e03cc80e809701820e4c810849b04e219141ca8e4d01ee153c85c8137203654c4275849082c703cc80e80c1017a02fc80f840303ae3ee4076871d01e2393475e901101b640640b18393045303cc80e80d720422ebc322907682c7075c06d9019017a02fc06080f3203a3ee438e81631d79036e05e80bf0182407c7dc871d1d7a08a480d80db0452406c05e80bf01823ee438e8ebd01e24044136824104763fc44a1900c84db02f405f80c11f721c7475e80ed1c9a08de41182830e0d08a6079901d1f7203c480880bd017e030438e8ebd01da3934201832907aa08a476687070e06458c3c794f90a1e0eca114c0f3203a0f5405f824104763fc480682370bc60ed414187a683af407c136901901ce3af47dc80ed028e09cc80d414781da393401a80f3203a100c93f80db81e240440768e4d010e019c079901d0806035c06080bd01720f3c1ef827d1a3e405c806832d24f609441e385e301b61d548b291bf22f646d49398bb304f606ac7a5815100b63e0c085814681b708ec1288067045240940eb8ff111620a0c06d81ab035e3e0c0858f4a84fb0f3c1ef86e1065a405a13dce4d0dca3fc213cc39d202d09b6079901d203e100c136827b20360ccc1448ebd01ca03a4726901104a209e480687b50dc245ec1f7827c8513407c13682891c9a0a2e0768fb8851309ec80d80f3203a100c14382790f6a0a0e8bd8bae84f703cc80e840304f61ed43d9917b0f4a0a0c143d01101e23ee2141c0f3203a0954128901505063af41439017175e0e347264287a5b213742708d511f050a0e80680f3203a039472686e526023fc213ec21d202d09ee079901d01ae) (q (ReplayFast.packedGroup 6 0x166c1c08617055a075401280910126023c04a80851db6398481b906d20d23e5c06c9543080a1e748b190cb24ea3d841639061006306a44c740258046157c00d81df0cda185a011c01b25ea466c0628080803700ac2608a3d118600ac2608a990036359c55585070d024dbc40d8aed0aae2a643008d27044229ba00dc5990982230c015881b15da399457386bf147a2a6419e835915561a0400d8aef03160eac0bb897915a9006e54c8507067a2bb42ae8661297e2bb454c8cc10f5617aa002c39f000a166200cc0070c7500161cf800480275554830400589860012007c8f31fa9001674782b9009a130489e90c3000e5132001c0191e1e0094726803700463ee4001901b011a004c002838f07260e2480e9021202e0384abf803507a2021419392a90dee1c042be878f0f6e3fc462092d9075e178c26e9011278e3d7420d800f203e4054289801a804b0e54011c025004640647dc80032036006478780130066407401890b51c9a00dc0708040806300cc80e80252032000c80d854300621bb475e80dd07aa42ba018c033203a000c80d9019080a00c472640339f72154c7dc8023036a00140b481cc80633ee4001901b00323c3c009803701c200d403a90170e021edc21483cf07aa1c4c75e4025890e3ee40118019000a07dc0b48025021e043408a4023a0323ee40028f4b004600c424680ff203d00c6001901b20323d2ca7c80191e1e03ec00980050f3a432c96289532b02407c7c190150122210a011cf4b2032000c80d80191e1e004c72680370046013ca7c4023806239340198f4b2032121c246901f1f72153c0dc80191e1e00dc001901b2032004c01f901d01c201d437b878f004621a201fd0191f72000c80d80130e1600fc26e83f110d23af43d3917b176500c600c8f0f1c9a00dc0198f4b01f6000c80d9019080a3ee4009901700ae016480f84870a9e00c480e870b09ba21a47e687a680633ee40dc80032036004cabf86f70f1e00c201fcfb90a9e06e4002840f292a113c1d09021010a2222019c0191e1e3d2c07d8003203640642028fb9002600141e78033203a00fc80b83d91d7a01247268057203e06e42078551089e0164243949500423f841d08ff1025a4084309857d00d62b7a02cc0451eaa013e3ce87a121961c04055947e807f00cc1cc901c80670f3c001901b1f720f541e88ebd0e26405a018d2d9004713749f6401189ea14da001cfb9000a008c75e803108160fb42a9844f0006033c1f6840b012a0b949b283c6800700c4205838f2032000c80b809500323c3c0098005050a22448b0901f038e3e0c7a5848d01fa004496240318006405c04a8013000a407401980311c9a0184070957f0dee1cb402c804f2032104c19995310726408401f8f4b00c60354142888f034a06dc80f8f8322624054201839704b20c042fb818d09ba0f32031c0050026025480e80330062013c80c84132a620e4c810803f1e96166c00190171c9a55fc37f87dd22f603840308df300c6133c26a8c2300f2404432285c90b8e01dc2bd8cc880f3033c002808304c2213c80a895d2019018e067901d1c9a0384030800504de40540d680630106213c4c7900c80c7408480e80132022191430e89ac807f07dc0b481b5029a00fc06584d303a63d9a027c0130006405c0188e4d2afe45ec0708061006600140318f4b02d2013c0da814d1f06022403c81ab0352407c80a8415050a0c248cc407988020254002879b049e105c06a4063880200cc02c80130006405c0188e4d2afe1bdc8a4917b01c2018400292c5203e153c10382851f06093c04481a70f35016600c8f0f01f203ec04e40338006405c00980330dee55fc726803182fa00c2019c4870006405c3cb9149181e406424d8033203d00c601880238006405c00c8f0f00b2121c011817d00c640641d1901d01ba0f7c60784010336458c7c187b504ca08aa031c3950047016404b8003202e004c72680d900c6126c80f80332196008a031ce4d090e000c80b80191e1e004c80c816b0dee1e5c8a48f550166071ca3f826280b30064787805903363e0a02cc003202e00647878013009e3d2c07d8171203e01641c79019038e015a02cc04f1e9605c480f81af00323c3c07d8063010e000c80b80450026001480e80dd00b2100c80c8413111e0e54127912100f101662008057a58a1234008c7230f423d52001c0191e1e004c0018ebd00220e2480c8399203a03740cd8fb91f060e7c726816b0dee013c7a5820f02e2407a027c10b03ed01068f68074806700647878013090e128cac28f4a800700140014011890e02540098005010e0e241cf8399203239340ea901d01c22ecc20086f70f2e0dcc0088041082e3d2c24f901f1f724584007824f00664052020c0131ffa432c04a80191e1e0014ac092c5202a210c80f403f80ee26ba01ad57f2396084200cc005007e028c72680591d7a00d406c804f0a86004c1c7838900ea407480b870122f601043db8019017210ba027d019007e013c80e85531f71013e01f8005014639342a1840101c2015c80b839d2042013c3da842d12c202e631e82812021015e01f85430026015a051c179222d01e6726801300f10166002914a80af55fc38087b700ad00fe01f81751f71015e0208836809f39340099002808300141e783df01463af201fc1cf1f71004e7dc81510026) (ReplayFast.packedGroup 6 0xdc2668c2300e2176426c8035039e136424380a30c263b9c02b8a75148e2a9c544899f02621afc30081bc80af121c055899b03ca015a055c68126ee491c4ce89ab0d7e180491140a3955a26c45439377248d01c62ec9515099a145c2ec8c2327d21d4403892a1067a02562cc85910cde0a8c35d4071948e1d6c53a403780e200da02bd24702321caa01bca83006e295402b89ad15722484536405780ae13645774037950600dc55c807180ae028a01bc03715a61414243805715de1a7c16e828d115e025456380ab06361e143c1878b0ea2423c3f286d5221e2bc428691ad234a0c2c53686c301663cb411f8a3b05aa01c49c68305020649bc56e8987106502ce01b8ad3022e3c8498192df155102ae02b8aef0d3e0b7414682f105a20b4c53682f715e246b48d2823f038603247964095806e2b4c7cf87df0fa2425c5364057806e2b4c357800715e2015c55c85170156025440e908f1506238453640ab8d5e001c57880571572295401b8ad30ec62a0a02bca8300ae295403b86af000e2bc405589ad0c4a390a02bc6af000e4d04578403781662a0c52a84d3015626b401b8ac7000e2bc451d84cb1552015c948851d097e2ae2060c5a1042902fe2f18148806b177401a40bd8ad623e2027c687009d02ee95b80d281731a44a0f40b78c12092201bc4cb155229b401b84d715dd00de3408a83006e2bc435e80b314aa1abc000813d15ba052c0158a9703e628ec02b824c816700dc57880b7135a135c0598aee816f2a0c01b8af1015612f45368ab928d613243c28cab155102ae577800715e202dc0558aa8816f001c5788aef016e2bbc0038af1017201248ca40b9947600ac0fc81fb15e21af433e88af1042013454b835f0552002205bcadd000202ce03b8a831cc629b2055c6850d7a0464284931b1dd22b1c40f882710521d44394878d2a2e0cf40558add00024e341a180771506470419080b702b502ae28489850bca05cc07a832a81471304577409d930219aca0c40398f861e3492940178072005c1134093a32a20943788813261e010c9e089570125025e07184030495025603b9194812706c4201825502b100d62608035118502363618aa12a9e5002041c03f00f102065e686b080f306040a7818a80eb0d2c922406f86be20442f3405798e604f402b860d065605142b0806f0b7a3b72037cc7300ae08f413b8a550d161ac440f8771210a29b202bc27714aa31cc02b827718e601d454b806f0a0e542a03ac5bd027a0004736814480af015c037c00715e1015e34581f50d61015613b8a868047008c9ce40358bb20d5499b843d09b200d2021c5c3217d00de269800680671a6410484ae804f0d4c2d24025899e13344d784cf004a00dc4e986c3096a27f402b8027142a000403b86b71baa207c47f825b0fa20d4c2d29097140d009e2678025006e274c02b85050d8612d44fe868910ca0d6402486b10d66207c3e89097140e00ac0fc8055004d0096267802500ee012400089a6804b010c2678d6729da01d425a84cd000e009415380328087133c03784b513ee015c03a84c713ba1adc41387e5141a443c98c91c10a1a010c50c407580de015c25a84cf027a1adc02d881d13ee27044ee908f2766184c50c406f80de015c26781110d6e207c03a85ff1ba901d64dd8505271901be02b86b7104e1f9426684cf00de01d400a81f30596001c4f6860b1ba901d626384b5099a133c90183c1000e27d4887406f80ae1adc25a84cf0d9e01bc9018141075601d44e589d907ba27ca03ac81d211e207c3e89081139a16dc4ed406f80ae1adc25a84cf0d7a2074847881f02da27844eb85b71391016e2b094ec806f133c26389a5099a001c09d8685006e016c358881d211e01bc03a87f506b212d426789e113f64cdc0bf89f880eb01bc1ac805b006e430c2e893bf0d9e131c25a84cf13c227e40a089f5261d01be02d806f0c0a057a037c05b096a133c9df89f680b71b3c01b8685099e01ac2e2804913ca0504502821721f501261ac8984806f1a1425a84cf0a06109401b80490b8a33ac4fb40498a06181c3e540378c0e109485d8503096a133c1ac8985271e00dc28b89fb009227e202bc4c7099e2692024c5d12185011e2ed804700de012402b805b09a6111ca6093c309aa131c9ed807502ee05ba03ad33b00e901be2ed806e80eb012402b804726724d742aa406f8092011c02d806f0b2207242b18675273a4dec2778525088e46f2037c02b0b1e011c035805705463f7a036c2a301d5018ea46859280b7016c02b84470aa9016e26980070976067c0374049809208e402b844100925304a67925b245e011c1b1404989a61b6c02b925b088248bc023804907ee353c1dc832d126e252420a858d0b1e016c2948839237a515c455813d11e60aa475540498882011c8cf80490ca9016630187ca80af176c2a9865526fe43c2027c68d0d2635ba023c5610e42011a026c50b0c1e205a023c06f0bb6011c2b085fb0c9e454440d40498882163c2e68d0f07f5010628090df07820cf41fb8473012e11440b28c48807f0cf44c240378bfa361a01ac65521ae3e049fe8337044500ce33a80ee804b07e40fd835929da19bc49c806d0011008e1c485ce80370bdc0e2401992221dac94e4005800a0ae400d80812b16031c06280050572130400c40058036001424381df0046)))) (q (q (ReplayFast.packedGroup 6 0x1cec0d040bf8146000c46d8089011602de3e7873722ee3e1445f40a39166022404380a30f9e0684449850909922212051c73d0f16028c4389253014f000c45c40a391660224043808b0d3e028c31e8277016e09fc3ae878906320bc416e828d0e123e32051c0a303e622cc34f808900060b741468225022e00dc80385d31132027c33f860d1d0a224c26484d7097a048a051c0371166021c04590070ba6545445085bd113218342ac875f0b0502362e28036805b00043068077005a01dc282800315ae29ec7318a6480770b8428d400f861e003a019cdeb0bf5002e5428af316aa2b52001c00709a6001c26c800b006e01040038003007600cc35c800b0146001c2608a77017e133453a81e50d3233440e78dd9055d00ee0198007017e1a6400186b9098233442668c23011a002c13f80a3039e00ec9118dd91bc209dc4338a24814714f440d817280771a046698dde80670a8c001c007235a175c04680bf014e001c2668c23018a001c34c84c119a201040058037000e46b426683930982548400180330fbe1f8439387510846109c212839d0192028c8318f5b007632cc0a9900b08ea115c06340a38ea21fac0618f5902aa376c022821d064a1be43c980a3068d030e65981530202402c23d80c311160c948c640c9874e389c0ad81191965031e55a8a49111644da019c0072a42000c00591ad07260e9c1ce84cd098216f40638547022e1434019924e818f00dc2118427084a38a42a380c71cb639647138325091a0dcc6598ab514922acc4458799040204ac95340c7818e06bc65980c9156a2924559888b0406082c647834320c503262478131091a402c5288a4f0f7e15642d140c79eb23d6c0aa821d00760c9439286f909161d443c9930306890316003800b235a029c2668c23074e0e8405f8699098233442de808d006e010413381170a961f7c3f187510de2031432393030c0a2aca062caa30c0a191a061c0c320162a9489d8aa281872ad489d8ab2814f029c00340bf800e0b748d685dd000e0b748d685d70167130402b408d811a29ea053c5dd235902360058037011a2b3c0538a4d0166308c55086810c464f7c0b9957314c902ce0538a4d000e12dc5588a6512420102053c08d159e001c16e956c811b002c01b80070b36029c52682dd14ca46b42de80b3096e28cc9ef8609011902ce2ee8056814f2994020800705e60c6c3c3876d1222130455840218d86382200cca2b04ee29ca005c0070bbe18640038613001613040538019262e33ec062401980420a5c00386990982081430f80a705ba0b7c0e0861321460a94a9084d3039e18f4a4991350ca24144257937f15ea38a400c83cf07ee081c5cf876701650066003802105be1a6426981cf05ba070489a905100161334a498651052e1304102861f26fe2bd41d4920103221d9c30990a3014e12bca948ec119f614341529521018601040f88019095602fc42d88730376125c75540a7800e008416f90d50982029c8fd86212341029e92892eb014e0ea400f8c68818b001c34c86132146008416f82dd19a2134c2668c230016030c0208c8303e207a429d81e724460792005c00700420b7c2ec80c30b320e7c16e935f2a421c442b280471f8a18f43578235018a524c89a888901d207041c482a5039e15cc01a8dcb186a172c3c087f71c6a38cc71f913f04ae077400540c5800e030c2ec85990732195200ccc23008207a40f8801914fa07945398a77148629d41a088ee8033320c91f8ab114ca293400c8ad081870a8c01040bf817e0ffc8ec40bf9fd610147f640b38376253c43088a31d561004070945e8043008400340b18d7a03349df40a38cfe47d204cc33d29c5025e30587eb0a0e0d0422240718bfa178c03591950d0a02fc10f882512ae204c88a82550a161bc404b8646808300d44d3867f004a07ac020809900e2174c4cb86111336134c4d589a50d7e17fc5a29223136101c601281eb006a269c4d78007000226c403b8070813300940f58035134e26a404c89af000e17044d8807180e21f2a04cc041004a07ac4cf8035134e19fc26089a100ae265c4cd80991362184c26989ab134a1afc2ff92228133266c26982fd1c762692020c035134e00dc02081cf1336181401281eb0cfe060c13f8632808300dc01281eb0082134c4d74041806a269c30286af0b8a001c3e589b0806b00d405980a3135e00ac02089a1014626bc3448035008e00dc87d881f0ffe26643618007132a26c4304950b244a13ec4ce89a3266e02c404c40b3898e267a051c4d30069010625d80358082177406280b3133e1a046118041134a030c4d880350e3626ac35f9223133500d60518034818700d405180b3133e1a046118041134a046c06140c5934a00d431e80b3133e1a044ce86590c0e03144d586bf2b49031602088530ac2206c06286bd0d8226c44d1869907d60a62062d0c3067a206c0f98561133a02cc4cf868100f2265201ac041134a00d4061c4c1134102ce2668040814718244ca4041814626bc774881f0d7a01044d289af0cfa00ac0fc81fb132a214c3988cf9133a26ac1bb806e8083010461180a3133a26544d780ab8c1e542a020c9af000e26c477488270fca207c3a887391846267c4d2867d132a387467c8fa1083e26ac02089a28147001c4d840718c1a265202bc2dd023900d601b85d92a2a) (ReplayFast.packedGroup 6 0x9c00883a1002e0eec26383531f16133c00384b5005e4b7c0019431003900be0ae8003003b04f400740179256480c2f04011898e0d4c26784b5002e435400883a900060112008c4c708ba12d421883ed1d3e000c00840179672131c1a98f8b099e13140038125023e3674aa5803a800f0d4c003843d002e13147c5845d00060a34092811f0282012a00bc051099e12d400b806900ad005e003843b087a000c25a8537099e073c00a8051003a19f40438017103e3f7410682330c0a028200bc2a5002d007629b802e802f0a8c02884cf000e10ec21e8003039e09fc2188353090a0e8c1c783a10cea005c89483ed003a0dd40458630802f52dc2428675055a017400480bd2a9601947da8e451fa6005c7df4051800e0d4ca2e805104be0d4c1d0859880a3001c26784b5074202ea022c45d2a623a7c20c8010800f01141a9800721be11747c584c500060a34092811f009723ec3184045800e2ce41a984c71f1612d40018033a23e3c840524007899a001c019804500962ce42ea8003289a452a025c04500660bfc00194bb2295011601983530089001e0198353000e011624286710cea19e406f400780660d4c25a8007075211fc86992030136023c02885b5000610343184007899e012c86a913d1672001ca5d4033899a02d417f803306a612148c784cf21aa178c03d82a9054a02da019c47f099e0bfc1a994b7096a00cc029800903be01b2019c2ff0cea01ec2309315032e133c2f182ff21aa02d426381cf000612d429b8353296e0fcc1df80830556009423783cf00660e4c32a812f0aee00dc3048091005f0de401740338a6e005405f80751c4238fc7168e3d1c6a0114033832501fa076c01940758a6e01845fe807517263f447e58f751f820af420481db015a3f2203ac01522de3dcc0c48074817f3e947d68fb11f6638c47d58f6f1f4e094419280e121cd02de7e18fa91c7245bc7e340b586a617dc1f940838cf20e6c431407f80560fac79f404f806e020451f40358cfe18344694015806a005403f804f0cfe000c2698acb0d7a292c53c8a31157e0bf43068e10809f013c5ef407f802a00d403484cd02c101a634f825c809f000c565807f1942243c2608d46802b00545644035802a2b2402785dd099a130401a871b266e06545b18c2300d21a0454f4069955e000c56586bd0fce210403487f51ae501a60018acb016a2afa01ac04f006e2a3430380031596130426686bd153e2abc15784d90069013e00a80231591010e2ed8e1a802b00540219599009e021c414878d103e000c56586bd158201a40168083271901a6588946b1645013e000804f014e2f7a027c0bf008702dc0018acb006e28c430480910f960004027806900862b0205bc12f0107131c0c74015920202dc00a81f300062b2c33e86bd0122087c3e58001158228c454685610105030e19e8078816f0cac05b80c3017f02fc09e40c3810e207c05b863d0cfa02fc01b8a31158a011c67c8abe808728c4304802b03e6000c565867d0d7a09340218a8d266e2b0a05fc02b03e615840018acb0cfa1af47c08721067a28c403c8a8c80b3178c0358058816f30f41bd860d166d029e156800114fa0ab40008dd08147170c40940698c8201a201cc039248d0286360950081370d4c1fa400f85c2003a011c1290045025600181fe8047176404a8023013644d42ec80032846412440d94690bb20d540a1409b8bb219541cc85d90129024e09b8e56800b06140024091810e207c03b867d0fce1f2ca4e408780ee1ada042cd99005a2dca03aca6f14ce00b45134071810e024a031c08700e100ce04390e0800b157c2e885910ba20e2499b834b000a02141ae88630d52157c05e890b1cf6399473581a32946084c1cc80330006522c189877b297100ce980836e800b17442af85930ba200141cc92ae800b157c2e880a129463a3c0199069017a00141d4403381421744019881a806302842af802b0ba202f4a51906900661644002c5d11d1e39841cc9071000a41b420b8244800b038420085d1000a019c2cd954306521e643ce91630f4a1c148658063052635b41618091206e41840188f9680c70d642e8855f0d52409c031885d11d2023c26e8edb0766026c7664063855a03e40878113286a3d847cb8f1f034e054c09940338ba2157c05e93370d52562c861806300ea0a4c42e890b03464c0401940a18ba2157c1c4859080ab2bc402a8a3e811718dca51408980060c3a03fc4d31ae1013e0018a4b14c60c0c565403d94a22ba455a8acf0262260428b866b0f75007e00f84c528ba2364ac58963126a06fc74e401f86b200f4092811f003e229422f808a807b0d646be94dc805f073c639827f1fa1007e2638003005e007c25a8378803f0aa42638003096a00bc28684ef009e0f0c03f93db06b60ef44aa80890756047c267803d15ce15742f587f90006007c417404f86b2047c092883313c63032017c2a90272278c01e93c30112000c25a8ae7009e00bc0bd408b9066165a017c02502a20d6445a801f023e1184242401f811600bc00f84c712b2073c639827f1bbd022e1ac88330142359c01e8630811304d42639398810f029c43a8089011621f40438685172d021e43e88b30112022c051800311b6021c26b80b71199021e05188551166022404380bf119a132425e88c51192142408c845308ea)) (q (ReplayFast.packedGroup 6 0x747348028800b001400480030d02002c00680430092000c01980308017002c0238d3d001200340018033008601248dc400b800a000c0068681001500360068003007600bc01680470022183c00d8019004a003c00c8561003a009c05c801528ce005a012c047007e0092008c00d002100fe0ce801c801b00fc000860d001900feacc803e804f009c00c8167004900c601890a88017010c005404b8a2e0bf404e401588c6005200fc4cd003d01262858011000e1424002400180022b7a022c00100bd007e000801e8017000400540438002090a01fc001032500ee0008954806700044464031800231ca017c0011d0100b600093c280570004656402980022d0a013c00116a100960008b70803b0004597401b80022e3a00cc0011631005e0008b048023000454c400f80022d72006c001147900260008a84800b2aac000c01b000200142a18003013e001c0248daf001228fc54d860f28d9002600380050a8636bc02483590f96465487c832b104e0d6c3f28f8b1f420052000c0050a86308c00180010012299c538950b144e1824307803700862972004c003000200246d38ae080130014001809f001200dc00885431846003c006804306fd0036001809f001200dc0088ee910521e34a3580051dd2207484786850a86308c001809f001e00ac2ed8043001a51a40a182f10da5004600285431846000c000867d15462ab401585db03e628b4021805915122a9c2b080c3218500260018005000218f4004801115462ab4015868501624cdc0fc8a9d0656185c03b8956802300142a18c23000600040088ae10a7a542a008c005001218f42a18c23001e4cdc195400fa8da00fc3a14009800a150c611800300122ba451b86851b45002631e80050d0e170c4ab8609065628b434385c30d62207c3e8853d0c1218f4001800506aa05cc51f80f500520052002c001000600140048a7d15c24d045274009800a000c01581f90012131c0238037001e2a1c52c8aad0d16013c2e1898515d20cf430b86f31579003e0238037098e003c5148a2505fa028c51b933701824914082833d0021003e34286bd008e00dc2638609001e26148ca80810ec2207a007c6090d7a00ac0f9813d0ac219f419e8355109601e433e8a4514e600641234009805607cc002813d0ac2000c00b867d14f62b5c5198009149a1af417e8ea3006e176c390859101862a3a002c0871042005c16d80770006000433e800514fa21e45438a7b00621af43428047145229fc01b804d0c1201c2002c003000200140078ae0800b00140018087104201dc33e8ad714661af4013804d006e010c54740178006000400b8acd15ae225401581fb03f228cc0128077004e00dc00e8ad10c06542c611835b0c85009e5198685010229ea012c01714f628cc0018ad7027a00740128036803b0004566856100b61c8461180ab151d005e357801b008e005c17084c7003a00dc13f8003004a28fc02a8a59155a18246fd82fa804b000c77488290f1a4d0451281ff0639007600d8017005607e42638047006e000c5218a8714ea3ba440f8751003a29fc99b8617248a29cc04c8a76803b541452d40178036011c01b80030cfa021c40f881d0ffe423c04f800510fe2a1c51484c70c1229d43f380170a0e0054539807f125a4cdc54083ab260e29fa002c08710521e340238037000600740028003146e2ba45718a68803b021c40e908f104a1bc403b801d22da3524513401d810e209437880771a9228fa00dc003000209d2007c0771cc6299a004c4cf18450006000800f005900060018a270002021c414878d004a006c2a18027011a000c2b98b271662007400487ca804f006c2a1802d144e006c2a180030002021c414878d103e1f443a8802d00ee19f4282851f004a1d04598801d000e10f453a8029002a204c86f82f1067a546437989b3027e29da012d46b147d0076000802d164a021c0908b1d02da207a00dc01d001f131c01280030002021c40f8027001e006c04f938c8037000c2848a5f00362ab2007c001004a009c0018077001e14245a98e631619003e0018121004e021c410881f0ae619f400787e70c1617fc0178b53120a2e247ce843b16be2db486f402f805e006c58a402f80362c3458b8b0b0976111c0178b0e804f000c0438821103e01dc33e8a750a12009c5848b311ce6025c28f8b2d163a1d0425d844714ee00be5ba90de804f000c043881f00ee18343e58cb11831009600194d3002a0004043881f09fe009453a80270d0a4e3498d84d51365009e0018a86804b005427f800329a60004043881f0fa220842b9938d001e02440128b1b120a2e345a981890e7e0eac03e9558804b0054342801b161a4c6c26a8040803b00042b9802d14ca2c94001801b0109005e00184dd09f60242008c67d0d7a0bf47518a3705720044a708a2c802319f435e82fd1d4628ba007c67f1cdd00266118007899a001c26380170002003c25a80030022000c25a800706a6517499b89e30d5a07e40fd806f10220024057833b216d005e26784c7001e001c25a84f88023029c498820d17ce23545e9400f8006131c1a98f8b096a003c0198b38801f004499b802706a63e2c08b84c7004a001c25a84cf002e003c000806b0d6e209c394897517b636ac3598a950fa62ffc098815700c2375404280631b29005e05480728023) (q (ReplayFast.packedGroup 4 0x440028003001201040008007001e293401c8ab0801f08649aa8a48801b000c002800b001a29dc000821914f500360068a74800f003453a8aa1148e012c54e400180022a1c0028ad70022001c5708023006e28fc96187850c1209fc02a81cf0a0a377c7174007800a004c54d8007184619fc543800914b228fc306800e802719fc543800515ae002452c85030c16003e0108a70801b1334000400980020b74004400b89820002004c001001600240008013001a002e00084c100020014009800f0016000c01e84d90081004e00a8000801f0004260800109b2005c007859b0436002c0018089002618e4068841d08360534a79905e802700042cd8012802f003c2cd821b011200042cd800b002e004e31e85df002654c41c4838f072a416c82b809320b9005e2cd800b000618e431881d107fa105c20d85e320ba416c82c801306520e741b990570f321e94620400f8112003a00ac69b04a5003e002801121b6003a008c4d90001003e7ea800b8002025400585d72a25002e00080950016003600684d102c1003600080b300170004004c5dd2a25001626980018002007c0024001808a002400080030085002600380048003002435e802f0092000433f8005096a20bc847800b14ee1b54263802a8017012401a800080131af401780010cfe) (ReplayFast.packedGroup 0 0xd0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35263 : (runProg 6 (evenMask 217) (s35263,get4 s35263 0) p35263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h20 h28 h64 h84 h90 h94 h100 h108 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s35263 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R Z7522 u28 28),(R u1 Z4 1)⟩,⟨Z932,Z4875,Z932,Z932⟩,⟨(R u7 Z1984 7),Z5506,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),(R Z6533 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4148 u20 20) u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z5123 u20 20) u84 84) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2171,(R Z5606 u96 96),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6894,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4396 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1564,(R Z5218 u86 86),Z1564,Z1564⟩,⟨(R u62 Z2360 62),Z5742,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,(R Z7073 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z592 108),Z4702,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u100 Z1799 100),(R Z5304 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2581,Z5826,Z2581,Z2581⟩,⟨Z3613,Z7314,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7595 u28 28),(R u65 Z25 65)⟩,⟨Z1032,Z4901,Z1032,Z1032⟩,⟨Z2033,(R Z5536 u93 93),Z2033,Z2033⟩,⟨(R u119 Z2860 119),(R Z6733 u16 16),(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4171 u20 20) u84 84),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u90 Z1322 90),(R (R Z5150 u20 20) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2223 108),(R Z5626 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3055 121),Z6930,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4460 u96 96),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5238 u86 86) u96 96),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2427,Z5766,Z2427,Z2427⟩,⟨Z3428,Z7139,Z3428,Z3428⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z4759 u20 20) u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5428 u93 93),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2633,Z5850,Z2633,Z2633⟩,⟨Z3651,Z7386,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z7675,(R u1 Z42 1)⟩,⟨Z1088,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1088,Z1088⟩,⟨Z2070,(R Z5558 u93 93),Z2070,Z2070⟩,⟨Z2891,(R Z6787 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4200 u86 86) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,(R (R Z5166 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5647 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6966,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z531,Z4566,Z531,Z531⟩,⟨Z1729,(R Z5265 u86 86),Z1729,Z1729⟩,⟨Z2453,Z5786,Z2453,Z2453⟩,⟨Z3489,(R Z7199 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),Z4807,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1905,Z5462,Z1905,Z1905⟩,⟨Z2668,Z5871,Z2668,Z2668⟩,⟨Z3713,(R Z7423 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R Z7739 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z5575 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z6846 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4330,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5182 u20 20) u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2310,Z5726,Z2310,Z2310⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩,⟨⟨Z575,Z4636,Z575,Z575⟩,⟨Z1756,(R Z5286 u86 86),Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z5808,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,(R Z7255 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),Z4850,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1939,Z5484,Z1939,Z1939⟩,⟨(R Z2714 u84 84),(R Z6307 u16 16),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3760,(R Z7455 u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,Z7540,(R u1 Z12 1)⟩,⟨(R Z941 u20 20),Z4881,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1995 7),(R (R Z5511 u93 93) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),(R Z6547 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4154 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z5138 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2200,(R Z5611 u96 96),Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z6899,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4412 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1597,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1597,Z1597⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5746,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3378,(R Z7077 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u14 Z609 14),Z4714,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5309 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2589,Z5833,Z2589,Z2589⟩,⟨Z3617,Z7334,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7633 u28 28),(R u65 Z30 65)⟩,⟨Z1046,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R Z5540 u93 93),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u119 Z2865 119),Z6757,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4177 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5154 u20 20) u84 84),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2230,(R Z5632 u96 96),Z2230,Z2230⟩,⟨(R u121 Z3059 121),(R (R Z6936 u16 16) u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4524,Z493,Z493⟩,⟨(R u1 Z1672 1),(R (R Z5242 u86 86) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,Z5772,Z2431,Z2431⟩,⟨Z3437,Z7152,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4763 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1867 100),(R Z5433 u96 96),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u119 Z2644 119),Z5855,(R u119 Z2644 119),(R u119 Z2644 119)⟩,⟨Z3670,(R (R Z7401 u16 16) u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3895,(R Z7691 u28 28),(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),(R (R Z5093 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u100 Z2074 100),(R Z5562 u93 93),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2900 u55 55) u64 64),Z6795,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4219 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1385,(R (R Z5170 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u108 Z2280 108),Z5709,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3188 62),Z6976,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z541,Z4580,Z541,Z541⟩,⟨(R u100 Z1740 100),(R Z5271 u86 86),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5791,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3501,Z7209,Z3501,Z3501⟩⟩,⟨⟨Z802,(R Z4815 u93 93),Z802,Z802⟩,⟨Z1921,Z5467,Z1921,Z1921⟩,⟨(R (R Z2691 u20 20) u36 36),Z6007,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3719,(R Z7435 u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R Z7752 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 Z2126 121),(R Z5580 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z6863,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),(R (R Z5186 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,Z5730,Z2320,Z2320⟩,⟨Z3322,Z7024,Z3322,Z3322⟩⟩,⟨⟨(R u108 Z579 108),Z4660,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1765,(R Z5291 u86 86),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z5812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7272,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),Z4856,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1950,Z5491,Z1950,Z1950⟩,⟨Z2738,(R Z6325 u16 16),Z2738,Z2738⟩,⟨Z3775,(R Z7468 u16 16),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R Z7578 u28 28),(R u1 Z16 1)⟩,⟨Z958,Z4888,Z958,Z958⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5515 u93 93) u96 96),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u119 Z2852 119),Z6713,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5142 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2210 u44 44),(R Z5617 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3031 57),Z6906,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4428 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5227 u86 86) u93 93),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2404,Z5750,Z2404,Z2404⟩,⟨Z3386,Z7101,Z3386,Z3386⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4730,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u100 Z1851 100),(R (R Z5418 u93 93) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5837,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3632,(R Z7353 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R Z7643 u28 28),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5065 u20 20) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u100 Z2057 100),(R Z5545 u93 93),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u119 Z2872 119),(R Z6779 u16 16),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4182 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1358,(R (R Z5158 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2241,(R Z5638 u96 96),Z2241,Z2241⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6941 u16 16),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z503,Z4544,Z503,Z503⟩,⟨(R u65 Z1695 65),(R (R Z5246 u86 86) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z5777,Z2441,Z2441⟩,⟨Z3445,(R Z7178 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4767 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R Z5437 u96 96),Z1879,Z1879⟩,⟨(R u119 Z2651 119),Z5860,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3689,(R Z7406 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3979 u20 20) u84 84),Z7712,(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5566 u93 93),Z2083,Z2083⟩,⟨(R u119 Z2914 119),Z6818,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4232 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R (R Z5174 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u108 Z2284 108),Z5713,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R (R Z3232 u55 55) u64 64),Z6986,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z546,Z4598,Z546,Z546⟩,⟨Z1746,(R Z5275 u86 86),Z1746,Z1746⟩,⟨Z2489,Z5797,Z2489,Z2489⟩,⟨Z3517,Z7232,Z3517,Z3517⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4822 u93 93),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1925,Z5472,Z1925,Z1925⟩,⟨(R u100 Z2695 100),(R Z6043 u16 16),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3735,(R Z7441 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4131 u20 20) u84 84),(R Z7761 u28 28),Z152⟩,⟨Z1182,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨Z2145,(R Z5585 u93 93),Z2145,Z2145⟩,⟨(R u121 Z2956 121),(R Z6886 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4358,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,(R (R Z5191 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z5734,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3335,Z7047,Z3335,Z3335⟩⟩,⟨⟨Z583,Z4681,Z583,Z583⟩,⟨Z1782,(R Z5296 u86 86),Z1782,Z1782⟩,⟨Z2556,Z5817,Z2556,Z2556⟩,⟨Z3591,(R Z7294 u16 16),Z3591,Z3591⟩⟩,⟨⟨Z859,Z4866,Z859,Z859⟩,⟨Z1963,Z5495,Z1963,Z1963⟩,⟨Z2744,(R Z6343 u16 16),Z2744,Z2744⟩,⟨Z3782,(R Z7491 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R Z7590 u28 28),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z4893,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z5520 u93 93) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2856 119),Z6720,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z263,(R (R Z4167 u20 20) u84 84),Z263,Z263⟩,⟨(R u90 Z1316 90),(R (R Z5146 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2219 108),(R Z5622 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3045 121),Z6915,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4444 u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5233 u86 86) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2408,Z5761,Z2408,Z2408⟩,⟨Z3422,(R Z7128 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4754 u20 20) u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5423 u93 93),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5842,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3644,Z7364,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,Z7654,(R u1 Z38 1)⟩,⟨Z1077,(R (R (R Z5069 u20 20) u84 84) u86 86),Z1077,Z1077⟩,⟨Z2064,(R Z5550 u93 93),Z2064,Z2064⟩,⟨(R u119 Z2876 119),(R (R Z6783 u16 16) u28 28),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4187 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,(R (R Z5162 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 Z2272 108),(R Z5642 u96 96),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3117 108),Z6954,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z520,Z4554,Z520,Z520⟩,⟨(R u65 Z1703 65),(R Z5261 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,Z5781,Z2449,Z2449⟩,⟨Z3452,(R (R Z7192 u16 16) u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),(R Z4778 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1898,(R Z5442 u96 96),Z1898,Z1898⟩,⟨(R u119 Z2658 119),Z5866,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3707,(R (R Z7413 u16 16) u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u93 93),(R Z7734 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R (R Z5101 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5571 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2935 57),(R Z6840 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4248 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R (R Z5178 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5717,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u119 Z3255 119),(R Z6996 u28 28),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4616,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u100 Z1752 100),(R Z5280 u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2509 57),Z5804,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7249 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R Z4829 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z5479,Z1931,Z1931⟩,⟨Z2703,(R Z6175 u16 16),Z2703,Z2703⟩,⟨Z3741,(R (R Z7447 u16 16) u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4137 u20 20) u84 84) u96 96),Z7785,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1203 u20 20),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2161,(R Z5601 u96 96),Z2161,Z2161⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z4366,Z387,Z387⟩,⟨Z1558,(R Z5211 u86 86),Z1558,Z1558⟩,⟨(R u62 Z2351 62),Z5738,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,(R Z7069 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z587 108),Z4686,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1790 u36 36),(R Z5300 u86 86),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2566,Z5821,Z2566,Z2566⟩,⟨Z3596,(R Z7298 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R u90 Z899 90),Z4871,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5500,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2764,(R Z6493 u28 28),Z2764,Z2764⟩,⟨Z3799,Z7506,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z7525 u28 28),(R u1 Z5 1)⟩,⟨Z935,Z4876,Z935,Z935⟩,⟨(R u7 Z1986 7),Z5507,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),(R Z6535 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4150 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z5124 u20 20) u84 84) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u108 Z2177 108),(R Z5607 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4400 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,(R Z5219 u86 86),Z1566,Z1566⟩,⟨(R u62 Z2362 62),Z5743,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,(R Z7074 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z593,Z4708,Z593,Z593⟩,⟨Z1805,(R Z5305 u86 86),Z1805,Z1805⟩,⟨Z2582,Z5827,Z2582,Z2582⟩,⟨Z3614,(R Z7322 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,Z7599,(R u65 Z27 65)⟩,⟨Z1038,Z4903,Z1038,Z1038⟩,⟨Z2038,(R Z5537 u93 93),Z2038,Z2038⟩,⟨(R u119 Z2862 119),Z6742,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4172 u20 20) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5151 u20 20) u84 84),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2224 108),(R Z5629 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3056 121),(R Z6932 u16 16),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4464 u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1659,(R (R Z5239 u86 86) u96 96),Z1659,Z1659⟩,⟨Z2428,Z5767,Z2428,Z2428⟩,⟨Z3430,Z7142,Z3430,Z3430⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z4760 u20 20) u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5429 u93 93),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2634 u55 55),Z5851,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3661,(R Z7398 u16 16),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7676,(R u1 Z43 1)⟩,⟨Z1092,(R (R (R Z5089 u20 20) u84 84) u96 96),Z1092,Z1092⟩,⟨Z2071,(R Z5559 u93 93),Z2071,Z2071⟩,⟨Z2894,(R Z6790 u16 16),Z2894,Z2894⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4204 u86 86) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,(R (R Z5167 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5648 u96 96),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6971,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z535,Z4568,Z535,Z535⟩,⟨Z1732,(R Z5266 u86 86),Z1732,Z1732⟩,⟨Z2454,Z5787,Z2454,Z2454⟩,⟨Z3491,(R Z7200 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),Z4810,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,Z5463,Z1914,Z1914⟩,⟨Z2671,Z5872,Z2671,Z2671⟩,⟨Z3715,(R (R Z7424 u16 16) u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R Z7741 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u121 Z2121 121),(R Z5576 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2941 57),Z6850,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4334,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1458,(R (R Z5183 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2313,Z5727,Z2313,Z2313⟩,⟨Z3318,Z7010,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z576 108),Z4644,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1757,(R Z5288 u86 86),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z5809,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7259,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),Z4851,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1943,Z5485,Z1943,Z1943⟩,⟨Z2719,(R (R Z6309 u16 16) u28 28),Z2719,Z2719⟩,⟨Z3761,(R Z7458 u16 16),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,Z7546,(R u1 Z13 1)⟩,⟨(R Z942 u20 20),Z4882,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5512 u93 93) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),(R Z6563 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4155 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5139 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,(R Z5613 u96 96),Z2206,Z2206⟩,⟨(R u57 Z3022 57),(R Z6902 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4414 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,(R (R Z5224 u86 86) u93 93),Z1598,Z1598⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5747,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3382,(R Z7080 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z615,Z4716,Z615,Z615⟩,⟨(R u100 Z1847 100),(R Z5310 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2590,Z5834,Z2590,Z2590⟩,⟨Z3618,Z7337,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7634,(R u65 Z31 65)⟩,⟨Z1047,(R (R (R Z5062 u20 20) u84 84) u86 86),Z1047,Z1047⟩,⟨(R Z2053 u36 36),(R Z5541 u93 93),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u119 Z2866 119),Z6758,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4178 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5155 u20 20) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2233,(R Z5634 u96 96),Z2233,Z2233⟩,⟨(R u121 Z3060 121),(R Z6937 u16 16),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z496,Z4528,Z496,Z496⟩,⟨(R u65 Z1689 65),(R (R Z5243 u86 86) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,Z5773,Z2433,Z2433⟩,⟨Z3439,Z7158,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4764 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z5434 u96 96),Z1871,Z1871⟩,⟨(R u119 Z2645 119),Z5857,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3671,(R Z7403 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3903 u20 20) u84 84),(R Z7692 u28 28),(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R (R Z5094 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u100 Z2075 100),(R Z5563 u93 93),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2904 u64 64),Z6800,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4224 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1386,(R (R Z5171 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u108 Z2281 108),Z5710,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 Z3191 62),Z6977,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z543,Z4582,Z543,Z543⟩,⟨(R u100 Z1741 100),(R Z5272 u86 86),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z5793,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3503,(R Z7217 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4817 u93 93),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1922,Z5468,Z1922,Z1922⟩,⟨(R (R Z2692 u20 20) u36 36),Z6029,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3722,(R Z7437 u16 16),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4122 u20 20) u84 84) u86 86),(R Z7754 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z5582 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z6869,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4346,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1470 u30 30),(R (R Z5187 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2332,Z5731,Z2332,Z2332⟩,⟨Z3325,Z7029,Z3325,Z3325⟩⟩,⟨⟨Z580,Z4664,Z580,Z580⟩,⟨Z1776,(R Z5292 u86 86),Z1776,Z1776⟩,⟨(R u121 Z2548 121),Z5814,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z7278,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),Z4857,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z5492,Z1951,Z1951⟩,⟨(R Z2740 u55 55),(R Z6327 u16 16),(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3776,(R Z7469 u16 16),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7582,(R u1 Z17 1)⟩,⟨Z961,Z4890,Z961,Z961⟩,⟨(R u71 Z2016 71),(R (R Z5516 u93 93) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2853 119),(R Z6716 u16 16),(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4163 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5143 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),(R Z5619 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3032 57),Z6909,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4432 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5229 u86 86) u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2405,Z5756,Z2405,Z2405⟩,⟨Z3388,(R Z7108 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z647 u78 78),Z4732,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5420 u93 93),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5839,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3633,(R Z7356 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R Z7646 u28 28),Z35⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z5066 u20 20) u84 84) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2058,(R Z5547 u93 93),Z2058,Z2058⟩,⟨(R u119 Z2873 119),(R Z6780 u16 16),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4183 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,(R (R Z5159 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u108 Z2269 108),(R Z5639 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6944 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z514,Z4546,Z514,Z514⟩,⟨(R u65 Z1698 65),(R Z5258 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z5778,Z2444,Z2444⟩,⟨Z3446,Z7182,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4771 u86 86) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,(R Z5438 u96 96),Z1893,Z1893⟩,⟨(R u119 Z2652 119),Z5862,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3690,(R Z7408 u16 16),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3980 u20 20) u84 84),Z7720,(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z5098 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5568 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2923,Z6823,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z332 71),(R Z4236 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,(R (R Z5175 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5714,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6990,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z548,Z4600,Z548,Z548⟩,⟨(R u100 Z1749 100),(R Z5276 u86 86),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u108 Z2498 108),Z5799,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3519,Z7236,Z3519,Z3519⟩⟩,⟨⟨(R Z809 u96 96),(R Z4823 u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1927,Z5475,Z1927,Z1927⟩,⟨Z2697,Z6067,Z2697,Z2697⟩,⟨Z3737,(R Z7442 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4132 u20 20) u84 84),Z7770,(R Z162 u20 20)⟩,⟨Z1184,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1184,Z1184⟩,⟨(R Z2157 u44 44),(R Z5586 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4360,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1554,(R (R Z5192 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),Z5735,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3337,(R Z7053 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z584,Z4682,Z584,Z584⟩,⟨(R Z1787 u36 36),(R Z5297 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2560,Z5818,Z2560,Z2560⟩,⟨Z3593,(R Z7295 u16 16),Z3593,Z3593⟩⟩,⟨⟨Z864,Z4868,Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),Z5496,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u119 Z2757 119),(R Z6411 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3783,Z7495,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7591 u28 28),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),Z4896,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5532 u93 93),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2857 119),Z6723,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4168 u20 20) u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u90 Z1317 90),(R (R Z5147 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2220 108),(R Z5623 u96 96),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3046 121),(R Z6917 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4448 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5234 u86 86) u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2412,Z5762,Z2412,Z2412⟩,⟨Z3424,(R Z7131 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u100 Z1857 100),(R Z5424 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2613,Z5845,Z2613,Z2613⟩,⟨Z3645,Z7367,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,Z7661,(R u1 Z39 1)⟩,⟨Z1079,(R (R (R Z5070 u20 20) u84 84) u86 86),Z1079,Z1079⟩,⟨(R u100 Z2067 100),(R Z5551 u93 93),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u119 Z2877 119),(R Z6784 u16 16),(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4188 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,(R (R Z5163 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5644 u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6957,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z522,Z4556,Z522,Z522⟩,⟨(R u65 Z1704 65),(R Z5262 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2450,Z5782,Z2450,Z2450⟩,⟨Z3454,(R Z7193 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),(R Z4780 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1899,Z5454,Z1899,Z1899⟩,⟨Z2663,Z5868,Z2663,Z2663⟩,⟨Z3708,(R Z7416 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u96 96),(R Z7735 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z5572 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2936 57),(R Z6841 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4251 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1423 90),(R (R Z5179 u20 20) u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 Z2291 108),Z5722,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3256,(R Z6999 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4618,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u100 Z1753 100),(R Z5282 u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2512 57),Z5805,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R Z7250 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),(R Z4830 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1934,Z5480,Z1934,Z1934⟩,⟨(R u100 Z2704 100),(R Z6195 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3754,(R (R Z7448 u16 16) u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7818,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1205 u20 20),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2162 u44 44),(R Z5602 u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6891 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4372 u93 93) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1559,(R Z5214 u86 86),Z1559,Z1559⟩,⟨(R u62 Z2354 62),Z5739,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,(R Z7070 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z589,Z4688,Z589,Z589⟩,⟨Z1791,(R Z5301 u86 86),Z1791,Z1791⟩,⟨Z2572,Z5822,Z2572,Z2572⟩,⟨Z3608,(R Z7300 u16 16),Z3608,Z3608⟩⟩,⟨⟨(R u90 Z910 90),Z4872,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5501,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6495 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3800,Z7510,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R Z7526 u28 28),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z4877,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),Z5508,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2783 62),(R Z6539 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z194,(R (R Z4151 u20 20) u84 84),Z194,Z194⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5125 u20 20) u84 84) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5609 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z6896,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4404 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1574,(R Z5220 u86 86),Z1574,Z1574⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5744,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3373,(R Z7075 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z599,Z4710,Z599,Z599⟩,⟨Z1817,(R Z5307 u86 86),Z1817,Z1817⟩,⟨Z2585,Z5830,Z2585,Z2585⟩,⟨Z3615,Z7326,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,Z7618,(R u65 Z28 65)⟩,⟨Z1041,(R (R (R Z5058 u20 20) u84 84) u86 86),Z1041,Z1041⟩,⟨Z2044,(R Z5538 u93 93),Z2044,Z2044⟩,⟨(R u119 Z2863 119),(R Z6749 u16 16),(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4174 u20 20) u84 84),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5152 u20 20) u84 84),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2225 108),(R Z5630 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z3057 121),(R Z6933 u16 16),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4468 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1663 1),(R (R Z5240 u86 86) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z5768,Z2429,Z2429⟩,⟨Z3433,Z7146,Z3433,Z3433⟩⟩,⟨⟨Z705,(R (R Z4761 u20 20) u84 84),Z705,Z705⟩,⟨(R u100 Z1863 100),(R Z5430 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2635 u55 55),Z5852,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3663,(R Z7399 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7680,(R u1 Z44 1)⟩,⟨Z1095,(R (R Z5091 u20 20) u84 84),Z1095,Z1095⟩,⟨Z2072,(R Z5560 u93 93),Z2072,Z2072⟩,⟨Z2897,(R Z6791 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z325 71),(R Z4215 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,(R (R Z5168 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u108 Z2278 108),(R Z5650 u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u62 Z3181 62),(R Z6972 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z538,Z4570,Z538,Z538⟩,⟨(R Z1734 u36 36),(R Z5267 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5789,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3498,Z7203,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),Z4811,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,Z5465,Z1919,Z1919⟩,⟨Z2677,(R Z5971 u16 16),Z2677,Z2677⟩,⟨Z3716,(R Z7428 u16 16),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R Z7743 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),(R Z5578 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2942 57),Z6857,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,(R (R Z5184 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2316,Z5728,Z2316,Z2316⟩,⟨Z3319,Z7016,Z3319,Z3319⟩⟩,⟨⟨Z577,Z4652,Z577,Z577⟩,⟨Z1758,(R Z5289 u86 86),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z5810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z7266,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),Z4853,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1945,Z5487,Z1945,Z1945⟩,⟨Z2726,(R (R Z6311 u16 16) u28 28),Z2726,Z2726⟩,⟨Z3762,(R Z7459 u16 16),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3831,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨Z943,Z4883,Z943,Z943⟩,⟨(R u71 Z2010 71),(R (R Z5513 u93 93) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2790 62),Z6589,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4156 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5140 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2207,(R Z5615 u96 96),Z2207,Z2207⟩,⟨(R u57 Z3029 57),Z6903,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4416 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5225 u86 86) u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2401,Z5748,Z2401,Z2401⟩,⟨Z3384,Z7089,Z3384,Z3384⟩⟩,⟨⟨Z625,Z4720,Z625,Z625⟩,⟨(R u100 Z1848 100),(R Z5311 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2596,Z5835,Z2596,Z2596⟩,⟨Z3619,(R Z7343 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7637,(R u65 Z32 65)⟩,⟨Z1049,(R (R (R Z5063 u20 20) u84 84) u86 86),Z1049,Z1049⟩,⟨(R Z2055 u36 36),(R Z5543 u93 93),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u119 Z2868 119),(R Z6764 u16 16),(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4179 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,(R (R Z5156 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2234,(R Z5636 u96 96),Z2234,Z2234⟩,⟨Z3069,(R Z6939 u16 16),Z3069,Z3069⟩⟩,⟨⟨Z499,Z4532,Z499,Z499⟩,⟨(R u65 Z1692 65),(R (R Z5244 u86 86) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2437,Z5775,Z2437,Z2437⟩,⟨Z3441,Z7160,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4765 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1874,(R Z5435 u96 96),Z1874,Z1874⟩,⟨(R u119 Z2646 119),Z5858,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3675,(R Z7404 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R Z7695 u28 28),(R u65 Z64 65)⟩,⟨(R Z1102 u30 30),(R (R Z5095 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2076,(R Z5564 u93 93),Z2076,Z2076⟩,⟨(R u119 Z2910 119),(R Z6808 u28 28),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4227 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,(R (R Z5172 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5711,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6980,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z544,Z4584,Z544,Z544⟩,⟨Z1743,(R Z5273 u86 86),Z1743,Z1743⟩,⟨(R u108 Z2485 108),Z5794,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3505,Z7221,Z3505,Z3505⟩⟩,⟨⟨(R Z806 u78 78),(R Z4818 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1923,Z5470,Z1923,Z1923⟩,⟨Z2693,Z6031,Z2693,Z2693⟩,⟨Z3724,(R Z7438 u16 16),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4124 u20 20) u84 84) u86 86),(R Z7757 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2131,(R Z5583 u93 93),Z2131,Z2131⟩,⟨(R u57 Z2948 57),Z6884,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4348,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1471 u30 30),(R (R Z5188 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2336,Z5732,Z2336,Z2336⟩,⟨Z3326,(R Z7038 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z581 108),Z4678,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1777,(R Z5294 u86 86),Z1777,Z1777⟩,⟨(R u121 Z2550 121),Z5815,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,Z7280,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),Z4858,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z5493,Z1954,Z1954⟩,⟨(R Z2741 u55 55),(R Z6331 u16 16),(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3778,(R Z7474 u16 16),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R Z7588 u28 28),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z4891,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z5517 u93 93) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2854 119),Z6717,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4164 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5144 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2216 108),(R Z5620 u96 96),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3033 57),Z6911,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4434 u96 96),Z436,Z436⟩,⟨(R Z1604 u96 96),(R (R Z5231 u86 86) u93 93),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2406,Z5758,Z2406,Z2406⟩,⟨Z3390,Z7112,Z3390,Z3390⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4751 u20 20) u84 84) u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5421 u93 93),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2610 u122 122),Z5840,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3635,(R Z7357 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R Z7647 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5067 u20 20) u84 84) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u100 Z2061 100),(R Z5548 u93 93),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u119 Z2874 119),(R Z6781 u16 16),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4184 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),(R (R Z5160 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5640 u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6950,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z515,Z4548,Z515,Z515⟩,⟨(R u65 Z1700 65),(R Z5259 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,Z5779,Z2446,Z2446⟩,⟨Z3447,(R Z7189 u16 16),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),(R Z4773 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,(R Z5440 u96 96),Z1894,Z1894⟩,⟨(R u119 Z2656 119),Z5863,(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3691,(R Z7409 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u86 86),Z7725,(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z5099 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5569 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6833,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4240 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,(R (R Z5176 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5715,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3234 u64 64),(R Z6992 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4610,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u100 Z1750 100),(R Z5277 u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5800,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3521,Z7242,Z3521,Z3521⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4824 u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1928,Z5476,Z1928,Z1928⟩,⟨(R u100 Z2698 100),Z6095,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3738,(R (R Z7444 u16 16) u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7776,(R Z163 u36 36)⟩,⟨Z1196,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1196,Z1196⟩,⟨(R Z2159 u44 44),(R Z5598 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4362,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1555,(R (R Z5208 u86 86) u93 93),Z1555,Z1555⟩,⟨(R (R Z2346 u110 110) u125 125),Z5736,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3341,Z7062,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z585 108),Z4683,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1788 u36 36),(R Z5298 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2561,Z5819,Z2561,Z2561⟩,⟨Z3594,(R Z7296 u16 16),Z3594,Z3594⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4869,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1973 u118 118),Z5497,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2758 119),Z6427,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3789,(R Z7502 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7592 u28 28),(R u65 Z22 65)⟩,⟨Z969,Z4898,Z969,Z969⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5534 u93 93),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2858 119),Z6725,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z270,(R (R Z4169 u20 20) u84 84),Z270,Z270⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5148 u20 20) u84 84),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2221 108),(R Z5624 u96 96),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3047 121),Z6920,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4452 u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5236 u86 86) u96 96),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2413,Z5763,Z2413,Z2413⟩,⟨Z3425,(R Z7132 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4757 u20 20) u84 84),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5425 u93 93),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2623,Z5846,Z2623,Z2623⟩,⟨Z3647,Z7377,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z7667,(R u1 Z40 1)⟩,⟨Z1080,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1080,Z1080⟩,⟨(R u100 Z2068 100),(R Z5556 u93 93),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2878,(R Z6785 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R Z4196 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R (R Z5164 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u108 Z2274 108),(R Z5645 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z525,Z4560,Z525,Z525⟩,⟨Z1712,(R Z5263 u86 86),Z1712,Z1712⟩,⟨Z2451,Z5783,Z2451,Z2451⟩,⟨Z3456,(R Z7195 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z4781 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,Z5456,Z1902,Z1902⟩,⟨Z2666,Z5869,Z2666,Z2666⟩,⟨Z3710,(R Z7417 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,Z4010,(R Z7736 u28 28),Z87⟩,⟨(R u71 Z1158 71),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z5573 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2938 57),(R Z6842 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4252 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1424 90),(R (R Z5180 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,Z5723,Z2295,Z2295⟩,⟨(R u119 Z3257 119),Z7003,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z573,Z4624,Z573,Z573⟩,⟨(R u100 Z1754 100),(R Z5283 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2518 57),Z5806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R Z7251 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R Z4832 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1936,Z5481,Z1936,Z1936⟩,⟨(R u100 Z2706 100),(R Z6299 u16 16),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3756,(R (R Z7450 u16 16) u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7820,(R u100 Z180 100)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z5121 u20 20) u84 84) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2164 108),(R Z5603 u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6892,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4380 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,(R Z5215 u86 86),Z1560,Z1560⟩,⟨(R u62 Z2356 62),Z5740,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,(R Z7071 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u108 Z590 108),Z4692,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u100 Z1794 100),(R Z5302 u86 86),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2576,Z5823,Z2576,Z2576⟩,⟨Z3610,(R Z7301 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4873,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1977,Z5502,Z1977,Z1977⟩,⟨(R u62 Z2774 62),Z6497,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3801,Z7513,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,Z7533,(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z4880,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z5510 u93 93) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2786 62),(R Z6545 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4152 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z5126 u20 20) u84 84) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2189,(R Z5610 u96 96),Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4408 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1579,(R Z5221 u86 86),Z1579,Z1579⟩,⟨(R u62 Z2365 62),Z5745,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3375,(R Z7076 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u14 Z602 14),Z4712,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u100 Z1845 100),(R Z5308 u86 86),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2586,Z5832,Z2586,Z2586⟩,⟨Z3616,Z7332,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,Z7620,(R u65 Z29 65)⟩,⟨Z1044,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),Z1044,Z1044⟩,⟨Z2050,(R Z5539 u93 93),Z2050,Z2050⟩,⟨(R u119 Z2864 119),(R Z6754 u28 28),(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4176 u20 20) u84 84),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u90 Z1328 90),(R (R Z5153 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2228,(R Z5631 u96 96),Z2228,Z2228⟩,⟨(R u121 Z3058 121),(R Z6934 u16 16),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4516,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u1 Z1666 1),(R (R Z5241 u86 86) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2430,Z5770,Z2430,Z2430⟩,⟨Z3434,Z7147,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4762 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5432 u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u119 Z2640 119),Z5854,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3665,(R Z7400 u16 16),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7688 u28 28),(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),(R (R Z5092 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u100 Z2073 100),(R Z5561 u93 93),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2899 u55 55) u64 64),Z6794,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4216 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R (R Z5169 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5652 u96 96),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u62 Z3182 62),Z6973,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z540,Z4578,Z540,Z540⟩,⟨(R Z1735 u36 36),(R Z5269 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z5790,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3500,Z7204,Z3500,Z3500⟩⟩,⟨⟨Z754,(R (R Z4813 u93 93) u96 96),Z754,Z754⟩,⟨Z1920,Z5466,Z1920,Z1920⟩,⟨(R (R Z2689 u20 20) u36 36),Z6005,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3718,(R (R Z7434 u16 16) u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R Z7749 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z5579 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2943 57),Z6858,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4342,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1464,(R (R Z5185 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2318,Z5729,Z2318,Z2318⟩,⟨Z3321,Z7022,Z3321,Z3321⟩⟩,⟨⟨Z578,Z4656,Z578,Z578⟩,⟨Z1763,(R Z5290 u86 86),Z1763,Z1763⟩,⟨(R u121 Z2544 121),Z5811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,Z7267,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),Z4855,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,Z5488,Z1949,Z1949⟩,⟨Z2729,(R Z6323 u16 16),Z2729,Z2729⟩,⟨Z3763,(R Z7462 u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,Z7572,(R u1 Z15 1)⟩,⟨Z954,Z4886,Z954,Z954⟩,⟨(R u71 Z2012 71),(R (R Z5514 u93 93) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2792 62),Z6595,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4160 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5141 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2208,(R Z5616 u96 96),Z2208,Z2208⟩,⟨(R u57 Z3030 57),Z6905,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4420 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5226 u86 86) u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2402,Z5749,Z2402,Z2402⟩,⟨Z3385,(R Z7097 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z638,Z4728,Z638,Z638⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5312 u86 86),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2602,Z5836,Z2602,Z2602⟩,⟨Z3620,Z7347,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,Z7641,(R u65 Z33 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5064 u20 20) u84 84) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2056 u36 36),(R Z5544 u93 93),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u119 Z2869 119),Z6773,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4180 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1352,(R (R Z5157 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2235,(R Z5637 u96 96),Z2235,Z2235⟩,⟨Z3071,(R Z6940 u16 16),Z3071,Z3071⟩⟩,⟨⟨Z500,Z4540,Z500,Z500⟩,⟨(R u65 Z1694 65),(R (R Z5245 u86 86) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2439,Z5776,Z2439,Z2439⟩,⟨Z3443,(R Z7173 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4766 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1877,(R Z5436 u96 96),Z1877,Z1877⟩,⟨Z2649,Z5859,Z2649,Z2649⟩,⟨Z3677,(R Z7405 u16 16),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3978 u20 20) u84 84),Z7699,(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5096 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2080,(R Z5565 u93 93),Z2080,Z2080⟩,⟨(R u119 Z2911 119),Z6812,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4228 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R (R Z5173 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5712,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3211,Z6983,Z3211,Z3211⟩⟩,⟨⟨Z545,Z4594,Z545,Z545⟩,⟨Z1744,(R Z5274 u86 86),Z1744,Z1744⟩,⟨(R u108 Z2487 108),Z5796,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3506,Z7227,Z3506,Z3506⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4820 u93 93),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨Z2694,(R Z6041 u16 16),Z2694,Z2694⟩,⟨Z3733,(R Z7439 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4130 u20 20) u84 84),(R Z7760 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2136,(R Z5584 u93 93),Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4350,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R (R Z5190 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5733,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3333,(R Z7043 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z582 108),Z4680,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1779,(R Z5295 u86 86),Z1779,Z1779⟩,⟨(R u121 Z2551 121),Z5816,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,(R Z7293 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),Z4860,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z5494,Z1957,Z1957⟩,⟨(R Z2743 u55 55),(R Z6341 u16 16),(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3780,(R Z7476 u16 16),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R Z7589 u28 28),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4892,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5519 u93 93) u96 96),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2855 119),Z6719,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z247,(R (R Z4166 u20 20) u84 84),Z247,Z247⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5145 u20 20) u84 84),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2217 108),(R Z5621 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3034 57),Z6912,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4440 u96 96),Z440,Z440⟩,⟨(R Z1605 u93 93),(R (R Z5232 u86 86) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2407,Z5759,Z2407,Z2407⟩,⟨Z3413,Z7122,Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4753 u20 20) u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1854 100),(R Z5422 u93 93),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5841,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3642,(R Z7360 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R Z7650 u28 28),(R u1 Z37 1)⟩,⟨(R Z1075 u93 93),(R (R (R Z5068 u20 20) u84 84) u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u100 Z2062 100),(R Z5549 u93 93),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u119 Z2875 119),(R Z6782 u16 16),(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4186 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,(R (R Z5161 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u108 Z2271 108),(R Z5641 u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6953,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z519,Z4552,Z519,Z519⟩,⟨(R u65 Z1701 65),(R Z5260 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2448,Z5780,Z2448,Z2448⟩,⟨Z3451,(R Z7191 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R Z4777 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1897,(R Z5441 u96 96),Z1897,Z1897⟩,⟨(R u119 Z2657 119),Z5864,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3696,(R Z7411 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R Z7733 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),(R Z5570 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2933 57),(R Z6839 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z334,(R Z4244 u86 86),Z334,Z334⟩,⟨Z1392,(R (R Z5177 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u108 Z2287 108),Z5716,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u119 Z3254 119),(R Z6995 u28 28),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4614,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u100 Z1751 100),(R Z5279 u86 86),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2507,Z5802,Z2507,Z2507⟩,⟨Z3522,(R Z7248 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z811,(R Z4827 u96 96),Z811,Z811⟩,⟨Z1930,Z5478,Z1930,Z1930⟩,⟨(R u100 Z2700 100),(R Z6173 u16 16),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3739,(R (R Z7446 u16 16) u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7782,(R (R Z164 u20 20) u36 36)⟩,⟨Z1197,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1197,Z1197⟩,⟨(R Z2160 u44 44),(R Z5600 u96 96),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,Z4364,Z386,Z386⟩,⟨Z1557,(R (R Z5209 u86 86) u96 96),Z1557,Z1557⟩,⟨(R Z2347 u125 125),Z5737,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R Z7068 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z586,Z4684,Z586,Z586⟩,⟨(R Z1789 u36 36),(R Z5299 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2563,Z5820,Z2563,Z2563⟩,⟨Z3595,(R (R Z7297 u16 16) u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z887 u20 20),Z4870,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5498,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u119 Z2761 119),Z6457,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3793,Z7503,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨Z1023,Z4899,Z1023,Z1023⟩,⟨Z2030,(R Z5535 u93 93),Z2030,Z2030⟩,⟨(R u119 Z2859 119),Z6726,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨Z286,(R (R Z4170 u20 20) u84 84),Z286,Z286⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5149 u20 20) u84 84),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2222 108),(R Z5625 u96 96),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3048 121),Z6926,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4456 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5237 u86 86) u96 96),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2415,Z5765,Z2415,Z2415⟩,⟨Z3427,(R Z7135 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z4758 u20 20) u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5426 u93 93),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2629,Z5848,Z2629,Z2629⟩,⟨Z3649,Z7383,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7673,(R u1 Z41 1)⟩,⟨Z1082,(R (R (R Z5072 u20 20) u84 84) u86 86),Z1082,Z1082⟩,⟨(R u100 Z2069 100),(R Z5557 u93 93),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2890,(R Z6786 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4199 u86 86) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,(R (R Z5165 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 Z2275 108),(R Z5646 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6965,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z529,Z4564,Z529,Z529⟩,⟨Z1720,(R Z5264 u86 86),Z1720,Z1720⟩,⟨Z2452,Z5784,Z2452,Z2452⟩,⟨Z3488,(R Z7196 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z746 71),(R Z4782 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1903,Z5459,Z1903,Z1903⟩,⟨Z2667,Z5870,Z2667,Z2667⟩,⟨Z3712,(R Z7421 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,Z4014,(R Z7738 u28 28),Z88⟩,⟨(R u71 Z1161 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5574 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),(R Z6843 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1436 90),(R (R Z5181 u20 20) u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2304,Z5725,Z2304,Z2304⟩,⟨(R (R Z3260 u125 125) u128 128),Z7004,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z574,Z4628,Z574,Z574⟩,⟨Z1755,(R Z5284 u86 86),Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z5807,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,(R Z7252 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R Z4836 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z5482,Z1937,Z1937⟩,⟨(R u100 Z2709 100),(R Z6305 u16 16),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3759,(R (R Z7451 u16 16) u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4140 u20 20) u84 84) u96 96),Z7834,(R u100 Z182 100)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z5122 u20 20) u84 84) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2166 108),(R Z5604 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6893,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4392 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1562,(R Z5216 u86 86),Z1562,Z1562⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5741,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3357,(R (R Z7072 u16 16) u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z591 108),Z4696,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u100 Z1797 100),(R Z5303 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2579,Z5825,Z2579,Z2579⟩,⟨Z3611,(R Z7302 u16 16),Z3611,Z3611⟩⟩,⟨⟨Z917,Z4874,Z917,Z917⟩,⟨(R u7 Z1981 7),Z5503,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),Z6527,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3803,Z7520,Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35263 ok35263)
