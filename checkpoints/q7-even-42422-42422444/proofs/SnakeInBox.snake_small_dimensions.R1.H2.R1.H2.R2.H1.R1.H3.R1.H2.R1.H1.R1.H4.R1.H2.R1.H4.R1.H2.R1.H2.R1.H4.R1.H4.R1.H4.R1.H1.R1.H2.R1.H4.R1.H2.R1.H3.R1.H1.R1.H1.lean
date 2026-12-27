import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s40645 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 999876090070286348) (lf 90117)) (node (lf 4228128799) (lf 8486204919017992585240) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 8264961099116549947444) (lf 15369543875) (lf 15369543875)) (node (lf 53332689952801) (lf 9372026978707803340900) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1253513) (lf 3522869) (lf 7969849206241004863510) (lf 1253513)) (node (lf 10846928735012479320070) (lf 8043735262827291246616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996997) (lf 8633913996089433210934) (lf 5167996997) (lf 5167996997)) (node (lf 135805726941383) (lf 1130493676490096662) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 3228009) (lf 999889284209819684) (lf 10403094675)) (node (lf 12819226795) (lf 9371756723147742019612) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 8855464078357723643962) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773452463) (lf 138004682096688) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619751945) (lf 1035922479140667403) (lf 18143619751945) (lf 18143619751945)) (node (lf 171531867439128) (lf 8412535047308448284716) (lf 171531867439128) (lf 171531867439128)) (node (lf 136903762043033) (lf 9371999948313946046548) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 8781415865796572561416) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597573) (lf 3211535) (lf 7969732111551181389844) (lf 1597573)) (node (lf 10805813401) (lf 9150359763266782461976) (lf 10805813401) (lf 10805813401)) (node (lf 56630687883331) (lf 8633995059783214399540) (lf 56630687883331) (lf 56630687883331)) (node (lf 8302034753247350751392) (lf 1130488177992351752) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112711552966797) (lf 3350935) (lf 8781650060673777647638) (lf 112711552966797)) (node (lf 11141415048) (lf 8265123213309972791320) (lf 11141415048) (lf 11141415048)) (node (lf 990906280989769868) (lf 8634031089679745056822) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1925227) (lf 1130514567479771162) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 3424627) (lf 999903577189630000) (lf 117108257235091)) (node (lf 3959873587) (lf 8412670146501176623132) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 8412679180088710447180) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488242360368) (lf 1130525566220091472) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 720660063086346376) (lf 1053944574500093963) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 8633995055385167888428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224209946) (lf 8855473100950141190230) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2056427) (lf 7674755336560062316552) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 8191327227616722354196) (lf 2483200005)) (node (lf 11476967587) (lf 7822239225953552613400) (lf 11476967587) (lf 11476967587)) (node (lf 14564253833) (lf 8855401024664405458996) (lf 14564253833) (lf 14564253833)) (node (lf 15772475619) (lf 1130491476795719692) (lf 15772475619) (lf 15772475619))) (node (node (lf 647199) (lf 3211601) (lf 7969876230037792391194) (lf 647199)) (node (lf 129205167055019) (lf 9150611964845915668504) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396644407632502292496) (lf 9371927874227233570870) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 925803) (lf 1130522264732368932) (lf 925803) (lf 925803))) (node (node (lf 7822230220957885309074) (lf 3441023) (lf 972881980096708670) (lf 7822230220957885309074)) (node (lf 1387137825643986964) (lf 9371954881531346681884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631447) (lf 9150621000632472748108) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 5534689829625983565832) (lf 2007219) (lf 2007219))) (node (node (lf 120407060603027) (lf 1053962166686400519) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 9150548925446248644652) (lf 17114325175) (lf 17114325175)) (node (lf 15101305051) (lf 8855464095949909688410) (lf 15101305051) (lf 15101305051)) (node (lf 141304358953183) (lf 7231790286609372577804) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 319495) (lf 3326247) (lf 7969714098252183502870) (lf 319495)) (node (lf 15369281699) (lf 8486340027006813945880) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 8634103146174271488052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 134155788370084) (lf 1103503963892465676) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5436088337) (lf 3440987) (lf 8781541979780278698016) (lf 5436088337)) (node (lf 11611226276) (lf 7895981168451274506268) (lf 11611226276) (lf 11611226276)) (node (lf 5839167571) (lf 9150639002936354357302) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324303) (lf 1130512369530224682) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118209782145171) (lf 1035911484024225803) (lf 8781623070961850581072) (lf 118209782145171)) (node (lf 105015642742935) (lf 7527082324569524437036) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 8412724220483030745172) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 8191029983444245594120) (lf 2023543) (lf 2023543))) (node (node (lf 1279039888305586188) (lf 1080990363466727526) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 9150611975841031946284) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 9371972933313251541088) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249018097) (lf 7453178237092054122508) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286727) (lf 3383707) (lf 675621311187435540) (lf 286727)) (node (lf 6375596059) (lf 9371648634557661675544) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 8855256909476329340980) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401457250336) (lf 9371999958209550696550) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 614411) (lf 3309881) (lf 7674728322658879438870) (lf 614411)) (node (lf 11745419427) (lf 8634031073187070640152) (lf 11745419427) (lf 11745419427)) (node (lf 44535388872717) (lf 7822338321638029361206) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846534) (lf 1130512368188047382) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013723795) (lf 3457387) (lf 8191210143922015158310) (lf 12013723795)) (node (lf 16040583343) (lf 8264961085922410414108) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785989) (lf 8855473085556978401338) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144046262788341934) (lf 138001863475268) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214797321) (lf 1035926877187244043) (lf 2214797321) (lf 2214797321)) (node (lf 1414164371814629402) (lf 8043618180232095678508) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711885013) (lf 8855419057754612645974) (lf 16711885013) (lf 16711885013)) (node (lf 16577650871) (lf 972852292208689160) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3326223) (lf 747678908983590932) (lf 1335443)) (node (lf 15100813469) (lf 7822230218754297856024) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504854511622) (lf 8265096207105371308084) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9445746396616225063072) (lf 137997836484616) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 918828892453732493) (lf 3162439) (lf 7674566195271317061658) (lf 918828892453732493)) (node (lf 58827831877675) (lf 8855419023669752184856) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 8043744286519220420662) (lf 5436465223) (lf 5436465223)) (node (lf 7181459499) (lf 1130534358689366042) (lf 7181459499) (lf 7181459499))) (node (node (lf 86321931657349) (lf 3375481) (lf 1071965570347876400) (lf 86321931657349)) (node (lf 12148170915) (lf 9150539909450900865052) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 8634058123372137234508) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753663541456) (lf 134704670769240) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 972865490711134344) (lf 1035944469373550603) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823216705567) (lf 7896161321232462676012) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610379350171) (lf 9150639020528540401750) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056413) (lf 972852293282758664) (lf 2056413) (lf 2056413)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 8781650059574266019860) (lf 10000343173)) (node (lf 12013854883) (lf 8412535036313332006936) (lf 12013854883) (lf 12013854883)) (node (lf 14564335753) (lf 8412697181293080428596) (lf 14564335753) (lf 14564335753)) (node (lf 15772442787) (lf 1130494775330652172) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433745) (lf 3375445) (lf 972862188887408666) (lf 1433745)) (node (lf 1053937981860438178) (lf 9150620972045170425880) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15101206733) (lf 9150593966940080570422) (lf 15101206733) (lf 15101206733)) (node (lf 925797) (lf 1130496976098770982) (lf 925797) (lf 925797))) (node (node (lf 1237015) (lf 98965106622475) (lf 1071961172301643838) (lf 1237015)) (node (lf 1098977826827436180) (lf 9150611967044938924060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068439) (lf 9150666036628746534988) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 7305577260705321746440) (lf 2023603) (lf 2023603))) (node (node (lf 119857237680274) (lf 1053965467167572064) (lf 119857237680274) (lf 119857237680274)) (node (lf 1144019321196298414) (lf 8486484153190006341676) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101305045) (lf 8855473103149164445786) (lf 15101305045) (lf 15101305045)) (node (lf 140204310388927) (lf 7969660049559096819724) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1368199) (lf 3260715) (lf 7453232285785140805654) (lf 1368199)) (node (lf 12148121765) (lf 9371783742546483036184) (lf 12148121765) (lf 12148121765)) (node (lf 129206375243971) (lf 8634112153373526245428) (lf 129206375243971) (lf 129206375243971)) (node (lf 61029942616163) (lf 1130494775867523092) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 14026940557) (lf 3277151) (lf 8781587015776552484896) (lf 14026940557)) (node (lf 1433647) (lf 8633850931400998748188) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9372062982216054931510) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567638062) (lf 1130525563669954602) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 963870386017198214) (lf 810733703893778460) (lf 1071975465952804952) (lf 963870386017198214)) (node (lf 855784546461073558) (lf 8264952087519248678956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332377) (lf 9150593983432754987092) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147447) (lf 693629112627183624) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 1080992560946429959) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 9150620983040286703660) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 9150639026026098540640) (lf 123710025195735) (lf 123710025195735)) (node (lf 2105585) (lf 738667311682322444) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 7969669061156398088212) (lf 548875)) (node (lf 1318945) (lf 7527046284777389129752) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 8264979113515059462196) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179345) (lf 9150666053121420951658) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 7969930271034297679894) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 8043744270026546003992) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301387) (lf 8633995060882726027318) (lf 121510062301387) (lf 121510062301387)) (node (lf 1108016365720617126) (lf 137998776467478) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 999890383721447462) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 8855256896282189807644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 7896161338824648720460) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211025) (lf 1130522267014070342) (lf 7584211025) (lf 7584211025))) (node (node (lf 84628054144109948558278664) (lf 1080962875676033076) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105015911276715) (lf 8855274919476792344620) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 8634085150467459645526) (lf 15101272217) (lf 15101272217)) (node (lf 8121032793) (lf 7305766411889671651336) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1089541) (lf 3277079) (lf 972858889278455828) (lf 1089541)) (node (lf 15100813457) (lf 8412526029114077249560) (lf 15100813457) (lf 15100813457)) (node (lf 15503909063) (lf 8855392017465150701620) (lf 15503909063) (lf 15503909063)) (node (lf 6778806307) (lf 1130525561388253192) (lf 6778806307) (lf 6778806307))) (node (node (lf 253969) (lf 3293511) (lf 8781397861293667696666) (lf 253969)) (node (lf 90068884532267569981440010) (lf 8486511163792654336024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 9150548930943806783542) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962027) (lf 137999447556128) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117108257235077) (lf 3473785) (lf 118754235842608) (lf 117108257235077)) (node (lf 12282388627) (lf 8855401011470265925660) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 8855446073854818779212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 1130534363252768862) (lf 974899) (lf 974899))) (node (node (lf 50029859676187) (lf 1080980466318344203) (lf 50029859676187) (lf 50029859676187)) (node (lf 11732696719070832541742) (lf 8855392013067104190508) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 122610245066907) (lf 9372062999808240975958) (lf 122610245066907) (lf 122610245066907)) (node (lf 140754267570396) (lf 5534689831825006821388) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 11074117765) (lf 3293473) (lf 7010456384819777716246) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 9150404799263056248856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760544960648) (lf 9371927873127721943092) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731139264581) (lf 137998104920076) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1140957193) (lf 3490133) (lf 855771894291759136) (lf 1140957193)) (node (lf 1417261) (lf 9371999915328597213208) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 8855464076158700388406) (lf 123709085556881) (lf 123709085556881)) (node (lf 827437) (lf 1130517866820010022) (lf 827437) (lf 827437))) (node (node (lf 84022336846697872777953286) (lf 126452897726475) (lf 8781587036667273412678) (lf 84022336846697872777953286)) (node (lf 4228309031) (lf 9150620974244193681436) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571222) (lf 8634040113371674230868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 8781316786604770230280) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1035953265466703883) (lf 18143888236565) (lf 18143888236565)) (node (lf 17181425824) (lf 8412724198492798189612) (lf 17181425824) (lf 17181425824)) (node (lf 14832803997) (lf 9371999951612480929882) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106302) (lf 675616913140924428) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9739988966106397196292) (lf 3244337) (lf 855766396733620246) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 8265060162915189489688) (lf 15369412773) (lf 15369412773)) (node (lf 128656552321218) (lf 8855491096656953032756) (lf 128656552321218) (lf 128656552321218)) (node (lf 57731273252903) (lf 1103492969312894996) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 936836693155217544) (lf 3440993) (lf 8781650066171335786528) (lf 936836693155217544)) (node (lf 7449485359) (lf 7527082315773431414812) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 9150566947541339553850) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735787) (lf 138001863180336) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13745439023113) (lf 1035913683047514123) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220062870) (lf 8855247897879028072492) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 9150611997831264501844) (lf 14564384981) (lf 14564384981)) (node (lf 7986798679) (lf 8781343808202534502408) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682637) (lf 1144042957273284714) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 9371999926323713490988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269373654) (lf 8634112179761805312100) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195139) (lf 936825693676109836) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 720657307461222420) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 8264916047727113371672) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311429) (lf 9150422829054728552500) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961569) (lf 1103458883646619656) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112710479126669) (lf 3211583) (lf 8191327228716233981974) (lf 112710479126669)) (node (lf 11208532105) (lf 8634040080386325397528) (lf 11208532105) (lf 11208532105)) (node (lf 121509793849485) (lf 8043735279319965663286) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642343) (lf 1130494776270176282) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801155093) (lf 3457393) (lf 972870984980430890) (lf 46732801155093)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8634031101774372962380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856716849) (lf 1130525565817438282) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307280507017) (lf 1053942377423388726) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998078634) (lf 8043699245025388494892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1794139) (lf 8634103164865969160278) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284696) (lf 7453367386077380771848) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 4630585349) (lf 3195163) (lf 7674728321559367811092) (lf 4630585349)) (node (lf 2885984291) (lf 9150395792063801491480) (lf 2885984291) (lf 2885984291)) (node (lf 14564253893) (lf 8265105214304626065460) (lf 14564253893) (lf 14564253893)) (node (lf 15504023779) (lf 1103464381473275916) (lf 15504023779) (lf 15504023779))) (node (node (lf 385035) (lf 3260747) (lf 936833390257504282) (lf 385035)) (node (lf 102815948431523) (lf 9371954879332323426328) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 8486484158687564480566) (lf 7449862223) (lf 7449862223)) (node (lf 1126030764498763946) (lf 1130496975964553252) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 117110136348821) (lf 3416479) (lf 7674737351848366751806) (lf 117110136348821)) (node (lf 1482805) (lf 8486511165991677591580) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 9150611993433217990732) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023669) (lf 630578717843881992) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 1080981567373705302) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325111) (lf 8412679162496524402732) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 8855446081551400173658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1720444884563640382) (lf 6124985642184786214924) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 6051252714582900473878) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 7896044216647034552344) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50032947060803) (lf 8855446060660679245876) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731139018789) (lf 1103492968776024076) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731785) (lf 3424599) (lf 999887084515098656) (lf 2214731785)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 8855473083357955145782) (lf 16174948497) (lf 16174948497)) (node (lf 69826572574827) (lf 1130534359494672422) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84023517546408279781031942) (lf 837753097467133959) (lf 8781650087062056714310) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 9150666010240467468316) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 8412697198885266473044) (lf 1777753) (lf 1777753)) (node (lf 2040053) (lf 7010438362724686807048) (lf 2040053) (lf 2040053))) (node (node (lf 10477894764999764770828) (lf 1080989263955099748) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4765294659) (lf 9371954890327439704108) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 8486529217773582450784) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249067257) (lf 7969669056758351577100) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 10268778629) (lf 3375413) (lf 999881586956959766) (lf 10268778629)) (node (lf 125905692565637) (lf 8855355973274968883224) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 1103503964429336596) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3391845) (lf 7674737337554715590692) (lf 1812127763)) (node (lf 4228243495) (lf 8486313007608072929308) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 9150593969139103825978) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735727) (lf 138003205521456) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48930482233367) (lf 1080949679992307723) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623129) (lf 7527091331768779194412) (lf 8120623129) (lf 8120623129)) (node (lf 136904298930391) (lf 9150621005030519259220) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130791) (lf 8191075019440519381000) (lf 16712130791) (lf 16712130791))) (node (node (lf 990878240020267148) (lf 7895909108658213191704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021381) (lf 7527091336166825705524) (lf 55531042021381) (lf 55531042021381)) (node (lf 139652943790294) (lf 8855491123045232099428) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260675) (lf 7969876222341210996748) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 8781650055176219508748) (lf 155653)) (node (lf 6375612447) (lf 8633778871607937433624) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 8412535051706494795828) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 9372063007504822370404) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 106507) (lf 3178809) (lf 8191210135125922136086) (lf 106507)) (node (lf 10847144907794593103878) (lf 8265096191712208519192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 8855274924974350483510) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 1130494776001740822) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 3309929) (lf 1071946878650482724) (lf 12013707411)) (node (lf 16040452267) (lf 7527091322972686172188) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 9150611983537613340730) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1144046262788374758) (lf 1130517868833275972) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2214797333) (lf 954862086109429812) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 8633895976193365557292) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 9150666041026793046100) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 855758700152225800) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204359) (lf 3244303) (lf 738671709728833556) (lf 1204359)) (node (lf 123705863938201) (lf 9371720692151699734552) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027664488512300269574) (lf 8855355988668131672116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005191840) (lf 1130491476527284232) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 774704907479523460) (lf 3547567) (lf 1071939182069088278) (lf 774704907479523460)) (node (lf 1360008) (lf 8412697165899917639704) (lf 1360008) (lf 1360008)) (node (lf 990904631520952460) (lf 8855392018564662329398) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960547) (lf 1130517866014703642) (lf 7449960547) (lf 7449960547))) (node (node (lf 99516339626131) (lf 3473779) (lf 1071961172301299760) (lf 99516339626131)) (node (lf 3691405347) (lf 8486457122796149047324) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 8634040108973627719756) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753663541456) (lf 138002668781648) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7969714099905612644488) (lf 1080966172666970123) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 8855355984270085161004) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 9150621006130030886998) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2056411) (lf 7969930263337716285448) (lf 2056411) (lf 2056411)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 972858890352525332) (lf 4630683653)) (node (lf 12013838499) (lf 7896026202248525037592) (lf 12013838499) (lf 12013838499)) (node (lf 14564335813) (lf 9150548929844295155764) (lf 14564335813) (lf 14564335813)) (node (lf 15504007363) (lf 1103472078054785036) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3244369) (lf 7674737332057157451802) (lf 647215)) (node (lf 129205167022243) (lf 9371972893730832941080) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716465226540220432) (lf 8412724203990356328502) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 876645) (lf 1130525563267301412) (lf 876645) (lf 876645))) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 8781623061066245931070) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 8486529180390187106332) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 8855491109851092566092) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 5903624711100845686792) (lf 2056439) (lf 2056439))) (node (node (lf 120409073885339) (lf 1117012563415990362) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 9150612001129799385178) (lf 14832853205) (lf 14832853205)) (node (lf 141304358887647) (lf 7305577262904345001996) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 581639) (lf 3162411) (lf 8191075027137100775446) (lf 581639)) (node (lf 99517413499043) (lf 8633913979596758794264) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385855918090) (lf 8855464075059188760628) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1099004218327990436) (lf 1130525561656688652) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5436219409) (lf 3473755) (lf 7969903254934091546656) (lf 5436219409)) (node (lf 11611226252) (lf 8043555121041219354652) (lf 11611226252) (lf 11611226252)) (node (lf 6107603027) (lf 9371999931821271629878) (lf 6107603027) (lf 6107603027)) (node (lf 69826438291535) (lf 1130514568553513002) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 819738705199775878) (lf 1080947480969019403) (lf 999913473465630800) (lf 819738705199775878)) (node (lf 135802505322663) (lf 7822230229749414133804) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348761) (lf 8486511196778003169364) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523817079) (lf 675614717875765256) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521223397525) (lf 1080990361923141643) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 9371972904725949218860) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451359) (lf 8855473106447699329120) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249018081) (lf 7674539165976971395084) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 7010438369321756573716) (lf 548871)) (node (lf 4228112407) (lf 6641602569237720039448) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 9150404814656219037748) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401054597152) (lf 9150666050922397696102) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155085) (lf 3359035) (lf 7674737329858134196246) (lf 1155085)) (node (lf 12282290339) (lf 8855392002071987912728) (lf 12282290339) (lf 12282290339)) (node (lf 5436448781) (lf 8265060179407863906358) (lf 5436448781) (lf 5436448781)) (node (lf 1108016365720846502) (lf 1130514567211335702) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161207443) (lf 3506539) (lf 7674737338654227218470) (lf 14161207443)) (node (lf 62125695672337) (lf 8412535038512355262492) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112149942421) (lf 9150620990736868098106) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696983726) (lf 1130534361507938372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48930482233353) (lf 1053941277911760948) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814563866) (lf 8264979109117012951084) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564368537) (lf 9150566962934502342742) (lf 14564368537) (lf 14564368537)) (node (lf 9372063017957162926262) (lf 999873890375565320) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597587) (lf 3162391) (lf 8781397857995132813332) (lf 1597587)) (node (lf 10805780625) (lf 7896017195049270280216) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768159698950) (lf 8412670159695316156468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 1103486371437723656) (lf 1859683) (lf 1859683))) (node (node (lf 918828892453707908) (lf 3211591) (lf 8191075029336124031002) (lf 918828892453707908)) (node (lf 58827831894059) (lf 9150566928849641881624) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 8412679167994082541622) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 1130496975696117792) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516339658901) (lf 3408249) (lf 972891874627551280) (lf 99516339658901)) (node (lf 12148170899) (lf 9371900838335818137628) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 9150566957436944203852) (lf 65426780905495) (lf 65426780905495)) (node (lf 17181843664) (lf 138003205652568) (lf 17181843664) (lf 17181843664))) (node (node (lf 972865490711117960) (lf 1053958870097805396) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216672815) (lf 8265096202707324796972) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510733439179) (lf 9371999949413457674326) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105589) (lf 8781623031379431981064) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 1071938082557460500) (lf 11074084997)) (node (lf 15235080355) (lf 8486322012608304431128) (lf 15235080355) (lf 15235080355)) (node (lf 118761216065732) (lf 8634058110177997701172) (lf 118761216065732) (lf 118761216065732)) (node (lf 8634112179769926238370) (lf 1103475376589717516) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433735) (lf 3391829) (lf 8781623041275036631066) (lf 1433735)) (node (lf 1053944579064430763) (lf 9371981900930087698456) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16174948557) (lf 9371954895824997842998) (lf 16174948557) (lf 16174948557)) (node (lf 925773) (lf 137999849750566) (lf 925773) (lf 925773))) (node (node (lf 30238650343447) (lf 116557292929035) (lf 7969903274725300846660) (lf 30238650343447)) (node (lf 134152566636692) (lf 9371972895929856196636) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804116066455) (lf 9372026965513663807564) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056419) (lf 7674512142180183867400) (lf 2056419) (lf 2056419))) (node (node (lf 119859250954395) (lf 1080987064931844192) (lf 119859250954395) (lf 119859250954395)) (node (lf 17248542881) (lf 8634058105779951190060) (lf 17248542881) (lf 17248542881)) (node (lf 15101305037) (lf 9150621008329054142554) (lf 15101305037) (lf 15101305037)) (node (lf 140204310257855) (lf 8191020978444014092300) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1630343) (lf 3309867) (lf 7969741119849947774998) (lf 1630343)) (node (lf 11611185285) (lf 7822338305145354944536) (lf 11611185285) (lf 11611185285)) (node (lf 129207314784459) (lf 8855473082258443518004) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273482311) (lf 1103486372243030036) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10805715081) (lf 3318163) (lf 972865487422292000) (lf 10805715081)) (node (lf 3288719403) (lf 8855211860285916020764) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8855355991966666555450) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332299202606) (lf 138000118644778) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 963870385950048390) (lf 819740903148535836) (lf 1071978764487688286) (lf 963870385950048390)) (node (lf 1107989974220161190) (lf 8412526040109193527340) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865689) (lf 8486529211176512684116) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 7305604282303086018568) (lf 8523800679) (lf 8523800679))) (node (node (lf 121506572230805) (lf 1080992562489983082) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235342531) (lf 9371981911925203976236) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862875) (lf 9150666047623862812768) (lf 140202833862875) (lf 140202833862875)) (node (lf 2105569) (lf 7969741114352389636108) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 8191029990041315360788) (lf 286739)) (node (lf 53328528793629) (lf 7822194189957278826520) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369543813) (lf 8412553066105004310580) (lf 15369543813) (lf 15369543813)) (node (lf 141302345490649) (lf 9372026982006338224234) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81000834017453136398098442) (lf 3506491) (lf 8191291199919214952470) (lf 81000834017453136398098442)) (node (lf 15503646887) (lf 8265105198911463276568) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 8855355989767643299894) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870067985174806694) (lf 1130534358420930582) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3285391) (lf 8781650069469870669862) (lf 1220629)) (node (lf 11216124826914795126800) (lf 9150404801462079504412) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 8043735291414593568844) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584210993) (lf 138001997692998) (lf 7584210993) (lf 7584210993))) (node (node (lf 88520954929301) (lf 1080962874132037643) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276699) (lf 9150422824656682041388) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 8855446079352376918102) (lf 136904298930329) (lf 136904298930329)) (node (lf 1693419988264484952) (lf 7674701293364533772296) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 872488965) (lf 3293463) (lf 81370840170516) (lf 872488965)) (node (lf 1008894837687255184) (lf 8486313005409049673752) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127008023044291) (lf 9150539922645040398388) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181492323) (lf 1130534357481406472) (lf 7181492323) (lf 7181492323))) (node (node (lf 385041) (lf 3342663) (lf 7453250302382673575962) (lf 385041)) (node (lf 96218878664867) (lf 8634085116382599184408) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 9371909859828724056118) (lf 7449731147) (lf 7449731147)) (node (lf 131407411765419) (lf 1130534359092019232) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136316053) (lf 3506553) (lf 1071975465952673840) (lf 117110136316053)) (node (lf 12550824099) (lf 8412697168098940895260) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 8486529206778466173004) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 138004682096744) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719070832541726) (lf 9150539918246993887276) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 122610245001371) (lf 8412724223781565628506) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 5682263784414951669772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 7674539171474529533974) (lf 13221601413)) (node (lf 1351717) (lf 9371765728147973521432) (lf 1351717) (lf 1351717)) (node (lf 118761216065672) (lf 8412724202890844700724) (lf 118761216065672) (lf 118761216065672)) (node (lf 57731139264549) (lf 1103486371706159116) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 2214731789) (lf 3539285) (lf 891800691847594016) (lf 2214731789)) (node (lf 26941055131685) (lf 9150666008041444212760) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 9150611981338590085174) (lf 132505178579089) (lf 132505178579089)) (node (lf 630829) (lf 1130522264866586662) (lf 630829) (lf 630829))) (node (node (lf 84023517438318590189256710) (lf 810731499300257799) (lf 972886378143219782) (lf 84023517438318590189256710)) (node (lf 4228309015) (lf 8855491083462813499420) (lf 4228309015) (lf 4228309015)) (node (lf 9076770979996205891734) (lf 8855401042256591503444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 5682272789415183171592) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1053967666190827620) (lf 18143888236557) (lf 18143888236557)) (node (lf 17181425824) (lf 8634085127377715462188) (lf 17181425824) (lf 17181425824)) (node (lf 14832738461) (lf 9150666044325327929434) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099733975230) (lf 7231799293808627335180) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188959098322862084) (lf 3260721) (lf 891795194289455126) (lf 1188959098322862084)) (node (lf 15369281669) (lf 8412634115505134338072) (lf 15369281669) (lf 15369281669)) (node (lf 128657491853515) (lf 9150639001836842729524) (lf 128657491853515) (lf 128657491853515)) (node (lf 61029808136231) (lf 1130514567077117972) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1204243) (lf 3490145) (lf 1071944679627227168) (lf 1204243)) (node (lf 3154468903) (lf 8043591149838238384156) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 8412724206189379584058) (lf 14430134467) (lf 14430134467)) (node (lf 132507192090799) (lf 138001997414448) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1677910037) (lf 1053928083772227612) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 9150395803058917769260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 9371972926716181774420) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986798647) (lf 720650710391455752) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 1144046255808168048) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479638) (lf 8855473108646722584676) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3219847) (lf 76972793659404) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 7674566191972782178324) (lf 1106053)) (node (lf 10625756950164884652048) (lf 8412490000317058220056) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 8043699249423435006004) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890896033) (lf 1130480481410842632) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552868493) (lf 3244351) (lf 972859989864153110) (lf 112711552868493)) (node (lf 11141415048) (lf 8855401009271242670104) (lf 11141415048) (lf 11141415048)) (node (lf 114912724033677) (lf 8265096208204882935862) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 1130496975293464602) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801187861) (lf 3482023) (lf 891817184522125360) (lf 46732801187861)) (node (lf 3691421747) (lf 8412634117704157593628) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 8855392030659290234956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584161873) (lf 138002266128458) (lf 7584161873) (lf 7584161873))) (node (node (lf 88520954912905) (lf 1080963975187660854) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 8265060173910305767468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909840411) (lf 8855464093750886432854) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905708437720) (lf 7674728314962298044424) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 7674737328758622568468) (lf 1409392645)) (node (lf 2886000675) (lf 9371756720948718764056) (lf 2886000675) (lf 2886000675)) (node (lf 13356277897) (lf 8412679166894570913844) (lf 13356277897) (lf 13356277897)) (node (lf 15772459235) (lf 1130485979237498892) (lf 15772459235) (lf 15772459235))) (node (node (lf 647179) (lf 3342667) (lf 972862187813339162) (lf 647179)) (node (lf 129204227498147) (lf 8486529178191163850776) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 8634058111277509328950) (lf 1712209) (lf 1712209)) (node (lf 1126030764498567338) (lf 134701180649508) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 117110136283269) (lf 3359103) (lf 8781541996272953114686) (lf 117110136283269)) (node (lf 3557187621) (lf 8634085118581622439964) (lf 3557187621) (lf 3557187621)) (node (lf 119311441649815) (lf 9371972922318135263308) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 7231754255613330292744) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957988797898440714) (lf 1117010364392734806) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325103) (lf 8486466138791496826924) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1720444884563509310) (lf 6272559594774731063308) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1105927) (lf 3227943) (lf 720658406972850198) (lf 1105927)) (node (lf 10773348923200854310916) (lf 8043618169236979400728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 9150593965840568942644) (lf 58829979623499) (lf 58829979623499)) (node (lf 6778560549) (lf 1130514566540247052) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473609) (lf 3490135) (lf 1071944679626768416) (lf 3288473609)) (node (lf 26941055082509) (lf 6715389547731715719196) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 9150620988537844842550) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826572574823) (lf 134701583302698) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615582834835) (lf 837753097467133963) (lf 8191327257303536304202) (lf 100615582834835)) (node (lf 105015642841255) (lf 9372026939125384740892) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 8486484175180238897236) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007269) (lf 7305586267904576503816) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635348) (lf 1080989262411497483) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 8486529189186280128556) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 8634103170363527299168) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067249) (lf 675616916899020812) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1122437) (lf 3391797) (lf 82470351798294) (lf 1122437)) (node (lf 125906229436549) (lf 9150503878454858579992) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 9372062981116543303732) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 1103512760522489876) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3422740499) (lf 3424615) (lf 8781541981979301953572) (lf 3422740499)) (node (lf 7449468967) (lf 8633886960198017777692) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 9371954898024021098554) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485287) (lf 138003608223792) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1677910025) (lf 1116978478555529244) (lf 1677910025) (lf 1677910025)) (node (lf 8120606745) (lf 7822239236948668891180) (lf 8120606745) (lf 8120606745)) (node (lf 123709622509721) (lf 9371981933915436531796) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130775) (lf 720650714149552136) (lf 16712130775) (lf 16712130775))) (node (node (lf 990879889489035404) (lf 8043483061248158040088) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 7822239241346715402292) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 9150639028225121796196) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7969903243938975268876) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 5903633724897170210836) (lf 286725)) (node (lf 2080595991) (lf 8855139800492854706200) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 8486322028001467220020) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315920) (lf 8855491124144743727206) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 221195) (lf 3227961) (lf 8781505945485701529622) (lf 221195)) (node (lf 10847144912193109417990) (lf 8412670144302153367576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167996941) (lf 9150422830154240180278) (lf 5167996941) (lf 5167996941)) (node (lf 131407143297191) (lf 1130496975025029142) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3391851) (lf 7453340380972290916390) (lf 14161191059)) (node (lf 12819226791) (lf 7822239228152575868956) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 9371972912422530613306) (lf 119311307530437) (lf 119311307530437)) (node (lf 1080995317913796782) (lf 1130522266879852612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1677893641) (lf 981883683873701940) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 8855256905078282829868) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 9372026969911710318676) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577781975) (lf 891787497708060680) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3260687) (lf 7969741118750436147220) (lf 1335431)) (node (lf 10805813393) (lf 6715425574329711493144) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 9150503893848021368884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397716005126304) (lf 1103473177297993736) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 918820095555379332) (lf 3178821) (lf 720660605996105754) (lf 918820095555379332)) (node (lf 1343624) (lf 8486484142194890063896) (lf 1343624) (lf 1343624)) (node (lf 990906280989720716) (lf 9150539923744552026166) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449960523) (lf 1130525562596212762) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108525670547) (lf 3506547) (lf 936857579513495600) (lf 117108525670547)) (node (lf 12282405043) (lf 8634031075386093895708) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 8855401037858544992332) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181843694) (lf 1130534362313244752) (lf 17181843694) (lf 17181843694))) (node (node (lf 972865490711134356) (lf 1035940071326973963) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216705591) (lf 9150503889449974857772) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765570287405265141786) (lf 9371981935014948159574) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056379) (lf 936823496263729160) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630814725) (lf 3473693) (lf 8781623037976501747732) (lf 4630814725)) (node (lf 15235063971) (lf 8043600154838469885976) (lf 15235063971) (lf 15235063971)) (node (lf 14027366537) (lf 9371909858729212428340) (lf 14027366537) (lf 14027366537)) (node (lf 15504007331) (lf 1130493675819008012) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3293521) (lf 7969930273233320935450) (lf 81605370723245044590002182)) (node (lf 837765199746654370) (lf 8634112137980363456536) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396716473473078771728) (lf 8634085132875273601078) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 876621) (lf 1103512761596231716) (lf 876621) (lf 876621))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 999903577860980798) (lf 7822230220957683957892)) (node (lf 134152566751396) (lf 8634103132980131954716) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804653068487) (lf 9150639015030982262860) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023651) (lf 666607514862911496) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 1026943869403299936) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866551) (lf 8265123224305089069100) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853197) (lf 9371972930014716657754) (lf 14832853197) (lf 14832853197)) (node (lf 141304358756543) (lf 7453151215494289850380) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1122439) (lf 3195179) (lf 720658410730946582) (lf 1122439)) (node (lf 125905692565667) (lf 8855274908481676066840) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 9150611980239078457396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 134155788124324) (lf 1130534357749841932) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9731940489) (lf 3490139) (lf 8191264183819008819232) (lf 9731940489)) (node (lf 95119165653132) (lf 8264916049926136627228) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107619411) (lf 9150666024534118629430) (lf 6107619411) (lf 6107619411)) (node (lf 69826438291503) (lf 1130517867088445482) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963853893275631750) (lf 774704900767711239) (lf 999917871512141912) (lf 963853893275631750)) (node (lf 135802505322647) (lf 7896017206044386557996) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 8634085149367948017748) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147495) (lf 8781325793804024987656) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397517) (lf 1117019159478976523) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 8634112148975479734316) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424395685918) (lf 9150621011627589025888) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2105593) (lf 8781343810401557757964) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 7305586274501646270484) (lf 155659)) (node (lf 6375596055) (lf 6715389545532692463640) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 9371765743541136310324) (lf 13758931077) (lf 13758931077)) (node (lf 123710025212113) (lf 9372026979807314968678) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 42334217805837) (lf 3391803) (lf 7674755344256643710998) (lf 42334217805837)) (node (lf 15503515811) (lf 9150539907251877609496) (lf 15503515811) (lf 15503515811)) (node (lf 12248998395249496195084) (lf 8412634131997808754742) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1071983720075411622) (lf 1130517865746268182) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013756563) (lf 3539307) (lf 8191327237512327004198) (lf 12013756563)) (node (lf 1369121227842879504) (lf 8486322014807327686684) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237829) (lf 8855491099955487916090) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 1130514570432561222) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 1053941275965161483) (lf 5972959257) (lf 5972959257)) (node (lf 1414162721943142426) (lf 8412553061706957799468) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762026649) (lf 8412724221582542372950) (lf 136903762026649) (lf 136903762026649)) (node (lf 2039929) (lf 74773770403848) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3211543) (lf 7969759133148945661972) (lf 1597603)) (node (lf 123705863905425) (lf 8043591147639215128600) (lf 123705863905425) (lf 123705863905425)) (node (lf 14430036163) (lf 8486457135990288580660) (lf 14430036163) (lf 14430036163)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483))) (node (node (lf 139275) (lf 3227975) (lf 720660609754202138) (lf 139275)) (node (lf 90067113590792198824411146) (lf 9371927857734559154200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 8486466144289054965814) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164155175485482) (lf 137999447097376) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117108525703317) (lf 3424633) (lf 1071971067906097200) (lf 117108525703317)) (node (lf 12550856883) (lf 8412679153700431380508) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 8412724216084984234060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 1130534362850115672) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 1053958868151468043) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 8412670155297269645356) (lf 69823216672799) (lf 69823216672799)) (node (lf 121510733373595) (lf 9150666042126304673878) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105565) (lf 8781650052977196253192) (lf 2105565) (lf 2105565)))) (node (node (node (lf 13221568645) (lf 3244321) (lf 5903651740395191353366) (lf 13221568645)) (node (lf 12013887651) (lf 8633895965198249279512) (lf 12013887651) (lf 12013887651)) (node (lf 972891882010476680) (lf 8855419039062914973748) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1876069) (lf 1130496974353940492) (lf 1876069) (lf 1876069))) (node (node (lf 11678122118) (lf 3424597) (lf 999883786651680794) (lf 11678122118)) (node (lf 1053944578930204834) (lf 8855491081263790243864) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027432081) (lf 8486529194683838267446) (lf 14027432081) (lf 14027432081)) (node (lf 925741) (lf 1130512369261789222) (lf 925741) (lf 925741))) (node (node (lf 47830836387863) (lf 117656804573195) (lf 8191327254005001420868) (lf 47830836387863)) (node (lf 1499191) (lf 8634112140179386712092) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 8265105231896812109908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 7969660047360073564168) (lf 2056403) (lf 2056403))) (node (node (lf 119859250946194) (lf 1117015861950873696) (lf 119859250946194) (lf 119859250946194)) (node (lf 1556640) (lf 8855419034664868462636) (lf 1556640) (lf 1556640)) (node (lf 15101304989) (lf 8855491117547673960538) (lf 15101304989) (lf 15101304989)) (node (lf 140203773386943) (lf 666609717644263436) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122313) (lf 3178801) (lf 8191102048734865047574) (lf 1122313)) (node (lf 15369347237) (lf 7896125281440327368728) (lf 15369347237) (lf 15369347237)) (node (lf 129207314768067) (lf 9150620987438333214772) (lf 129207314768067) (lf 129207314768067)) (node (lf 61029942616135) (lf 1103489670777962516) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940553) (lf 3375457) (lf 8781623044573571514400) (lf 14026940553)) (node (lf 3288719399) (lf 9150359765465805717532) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9150539925943575281722) (lf 14295916739) (lf 14295916739)) (node (lf 110621361574202983892762670) (lf 1103512761998884906) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1253401) (lf 954848891969896476) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161174) (lf 8486313016404165951532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769369) (lf 8634103163766457532500) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800663) (lf 7674539163777948139528) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223348365) (lf 1080992560946429963) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 8855491092258906521644) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862871) (lf 9372026976508780085344) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 7969759128750899150860) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 675621314945531924) (lf 548883)) (node (lf 53328528777241) (lf 7895981166252251250712) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 8633913994989921583156) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179297) (lf 9372063010803357253738) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112709673787525) (lf 3522875) (lf 936831192845123606) (lf 112709673787525)) (node (lf 127005875364007) (lf 8412679151501408124952) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 9150503894947532996662) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454243941) (lf 1130491477735243802) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 29139004497941) (lf 3309935) (lf 93465468076074) (lf 29139004497941)) (node (lf 1369155862660497424) (lf 9371765730346996776988) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834406084) (lf 8412670172889455689804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 1130534361642156102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929289) (lf 954863185621057590) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 7822338316140471222316) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 9150593984532266614870) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410315284696) (lf 8191210127429340741640) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1409359877) (lf 3326231) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 1335331) (lf 8633886957998994522136) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 9371900851529957670964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6913024067) (lf 1103463281961631756) (lf 6913024067) (lf 6913024067))) (node (node (lf 647185) (lf 3162443) (lf 765696606027989018) (lf 647185)) (node (lf 102816082665643) (lf 8855446045267516456984) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 8265123229802647207990) (lf 6375989319) (lf 6375989319)) (node (lf 129207851638955) (lf 1130494776941264932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 99516339626117) (lf 3187075) (lf 122052770775088) (lf 99516339626117)) (node (lf 12550824083) (lf 8634058096983858167836) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 8634103159368411021388) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 5460866824533992112136) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 1035945568885194763) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732696719070564040734) (lf 8043744281021662281772) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 120410684874907) (lf 8486511200076538052698) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826438225983) (lf 5903624713299868942348) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 693636812966674454) (lf 11074183301)) (node (lf 55528894275619) (lf 7527109335172172431384) (lf 55528894275619) (lf 55528894275619)) (node (lf 118761216049288) (lf 8486511179185817124916) (lf 118761216049288) (lf 118761216049288)) (node (lf 6778806341) (lf 1103490769752735756) (lf 6778806341) (lf 6778806341))) (node (node (lf 3288473613) (lf 3359063) (lf 936836688792387616) (lf 3288473613)) (node (lf 26941055131661) (lf 9372026936926361485336) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079633) (lf 9371972910223507357750) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 810731504870522904) (lf 8781623065464292442182) (lf 84023517546404981246148614)) (node (lf 3691307031) (lf 9150638988642703196188) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061472918) (lf 9150548947436481200212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 5903633718300100444168) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 1053967664244621323) (lf 15944730714125) (lf 15944730714125)) (node (lf 2097312) (lf 8855446056262632734764) (lf 2097312) (lf 2097312)) (node (lf 8265136760400524181660) (lf 9372026973210245202010) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445881521099197104318) (lf 7453160222693544607756) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1188963496369373188) (lf 3309873) (lf 936831191234248726) (lf 1188963496369373188)) (node (lf 99517413499013) (lf 8486421091800106762264) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173263995074) (lf 9371999930721760002100) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 108203214782563847118798918) (lf 1103496267847827476) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1543675923) (lf 3514795) (lf 765702103586127908) (lf 1543675923)) (node (lf 4228243499) (lf 8264952078723155656732) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 8486511182484352008250) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 138002265882672) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143619768329) (lf 1053928081825431563) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421721) (lf 9371756731943835041836) (lf 3691421721) (lf 3691421721)) (node (lf 119311441764505) (lf 8634112170965712289876) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986667575) (lf 7305631303900850290696) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084564) (lf 6346382606463792283672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021443) (lf 9372026947921477763116) (lf 55531042021443) (lf 55531042021443)) (node (lf 139653010940122) (lf 9150621013826612281444) (lf 139653010940122) (lf 139653010940122)) (node (lf 3227907) (lf 1071933684510490636) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 8191075026037589147668) (lf 1204357)) (node (lf 10625756950164884619280) (lf 8633850929201975492632) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172895966150788) (lf 8265060178308352278580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345375905) (lf 1103463281693196296) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112710479093893) (lf 3277119) (lf 8781623039076013375510) (lf 112710479093893)) (node (lf 1360036) (lf 9150548914451132366872) (lf 1360036) (lf 1360036)) (node (lf 990906280989769924) (lf 8412670160794827784246) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1621357445551800420) (lf 137999044444186) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 86321931657363) (lf 3359091) (lf 936853181466918960) (lf 86321931657363)) (node (lf 3959857203) (lf 8855355975473992138780) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 9150539935839179931724) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584161841) (lf 1130534361910591562) (lf 7584161841) (lf 7584161841))) (node (node (lf 119307817394325) (lf 1080963973643681803) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998013082) (lf 8412634126500250615852) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558297154224275530) (lf 9150611998930776129622) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140754200461528) (lf 7674737322161552801800) (lf 140754200461528) (lf 140754200461528)))) (node (node (node (lf 2483134469) (lf 3293467) (lf 7969885233938512265236) (lf 2483134469)) (node (lf 3422871587) (lf 6863008534118911098904) (lf 3422871587) (lf 3422871587)) (node (lf 14564335815) (lf 8486466143189543338036) (lf 14564335815) (lf 14564335815)) (node (lf 15369789635) (lf 1130488178260787212) (lf 15369789635) (lf 15369789635))) (node (node (lf 253959) (lf 3457357) (lf 1071941381091885082) (lf 253959)) (node (lf 129205167038635) (lf 8634103130781108699160) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 8855419040162426601526) (lf 62128917192781) (lf 62128917192781)) (node (lf 1126029114627145898) (lf 137999715532836) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 7969930293024530235454) (lf 6641530511650192507012)) (node (lf 3557187605) (lf 8855446047466539712540) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415255) (lf 8634112166567665778764) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 7453115184498247565320) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 1144031961552699403) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325179) (lf 8634040091381441675308) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 8486529214475047567450) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1720444884026638398) (lf 666609713886167052) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 73735) (lf 3260711) (lf 7010483406417541988374) (lf 73735)) (node (lf 11611185315) (lf 8264979098121896673304) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 9371954894725486215220) (lf 58829979607107) (lf 58829979607107)) (node (lf 13134550210374361710628) (lf 1103496267310956556) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5435957257) (lf 3359067) (lf 8781505950983259668512) (lf 5435957257)) (node (lf 95119232770189) (lf 6862963500321660567580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898653840) (lf 9371981917422762115126) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826572574799) (lf 138000118186026) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118207768879251) (lf 1008889885857349639) (lf 972888577166475338) (lf 118207768879251)) (node (lf 105015642841239) (lf 6715425585324827770924) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 8634058127770183745620) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007253) (lf 7674521149379438624776) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305635340) (lf 1053968765702455398) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 8634103141776224976940) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701911) (lf 8855464099248444571744) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067233) (lf 6272586616372495335436) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10268844169) (lf 3424565) (lf 1071939182068629526) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 9371864807339775852568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448843) (lf 8264979114614571089974) (lf 5436448843) (lf 5436448843)) (node (lf 131407143526567) (lf 1130534358286712852) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570224147) (lf 3457383) (lf 8781587017975575740452) (lf 5570224147)) (node (lf 7449600047) (lf 8855247889082935050268) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 8486529196882861523002) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407411994799) (lf 16845176880) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48929945346057) (lf 981879282806915079) (lf 48929945346057) (lf 48929945346057)) (node (lf 171527438237720) (lf 8043600165833586163756) (lf 171527438237720) (lf 171527438237720)) (node (lf 16711885015) (lf 8855491114249139077204) (lf 16711885015) (lf 16711885015)) (node (lf 16712130743) (lf 8781370829800298774536) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 8264843990133075312664) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 7896026217641687826484) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 9371999957110039068772) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 8191327223218675843084) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 6124994653782087483412) (lf 548869)) (node (lf 4228112411) (lf 9150287705672744402968) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8633895980591412068404) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457315872) (lf 9150639029324633423974) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 352267) (lf 3277113) (lf 7453367393773962166294) (lf 352267)) (node (lf 88859811120685952352403462) (lf 8486457120597125791768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448837) (lf 9371783759039157452854) (lf 5436448837) (lf 5436448837)) (node (lf 135805189808295) (lf 137998776008726) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 3441003) (lf 7969849215037097885734) (lf 10403111059)) (node (lf 16040452263) (lf 7896026204447548293148) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 8634112156672061128762) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144046262788374702) (lf 1130525565414785092) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5972893717) (lf 1026919680147488820) (lf 5972893717) (lf 5972893717)) (node (lf 1414164371814629418) (lf 9150404810258172526636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622493337) (lf 8412697199984778100822) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577781943) (lf 936823494652854280) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 3293455) (lf 8191102047635353419796) (lf 1597575)) (node (lf 123705863938193) (lf 7527082313574408159256) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504384708614) (lf 8043735278220454035508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9445746397715736690848) (lf 1130496974085505032) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 918828891648401540) (lf 3195205) (lf 7010483408616565243930) (lf 918828891648401540)) (node (lf 1400875) (lf 8634058094784834912280) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 9371900852629469298742) (lf 5436465227) (lf 5436465227)) (node (lf 7449960491) (lf 137999044902938) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136283283) (lf 3252619) (lf 972886377069330480) (lf 117110136283283)) (node (lf 12550840499) (lf 8855392004271011168284) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 9371909871923351961676) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175186128) (lf 1130525566756962392) (lf 16175186128) (lf 16175186128))) (node (node (lf 972861642219094152) (lf 1026937272333533268) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705583) (lf 9371864818334892130348) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350219) (lf 8855491115348650704982) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105595) (lf 8781587002582412951560) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 999880488116797460) (lf 9463472261)) (node (lf 11476983971) (lf 8264961083723387158552) (lf 11476983971) (lf 11476983971)) (node (lf 14564237449) (lf 8265123228703135580212) (lf 14564237449) (lf 14564237449)) (node (lf 15772442819) (lf 1103473177566429196) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187975) (lf 3342673) (lf 8781587012478017601562) (lf 1187975)) (node (lf 8633913991695816810658) (lf 8855473066865280729112) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12396716473473078755344) (lf 8855446061760190873654) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 876589) (lf 1130534359360454692) (lf 876589) (lf 876589))) (node (node (lf 7822230220957885309060) (lf 85770966892555) (lf 8781650082664010203198) (lf 7822230220957885309060)) (node (lf 134152566751380) (lf 8855464061865049227292) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976533143) (lf 9371999943915899535436) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 7010429355525432049672) (lf 2023635) (lf 2023635))) (node (node (lf 102265051635858) (lf 1035951066443415563) (lf 102265051635858) (lf 102265051635858)) (node (lf 140200551833775) (lf 8412697176895033917484) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853149) (lf 8634112174264247173210) (lf 14832853149) (lf 14832853149)) (node (lf 140204310388959) (lf 7674512144379207122956) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1237127) (lf 3244331) (lf 8781370837496880168982) (lf 1237127)) (node (lf 125906229436579) (lf 9150422813661565763608) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410282221763) (lf 9371972909123995729972) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892455) (lf 1103473178103300116) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3539291) (lf 8191291205416773091360) (lf 10805715085)) (node (lf 11611177100) (lf 8412490002516081475612) (lf 11611177100) (lf 11611177100)) (node (lf 5839151123) (lf 9372026953419035902006) (lf 5839151123) (lf 5839151123)) (node (lf 110620845065368920025317422) (lf 1130522265135022122) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7896026202252887867526) (lf 774704900767711243) (lf 8781650096957661364312) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 8043591158634331406380) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 8855446078252865290324) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 5903651732698609958920) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682651) (lf 1144040757645852683) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624729795) (lf 8855473077860397006892) (lf 13624729795) (lf 13624729795)) (node (lf 105785658223678075989245982) (lf 8855491120846208843872) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17248952545) (lf 7969714092754625363980) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 7674521155976508391444) (lf 286731)) (node (lf 6375858207) (lf 6862963498122637312024) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 7822257255745224917044) (lf 15369674949) (lf 15369674949)) (node (lf 123710025212065) (lf 9372063008604333998182) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 80999653353768227677749252) (lf 3440955) (lf 8191264178321450680342) (lf 80999653353768227677749252)) (node (lf 12282355879) (lf 9371900836136794882072) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 8486421108292781178934) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108012517094375590) (lf 1130525562327777302) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 3162479) (lf 972868785957175334) (lf 14161240211)) (node (lf 1369155862660497452) (lf 8633895967397272535068) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 121510599237781) (lf 9150666026733141884986) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584211049) (lf 1130517868967493702) (lf 7584211049) (lf 7584211049))) (node (node (lf 5972893705) (lf 1080962874132037639) (lf 5972893705) (lf 5972893705)) (node (lf 11584834533905444192282) (lf 8633913990591875072044) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711950553) (lf 8486511197877514797142) (lf 16711950553) (lf 16711950553)) (node (lf 8121147497) (lf 1071931485487235080) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 873787397950718084) (lf 3227927) (lf 765693307493105684) (lf 873787397950718084)) (node (lf 15100813465) (lf 8264952076524132401176) (lf 15100813465) (lf 15100813465)) (node (lf 15503777987) (lf 8634031088580233429044) (lf 15503777987) (lf 15503777987)) (node (lf 7181475939) (lf 1130517864806744072) (lf 7181475939) (lf 7181475939))) (node (node (lf 139271) (lf 3260743) (lf 8781370839695903424538) (lf 139271)) (node (lf 90068884478223274941366282) (lf 8412724187497681911832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8855401025763917086774) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962059) (lf 1130514567882424352) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 99516071190661) (lf 3449251) (lf 999917870841004080) (lf 99516071190661)) (node (lf 12282388643) (lf 8634040082585348653084) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 8634085144969901506636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 138003608305758) (lf 974931) (lf 974931))) (node (node (lf 32437673631771) (lf 1080980467862077524) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732412989545260630046) (lf 8634031084182186917932) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066955) (lf 9372026971011221946454) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007261) (lf 1071931485487693832) (lf 2007261) (lf 2007261)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 693636809208578070) (lf 10000375941)) (node (lf 15235113123) (lf 8855256894083166552088) (lf 15235113123) (lf 15235113123)) (node (lf 114362498449544) (lf 9150566944242804670516) (lf 114362498449544) (lf 114362498449544)) (node (lf 7047258211) (lf 134699570036748) (lf 7047258211) (lf 7047258211))) (node (node (lf 1187857) (lf 3473749) (lf 7969759139746015428640) (lf 1187857)) (node (lf 1053944579064422562) (lf 9150638986443679940632) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 132506252353741) (lf 8634103147273783115830) (lf 132506252353741) (lf 132506252353741)) (node (lf 827469) (lf 1130514568285077542) (lf 827469) (lf 827469))) (node (node (lf 47832447000599) (lf 123154362793995) (lf 7969930297422576746566) (lf 47832447000599)) (node (lf 4228309043) (lf 8855473069064303984668) (lf 4228309043) (lf 4228309043)) (node (lf 8191327264458147414166) (lf 8412679184486756958292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 666607518621007880) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 1117015860944044043) (lf 1286173) (lf 1286173)) (node (lf 2097342) (lf 9150566939844758159404) (lf 2097342) (lf 2097342)) (node (lf 14832804045) (lf 9150639022727563657306) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 8781316788803793485836) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9739988966106397196292) (lf 3211569) (lf 7969759134248457289750) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 8043699234030272217112) (lf 12148056197) (lf 12148056197)) (node (lf 119860459299010) (lf 9371981916323250487348) (lf 119860459299010) (lf 119860459299010)) (node (lf 61029942616103) (lf 1103490770289606676) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027071633) (lf 3408225) (lf 999887085186564128) (lf 14027071633)) (node (lf 4228259887) (lf 6715425576528734748700) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 8855419042361449857082) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090855) (lf 1130534359763107882) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143619768341) (lf 1008892084880637959) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107986125593821334) (lf 8633886968994110799916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 8855464092651374805076) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800631) (lf 7969687068957837836296) (lf 8523800631) (lf 8523800631))) (node (node (lf 121506840682645) (lf 1117021359509012586) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 9150638997438796218412) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612375) (lf 9372063005305799114848) (lf 140202699612375) (lf 140202699612375)) (node (lf 3187075) (lf 765688909446594572) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 8781325800401094754324) (lf 548899)) (node (lf 53328528777233) (lf 8043555118842196099096) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 8855274923874838855732) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025113761) (lf 9372063014101892137072) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95118293082253) (lf 3162431) (lf 8781587010278994346006) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 8486466127796380549144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 7896161326730020814902) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 1130493676758532122) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190542357) (lf 3342703) (lf 8191327239711350259754) (lf 46731190542357)) (node (lf 1369155862660481040) (lf 8264979100320919928860) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834406036) (lf 8486457149184428113996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 1130517869235929162) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307817394327) (lf 1035927976698888203) (lf 119307817394327) (lf 119307817394327)) (node (lf 102816351084699) (lf 7896125292435443646508) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187843240088) (lf 8486529212276024311894) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 140754200477940) (lf 8781505937789120135176) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 2483101701) (lf 3522841) (lf 7453367392674450538516) (lf 2483101701)) (node (lf 2617548835) (lf 8855247886883911794712) (lf 2617548835) (lf 2617548835)) (node (lf 14027382981) (lf 8043744285419708792884) (lf 14027382981) (lf 14027382981)) (node (lf 6913024035) (lf 1130484879725854732) (lf 6913024035) (lf 6913024035))) (node (node (lf 253963) (lf 3195211) (lf 891797393312710682) (lf 253963)) (node (lf 129204361732267) (lf 9150593950447406153752) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 8412697182392592056374) (lf 7449731143) (lf 7449731143)) (node (lf 1126030764498763978) (lf 1103475378200330276) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 117108525670533) (lf 3219847) (lf 1071978764487606320) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 8412724189696705167388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 8855464088253328293964) (lf 135804653084887) (lf 135804653084887)) (node (lf 1666396739890462770) (lf 5534653800828964536328) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85231410240267290920763402) (lf 1053959969609433174) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251522628260181950494) (lf 8265105209906579554348) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224371956933029675210) (lf 8634085152666482901082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1720444884563640414) (lf 6051198665889813790732) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 8781343815899115896854) (lf 13221666949)) (node (lf 55528894275589) (lf 7822257240352062128152) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 8634085131775761973300) (lf 1663051) (lf 1663051)) (node (lf 7047258181) (lf 1130512367516958732) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435957261) (lf 3408215) (lf 972865486348222496) (lf 5435957261)) (node (lf 3288703019) (lf 9372062965723380514840) (lf 3288703019) (lf 3288703019)) (node (lf 15101206673) (lf 8634112154473037873206) (lf 15101206673) (lf 15101206673)) (node (lf 62129856929895) (lf 137999850209318) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279848181766) (lf 810731499300257803) (lf 999907975907491910) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 9371999917527620468764) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 9371909876321398472788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 675614714117668872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888187405) (lf 1080989262411497479) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 7674521151578461880332) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188963496839159814) (lf 3326257) (lf 972859988790083606) (lf 1188963496839159814)) (node (lf 125906229502117) (lf 8633995044390051610648) (lf 125906229502117) (lf 125906229502117)) (node (lf 128657491845314) (lf 9150666023434607001652) (lf 128657491845314) (lf 128657491845314)) (node (lf 108203214782563847118798886) (lf 1103500665894404116) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 3539297) (lf 90166933192740) (lf 1812111379)) (node (lf 7449468971) (lf 8412526031313100505116) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8634085135074296856634) (lf 14698569923) (lf 14698569923)) (node (lf 132507192058031) (lf 138002668585008) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214797335) (lf 1080949681536499740) (lf 2214797335) (lf 2214797335)) (node (lf 8120623157) (lf 6863008545114027376684) (lf 8120623157) (lf 8120623157)) (node (lf 15101272279) (lf 8855473099850629562452) (lf 15101272279) (lf 15101272279)) (node (lf 17114800375) (lf 7969714090555602108424) (lf 17114800375) (lf 17114800375))) (node (node (lf 990879889489084556) (lf 6715317487938654404632) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 9372062976718496792620) (lf 55531042086981) (lf 55531042086981)) (node (lf 139653010940118) (lf 9371981942711529554020) (lf 139653010940118) (lf 139653010940118)) (node (lf 3252619) (lf 7969849200743446724620) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 8781370836397368541204) (lf 1335429)) (node (lf 88521223381137) (lf 8855211858086892765208) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630279) (lf 8412634130898297126964) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191888) (lf 1103464381204840456) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 112711552835717) (lf 3309887) (lf 999881587628425238) (lf 112711552835717)) (node (lf 11141415048) (lf 9371909843336049639448) (lf 11141415048) (lf 11141415048)) (node (lf 936861435992506508) (lf 8486457137089800208438) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1621361844068098150) (lf 1130512368456482842) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 99516071190675) (lf 3391859) (lf 972881979022753840) (lf 99516071190675)) (node (lf 3557187603) (lf 8043735265026314502172) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 9371900864724097204300) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 1130522267685158992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119307817394313) (lf 1035930175722176523) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126002723126591642) (lf 8486421102795223040044) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224275482) (lf 9371972927815693402198) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2089211) (lf 8781541966586139164680) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 7674755343157132083220) (lf 4630618117)) (node (lf 11208532131) (lf 7527091320773662916632) (lf 11208532131) (lf 11208532131)) (node (lf 14027382921) (lf 8634040095779488186420) (lf 14027382921) (lf 14027382921)) (node (lf 15369789603) (lf 1103469879031496716) (lf 15369789603) (lf 15369789603))) (node (node (lf 385055) (lf 3178833) (lf 8781505947684724785178) (lf 385055)) (node (lf 102816082649251) (lf 8855464059666025971736) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750395921) (lf 9150566945342316298294) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224444022773874507946) (lf 1130514568150859812) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 8781587032269226901566) (lf 7822122132367603810436)) (node (lf 3557072917) (lf 9150593952646429409308) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631495) (lf 8855473095452583051340) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 7674476113383164837896) (lf 2007251) (lf 2007251))) (node (node (lf 102814874558611) (lf 1035947767908483083) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 8855401020266358947884) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 8634103167064992415834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884494345342271550) (lf 7010429357724455305228) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 188423) (lf 3309863) (lf 7674566193072293806102) (lf 188423)) (node (lf 12148056227) (lf 8412553050711841521688) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 8486529193584326639668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 134155788370116) (lf 1130517865075179532) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 3288604689) (lf 3391835) (lf 7674737335355692335136) (lf 3288604689)) (node (lf 95119165653132) (lf 7822194192156302082076) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 8855491097756464660534) (lf 1728595) (lf 1728595)) (node (lf 69826438324327) (lf 1130511270018580522) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 118209782161559) (lf 1008889885857349643) (lf 972891875701358672) (lf 118209782161559)) (node (lf 100617327796375) (lf 6862999537914772619308) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 8855419056655101018196) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007221) (lf 7969669054559328321544) (lf 2007221) (lf 2007221))) (node (node (lf 1279038238836817932) (lf 1053968763756265483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 8855464070661142249516) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701855) (lf 9150612004428334268512) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105599) (lf 693631311650439180) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1187977) (lf 3506485) (lf 7453340372176197894166) (lf 1187977)) (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 8486340043499488362550) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 1130488178931875862) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 3178857) (lf 972867686445547556) (lf 10134659219)) (node (lf 11745452199) (lf 9150395794262824747036) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 8634103149472806371386) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203773485231) (lf 134706147213360) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972893719) (lf 981879285827190828) (lf 5972893719) (lf 5972893719)) (node (lf 171531867439156) (lf 8264961094718503436332) (lf 171531867439156) (lf 171531867439156)) (node (lf 14564384921) (lf 9150639019429028773972) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 765686706665242632) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846487) (lf 8412417942723020161048) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 8043600170231632674868) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 9150666049822886068324) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 972854492306014220) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p40645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95c7638255003111763a7833923720df414c817b1c65095e13e837f04ae3b1a22ccea90f4a1e8422e8459171e2e840d98ae923ba03321bfc37d06fe2db40bf869722f5214e02f87a50f461d3c39d81cd003a03cc0808e7d068e05cc13e81511d8e20ac19f87ef11060df212cce9300be02dc40187a50f461e7c3a7873b247e178492a80890b363aa40e6924f003a00a407981011dde39f492c83c9069a05641a3882b04fa1fbc763885304720cfc0208258a4b31e8c3d281cb016e03241748f0103a6491c75980d503ca399292bc7fd10bd49562f085d710061e643d187a10e9a1d0c78e91bb0aae1b0c5de5253860a0dba482c9391209494642f80c50ffa209a924c7a50f464922927c7a50f42493618082ca817b463c79840b79e021e943cf80b7079202fc058830d10da1fbc42b88a9017948e611d8280817b0d3406080bf017a1e8c3cf92391d5208141048e931e620d842fc8ed90a3e151c1408f15002e108a91cc7a30f3e49349259238816f1e8c3cf83050602492c76c8f011dde3cc411d80b70be92b8e30a8f2c816f02fc05b80b10f4649341868ea910da07f43f78eb310c608a415681b5035e2b8a926c7a50f46072c0e68229020e3acc0ff8e92a4971e943d1820d04123a4c7549249820e0732923c30d248b03144369243926a207a91bc7a30f42038c186886d0fde207c06284a7095248da0e9c7a50f461e7c06f830d10da21cc3f787fb103e213c062923f1e6217d42fd821b039e074c0e58ea883a7073c0e881d31cfa3994920c04f014548fe3d187a1096a12c491bcf1523763c72918c7a50f3e032c1e4522f8f4a1e7c48cc0c90791200e40187a70e861cec3cb4805900a24628bdc7630f722f268bd87929007200c3d3874b0e76197c9188bc9245e110c3914bc99e661cec3a5865f0e861a645e484390d1148be3d187a117da2f342058401245e2e8a5e4c7a30f422f945e4840b080248bc5cf52318e961cec32f87a3179e1e845f7840b080248c2401c803246d48f63de8ea8a4771b045f952378f4e1e8c3d0874b0e861cec32f8795081610045f78bcf24632e94917c47508b63c72400c7a90e9a1cec400480984e246e2400c40f0a291ef63d287a303991e66400879917c21ef4401cf2d0f223cca3dec74b0e86156491782930d151e6691d87a3178e1e7c5f183a324623cc43de893b1282202440188c911b21e642ac85790b26161430a8bb914362eb4759876d09ca14bc0b785008f331e9c3a1873b0f3148c63d18bc70f3e2f8c3d387430e7617845dc85790f31200691d879f17c60e8c5c0876f24622f8491b891f100224fc3dc523b8f462f1c3cf8be317a2176c91cc5f51e6148de3d2879f07921e943cf8b8d17020c845f1876f0f462f1c3d08bdd0f4e1d0c39d8305246a2f6c319873709c62eb42c28798a46b1d2c3a1868aa46348c45c052338f4a1e7c1e452318f4e0f541bc822f143548be3cf8be307462f6c3b587a117ba1b7c3dc893b101224a43c9869917be1e9c3d0879f077e1c2c392522d8fb61bd43e8522b8eba10242e78514849709241258756a3bb174c8ee51c78eee1d648e3522984560f52403c8071265489e10883d4a44b0854303522380fa08ac0d4522182be0dba90fc1b303b548763b187ba90f724e443d521b8256485e3af9216a43313640665217864a0d1a90ac77d2401484e122802ea4231dbc3dd520f82561d641938346a41b232c49c88eea4171d7427485750ba204b428b520986ee2daa903c4e30a01481627091daa4071dec2be92018fca47ba490c9210e6d47fe2698728a3fb210c466c92f1199237646e893d107d47ee07783d4a3f31d643bc8796a3ef239447a8892a3eb23248f9c93d11b947c646e893d125147be3ac8794a3db167c8f5c73711c224bc49051e98a5a479e46488d5927a23528f2c7a507360e7419982c890fb24bc43e51e3805200ac32551e18ba6026411381f6a3bf093c18182c8a3bb089404c81f6a3b71dd42b1814f0a5d47663a5873d2311475e18082c4a3ab0bfc16451d38b9e105424e51d18b8a11ac24e51cf8f26473630291cb925a24bc47851c98eb6197a8e3c7d90f2d47161cd839f0482470e18082c8a3830ef41cd51bf8a8e14fc08851bd87ce11ba8ddc3e708ed46e63af8344a36f064c07f813ca36b46d48db86950d3635028dbcd490d2e34fa8dacd391a6e1a6469951b3862246c642b893510d90e7e3d2839ea35f151c2f84897926a225a8d6c79f0fbe1ec28d5c5f1234a154a8d4c9131061469e1938344a34b17c43c085f4848b090c1228756a347041427d51a18b9612828cfc7450ea215423cec7e50f391e6e3bc879a8c13176c304519d81d606541194e318b321e7c8c78e30a33703fc09f51998b9612928cbc58f0f3946563ac879ca3271d643bb87988c3b108c26088a90aab24d445f454f8aaa1d1c2a7461b8c3a186c3d84e319c5a166c718460f84661fac30787b0a32310dc2a7518d87c246328c7c6170be94636247846e84cf09ec133802ea3171d3439f91898ba61ec28c3c247058923e649c88f8a30b1d3439f91838b961ec28c0c45b0b4545fe342916ea2fb135c066517b925245e649e893aa2ef043c0e45175a2ea359c2ae8d92a2eb15842b38d52a2e713b4277802ea2e345c4363827118e145c6136827116e145be12382ff052d45b62ec84e50b39) (ReplayFast.packedGroup 6 0x20ee74d82051d0920ae0f692408f3322dc230437f926a20aa12cc7a10f3e2f745f186d917bd06c603780c52486202a05ec9131075002e05e837f00161e943d082e1060206be16780250199067e1768061248d02f6732800b1e020b7477782eb010e0b443d387a50f3e067c0e78ae31d5206bc18283c906c20f54749829900be081471980db017906be7598e6500163c040d88e3305ba3bbc76c823b00c2067c16881ae83a7074c42b40bd8f461e7c05e41af81b6073c5718ea905d6021c3d1879f1cfa1fbc43182ad035e02f691b92471e4a48fc05e41b19cca002c16e8eef1db208ec030819f039e2b8c754805106fe029478082eb010e0b443d387a50f463acc12c823309923ccc3928f250e3e48dc0d881af19dd0966030816d032a3a4c12c8355040a1e62759cf1d1d653c561028150833f067c1bf925c92fb25f40664f0b83ca2b8a73ec0db160f21b4186419f9cca002c780819f1c66036c02e8f1d1d660b7477782eb05a21e943cf923107920c1476c823b061a21b443887ef0fee215c406828106aa3a4c583816301fe39f401a818500dd2c1e02e816d032601bc01a8e7c833f3c747598e6500163c0416e8eef05d6021c16887a30f3e1d343a182991db208ec92a8f0b032a08840cf822f1d263cb42fa83551e6215442918b069e170184799925910ae217c3f787fd10da22c418680b501c63c94222843f1e163c541ec924aa4b30184032828105060d543388e931e2a49240b48547087e3aa47988f25041248da92ac06506fe496a925c671084946be49a88569e3b08444bf4ec7926e20e2732c00b0c3b1e943d082e303770b9c18081ba86ff002c3d287a1019202dc171825785ce06ee12082ce816f1e9c07383d48017493c77780b712fe3c0416a8e6501ce493c777897f1e020bac05b82d51cca0b4c7638051010e028c05381ed1cfa079475481bb039e002a0ddcf010f521e9c3d1874b0e86061c0c28f2d1c6611242238f330e4a3c9424e844105321c7c07181bb1e2a1a2476c86711b91002e05b924f1dde25fc78082d51cca0b4c7638051014607b473e80a705d6021c3d1879f01ee0dfc0058e9300be081492c8151105a20bc3f987f71072208c0dc80c5037648fc78e8f31094e095a005c37f016e493c777897f1e020b5473282d31d8e014405180a708f20bac04387a30f3e002c0dd8f1d0b363cc48c78f250c3a147c8d785471e2946be25383dd00c6108c45487ef117e130c38f8f328c3b1e8c3cf82290be506ee23c87a30f421e7c8dd849709263c547858f2500c612a41ec81bb1e6217d42fc85fb0a3e18726c8c935115106ee25480630412031440f88230fde1fdc45f88ad09821764211400b9e020b5473281ed1cfa03dc17580870f461e840058f1d2376125c2498f151e4a018c25481bb1e6208240dc8a5b818a20e445cc937104106ee3d087a323761e7c2fa86150895002e78082d51cca07b473e80f708f20bac04387a30f42364479284a70016492c7988a5b11721fec41d81bb055208845534a5b810e1e943d1846308be0aa41ee8a5b1e2a088c8d7400b837220e441d87f30ff6208445c80c50016117a6c8c4790f461e7c8c7849b1e623c2c91f820924a90dfe4bf8f01016e1e8c3cf837f1e3a038c792918f1e6236442cd8e930f4e1e8c780830b01b638cc0ca8725155149764be925b877e03321bfc0b7249e3bbc3d187a11e0211cc16a80e306fd36462eb80b1015e25fc05b924f1dde021c3d187a10f3e1d343a1814904b249640a8882d0fe620e40db81b90552166c78e91bb1e2a155c2948b2f153236ac11185db1b2149663d2879f069a0d541e483051db149561ed81b908be20ec48988b8a47b0184140821910ae24d44254b8f843203145c4d24310952b8e3d287a3039525fe3d383d492fb1d3c3a1806700d20dbc918480381fe058a3ccc15105020b1e418891310b90aae0a8806f04ab20ac0e9c935101502de9278eef0f461e9412a8b890f422f2c155897f12fa02dc043879f0e9a1d0c163879901920efc780923703a63c94759918f1e6248fc92380db1c6606542248169087e15323ccc2c7249e2b8c77742c78f4e0f5474982c7249e3bbc3d187a504aa2e243d08bcb055625fc4be80b7010e3c0491b8f2508b303bc06642c78f46095418283bf1db20d545be4255a49e3bbc12a88030f321e7c3d086c317e1095612a80b70f461e7c04384591e622b8c06482e9060a3b647808061058d2b8e3d2879f07920d341b08ed900c208ec179828110ae1fbc4368f0115c60c3222cc08704aa02dc3d2879f247e11641e4834d06c23b64030823b05e60a0442d87f710460314571c0cf10a7019c0664459a47e1e8c3d082e9060a492476c8f011d520184923859b246e035422c8f1c88bb124c239445988e60dfe79284931cc9096607980f92479095612c8f311d26017c05b87a30f3e095406482e906023c047778087058f074c91b8eb304af463c792425584b23cc474980b710061e643d287a30f421e7c3a7874307460f241a6836f00d20a4c14582c71dde214c75480f904ae09541eb845908ee3c7212ac82d0fe61fc441587ef102a03e4043805f04aa00c400c82391d8e015402882991cfa399471980d103aa023a12bc05f0f461e7c0ac81510a3e05dc0bf85f315c63aca12ac05f105620b43f787f311061fc422e827d06fe)) (q (ReplayFast.packedGroup 6 0x14543ca8eab0e2e2b1c7498d771c1621b42b587ef1da6215c3de4eab9d0e3c4c7848ed7096e0f6474ec7bd084a118e42f88eb11610c4e0438e870e861d2c34982f10f4e1ca423183130f7a215c42d87ef0fee21b44118e930e323c3c7518f21096e08240624e938f4a1e847028d0905520c42189c08705e21e943d08ed11d323b5425687190412381468480c505520c4a743c06100c63b32231c08705e21e943d187a108c612b438c8e051b923424154831110da1fbc40f8857018a1ef4722c1b51d31118e3d1879f1da23c3c3de84b71d2502be07280b70e861d2c349800b04b20bc43d1879f015e02d406f80e308c639147438ed11e1e1ef4749c85f0ffa22c4214851f0bf13a1e3d387a30f421e7c8c7872508ba3ac475787170d563812722c0670f461e7c714918f019a0c047554e2980ce3b9441dc3010199118e07180af05e21e943d087fb1076118c7148ee51da20c041418235059d38a6040804700ce1d3c3a6874b0e861cec22284490cbe15340b48165069a00a407f8285053a0d1c76482dd04f920ee3d287a11e463ba23fdc0e3015e0bc43fd8ed51e421ef422488571e4e3cbc3f787910e2e23fc34f47fb81c602bc17887a70e9a1d0c39d84630f7a3b4476684491dae1e5c769854d0f2214846d147bd84760a0a231c0e3016a02bc42b885f0fde1ff447f88b108c63c3c2248f111e261e4438b869e88c7109421483d90a42118c22284491e09118e78184471e3d096605b800b1d96018417d8e4510761ef405680cf0ff6492491a8e9d1dba08ec15184631dee0384756819504b23bec75e828310be1ff44588e291de6109421483d90a423bc42238ef89c533b2c75e87a30f421d2c3a191bb1dea1a2c355859b1b8d0966924806705f601843a7825911621ff442f8e9305060d34339816302d23bcc07f91be90630f742124463808e08ec9248e9d05f620c442c885f0fe61ff423188b11df6391403087a30f3e117477a85f91e66147c779867307ba10aa418c2fb00c23bf2231ce4510ca22dc22e8ef50d56166c157846305a211e4053445d8f461e8422e47fb8f7a02c441d800b016e3b2c17d80611d0e48d476e823b1d7238a406c8ead1e160d5474e828101f221743fd883102f6054275cc0b71d96002c41d92351dba08ec74387bd01620bec03087a30f3e25fc1aa8f0b05023a7442e80f90ff620c40a8815902fe147c77c85f908823bec2948ef299df0f74294842a8f7b20ec05b8ecb00161ef491a8edd246e33bc75c523784760bec03092371df93cce3d1879f1e6548de9248e9d1c8a0bec03087a30f3e216c42f87f70ffa208c45880c5246e08247568efb231e096477b52358f4a1e84791c30105960b7414e47bd8f4a1e8404280871d3a3b743de830100520b3a75cce871c8a0bec03080c510461fdc42d83551d2701843d287a1050248e411a8edd1ca30c041674cefa46e33bc7858eac9077002c72280b71d960bec03087a30f3e1874728924f01063b7475c8f23018a48dc7568e9304760bec03087a30f3e492491a8e9d1de608243398efb0506463c41d8ef6a46f07f40ff8e9d24923a1a91ac7a30f3e492474e82091df63cce2a385f89e4708ec17d806110461fdc42d8efd85063af63378efc9d731e7c72880b71d96002c3d387a10e861cec06b80d11dee38a491a87970e4a3bf4224866f1df21e447078e070db2382a722c7a30f4212cc25b8ef523763bca41dc85f0ffa22c412cc4ad00c21e8c3cf85f90a3e151c7798673085102de00587a70f4a1e8c3cf8305016e187441d825907920d8414983d51c8a3a4e7438cef041a2b8c9188efa9c8b1e9c1ea80691c8a0b5422c87a70e523a4c38c87171e453a4e3d0879f17ce3ccc5f64e458f4e0f543d187a10f3e38ec102820d1c7a398c57181e3231e088471b87291cbe05cc38c8ac715aa1b7c5664259801620ec17b8087016e1874927830500d21e943d1879f12fe0f241a683610526096475c8e3b1d260b4c72282991c3620bc25684b91cbe463c7314e939c76017c17b80871d26116472f4eb98f461e7c00484ad0972033407782310bea3c8212cc2f7010e1e9c3d1879f1ca23a1c02f8259231e1ca477b80d7095a031475c88211c521fcc14c88651d7a3bf416c82390e2a0abc5f38f338dbe2fd212cce8705ee021c77d84b91d7209647144eb980be00cc068817b0361096677d8e870f4e1d343a587430e760a6475e87250cc23bf416c82590cb23bc421d8ef30aae14a43368bba8013021c16a80d5001120ee05b861d249e002c76e8e4d107625fc06a808305e20c143d2879f1e660f241a683611d0a002441782db1c4e0a6475c483b816e187492783050f4a1e8c3cf83c906c225fc742883b041a2b8c7749231845217d2799c7a30f3e12b425c8ee5231e3ba2417c05f01b605ec062881f10461fbc3fb880b105e3cc6037800302a13a4e07184ad1d253cb618980c49e4b023c1868817902e3c7649b886e9e033b640624ea99d520312777c927105d3b664178eb3924e208a754c82523520542752c06901993a4e06287190627209c18988758ffa21d273ece7d1d4a083473f4e7d840a08247474e65800e1092004c2f10f461e84186924710da002402f80630fde3a14744886323760abc3558e8a9c6702140438e9a9c5f038c06d8e2e816f0c1403480b7019933be74e82051d0d) (q (ReplayFast.packedGroup 6 0x1e7c12c87a30f420b5c5718f0b0452187471d85f505aa3a3c5f885e317950b5e058800b015e02dc4bf80f7060220e474286ab068a12cc044825905e21e9c3d1879f1cfe39f48c7872905ae3a32454c17314990b5e38c82d6907302dc05780f706021d0c3a7836f068a002c12c83550f4e1d2c3a187250d161fdc3558eeb0ff71c5c3378cd88fef1e843cf8ce319be1b6c66b4345801602bc12c80b70f4e1e843a7874b0e861cec22f8ec90d560dbc4bf83450e4a1a2c76b87970e2e38147088cdf0d2e0ddc8b88df88e271e8c3cf8205041a3a6476a923115c50d1676487a10e9e1cec1708eb505360d141698b6f17060dd419f8a1d033639a222fc30101ef1e943cf874f0e860dbc1e440af816e1e943d08067015e0c0416587fb0c3a039406640af815e02dc07b845f1d9e02dc00587a10f4646ec38947bd81c60354768845d1c91117e00580af01ee1e8c3d0866f08be46ec78d445f801619cc3378f1285af08ec03087a30f42373422f87ef037321b418a40f7a49202bc05b800b01ee3a643378ea681ef002c07b86ab015e02dc16b81b91daa3ccc389cecd0cda3b5a16bc00b01ee4924719825905ae0c2a22fc81f10c603140da82b0861708ec35582f1055e218c3f7886d0e260c3a0dcc7a70f461e843cf859b1ba21b6c3928dcc81ef492471980af0016096417880b70f461e843cf8ec91d3601843398ee123763ccc22f8ee31dd212cc104859b018a207c3f7886d062a1b6c36b8dd0815f4924005825905e202dc3d187a1015e46ec79980f706163b247748e9b1dc612e4044845f00c23ccc7748209248e3ccc774859b0412022403081b9018a117e07180db1dca10fc71341b985a20224030882110461fcc3fb8839116e216c1428283069a004c00b922f0372117c0e78479011a02a4726430b8f4a1e8418082cb059e067e12e829c81ef02bc79992490016096417880b701ee067c35587bd1d320c2c76a47bd810e018411d87bd055e21643ccc93710c90c2e00580b704b202bc07b819f0d561e8c3d0874b0e86166c3458dc6833f021c79987a10f4646ec9248ea11d9e3c6410484b9033e038c06d8f17087e38b207bc0871e661e843d191bb24920bc416882d305aa03dc38c871706161e647508ecf1e32082403087bd09724942418ceb310b51e663d187a109661aac3cc883100c222a44e0483189661aac3cc8087106227a43fb885b0f7a3b5a683c22907a927a63d187a11046244406286ed0412177c10185e31d2e3a8c6db8e9500a203a411480a28f33021c7318ec31daa3c84028806101d2029c3de84790936216478387f307b61e6207bcf3324920bc407b84b30d561b9c48887f710b627a476a8beb80c21ef24f4c7a70e4a1e8c3d089e91b9a1ef4454c59b1d3103de16a82d305a2021c79987a10f4646ec92482f11cb63a847678ebf1e3201843de80510972082442c885b0fe61fdc41c88231222031437380e305523c5c3d087a32376492475082f101d2028c79981cf1e3212e410480c5036e037c07b8eaf105639ca418c0871c9238f47318ebd0f791ff640f893510291fee3d287a106020b2c755861c8627011c05140af816e3a1c3a1874b0d264924005825905e21e9c3d287a3015e18749278e33062639347648ee101aa12dc3fd8e2701021ff43948ee50e3237246848ac71d5a39123fec7a90f4e1d343a1873b088a11243928eeb0f2a3b9c28a87171aee2b1c2b58e0a8ff700cc32f80730506202c00b87ef11521092189d249015e18749278e33016e1d0c3a586930016096417887a30f421e7c18987fb10621ff423984cb1a0e0b545f28beb1c371b645f34d079d0e392472b8e1b0f7a12dc32f483181023a4a3fdc7a30f3e037c06d80d51c82386c8c787fa86270c4c07180d51cbd02be05b87430e961a4c9248259001602bc7558e331cca20c47178312906311743fec2f10f461e8441887fd01be036c7118e211c5a38c43558dc6906312cc25b8f0c8ffb3a1c3d287a30f421ff47668e9f1e1a1ef4355885b1a0e371c3fb81b51d711ff676087bd10be197c3fe8e2d116220c2760c7a50f461e8474c8ecf0d560f746838dc7084a06d43ffc8b3018a1ffc414465f90ae217c3f787fd101622c432f4e65816e3aac74387430e961a4c924800b04b20bc47648ee11c4e12dc06d8e6508ba3b8c1ee8425115222c43f787fd1016217c039800505053af642d82090fee3ae641180c49ccb1e9c3948e649d571e943d0830105960b7414d4e659c5e0bc43d287a31c663a6c7708ee51c4e12dc38c8dc91a1206d4714c0c5103e208c3f787f7101622b432fce6500e502be05b8e870e861d2c34992490016096417887a70f4a1e8c3d0879f01ca02040578e930cbe1ca471489e31c0a37246848e0d0dc23aac2238e4506023a6c7708edf036a0f64062842510463ac649388ac9d5b1e9c3a1873b0f2e382c1bc83bf19b1391692487a50f3e0f241a6831510da1fbc40f8857018a0a147224eab8f4e1e943d087430e761e54705829d1d560c0416e82ca9d573bac3c88ee69c531c64714465f8102096405b800b0f4e1e943d0844508921c9432f87171e463baa32fc7430f4e1cec3ca87a90e9a14543a5865f0f4a1e845638df31aee382c2b58ee71e563c1418082cb0cb20b747604e939d0e1d0c3a5869305e21ea43d3874d0e760c4c22284490e4a) (ReplayFast.packedGroup 6 0x19c0b5416780ce059a0b2c06702c919963ad86648cc71d6c331451d8eba147228cc75d0a3114563ae85148a371d7428d46bb8f421aea35fc7a10d7d1ade3d086b6868f1d7c1a3434b8ebe0d2a3cbc7590f2d0e863d283a0873b1e941ce43998f4a0e622dfc7a30b7d3c0e3af91a69dfb01a48b74efb8fba1ec2592c309019901be592806e9007019c0c98802816f180c05b4ef98c8e00ba77bc067032a058a3cac57d0ef61e5277ac2ef1de7037c1864ef186a220aa775c7eb079d219678e88649dd31fac8c14899810a081c1c282f904760d6444c4ee78c2e17c203bc0db00ed22661588865126e2262772c615046510d603584349dc73bbc44d4e458bea17dc27885bc9c7b1bc43ed87d4913f23ac44f4dd181b63912415c2f900c2081c4158e3c90bf374442f4ee18f5a0f3a155c35505553b7e1a8835320d12ed62ee8bb49177228445d4edd8996127276cc0f502de054276bc02b08393b5601481cc9da704040174ed18862154a16bc2d705613b3e0c6821c9d430c0c385482580c23a82062c8250189226644c8e3c8ffb164431440918ffa0242766c4d50c5120ae415889a9d9701740d84ec98e32130a761c1cd1d8300ac23b4ebf810e002a75ecd91101525f6184897c9d6b3b1c4554e8980ba3a22759c71906293a6e3cf87a70f423a6a757c3fd089d3ab61ee8e629d5701740c4806f000a0a02418c83101893a9e17992389d4722ac45bc937116d3a861a88286903f0174062881f126a202c03980051c913a7e02980a4915b1ed42f34823818a3b640a94071818a207c4118935124e202c4568071000e108a74ac0c5103e208c49a8927101622b474a84229d3b0d841e44e9b860e1cac38340b780ee02dc10e4e91840e02147484e998bf6130274bc05d1d2b001c0394e9386b20aaa748c0f91d1f0d640054e8d899a0332745c2cf005a11da744c315236248e2743c05d08493a16062881f126a22fc2614e83804e11da740c0ef07a539fe26980cc9cfb0c0c1674e73887a1542734c05d000e01c2414c8290189399602e817502a5398e35584649cbf18042aa4e2980ba38a23ffc529096a1ffc2144e5b903e0312406c80d124e21c418a4e5780ba01da726c0c5103e24d440580729c9349441414e4582f60aaa720d1b10629247e49c891f0e6d38ce02e8e329c7b0e141d74e3b815e21c2719c03700dd38c60ba80d905da0aaa717c05d00e138b602e803900e1389e30084c48557017471188eb10be0a0400980050555388e02e881110663cc2418c83105092276489889c971303145c4821c90d723ac4354e2180ce14e40b248b3914222ca6e8c8eb10791ff63fe80c4904320840624555818a13142aa881e98ff10041334b25816e086240cc05d01a2023c03880af10310ab61c282ac960f13942ec859e95c717646f04a03810e0ab24f4c93f111b24e444649c18ab2188a40ec86b11d620724bfc24705fe0b3a49dc92d146a30bc08b8afa925b24b408a8119164924b6544811b1405237e10883d0919715dc3114807900e234245cc93f115324e446f488b925e24b2413c8270189218e1d183d090b7236c47a894490af24e4465431386261fca41cc29306d520ae493885b24711fee3b685dd0f751fde526837b180d1fce3d383ce8e771cec1ea47ef861200223dec321074a0e2239dc0e71055117649e893b24390c4e189800906121e7c3d387a108ba1c1c151843f0e551c4e06780cc88bb1d2c3a1868f0f3e1e84385431380120c243cf87a10f4a0f24149870a8617039418942d7818a22e44324259926a218a0dcc6110aa503de493885a816f2134057c9271019002e02f80c51db20562004c0b70016096405782d706163b3c3d087a323763b3425b8e8300be1ef4178897f01ee0c043898ec90012021c72480c508ba207c76887ef0e3206e2185c30b015e002c12c82f1016e1e8c3d0874f0e961d0c030836f01ee0c0439d91bb08ee1a4c1eb87f31d123a1425b86731d391fce3d087a323761e9c3cf83550fe63b843398cdd0db21c9466c47f380c20bc43d2879f2472215c3f7886d0fe6038c06a88390ce6337463f86d905520c3a39dc0b7015e1d0c3a7836f05ae002c12c8e8b06aa1cea3f9c2f10f4a1e7c186831505521b64643473b8f4e1d2c3a187250d161fec78d445f927a222a185c0af016e0c2c39d845f1d091cee18582d7015e02dc00587a30f421d2c3a187f323761a4c39d845f1d911cee3d087a323761d3c3a1836f24660c0439d8ee08fe7117c771430b85ae02bc005825905e202dc3d0874f0e86021c1b7897f245e0c2c7458ecf00be08ec1aa923910b21fcc43282af05a20b4c16a8ebf1cb620ac02880a31ce60884454430b816e02bc3a182d7001609643d187a10e9646ec349830a8e7719cc1aa8cd686171d0c3a7836f0f4e1c943fb873b06aa0c2a41cc7a30f4246ec2398e5709263c3a39dc7a30f423b3c76b91bb0e2e3b343368e048bc70abc43187ef160d0d164328f1d06210c2e3d387a10e961d0c392868b1d221c5c3378e0485af0d1400584b3015e096405b87a30f421e7c3a7874306de25fc91780f7060220e474286ab05ae002471d8f0b1cfe0c2c16882d31d02014405182290bea3a3c2cd85e319750c2e044830a8bc71e8c3d0874f0e7608840f68aa7068e0dd462542d7801602bc05b897f01ee0c0441c8e850d56)))) (q (q (ReplayFast.packedGroup 6 0x278c37887cf0fa2175c1d1838b112623942d089bf235a11ac39e86b6a5a31d6c8d652cf871a4b3622f883ea58f1e7c96392cb93a24b263ad87b0a58f1e7c36186c90da2277c4f189810de20af43d8873d0d714b1615e86b8a58718ec3304edf810a021c1d1838b1dbd4b0615e8398a57f0e2c4cf52bb864e0e62882c31d071941fe12082c89dbf0ef44cf48df9e06097c164438f8f0226d43bb89e50ac21e0c39c8749010a0e3c76f89bf0bb22c1c45488ef11be181a76fc9970f3e022495d899f122e0e643d885ad038a3bf40b5907f1dbe0d5488252bd919a13fc1f983f72392274295dc3210f62021404180870b8e25c41c68893108e3f7646f81dc871f1e044da877713ca1e0c4cb87390e921e7c04280890106021c1d183c3077a267c190838f112623941bc916d06ee25844df898923720d1c3d8805504d2097c08f812b0b8a02ac16281c71fb94ae60428089010e1f3c3e885d70bd617b41d183c1077a26fc4da8997133e1394190838f23ee169295bc7eb0f614ad627185a2a5670c041ca83c8a56301844588eb124ae3ae40078282a55f039c06652ad8b8a16f2955c67711fa2472954c385076d4a9e239847707c24662952c20f041a41c2951d121041641e2950c3dd1f2f109475ecebd00e5205689682ef227d16c629f928b0b62089c2f841d79f2e3e0c17e8f8e807700ec02f80d303ae24941bf881483af075c047529f85de0eba94ec0392537036c03952998c821ada94bc827113e0eba7cbc2f105de3e5a94ac039084a4a4e75e8e2ea523011c052507f9dbe41fa77bc1071ded4a3e27885b6a51b041c0e3528b8b6245da944c0c9238a4a1e3208706a50b1c5433686e6a50717c43c087d08c4f0d4c0a846218c4e1eb431052818eae0914017863d04f949fe27885c10bd216da93ec16302d614e40d5527b8202078c0e352798f221a7a93bc1c70396043c2db4ef98c923be293ac67b0d021d5a939c64b0ead49c62e887b0a4df0d6478643eb87d60fa43ab526d9166108a16bc08705ea0e1416b526b83a60a0a934c90f11c21672933c7450f2d499619291b8a4c71fa41e85261a35e495292fc7810fba17b43e9525d9026231c262525b8c76472292cc6f10d7549561a88ea6a4a303440198e2ea49f16640de48558fbe1f42157c5cf0f61096e11c82af10aa096a925c57109d248aa924c3d90845490e4058e56a48303fc0b5523f80ce2c9291ec2832473005c212523786ca0d743ab523585da19bc38b86e6a46718ec35e4f259e4a3a9a918c7cd238948b61aa8f0aa3f30c741c34019a35200628d9c2ed0cde1c5c8d98282a3b314a40ac51c586121c228e0c12304be00ba8d3c8750629465e1ef8434a3271f7c1ea517f8cce10d28b7c7cd0bf141a6122827c9e67495c4088e5688c719c42318bea9e631e043e74f2f81fe058a792c85d110e0df2791c4d50e553c86265872a868b0bac1a282ae9e3f03dc4614f1d805204241a3827c9e37102c8ec91c89e33236c39b4f1786fe3c2a724c0af1cad178e16a82eb010e392400285e29e2b12a447a4f13861a398c4384f1181de08ca1f2c3e507c61d5a787c79115a53b663ec91929d5b1f743c085ed0f9d3aae0f888669d231f848ca486787961ec242ac85510cd3a264088875062a1b341864e8782da395a1b8c1650f120daa1b4c3690e920dc2231c463084939963c883809cc702bc039407780ba01da72dc0df247902de02e80b68bc70bac2f14e4981063c92048c083012138f60308e489063018441840d981b23aaa718c2ed1d11197e031865e855b021c1564e278956389a677c2ef062924f60448e629273022475648ad897222b249bc2f91d2124d62588cee9033020c40c492f8fd247e2493c7a5238924960ff8ed8924707fc732492183fe38c248dc4a91d0d245e3d291c0922b1d648cb407380ba01ca03ac05d00e906de04281b68503018414042af810e0aba0dec0850379109e0318426884b018c212408f8106023a230c08908c1108e03184228857018c215442980c610a2143c061050d0a0e0308282850b0184142415980be05620a9c05f02a5055602f815482af017c0ab415180be0542049c08301250ac604382b088cb022423247958eb21e52489c79f1c79243e497892091f724bc47d48d9925e2362420c93910811fd649387f49203249c4804885924e221242ac92710a923d649a8e5a8fdb24d43f648b5926a243a451c9351169225645188949103228c44048499146212241bc8a3106d23ce47a88f291cb23d447248db91ea236a468c8f511a1211e47a88469213246c48448fd923623f245ec91b11791fe649e87f89143228448b48c79142231a475c8eb1229240e4758902911323ac44448e9922623a2443c913110d213e489884e8fe324dc3f848a7926e229a39bc9250e6d247649187368ff3247439b40198ff200623fac7f500311fc63f880188fdb1fb400c406f81b201740374f0d870a081c17a83ae9d4f01847534f0b81f2017c78a4f098f3e48b2783c7e123dd1e6e3ac879a8f3b1d643ce46618eb619821a4c75f06913c16034917e8d731e8435c429780d20a5a3ebc79f0fad1f563cf87d48fa31e7c3e8439b8f4a0e6a3e7c79f0f9d1f4e3cf87d28a2f1d7428b45b98f4616e235ec7a10d7916ee3d185ba8b7b1e8c2de45b78f4616da0b1c06702c505a6033816882d7) (q (ReplayFast.packedGroup 6 0x3fe44c452f987e61a6c1fb89e3134a132c97c527ba4f604042dc92fb8f5a0f5293dc951005e18fc8e4514b87e6452c2db85c5134a0fdc4e891778c7a47228a5c46d08ce277c36289a4a19f1e8c4a8821506f20dec4b889971312171c3c483250ebe04d48dc85b70eae0fbc8e04ffb91a621240ec89a90ace0e3c4f380ad0c0a17744da85d70226168404280831ff2262409581df12e13fe61bb89971fef1e240af857f0aa1168697989bf071e279c26f84f10a0226d442b85dd07d10766056838f13ce076427584e9120a26fc4da88a90bb615841f4c8ef0c0907660568113010a022404181d925d625c410a8961026626240ef8845107e212445e91f311ee3fdc2ac85ff0b420fa27fbc38f13ce18141bb85d70bba265c4da878902be15d42a84609838616e20ecc0ad0226021404181d9071e279c0448083108a212445e88f70c1618242ac83e9937e170c9158515134a0fcc24640ad815a26a41f485590ac226d4274922b1fdb269436286cf13be27447f5c63b1fcf103c8e443e9815a26a41c789e70ec60fa43c9892b108245dc7f341d983b23f9e975897087d302b44d4875d071e279c4a88083010e0fa48a589bf0f464bec2eb85dd0c0226d47fc85c309d616e42db80570a220f84080802f1ff63fb47f3824d049e091c93d87571fd60e543c48ff7132e200c1ac8fd89ff704041f0805703d2125c05280e7038e11c416190ce9ff3021404480831ff615c47fc52fb815a26a4975897122ee20fc424917911ee4302975c139025a26241bd8960a2ef044c042808303bd452e1c789e7010a02242ed85a111ca22a44a288ef21834bac3034ff9a2963fe4860851503d216d48bb4ffb810a143c2e185d12182183608081c887d302b44d484bb0112020c1f9860d08aa112c02483e90a2a48ac2e185d1237a3fec07280a487d30fa427484348c1b0e3c4f380ad135215c44da85dd0b162584306837b1312489409c89708c1b0fcc05689a9071e279c042808911de22a430689050a2a170c97ac9bf25bb176c2d04905810a022426f84eb25b91836476917911de210405689a902260e3c4f380850106162c2b88961136a0dec2ee898902724bac0ec8970815b12ec089838f13ce0224043856725e626fc05688ef10ae241428085030e660fcc24389a523a2277c35686d90daa1c9c4f140ad8226159c97989bf015a18043068971244a258497a85010a0613844da83f309764be62bf92f78102115297ac38f13ce1d8c46488d122f224cc9758792a5e7021404492b525e3138c977c8e1119a1402306c56702260e3c4f38763010a021c306899f25e21e4c977892aa5e318042b392f1127e4baa978c085010e4bbe44688570a0238fe39a838c8c1b171c30082110ace044c1c789e70ec6070c0fb804f0c1a1e4c975893f10ae140428184df1c7e16f2975c211071e279c3b187b70f761c541d1926313c538fe24389a508d602844ef88c18d8e2602306c113071e279c3b18951125624a442b91790a02140c3dd84df074616f41cd8103066600bc2338487134902b62b38113071e279c0428083010e181c2eb85db0bba26fc4da84f1015a24ac420888d10ae077c28089710e6a171c1c6860d0b7102b62b38113071e279c3b180ad0022000405d808501061e4c46081df12e2171c2dc81c303d249ec71f92eb13a21a6c4f192ed8fd20f52975c7a30f6212ec3f489e3097a269420584a49183210c46685030e36121c32b84c307f6229c46052d784d23c0a96ac26924c94b4e3f487b0871f1f7c1c752cb826e146a963c63f0c7a00ba95ec5670a0213fc08983f3257307ec25282110976182a3bbc4cd094118360e1899e8b4b13ac2db438f8b4a277c1c789c70c1a26fc2e092ca8b4b0e3c4e3860d137e17042f585a511ce225404280870eee4b5448986f10b720e8c3e7838b0e8a267c1ca86b88eef0e3c4e3860d137e1704969460d8eee269430692d68eef18344f1838f138e1e7c2e592c68c1b0e3c4e3860d0de24bb44ef89a50b964b2a306c7770f3e1834974838f2572271a306c38f138e183439447778b4a23841c789c725d6172c2e489a51352138c97687cf0e8a1e043bb89b513ca157495e52ed8de21b144ef52eba5d61bc496589dea5d71e7c3e792e98e721ec24e0c21113814b2e3cf86c325954b9e39f87b0a5bb168c4df50b38df203322d2d0b325ba0e3c4e385a50e721d6c3e789d10de24b9636189dea5c7089c06652e1825a145a859c38f138e16a485952df86ee265a2d2c0850112175c2f585ed137e26d427285a4a5bb0e3c4e385a925a54b6e36589a4a5b3046c0ef52d78d96278a969d2d313c54b5639f90b2a5a71e7c963c6c925954afe36589a508d61b044ef50b38f3e1ec27f0c4370a2916a604280890b8217247ee438fa58e0e3c44988e50b5225c40418847010a489c0ee45a9810a02242e885c71fb90e3e96989d1258e0e3c04280870b5225c42e989a50d961b1436989e313be260431d86f10fa21ae41d182bd257d3f764df8edfa56a26a22d4d2c7071e254404280890106021c76f87d30fa2175c7ee883f23e616844df85a90b4e42cc7f08303255e0f4a7eec08501063f72969d2c7071e021404486cf0d861b244d289df13c617142e786f1137e26a43e892b511ce225476f52c7871e02140448087258e267c96889d10d9e1b0c36489a513be) (ReplayFast.packedGroup 6 0x178495a88e5128a218c3dd52f58b2a2582972c0ad13ca1d643d185c71ce14b7e303857d0bba26d293fc4eb24553b7e27585149ce31f943d84e59815a27944c0c759130138fe07484dc933f02b490089e493031f843d8474d8e8a19822d0c7530cc512363bd91ee815b02b43a689a9091a27442e78904815b02b43a689a90b42156424689d10a3a1024482c6cf134916863a689a90b4224ac24689d1015a0e3c4f387630f261a6c4f18905138e17242c187e709aa145c45e861f09d217e2482c5a1071e279c3a689a911de02b44cf89610b164bfc10888bd137e23762ed8606917b170c27585168e9b1684495848d13a20e3c4f387630d9e26943a68793130238fc32b89c7117a26d23a6c48d13a21b244f186cf134a1d344ef80850112020c2ac85670ad615744e38961136a172c766930f120a08444b889bf03ba237495a4e3f891a27442d0892b071e279c3b187931302271c4cf896101021a6c4f184cb0e9a277c49f80ad0afe4c0c0d384530bae176c2a190cf137d267e056837906f64c1245ec5a112560e3c4f387630f26177427088bd09fd260624689d10b4224ac1c789e70ec64b7a4a8c22f0fd618a2482c46b24fd1d3624686c313a1168624689d125ca22a424689d1071e279c04280890d9e26942d085a90b8a4bd44e345a1891a274436889810d9e26943a687a1115202b4044808312a226fc2d0890513521fa43d8875f1ce239644c480a1023625c2482c48d13a222a436789a5015a24124a8c38f13ce021404492b525ba26a44e3875d12a1241648284090a351d3624689d10d92278a246c0ad071e123449588a9133e271c2d48e3f134a1d343f389e31dbe26fc36089df263318ec235923326231adc1818708a6030fcc8e84edf810a022495a85a31352137c988474d815a123449588a9133e271c2d48e3f134a4b2404280890f461d344df84151dbd3f76275851a9c7f123449588a9133e271c2d4875b1c7d1d3604280890e9a1e8c28d8fdc9c7f1b1436589df13c61e844a8499fa6020fcc4cf89a50d8a38fa95cc0a125714c4e1938346933f4c041f9899f13021b1c71fd25b13bd267e044848d125622a404280ad262626a495a89bf0b8a24cc4798857111a2104043931912e2028498d92bd1c7e267a98cc0850106077c08d898904ee0d2a980c089091a24ac4548085015a4c4c4d492b5137e1e8c2b3892922f2215c3ad838f13ce13fc26f9319134a171498089df0f621b043f489e2a637171405081c303f14c062e287630c7611ac2db93010d6d4c6636286d313be260498bc63b262b09b43305313871e279c0428089120a4b744df85c3081e146a988c4150a354c2e14e863b060e1c2a981c38f13ce1d8c3db90c18daa23024cbc78906d923063f48724917b232442b917911de4304302448da606271c1c789e70ec6265c2ac8793261625842bf858b136a26a42ee84e11182022404183f3081613fc4d288cf1192215c45e917911de43042464997a606265a986c4e90a31265e4e380ad071e279c042808326164c344b08971010206ac0d38211261226241bb899703ba057c42489b511ee17742b08606a61b4c2c4b0822125fd4c0e9869302a61f088c97f530b815a4c2a986c0ad0b224c32981c0ad26064c364b0930b86f62624984c27106954c1e3f5861e9d9b1f9c76653059312485c4cb5303845e4bfa980c6d50bae1eda97fc0ad010206aa97ec4e90a2d23068e4863b13be199413688c0a5bf1e4c34d89e31ff71f9c7904ff98b0614520ecc4150cc502b608980850112020c05689c703b226fc96f81df12e24bf44cf8ff91126239495a8ffaa5fb1e942e687eb04521ec43ae875b1352274497986cf0d9215644d289e3099e18a297cc78925d7057c1b652df907e117c042808703b226fc04491f30b461cd41c6899f0f4a4ad44d4875d015a271c2d492b6a57f1fac93dc75f0f61452e15e839e9ff74bac4d441d9815a271c2e087a302260e3c4f38763010a020c0ec84df0e7e13ac27889a9136a157428088c911a623448bc845f109224cc0ef879312e23fe44cf8ffb0f721ec438787e713c5076605689c70b821e8c08981d90b6e16844e8875b257e278c4a8c7e70f61168636186cf229507662e087a30bd226d40ec899f0fd61ec404280870ebe1d744c489a9063a1574270838d0a02233444741d9871e279c2eb87630b4224fc3dd83a30f6e1b544a881d9073616cc1cc927b13020af415a89df019a1b1436089a513c6133c04d91a0a4f71b4436389d113be478631d86b6a297269423589de9ff70e8c2e087a303860e6c3a092b68b4317040428083108222340ef89711ff2267c0e185a09ff30214043838b07461fac11483d08b4325440ec839b073e0c0406692e323c207dc4d280970da626020ecc327065a4b7c4c440ad82260e3c4f38763010a020c04380ad03b226a42b392f3137e16847fc88ef11e223b4420888d10ae222c8bc85010a061e4c39a83f30cae077c1c68ffb13a225c44cf85d72392070c3dd875307460e6a7fcc113015a07644d485670b424bcc4df86050bae3fe44958841111a215c28087351ff5433e2e2846b0b6d3fee0428083010e077c1c68971133e18262e386089ff30e3c4f381d91352159c05686050bba26d42eb860b0422044c2d092f3137e1d8c3c990cf12c23fec28183f322964be44e8927b025e))) (q (ReplayFast.packedGroup 6 0xfbc3ab4193832605924cdc5b32379232e17982868e63015c20e851108a5168e085854302d5121610581588837106c240c0550cc507763b4939124be17b40ee9343077a320a0eed39124be3ab418485ed0fba1d9424089e103ba232c5a741dda722497c75683090eca12044f080cd268237241d185ed0fba1cc43b0872f03660e244478893119a211c47285a308ae07747f08d771382468469f41dd8eca278439785c90b9635dc0ee8d3e89034e4492f8ead13364d0418483a30bda1cc439786fb1b9a27ac9718b5303660e244478893119a211c47285a3273217242e58d7d1a860776242848103ba13fc108855922fa18829ccc45724be3ab418489eb019a17b43ee87610e5e3f846be89c11a8646862688625255e46824e0c485090207744e084fea5c7497c75683090df627ac2f687dd1197173497188ca93374e4492f8ead061217b43ee87692732266c3628c930b964e76066939b846213443125399a7224e5e1e0925ea6830e0c2e093910ec213c42f6838f0aee4d029cac6af27270fbc2385341a4be3ab418485ed0fba4d042a8930f25c64a327f0c5ed0fba15bc30f84e91fc215329c8c7650ece1da43b087dd195e36841e087d10e0226e4066938f84620f424b6c96d271e27fc08c8b20a71f045408d8a8492db28c457b8117185525a69c78969023225b29c7c117022a260a9c6ca0d011a27da8f6c321036647b29c5c7a50f614e2637a93878efe1f3a9c2c7650f254e0e27493818f121d5a9bfc43508a14df62c4922aa6f7173431253438f060f049a153798ec61e4a9bbc46b09454dd631c91c8a6e71e242a653718bb616729b7c0a105c54db62008413005d3b5e00e8ed6a6d7014c05553698ef215e29b3c03301214d963f2858d23dd3f5e3f28fd6a4d749ac039536381020a929b0c8c926bf23542975109822e4d1a784c77f1e1142263f4872a9faf16548f74fd3a1123f5c23d8fd2a11311fc2419088a107420c1aa9108a6bb1f941e845798fca1e5a246c5790919006600c8924a6b745e43dc53598e6e234427f535791a21cda9aac5d309414d4e1fb84fea5074a0c3ea53518b16145a9a7c0810afe10c4228534d8ea646e29a5c7851da14d262e4856f25f94d1e270855f0a014d163ba814f0abe045c29791e70a01220644088d2a6871f7c3e9489192122242950c4af25414d062f68622a67f176c2cf533d89e216f2403c8070a014cee48789408b031dec2c092008e5b1cb4399852c849b09341278756a6731eac3d38333266f1d5c127839ea66b22a4999c8ef0c0d3a8e25783dd08563a8c23253318c2a17da997c4b307ba19cc215532d88e211dc995c5c5071d4ca604484b111e94396097834a8bcb17f42f250e3a1ca456c30090e2a1cb17f430190e4a64f0e540e353258ed61ee2991c24105894b7e01592df22e604fa22ec45d12514c86216802ea61f019c987531f88fe11ec7e05293a526108a98ecfc902fa3ec298dc8b90b3d4c3e035854ea60703bc0738fc69d7b12a475e8428903b0b5440e4a0380aa050a40ec08f103a280a97ac685052d03e607a80f91f65208e02f8822a5e7016401752df8c861e1c3ab52db81360b8a835c4b70cda1092780c10702d5279e0ff8f0102ad27961ca91d693c70ee4196839893bf174c05081fa93a316543ce49c7845e0f524dfc35320d526d6270855b0a01267e270899e9353181c4d2c8f31289267e2ad87fb0a0226264668940834b16540d2497184d246e24b0c12b068d241609983468b53172495b45938b9214522c2c77d0ae71f843cb438f89e216e20a3c101038d05060a3801d028102b605689e50ae6164c3f18585071e271a2c9c573108e020c4828971010a077410888e50b0a0e3c4e385a91d9a18a44f184c925b516164238083120a25c404281dd03be02b44f2858525be271a1c7c847010a020c482897103be044c472838f13ce02244c492dd135222f44df4585920a25c405689e50b0a164c4d4811712c115ce2b989a9128a02b44f289b5133e1f844f186c10d921b2c4ef89d1134a4b9631d8e59881647224cfc0ad232a27924c4c90512e2021404181df0226046c4cf89890e920d1a4dac90512e202b44f280850106156472c89c70b2615e44b089b5022e13840ef91fd0a0139664828971015a27941c789e7010a020c72c81df03ba045c10887e512c216049814e59920a25c405689e51cb24b7e10a92f49cb3212447b8559015a27941c792df13cd15ce4828971015a27941c789e7010a020c72c85590b0a15cc2c689c7136a25842ee8215244a07747f6c84111dd396698785cf1fd9241648289c7015a27943f18d06920b4bcc97289bf015a27941c789e7010a022496e88e1119a4c6c4d484e3120a274472c87e113c61b044ef863b2392102c96d4e59815a27943ca91ef136a1d142ad91c907e613fa482ce590ba6241298dd2f30ba24c3e9878e5913a14c3e20793058a2a4bfe3a891c89cb31b2436189e313be1e8472c52f3a5ca26fc05689e5071e279c04280890ab21f9497f89c70bb64b7447288a9128a23bc303821125e626a42b99303936a218c3fd52f3871e279c2ed85590112021496e88a911de181c47088d9015a279427192f3260615f44da53038ab202b44f2838f13ce1db4297816f25e94bfe05689e525ca26fc3f2838f13ce021404482290af216144da89a90eda) (q (ReplayFast.packedGroup 6 0x261a397c5b5035a171423387a3054e115c168808b05ba125c249809f01365174397945f0f5627144c1928d19e6198c31587530e8a18e4a0182e906060bfc3eb83731122303c4b7884528e525be58b896f16822ce458486df074a1b0489f90852246451c255820d01c63cb2422d2d9108a20fc484845f0d5a441467a86df19f5303e6078d649123304462b8c5518ba300436f87bd11221ab2679d2cf19ee303c67986c3166d33ce96c883f0d86117c8828cf2a8d71b043618ddca59f314c3618c56938b27243618665138933de6b086c31ac9303e59d92cf19ed260e15a80cc8e5f517416e85b5035a1e8c3978983251a51ac3ad86630f621d4c3a2863928060c0c17f87d706e6303ca3894738fd21f943608ca306ee360aa38cca10fca0ddc6bf4c0f981e30bc6168c3517f61dac36f946f874a1ef4a36c9e90f7151aea2f87e928d327cc4f0545f879e51761809327004603324f9c6c10d8635ba4f0cd7d13731b246b649a798561b0c61749838f4607141cb8395057200bc03380691356260c36189a70eb6198c3d8874506e626543f2837713651cbe16e86650e5d25de36088f792ee27844f989b902361b7c2ee90488e5f022c0d682a728be51740148023038a0b3c41d830328121cbc36086c3168e4b3c680472fa8120f3410883cf0fca518ca33856702364b64421883f1092222c466845f11ee1404305872f0e6a1e4c1c6871b1a195176a2e87e928ca071aa33cb450d922d4aa32c2b513a60332967c11b063a4b3c0ef54639c221b246fd49d98db617745e449d393a61b0436189d893a7274c36489eaa8c30c0c383545fa8be008c41d83cf0fd25162a2fd45d0fd2264401782b3019926464c586c11321517699383cea8b7222c9bc5459a70631843608c62a7071b243618c70930f261c361898a811f0bbc04751c184de470216bc20705ad02de06e80b69e3b03fc78e4e6981ba39a27fbc4f11fed3ace0718eb28bcb12ac2f24ebd81ba3af2954c2f525514a1625b92848bc703542f14dd185da3742718c0db1c613f861048fe0a6ef17149bb53458eba4e0a952c4e12689189e1058626a5474a949514f238fce3c8a156c2f50559389e0708e26a8af037c677493d896624f249cc4af127122b610788ac926b018c49a4ff98b923fe2a27c5c7289d51062e19440a797174c9e552f5860e4bd2492c05f124924563f18914a8671f7ca19448d8fc612329c4c7db2711477e35891dea30f0bfc8c35449a892514c053545588e611c427583e10a35514e0108470a8a319cc32f544f838616eaa26c1c30b721d541cf544b810a021c882544981920b240168470a88f0c0c0665445897a1812a21c74907314dee114937aa883070ca07543f8e92245aa1ec32d06d550ee08c9346a8734dcc40154378ae21452a1ac3bd0fa150ce1e081b6a8630e8c0db542f8afe153a038c0710002004494948558f022152a16c8f50022108aa15c327073550a61ec8426a48305a492081aaa84f03a40544f9786061acc382465f9f2e197a465c23b119550963c084f10bde1532a11c7dd0fa5508602a814499fb1a6c34c8cfca83f1a6c34c8df0a83b5074a0f86cb0d9234d2a0fd41d1bf21b3c6a1541d8d821b143618d36a8372ebc3668d7ca833172428b54178ee21d9c3b68e0e9e83061c7a05415957e29e41fb8a8aa827046c4cf481980662062a08c60309890b1e06180c105020b1c0ab529181ca4a42a07c4eb0b715036322802e97931d8c5e487b6a817294c51d837715ad50263f48728a80f0e7c1e451d5848e4752a02c2f906a220c2a01c24d0eae1ad416754018b6617d29ffc64708d21ada9fec03501b638ba9fdc68d0d120d9c3c2816aa7f308fc14b53f7857a0b82808c2210fbe0f422aac71f0aa93d367a6817b20214fd62af85630aca35a29f9d2b70465468633991a0a7e3174c0fd53ef8b9e146a9f6c4e309fd4fae2d981c8a7d308342948152a7a3082c9e8530f8b8a12824ddd30f13754f9e8e493e58ea2146a9f1c67105da037c958842b0022005c9cf53e186b224829efc7b30e1a032c03286670db61c247a853dd846e0a029edc06b00ce1d443a28556a7b308ec71e4beb85e62faa7d0c17903fe087279fcfa109063cfa9a0c1c326814f5e4578eb123523ae40068152a7ab18e433053d38ea21d142a953d185f23a4a348c7e927151a3634887450d1906c601981b0a79f1d8c3db53cd88d61ada9e5c0a109494f2619f865c9f2f005c0028f96a78f044c9e2c21103414f0e1d1899ea783171493d53b780ce01949db53bf89c213fa94ac3d925294ef671d8310a77705fc7aa53b7a76a4edc0c193b982ee3d029dbc067276a01947a1cf5502e63d0a9dac189030a05ec80253b3850e0b1c0ac53b180d2019415153af928a23cc30253ad8efa15e29d5c3bd07a54ea62e387b08b4309dc2d091b8a74f243c47853a580d601a49d1c6390d1d479e27093a323ce476a9d1c119136939a640788af1cd2108a9d0c6b30d6a1a2294fc201253d4e7e1768e3c855705ec155465f8cbe0a0a9ccc7510eaa09429c8c2cf26830cb41cd52e38b8e07ea8d0c2fb0505398e73188c29d3b0c1474e4b8f892e20761f0846e903708045c741b78f061f42047c38505aa023c0db800300262072047c83d017a21ac40d82ad000a023a7f0c59b03792076175881c9b93039c0f280a29383) (ReplayFast.packedGroup 6 0x4b4a01fc5c5007e16e439f875109f2006c4028e1912e526be36b8d7a92e727c4a344841935e30ba402c03f003625fc2e285b909f21d543a887470e7e0e3c23387a3100a27ac70e8e19108225ca679c6330dbe1ab24b9d2b70d8625cc1d18cf30d8234041d2836b19a138962ee86068d471a8c3db4e1d9c32387270fc2410cc538764f894589c331fa44dc49eb8b8a16e439f91ac9397046c4da499189a620ea402c03f003617142dc84f90ea21d1c39f84df071e20144c889cb0b8a1e8c95b89ea96332344499937893d71fa43f289eb13e3119c420c72f108226da4f5d46112fe1a2c4f88b190eda27ac08d8e1d11a2387ca31941f1a1a0c7470c49eb9676156c4f54e1f9266518c2ae93789c3b26d4280855d1bd138666f38df91c0a26d4598c62d26ad27c66d386c91b31272e39f89b98b8a1e8c3d849b7859e26ae065802e900b13e43a8873f0b8a119c3d187b10fd2201412089d928b1264639f88f78b8a46b2420c24113b1006e2e285b909f21d543a887470e7e0e3c3d1839b0f62006c95b884091231b0c67b484185720ad43f487df28c21fa4233889111ee27cc3978841005d23de6be89ab005e1cbc4dc48918fd21f7c1d18467112225cc3978145005e01a403586930d8223dc4e549738d8651ac4b5897302361b045a34973933e33ca4b5c6c30d82366a448c3a312d600bc04f83cb112203324b5c9c913e226ac4b99413136d006e3d185c50b721cfc3d8875507360ae415a84f9071e006a402c991005e1cbca2c401b88ce0f2c1dc816b100a006c4b54a7f92861ee2402c145005e01949db880492d7033404f889185ce012c26680f08e5f106413c86628b6b132c205844e807f00fc0d7c7eb0b6a29fc4b588910f461714946897f0e5e25a4a2e81af28c22cc495b4cfb89921892598c7410e720dcc5984b4d96b2046c6c14b318eb62cc4361809119e62d3408d89f299e71b047004b318eb6519c58c8b31169a046c4dc4b4d9cf239ac3da8e7a9663343466f8d7d074a046c7354b199bfa1b247094a7f8f4617143d8939b13063c843ad89d2908b1b6c992472f899e071c01482cf06061ca20d7c7d5060606ba2daca7f0b8a119c3d181c505721ec44228983005e134404d8b16807f1cbc2da803f0fae4a344b4897f28ba2c643f487e516621b046f5837706d2331a598cde906ee0da46624b1998ae1fa44f3c6c118b11f5e23389e70fae27243f486c113952c5e252805905cd279e23387e928d60ae40e289c9005e09ac17349d98816198a4cacddb0d92379a4bbc3771985243602f89e68b6b1cbc2da8467007e2c5c2478721251a25fc4bb890d09964dd44ca8f97086a1f943ef89d90d8236146bb8d531b06177436f917522b2444c4eec671179127666be8d7f1b0235d46a88699138b15844ec49af8d8230c2486c9770e4225a4a2e928d162e123c2da81ad121a132c3f289950fbe26bc4ee9375138a1b045988b4f16322d6c27094170c660c7436f85dd121e25043db49dd8ace156c3608dac935f4dd44d789dd13d72d4c5aa8b57169a2cbc2ee86990db62f224eec9af138b12ec08d83cd042227124cac99513771d148e449af8ab2159c2ad8da9233e47224aac559240124364bb872112d251744bf928d162e123c0d682a708ae132c9ba89550fbe1b0463c8c1718d61b7c31986ad121a22543de83691811255694681ad182a31c463487e518e6159c3b286990f2624ac446895492ef1c844b4945d162e132ca34897f054e51644bb897f251a1b0c3f286c11bfe0ddc1b48cd092ef4a340d6946702361f94a318567135e1b244bb49af86ee0da466749779bf2343418e838d111e21f446683410cb6140a4aac38d06420da46034721962e119c67987d709961c844d588418d8226ba402c1a112a91f5e15c81c5005e09e4173472199e60e5458b848f097606b426584cd26ea260c7cb801b11222644390937504da198c3a293db0fae25da390c06900ce27ac4b989dd02361f944dd89ef0d324e143ef892b126224a44f88841100a45e436d93df03b61c84992901727c240aa67bc6c11bfd33ce58b84cb099a51924ddc5590ace156c4dd4b17962e25a4a2e8cf299eb08441e64cf392fe0f3411980810545303e4f7837713312c5e60782b9072a07142e284a508ce103401787df162e1f943ef80c700d601a403383cd06d208cca17878a981f1e8c3d583970b6a1d5c15c81c50b8a1294233840b081a192c01787df162f01ac03487e928c21a3201fc03f14ff25a4a2f49c58c163fb40ed49b38afe02040d149959ce6155a4bdc7d50fa61dfc7cb496f887a1a324b5c01d038d25a606482cf0052071a448c101028920662b08a7e807f1cbc2e284670f460b440e28397072a0ae43d8803f130600bc06bc4cd081a1292048c6c100b71b0c5a3403f8eb61ce43ac84790036019c034814506e6035c247898712de01ac034806500b61d6440c803f023625ec1bb896a807f39e47358e6d1cce39bc70e820f007e0be425a80d10121206603480671ca638d471c8e4702360d644b540d780d601a4033806500b61d6423c88451122035c4b48819023625be4d9837713292066034806700ca20644b58e2b1c4a0d6470f40d79cf239d47358e671c3a12ac06b820f05f24d9a448ce531c3238d472a8e5d1cc238e4723820f02e2037425a80f50a520be441148458eb6))))) (q (q (q (ReplayFast.packedGroup 6 0xf8476949c99d8207224d3c5dd1b0d22e61bb8cd09073173c204922b0a36162c09e438b8ef616048dd92150a9a153c27a8162807f00fc1c585d3014220e445c49078142174c45ccec1039a07e40fb82211af5225611089de87d322a41f441bb8142174c3f482e708ee06ec01583d30442280c420c1cd03f120e61c5803f1cda134641c84d1056a02844bd884122b227ca420c0a11d0621048ac80a108ae305436186c11bba2644700483989a202848ac87a50ba627c444844d189a2225415c82b50142174c741845712f6210438388391afa35746c08d650ec6176c6ba8d6d0d36269c544856d11721e4a41cc0a122b20284741884108ae241c41c837b13922acc4d3c22113be04a408e802f07c23a349e5483989c6159c4c889a71c2637f4920869b1c121e4c3b0876919c60cb41dc8838920f36fc3648dcc912b1e942e9897b120e22544f88d7e912b0ad415c91bb11291f8e3ac87e30f61225627187a50ba6115c4f88e1113de38544208de90bb639ac47088e5115223344a288ef228e381c44a89ef0ab215a42ad8acf1b520884a17878513be05742a6812912e713cc01749078ba627c46e74027856a009a45cc92b126622a447992dd0c0e06b410881f6912b181c28082110226277a420c5d30fd64e72013c477004e0f8473f93ca843f087c0a144d1856a0a9c22b897313d631a42688841112a47ac3608c6b120e31e2268c7072376115c4c588b908164f2c26880cc917327848f888b898d3174c3d28afb8eb64b4a4f0cc4b13c230ba4f5c5d325a225ca4d3c5d3125624cc42b88f32579264627185d31cd6238445488cd11de4af24c3c9450f6d25ce4c382b5132225cc4d3945893c331cc63a85d318ae39742b38e6b25d20fcc454811311de4ae24d3c0a10ba6502424789ea92e71c1c23b83e112e526464c385d308ee0f849e594590f4a264471548cf8fbe1f3a1c5c03f119e0a9c22b838b134e278463488e70d861b046b78b4715f63402634c8e7182b1b0c3608dc093c300fc467838b134e30544f088e728cd27864d382a708ae239c63481b3220a224c47292b513c131a668686c919fd305601f88cf134e373436488e71b7d269e4d384cb28112bee0d992b523ee44124d3c3031d150e2e01f88cf11ce0e2a349c77f0d25239e23b88e387de0f848e448958d823132356c24f048219821c5c97f054e115c4d393b728b21ab457d86c31826312457b8c6703664ad447188e712122254679838b071a1ef462f83a30632300c3c3836a95f7516460a8c4b15f631a40d988e7112a0e2c1d18e1898d3305462593df15f51ab63ed938918d21b0c6098c6518922bdc62f81b309c618cc3b292b511c2238c473890f1212225419086ad0716300c36a943098d330546308c7318962bec63481b309c618b434b8765256a2384473888b121e22549c2831906420e2c2ae856b180e0e8c61f8a350f064baa9dbd3b728b14f7e0d992b4a76f1f847904d758bb647ac6ba86db0d3245aa9b3c4f5005d233e96788cea4831a649c24a7f8f0a1a22485c7510e8a1532483c76b0dbe33cc4838909074629fa483c4e30c661dac67989071216243c472831924824ad28f5c40b26e939d610b8e849ca718e43444cfb8db61a648bd4b5786da041c0e44b5587e64dd25a9c63323d52cd639a8500965f45b48fa89b4919f39d473682b5007e46ec22b897b00b61c1c3f5805b0b961e948c287b10e821ce439e9459125a0246360889113e60a9c467809092d70ee49c848cf82361b0c4b58e011b82138c28088cf121233cc3448df292d715642ae854d12d524b64f091850b962d4ca318b55166a2d5c5a284e30d362cbc9bc892b10ae1404496822f19f52cbe2ac855d0a9a2cba5aad18502362d54729876309c61b249b38501119223448bc91f312664ad49bc81ad0e1e0e6c1d187b8a6cf15642ae854d1b31394e3648dfc96ab1b246df4b539b9a2d4c70884e316aa140446491f3256a06b41bb839b0772337a5aac5590aba15346d3405ba8b22d544f9946b0d82016c08d88910d86159c700919f1b812d564f0899526ce4edc59a8b5716aa394c5a253b782361b24a318dbf25d237f29b3ce131b9a2d4c70892e99cd6138c2b392ee9ca71d8c2b3869b1ca525ee3ef83bd12f54b3e205918aa54f0e8c920c1ad073547c631c8e7aa33f4bc4735518b84da19928acc26d05cd22e662b8c7118ea30bc6258c690bb639ac45c91478ed61b6c3db51138bb2479a73cce791af939d63f28e74a10b0a5c151502b8ef615f42a64e75807e1d643d287b1092239d273dc7790d1139e636d8d7496a72d4c08d8d7c9ceb11dc1f0802723760f3c1ea883b01d6113a739c6d90dbe35da738c11b02322822737c6d90dbe31aa736c03f136d394e3c984e31ca539ae27193709ccf00bc19a8e6189ea1d5a72ecc4b18ae31cc63a84e30ace4dc48fa84fe9cab03fc1b74e53a3e24dc270ec7e11c3a260243ec87d11c1391e26792a69c731f9c3124e2b8fb64ba43e949b7856a1fa423b802707c226dc4f58e1d89221caa70cc7e9079d27ae73f84a4936f026c066403f84ae00fa159d2410351095e4f580a108ce095c17382b31c3207044db4e19814217140fc81f70b72088427c8d7b94060b9a4dbc26b136d27c63ac8e7093d702842e281c303ee16e43aa918b07960e6a4b9c4cb279520160e185b90e7e) (q (ReplayFast.packedGroup 6 0x4af270fc63f1c3d26463b184e308ae39ac974899111c20cf424b890f0c56472295ec4570fd24b6495e937b17de1b446fd537ba6f6376c3688bd2a6f71d8c73585db0ace2394454894511de34ce3db8d330c094af65e586d11b7d38e671c81bb0eb211cc95e84910d214af63f0872a9fc71e948c44e47a57a4dec7234e3983763f8c71c93898eb61f9c9c585cb08e538e60dd8fe3257a40ac4b585cb1c7208a47234fe38376239c7f152678dbe1dac3db4fe3837640ac9338d871fc61b0c7f24fe388ae1b0c7f186a325731b1c5e846a389c61d8c73585db25d2239419e89450d461cda7f1c6c7178d3b4e1dc8979852625e26d4c0e11035009e013936e965f0204229438b8376239c8158ed30376073c6d4811b1fc625d472392b90da2115c5e58bd3165e0e2c5de52b9a572376a975c02d05914ae66df8457165e36641c5c57d07153f8e6d4811b039e115c96c8fe31c8e25d27f1cfe325721b445f752b98da24ae27f1cfe31bf54b666fe86d117e14b4e3688b6ea57b133c23952b997964ba45e9502b8376006e00d84729fc736fc9748dda9da73b4c0e781bb1fbe006c7238fe311ce1b1c3f4811b08ae1b0c8158fe49fc7073c72388e71fc5391e3f48e469fc7115c93386c71fc54a062b38cc29fc7046c3618fe2a4cf1b1c3618be2a0572f1c5e88b2f0f2a2ee27f2c6c717c13f8e5e392e917a13f7e0dd84729dd3045c51d4e4788ee00842e58e472736028a769c1bb08e6006c4738d869d830ef40d74ea1920622c2745c32d13c60ee43be91d506d53a062ee87b69cff0c6c3b987f89cdf499c8e44de98d8630aa69ac6c31ae126b61dc8e188faf1b0c5d7421f8fc21c8a0ddc1bb0fae26b42e285ad043d02662e285ad038627542dc87510eaa249c1cd8663060210641648099004a20ea10fc5c50f4a102c10f91c90cca070c607c753124d16d63c3836e843f102c26584a523920c2c3a985b500d61d6c20584a5239219943a8874500a24a0204cc09903ee087c0fc49ad8fae06ec6f489ad0b8a303c69a86d11cdb1e944c08bee9a6b1e944c08dfa981f34d43f4878d181e0ddc1bd8a4d07aa0f3c1158e5d8776033259acb35068138261bb8cce935b06ec3eb8e090d86171436389ac9c1306ec6f48e090d861b1c715c377170138260dd8d350fad37a66c38da996de1b446304d878d861b1c5b54d358b8a34d26bdd1d5287934d64f183b90d22475439c943c8e47132c39140d7812a035a699c4bb0daa1c8a679c05101552c5e117862293db1d242bc49d58b8e51324e9c377170527061f689c093931b143638ba493631f8439149ad8f4a27c45f049a38aba159c6c649a18d8e1b145b0494f929e514ca2481c303ee07e411081428faf06ec3eb898d92d625d24c1c32d07720e6a4bcc787287925d64ba86d10d9e2e824bacbdd0da634d24b5c6c30d8e1b145ce494f805611c24a6cb6f0da630824a5c051014916ae149868e8377006c0dd85ab0fd20b841718051014a03a4395494984da0b82497c6c50d8634e2496c2a5100b4a4417345ab8b56006c3ebc8e308e11ee69b691c88b5b13e40e285b88b5724b43f485ab125e20122d5c5ab00361f5c36186cf0fd235144848377192116ae3eb87e9003612640dd87a50b5a35b45a2811b1212333c1bb8dfb13e224bc2e085ab1dfa376c4a4887f11a21ee24a4c31b0682094c173929105451ee64da902b1b3116b649687e905720ad400d87a508ae25244f885ad12d624bc3628d3b191a34cc3b787b892931f5c00d86c50fd234e44848377191924261dc83ce8f730a9c36f8cf31212250c3dc492d8fd21e941de8e2b0fa616b4a1f47d780361f5a3dcc7b9120f0e8c1e748059d421c923ebc7d70d861b3c61047e3878a1e0c3e947d7983e1b1463047219bbe156c6ce44d187221d5a24cc3e708e1095e1f0844c83771e942e38804835f510c3e9403f8f4a1fa417184990f6211dc3a0802b03920e7a00dc01b007d016e04f82e2807f1fa417184930e55006e01f801b120e016c01f84d10035016e01f801b037600fc013801a807f095c00dc01b11ce016a00dc05b0b8a1e8c01f801b0fc62bec390892d035e1f5a496c6c112f106be042808325b220fc360845f2896268a02dc03f00361f8c0d784cb00b51f8e0428083131a25d44d689a125b24b34a25405b807e422402d81af8d861b044ed405b93da1b244ea401b8036016c3d280918eb63ba200dc05b003646ec15a803f08ae06bc4bd87070f4a3ba439f87410b961e943f18ee90fd61ce439e892d01225162496c92d131906be02d89b7003706bc00d494788ee0fbc8e4405ba59e016a3ebc6c113611c86360899280b71f5c24887a5099627c4390845712f6016a3ebc721056a1e9401f80850106115c4db897b0e0e016c4f884990fae3f8c7f28fdf0e3227b436189da8faf2724390c2b90f4a00fc042808308ce171400d81c50fae1d6c3d8872105ba125c04f8663005e4f6c4a4894f1296251c4a6811b03be47f44da47d780362c5c2498721072a35ec4e98e8113051c8600d87210fad2c5e00d81c50b8a119c15c8d8713a600bc04f8b169b0f006c6bdc3951c3135d6a1c854e9acb1e7c3c087569a1b24ac454916c99ff45b45514c73824a00ba634ce6f22f530562c58514981b28ec1bc8c0c9513269491249f386f62b0a4f5c60723961e4a4f0c5150a2e) (ReplayFast.packedGroup 6 0x2d4c5d051138bba451a5a9c7e528364dec0d69369275a2fc45cc949129261b1c99f84e30ede0c6c5a98b9e9aaf34446448a6b09ca17648ed4d239a46444c53b4d27960e349c8c08d56a9431b046c2549b8826198aa4ac0990fca506c697537b8fc24f6c3a48796914b102c24e4099813222941b94e3986ee337a607c3bd1c71253e9b68662914b070c2e380cb23924f6c200875508e216f23f6c1c30b8e253c2dd437381320dcc4a647e383ce4bb2352c4bb0bae1812199d3db181e0ccc19a936c86e702644e48099173202641b9949a8d471fb445283fa86e734bc35194950eb60dcc9bd87e317411a8ea4a856709c60cb43518bf10bb64f6c0d6933f11c222a446688ef09fe121c30246a3865a52845f885db0d461a949ed93cf035a24fca51c8a9267d528619685671a8e176c9ed81ad267e22a447786070422523aa4fc43114fd527611092eca9331e1ca4c549b98e65242a4cc4310d1d525e3c09472a92b0ddca49d4930da61b145c1549399221b1c5bc5491a9221b4c3628baea92334643638b949a87032c6a1494d93422532a3dc4e30b3d519e0fa81f901ce029a8c0c4e323011f8e3c183c5065a1e943ed87e3036e477c2f885410ead510e8fa933ea7b7032c49386609733510c36286c717314cfe271933e9a5f34bc36286c7173534be69786d317a546461398664935718fc31e947a8133506c3ef80990f8b032c72c40998132070c4d587c51cb126ae2e98021013a10648f247c5838618fc31e93db28f51206401919081971d4c31f8d348133506c2e98c730196070c04c94670f8a0e6c3aa8753066a16f44d5809d083212040fc5467819631cc2fb80988197102c06542bfa8ee0e62012c02504a20afc06654398bba479a625c06700ca069a065d41b0fbe174c63991eb22ee479404e80cb1896278c2cb878b292201949bf4c4ba2ee174c8f28c4b23d60884a1c878b2922519c0328067034207a48e487531a6952462e991e518960274a33947aa91f0ee41e64cdd8ec61da43b28cdc91c70ee40b283688197238c06582bf28f5312e3a8875509f6198c0df8926980f1764a2f860508b623c446c8c0687d32c1c2ec83e8980f30fc51a8c07189613948ed4c4b9896176461f548d8d1e1a24a45c2910e0d522609c8346988b521c62885d91889521e2ee85db186d52161d183cca7b717d49ed5483a90628bc2b28c38a90715b42b08a2aa90334d40fa81f9003e089405349e793ce315aa3fcf01034151f6a3b839aa8f751dc0179479837e34d2a3bc333066a00ba71cce39073550fea1f9472a7571f7c9d5533988b6517a8f2c477094538e63a487df077a47941ce83030fa126ae0e1941b08ce1f043e29339135647921b9c32d078a1e0c71c8372a8eb0e648ef8756a8e71f7c1de87d2a8e30ddc1bd8a4ca8d70f8423854698db24f3a9c4c3772711519e3ad87a5066618fc3ab543789d21744a1b4bf197e21b143638ba697e32fc43698d469b9b373436386c117e951962749436a8bf17641f4916ca7cf0deca054c73881e31ca91dd3af0f6d31ce2e893e7026e31ca760cec10d8e48ea4e4c9c917de1b4c6a24c73a76231cc8e454038b121e725d0cba10d8e500aa2ec6c70d822e12a29c5dd0ac24ebc9e7544d8ba204b42c5851ca8971e1c14986390d1551261bb8cbca8872f2c3698d28a87b0ee4a1e4c738ba21d4431f863d18e6146a607d1c9181e1992a20c6c10d8e2f52a1cc983077207941e65431881e4dd2a0dc75b1fc5500e36086c517454f7e1bb8b84a76f0ddc660539d8bba15845e4539b85321a329c4c37b148d3f7e1968fde9af70ee44f187891af54dee19683c5073127562ac879a93230c2c227494784e6198a00dc01b12f6251c4c8894f8b8e275404c894e9323006c4c88ba10eb61e942e987b10fca3b0670886cd17dd373670986cd17e1264600d89471d8237345d0941b0d9a2f2c4c88bf09b9b35f46e68e1313222e826a1c9270cc530562ee9224928f006c5ee840f128e51042e185ad1a86170c275851b182a514c09e52eb87720f426a1c4eb082a20e447386649743350c36586cd1741350e6a186d317d94a9e46c88e09d83379c3668bd2928f006c4a38bdc92f725ec3ef8ec097bb4a9c36686c917b94af61789246a54f37e43688bec928f11cc20a8946a39b078c0e451c386f628724d3c5db134d40ae275937c9fbf35ec1cc4e838bc2176c6ca4e39a3aa0e6269ac39f23860e6a00dcd351c72006a723c37b149138e62398e1f8eba173c3484e1d8bc236326f4c753073134d600d875d0b861a42686c37519292d16479860695d318fc1308660936f1e143ab48e78b8613ac02c81bb80aa146a00dc1bb11ce006a013d2a72439006e00d80271ada40ac3688bae804f3f7c01387a51c39009e0dd88e7004d238e70f82c888eb238c23a402780363f7c5a28d3503761fa4013801b136e11dc016802b15d20eec1818399073a1d047f181c895d30b244f18ae8936f06ec3f48e832812134c066803f87760f3a013c027136e00fa5a2c01b1bd12ba61bb86c319390e2e8e69378835f0cb41d0401b871606ec00d87db077a1f540d786f925d611da4bacd0d0f251f9e1bc8a30871706ec47381bb1c721f9c3f08759071640ac4ba8ae90da22d124bacfe308e51f9e0dd92bd271238e495e81bb20561f9c7238974a57b38e40dd902b11ce))) (q (ReplayFast.packedGroup 6 0x26043eb80251bf634646fe8d6d0c1236fc6948c6106f61fb455e46098c12070c4c14609803626043eb80251bf634646fe8d6d199e1824723cdbf1a5225aa3f6c22125da2732304c0250fae006c6678d19130237ec30487550fda25ae1bb8c60804b006c012874112d5009600d908f0049361e2b091c2804b39b46bd8edd0fae006c0128d868fcf1f9c7238c028fcf0ddc3f340259cda009468c8fe49cdb006c78389e323aa50f439c896b92d6174c7364f0780361f5c76e8f071b0f1b1c7158d86a30332dc1bb8c489e0f34647838fe580361f5c76e8961230247747f283791a522a128eec3791585470e2b68a949a9f15846a75181993a32dc6948cd49fcb32dc1bc8aa29dbb006c3eb89811fc9303e1ba8ac093a704b49a847d78fae0cb460786c31dba1b444e94edd8fae1b0c19392d29afb1e143ab89958c865032471c4091db91f5e47187d70036303c36189950fd20dec1bb8ab3198a08849754c578c8a0a3434748e3981e1f5c3618c5711c62584662837915652fb60e1839a804f17840134bcb8806146a5d7c85b0a5d1f5e60787d70ac215b42b386c30da22ef450e920b175d1cd639a859e8faf1f5c5e58c0f0d8635f42ed91810da2470c9058221175e138c01393790d364bb45f651c38da2470a8c0c5db0da22ef4272802726f21a6c1bd8bed293a28723ebc7d70d864b4a013c92b125222a48bc80270b3d3a160708e849fbf0de451b4bcb8fae303c5e58fdf004a1b0c1bb8d7b1975438e3f48f209fbf00947ef508f8eba17447364bcb9e0e2f2a7efc6d116cd3c1e00d85c71a32182439f8e6c9d7b15842b38ba89d174d7c49440258386249c69a839f23aa00923ebd489181e35f43eb8d290fda238c4b086c3154e0de465d4e6d8d22273270dc57125f91f8e27287e29c27097c137802e9b571e1c1498643085e1a3a6becd1900361b0c96c4c0f9302006c6078d229aaf0c6c3b7890e804b070c1cf824f005a171c27885bd004a47742384a358f124882471c32712c228d44714d518da21b0c5f748e393c60ee48ea8fdf0f12238a6a3c7e91fc5349e1bb8c3a9a472f843638dfa9a330ef463fc7df079d31d60408450987f1f6c37a8724985f038c38c82f11e592f2e36886c31795303e00d89cd131a1b4436185d31cd9301e26c87268faf1b443eb4bff8ad6157454947e38eea053c2ec87e297e31dd418d873697bb13943f1c7e30b3d2ed695c8dda973310c43464b538eda13942f0931b0f7528d60149478813b02749f849ef95160dd465149ed86ea2ab24c0c01b0f4a27344c0898c935326a43dd49818ba626024f3c77b0afa3c1a4e6cbdd0d821b1c3618bde9387176c2ee8d889357176c5da49858bb6177454848df8dbe386a46bc7a5266e34d2304c5f70c111fb60e189ec8fc74a9c29747c587d610d22c0c5f50aa10cd63d29474834b13849b040cb8a523af204cc7750a5d006e00d81c30f8a1f8c00d88d718e61fb404c81c30196171c3ad87a50bee1dec2c084f10eae16f419a81a491af070c60747e3803611d60e18bf08037006c23a91c7013111d600d83bd2576237c1b9c30306671f7c941427b89e610b41f8426782de181a00dc01b0f1a26aa0f5c32712c1006e00d81eb04ce268462b426783d609eca0d87e506e627bc133427b83d60ccc1b989ef04f50cce5cc8c73003611d43f08795276209ec63a8c2f187e0ccc2ad81ad29461e5a23acc73003611d46108c2f18e212f43f28e8b13a21e5451a8c3f0ad2301a23acc73064e483c23a8d811a8e384c56884bd0ad21f943ca91b91b56235c4934475864e31cc23a87e31a3212f43f2879523721e746a889270ab2235e0d683e88fc70c9c27191b9068e1e7449381130ab206b4a21850088eb176c90783271afa2b3427185691a461f9474588d70f2a337c8ed8da683d7006c0f584751342311a23ac1eb08ea506c3f283731386099a23ac1eb135631cc00d87a51342309c60d8c51130a11d462689810fc60cca3cbc8ef127e2d4a23ac6d9097a1f9474589d10f2a2ffc51694870ede15a491d41eb83d611d43cb8373139a099a3cbc7e5283511d60f589ab0036268460e8c5d08b61f9474589d10f2a30045178c3913ce17cc2f0814f08ea1e5c9bd41eb83d6506c3f289aa83d707ac4d5c37313430c9c40441eb803631cc3f289d10f2a07ac4d047979e02423a0f5ce8b0fca1e94193879723720d1c3ce8761124e044c0f18559035a07ac1e88981074626ac69388e1119a481ca5049ab8bb61eec49f89411152348c46c92dd08b6355a13dc32704f626ac19991c90cc206fc63f4d4384e2198a699c4f30ead099e19393db037e09ec4d591c90cc210141334d298bb6138c193856703ce23844a0933f243a06b41d1942a83cf23340f34d2389c6215c45484ff267e0fcc0d68d4283cf079c2804bf1864e27b64938f0284f704d413d834883cf044c1a3401b98e60ce404c87e52836006c0e185c713da34d4a40801f005227440a141a588e200840a1946680370ce404c91c7034a31cc19c80990fca506c9d694950eb6348c3ca85f300361b4c5d08bf117325244a49938b177a4dec2ed81e70ab6479c0d683e9143a11f42ca90e29a471b140d24b538eda177469941a598e60ce404c9495238e1f94a0d93ad0eb62d4c68c8c911a522e849c5937b03d6079c3ca8d231e0206925a9c7e52836) (q (ReplayFast.packedGroup 6 0x531e1908388a7730ddc51b418383064ee2804d009298e3d12aaac87528ad4ee610893b52771554e1b083cca48b0bc49228eb291333efc7d88fb31f7222647dd5551805a00ac19b83e4aa9f1aac2f1554d85d60c52aa5ca2f1456177451d5549820e0592aa3c3e7086955161928055068d550e95884252a83004400b8e3caa7f12e42568604aa7b11ac956553b8b8217ac2dc553981fe059aa6ec22f29b954de0af81a8a77b036c9de8072aa6b1764303552f85260a82a95c4a70985539603f8452a727016413e534d84e24d3299dd361005e047c1a351dd8d1a10fc1514ba98102539259fc64308661a3a58cc4e10aba2c642804b3d8266162c28c494f901209c41958329129d2ce63a893930b792c2699d87ba95eb1d543a4855092872ea48ee474d8e9a250c57a8271166e09a43688ae493fb0a4c1b449438e9a250c59e8b39167e1614584837513a227f259cc7e927620ddc584932516721caa992c3bf24331fa459dd3b124321caa59cc3cd08b20a3ca9549438d922cdc13686cd15c91d363a68b3712861b2459e4943a7621fa43958725053a0a9418380ed01991d36a978b3f0ec61ecc9d8930b167a2cec3a68ae90cc2199431587530c7218ec31e880916721c0c57a869922060ddc19f8b092096015c01780ff06de0db413f83a30cee4c9447e8942aa5f54bc59b874d0af154be3648b3d0fca54bc3954b3b8db24b0c59d553384e24992a98c46d0b6d54be3ce844905494c2e3f493d50e4a4c2c330552d89ea154aa95c369079a46741515529a6d24eb4a93cefd0539549611083ccaa47038c2559246a7831e8c9e0552180b252b271fc4931c7d47de8fb859eaa3f37ec6a2c6cf1a89547616082b500353b260718ec89c9b0174726551b86aa3a9aa8cc4b52491545e076951580ca0332a89c2ff0199544625783dd0845093e16582c5049e1adaa87c10727d5476610691d8aa1b1acca305009830205d4804550ba1b2434c294905aaa1318ec35c55078de21c92a82c6f10d71503e2e1940eaa07203c71744e78c824b1207ac0f509ce14baa80c4570d6d4b862e892e0960f06cc58349d38ba2274a07ec0fd01ea1402a7fc31d071153f6270852c93bb19cc4ee54fb911a0e1a836c35306a241b2a7cc4f10bde155aa5ac58b296953de18e87f8a9eb170c2db54f389c2201e4038792a9e3029417354ef90ae4efaa76c595242953ae96282bd1bd152d62078edea7af1a441e44eb385e23aca954c207255137461aa8dd0a50702849414e478b8e391a471c5cf11c54b7e2e094b49dbf170c76f419381fe064a949c02d25bd3aa602f8ea8938f1fac4e34e5b85da396a734c05f27ad248e0ba8e692352248c00a8003252553a60259212a9cf18144d287baa9cb10c42bf84528c4b1f742e08624a9c71dfc38087d0a9c313940d9859ea9bf4724574936c93332664a6ec7dd07a9536619583469333266411894d8a9b708c4a6b51fd89c6045c28091fd243d53663ee83cf29af0f0c06646258bd618929d2c08102be15fc0d3494786620cbc3c393a50c7236ac9b689470a795356a6a8e110d963512a6ac6c10d8a352222ec45d26f1534e2ed9210a7a705849e954d18a7a506aa67c15b06dd533637b8726a9971d1c3a48110a993039405344078c7a101c8e4408f81aa023aa63c18102de3d5aa3fd47f03e553163a9874506d909461458250a98715ec9e94d8d8ec63632a60c6830ead52fe3c3868ea97b08941ea4e8389d613bc0e64dbb8c7e099433046ad8d5a0b3a501c1fb03ee04045014d8b9d06362c6dd54bb805e06fca3e54b989e60fc2a5bc15d022134ce3c48d329b4b505c6d254b58bd20e3aa59c40709da146a730c7851cc13b5676a82c4a7b74f6c39353818f4614f49c0533da67a17dc2dd538189e24e02a58c05923913d367a6818502e63d7aa57c10702c552b61f0802ea957425c3009066a953054c00688f4a94f0fb423754a580ce042c4b9816aa9471d541a354a182ca0dba6c6d4171b1952563a993d312c20d1c0918162a9130c243854371a4360c941b8548788ce12721b8c37106d152063c3853d0ead51e61b7947582161d5aa21c53d06d5506e3c48e60a69b4d34330540d824600ba9b0c329065600ba29ec32f26c114ce29e85330ead4fc60ae81a0a7b70324385537b89e248ea9b0c331005d362e2ee8d8a83cb079408381a0a6bf1e2427a83310ead4d562e89173005e049428b535181424d5299bc15f06d14c6e095834aa5b31d541b54cdd99ba1e4a4c2c985154217845494aad955a176454f407180c601c2969c103020a1d5a3fec7630ff94ae62928936a54f0cc41b552838ba6128a91dc5c70b6d488611d82d69b4b1d946d2520f8f42479e2e692b697532ea42ae856b14292ea65d48565142547765d98bc10abe28828e1c37515a5423e3ae92b69fcb058c2a94f078ec61d9c6d74edd9e0207d2736c6970d3631aa723c1c30b7936363b58da29b13138c2708d889af710c42bb845098c31354a044bb59c2646e24c0c22925d925de2c88ecc92d71db45d787b68ffb1db43b78cb08fdb1db42f084e526361eda3ebc4c90ff918261bb8c52804b2abc2b28d8c80371f5c00d8025176911d64bb8c52804b006c847801b0fae009430484751af6333a23ac01b13021f5c0128dfb1a3237f46b68e47003626043eb80251bf611d44b546098036) (ReplayFast.packedGroup 6 0x3ed40788201164a3efa2d1cfc70cce0bb433d806d1c6e38d440f84a9095a12ac7e18fcf1f9601ac27d8fb501e22c947df93e10b463ec233dc001001e49aa27dc66700d61a147dc82ed19d611640668fc701d63cd433d84fb1f8919ee04484a7103d13ee0758f350d0a3ee43338e371c6a543c7df85a31f6213ec1ac8fc12aea074c94e45a3885e10c433d866700d6168c1a69575235e202c72b807302da00c40b2810b2901543e21880eb1c6e38d43e693310bf217dc22a85af045a13ec93a835d02d137466e88fb099d73f343428fb905da199c18187010dfa3eec043823b17d638f443088c7086217dc2fd86171f8e1c7c25384c71f8a11e424c499b8162082c7d885472a9205b40ca88999cae3cd227dc3df0d0a3ec471b8e352c0213ec238899b0d421acc433889889f758043428fb91f9a3ef41768e371c6a11e42478fc701c61c7c4338fbf041601ac3428fb908720f8471b8e351f7e33ac7d985b3133611dc27d86fd1d264a1606680eb1e6933ae7df86851f7210e41f08e371c6a06b4942854709f6168c23886ef0d663eec0d7838519d54a16749843b1e6913ee33d806b07c2103420484310b46520408585af09f5168e0b585a3021249d2749cfb1263a3a4a113ce35250a3efc103820b1f663ec42d9950f020e07341138fe30f865002942ce371c6a219a8d3c7b30bed0f5e75982f1095221c443688771d6222d4463906b250a3b241eb83dd0d4211e42388fc49d2f3ef4178871901c63f348d388b110223a5c835480d901a01ca944c4a9096e3f1c7e78b250f9a4e542699288ac2b1c5c7de56138ce60f6425b842aac230d8477e897f1e123a720fdc09703f54b8628b92e1028d583e8dc92172c1b015409f560b943658263698a72a7771b445d3c6cf174d28463678a10a0c315ac2b68d608a7f14fc2a2824a868b038c1a24f77a7763ddc0bd9060a777063c9dd5607a7f20a92a95cb01151d4c7e2a5875696c714f44cb4adf8f121542509ca1316c62b7c08c8ad896c7045408b8b629427284c4fa811b141540e698f9038a07f54ac81f84831f8d54ae244847b1f89398e06e8e6320d950460ff852502ad420e2549410892f014c3ad875d07c2125a836c47b2a553ba64118e691ce300542114b23a0da420a500ca011646046457c4b019ce23ba458056058ea61ac4a0352ef89c64bbc2ce5603821a071a9dac6f30e493d0e4c493ec83074ed40c18f42ac0312542d3881c92ef08bc1e642238b9a088c4bb55ff810257baafec40b0cc957ee2f89342abf313842ae8500abef138c08b85009d9b160c76655f5881e5192af9c29908a157c63a487530d1157be14982a2abdb111c33255eb9f6e19647e055e98bee17042de55e78f0e0a4c3478eb58ea60daa49ac9351d6a3f82784c77f0c823c22af2c4f10b7d578e016802b066d4c6e134931aa7cb04840ae8575034d07662e7841527ca0762956c02b09ee071c9564efb8f3e3beaaf0c0a10fd2462430e83cea8fb51f415c82bea8fb00bc0e2947cabbf18fc13281d89e6317bc79855dd8f560f52aedc6c91581576655b84bd14f5575eae18c64abab2894520811b13ed16ae39e8739086216aaae9c697158d574612a8154ab9f1d6c3af95cd9cda317c34c8c62ab9716cc2f855c98d922a52ae3cac12b8b1b2456955c38d9231daae0c2bd13c52d063648d828e9b1d345a055bf81360b9a24bc4970839569e22884532b4e126e24d8e9eab7b151caa355bb8d921b2c69055b9845e4bb2adbc7ab0e55358e6b1856d150d56d62b3856b15612ca6594811915fd56ce2b3856b156956c63ad875d2b621a6434d8d6aab631d6c3ae8d6f0d2e35daad7c221035556b614782a2ab57136439555a98dee1162ad3c0e901ca114a556c985155a2ae2922c0e324894a2e32086b88fb31bc43ec8724866b0e5c9458334a4e31d7493843ed87da16bc23b55a5a5a600baad1c75d06de51e49a28164ab43051c9564f098df61a224a7c94f155e4ec436786c30d9229c45598ab50c821beca8287db1e12567e8ff883a929f18e49d8959f129e28baacfd59f238e4e2455b559f8efe0f04acec2932b37251c1b5559981d608caacbc5cf082a1452a68d4d1005d56563ef959387820f3aa27c46b289d56463bf86fb0d15529e27894a6ab1f160c20e50fd840a07f41049062a1f7017402f80631eb543e687e90fb095a43e287ec4a9096e43f2ac6c4a9095a44a271dce3b1c6506de1e081b7079a08ac859558b89d21e240af8552ab131d743d185c30f61561e2ed93cea39f1d9c2ec91ce975f1db45d787baab0b13843b687fb0bba156c5d755838b0e1472a64c5c10b9a0722023c047299156069a485c90ade015c28a51e9a77e13848f44387874a0c841c3557f857a0e741cc8753021a4fac35e557d820204142dc557b8ba2146aabcc3512ae955de1818458a33b0f347708617233a07e41e78e191c7e1e9c3ef8e44aaeb0be4142557388ce0fc296cc74725b155c63389542a16b021c04290b4aadf1e1462b8b3f005d514625b9450aadb0344039556b85260a72ab4c5cf0a39559e30f80ef0c4547b631691ecaacb0c243834f5f82ee06240c68f5eaac7558c0c5817520ed558e7ab81791f115586014813caabf0934162555d872a49daaadc2d505d60c3271dce3b061941461009050aab30e8c67a54198b065062aabc08d1441)))) (q (q (ReplayFast.packedGroup 6 0x3f2a72fc4ab1cbd58ae0678fc7260603b421e8fb51e6a3f240c58e56a4d745f4935961b895a3f1a935c2f10bf645f47e38719098a49ac37355178f9a1acca54d5e90bf13cce46188bf1dde52a275ac34d06c2586c7d84e718f660d341c183c507663efa720cfcb1c8214847e481971f6a080c8d7807d069a01740678e711f7e0d847dc944311ea003c1404e718406225c03e815b069a05b402e80cf1ce213ec7de4e71810a02e40008fb3075e01bc1c18e5b839e071a720cfcb00fa36441158fb500da06ac0b680cf0846001c1ec8e2f1f82203c4278e4108863f1a720c20302da180410e44fb84020bbc47a40d9810e0bd475c407d80ce05b41a680791e6a036403e84fb1f8612dc738896fac563f3a27dc06702be01e406c807d1e6a02d40b6834d09f6551c8cb8fc51f8212cc71680cd1f9e202c1838303235e3ee4380cea71f7513ee033815f00f203640d581991f8e3cd405a816d069a13ec7e784b31f8a1c0422c82951f7113ee33395770d0a3eec7dc8f331195066605a80c109f5036603c8f35016a030c0af816d069a03647e384a9094e12b47e18fc51f9e10e4aa38fc10cce1a1471695171f71036603c8f3502be019c71b8e35087a3f0c25a84af096e3f2c7e28fcf0c2203642fb85f11f721e0c2d7835f060e1d5c06693950d5e19f4269870480f3066403c470184fe0d340b6815f2c5a3f2c03680d91f86551c21b87010f0e25bc7e0868b1c823ad206cc06d0182030c25d815f02da0d3472d8fbf2c5e3ed40d586110bee1ecc1da889b015e03dc06c562f80ce4c0c7384701869a05b40af962d1f96019caa3843d00fa06ac06686170e0217dab16c0b5018612e425a8fcf1f86551c21f86670d0a10dc79a8fb91f8238b4a8bc1d30509510e1768fbca8231f3430885f69cb7057c03384b5096e3f2c7e787cd164a17dc308807c80f3065403c8fc71cb63efc21f8fc3096e4bce91a83091f9d01e60af80670952129c2568fc31f8a3f3c1f3954725e61e1c3428079288501f60af93dd00fa06aa9eec0b501824c0c27dc4a9094e12ac2568fbd1f863f147e58fcf09f6551a72dce5b01da06aa72dce5b035539c605a80c3096e3f3c06683031f7608ec79982809cb73ed40ad806702da0d34060843f1f8612bc25a84b71f8a3f2c7e780cd060e0c0c7dc8fbb1f7a08ec72d882b039e4fac7d94e4182be019c1a6836106ba0d947dc8e7103564bcc7e380ed247e3f3c25b8e40a5e712b47e7807d164939c6033816d016a030c71b8e35032a3cd401c8e2f101646bc75382851f76199c41d87c5260612a47e14e3387ca4bca486c0691c6e38d47198e2f1f6e00c411f8039005e0f947e048af82da063c7108fc888c7019407584471f8211042248fc31f8e0f642548fcd24f203341748303060e3eec2318fb8858f3f240cc8e20846f08dc7dc817f115e0b1c17480c305d60bbc1788fbb1f7e3f3c123951108523f1433386b3052e52241e2897e915f01a445788b32352204ca08815502ae3ed400180b1041638bc7df8f35060a03aca8b8b251f9a49e47e342c7846e3ee40bf82c71e6a036c719880b06fe05540ab80150182108a163c17f058e12a40718423002224347da906b1f990b1e7e382c7096e3f3c1839234858f49242228fc0846f05fc1768355046e4f74163885d10c246a44598e7102a919661ec84a924f219647de871f1d4219c47dc9515860e03aca8a562781ba01cab10c2ef1f7d3a867508424a0d703ac032906b0022005c93c96212c4e19c4b15cfb92c530c1c066562781d6019425484290a3e14947d881952a92214c5928fb3060e3ef47df82071f72038c9cf52799f9e0f5c7de506bac4e3f3c336906b0e2a22c4481c90324f1589e07584a92c42109421186710a4a3ee47d89625860e214ab10c0eb00ca22c492b9620ac47038c38f84c4ac4303341748303060e3eec7dc823b0ce20a0ab0fcfc9088e3f02b0ec66d2bd641ac750cea10d39586e0bb8f0aac3301844148e3d1176005c23253d9810e4f62b0bc0872c0320ec7dd51a19f9a1c5c33984b708923f243c8869f11fe36448d791a0aaeb55d44388eb2aaeb19cc25b8eb101ee468621280172341543e7e0946b891e51aa91ac4a92a2e3f1a8d9c5b323753b26058866f17d62184450880d0d421aac7e28ec92375390621f8fc2846b1c5c1768061046a003c00b800504763eec18082c9059e0b441ca83111f6621c475880af20d601cc7e18f3500d60c04a8b883b1f8e03ac2568c2f03fa3ed2406c71705da48d42568fc71c82001411d8fbb0602545c4068f349c831c5c33782ed1c820a0a165c7170cde0bb47968087010a003c7dd8fb323660a0c1ca830105a2218416588a10d421b9a796c2ed00c238f44138f2d046a08ec47582d11f761b9c4f291d70d420e4469a4ec98182177c25d8ec926063ed40fe82032ae93b2603587170cde0bb441d8fbb17d621848d788a110161b9c3508499091e3f0494e843f1e69177e38b866f01820bb47e383d71f8601ac1f3950f2c023efc2ef883b1f762fac43088c711423b2437384790d4211c2b00c20f040e55d67e585b31f65543e1f38717237a11dc23c86a1098648d4935c8eb1189177e7e3871705da09fc2ef8fb303fa3ed407582a28bbf19bc06085b31f9608341018fb11f6a041c11293271f762fac43088c7114213142ef86ea99d7) (q (ReplayFast.packedGroup 6 0xbd42a28fbe85eb0cc40d78e5b005638dc71a82fd05ea3f3c7dd86850d622266a0d84348a8b226479a82e90046151244cc0bf1ce2396c1b08fb1069a03cc0bd81512352203c1748023113139c622b81af1cb60ba4014829725ea4a620d7c1af1cd33f3c49ac2f11f791c2e7e58fe11f8908e62948da0835f0ba401481af059e08e20d7c2e90046396c015801d005238dc71a9477035e19f414b870b078a58847de467d8cfa53020d7c02b00460074a3b83831cb60ba40798029021613e408784f51f6211dc7d98fc5035e199c3428fc3073624d48b78fca835f0a5c38583c5272206ba72dd4431f7138b63e6951709f217e2675c6af265903e60c78fc880073ed4067817503fe0d34711889f1ce2000c037c83f02a1000e0ba81ff01e6000c07c8e5b00dd240625682fd1d7114864598fc10c06037434e8fc300c612a484183d924921c3438c84250a423f3c3338fcb1f2e48c47dd8fbf010e080427d884b1d9d1a7630183451f9612ac263d6231f990d161f3806b0c06156406e84bb1f9a115438f9623098e12b423c8fcf09324e548de869d0d421acc92d85af1f6e3eec1a284350dfa151603f80cc868b012c38f806b1c6e38d42a2938129d209143ab92f5065609f47dc82d104760d12260c0dd09763f1481f84a709811a7610884bb00d61a746758e2c8d3b3f34129806b08763f04af5869d1f7e58c4592469d8e3e180c06e84bb28ae21c443988771202213c463869d1f42131c3338fb12b7a40fa716cf35016f062c05b4cef9cd2108a487ce2d1f8123fe0bc8fc89157395c405837f2459037606e80e110c9220e12682ce81bf0b3c23b8383249d036e06f80db10cb3ed40228f3490873f3c293c2f10a4d1fc606d82ef1c760ebc16882d31f760e0c8c340159f6e3c2c41988891cca3f242208449088e3f0c7e38fc12bd60f6400a87f0907f46a44078e56905705ec79a480d82ee3ed23f8c71f09523a8236ec4ab1c991a7e0bd8fb08cb312dc25696471f85194e29484288a570d4c7df45278e2e0c52268c4371f81118e03580cd10760c147dd8fb91f7a021c11d964301b63b249cf43b38d0a10d210cc2190cce3bf411ccfbb05d63ef210ccfbd07ba030c21288b31026107c0598e371c6a0bac9508e571f7600c41238efd0d0619f40bd8fb12c22529426840fb9f820f64b0e40e39f7a0f5c7e64015802a3efc0718fcf0cda3f32071c07f00ca2c9200ac4491f8e003603180451f6a07fc0bb84a901c20d4c00a800d10663bbc44f8889109a03641c0837d043a086430080fb010a038a07dc1df107e45e422f9105075e0ecc17e93ce801b01147da81ff00c6054400680e3818a0bbc7de4015808a3ed407084a902ee07fc8d4884f02ae054478582190a56149c00a80fb03be210c4878fcd0cd6194c38d8ea0808b3f3407184631f860a647db86591f8e011434f423786a63ec2022c0e305323edc4068fc1008a118c7e183d90dba3f3432c8fc700c6592c7df8559046e3ec40ca81631dee05a4079810b1f66147c042919d1f961534a8c878511563bf43f882391f7508de1a982368dbb038c14784631f863f3414c8fb70cb23f1c03284588d3f11247e442378a4a08dc7de44639f7a03ac7e680e308c658947e7871701c60a647db964b1f7e0bbc0758065019a544c1478fbb1dee0b4c11c8fb3061e2194156446381c6592c7df8fcd1f621a7c7e584631f921b741a9882a8dbb038c03280eb019a0c1c7e78fbd05d2118c7e4964b1f7e2214438888306fe225c105835302fe0ed475981570f663f1c28f86170bed1a7e071964b1f7e3ec4105869f1f9e0bf43da86dd11060d4c44b83b48dbb038cb258fbf1f9a3ef41a986dd1f9220ae0bf8e648d3f5454071d64f0d3e01940718fc7105655dc7dd482b9f723f3447f8fc30ce21a7c0718fc7101a3f04032845906123efc7de961f19de2fac7d88861116650a428f81692a920d344158fb299df0d64753886111661494a1448ffac9a038e34f80eb00ca511c7dd80cd0d3e3ee47e683091f7e3ef4071871f06a233bc8d88ea6901b111c7e48fcd088a10ec7e3906b1f851a7e7e68fb91f9e19bc17d965124f23f247de87910d3e23fc8d788b52af20a0cb1f8fbf046a1a8440652799f9a11242208fc724f23f0ab28d6151f99593e2318fc8ac9b10fc7e3561f84760bb47e6816d032a3ec41aa828110ba221c73246598cb241acb0f564b80ca03acb24c3050199591e21e8fc68dbb082c17784411e6a036c155817b1f72388c44f8875076a0ebc18683150f660e0c168870d230e3eec043882f0dba3f3c18386850e11511e0758065288d59162208fc8ac8719bcb20cb251f9d58fe05980cf00ca2fac1428fbb06a220ec7df563d85fe3eec0438fbd060e3f3c02f82e901c612b438c88291042228476386e70dd61aac3d987b51f8a3f2c2fc85990b663ecc07c93b3870a06f2009c20b00be0d649d98eb9001603dc0098286a767003400793b2aaeb0c14aba8fb8ac7707fc10096399f620d847df5475821251d2b1bc1631f614a161828e371c6a00a408692850eae506c3c28296a50b03cc01481490a3e0c14034867d052e0d3494281552352203c44cc0cd00fe033c44c52859f6205dc0bd92851f6958d66c8837f2c6a0d341b08fb102f6055ab1acf051dfa3f0cb19c667085158c625d82112c5f01fc078562d8a8e) (ReplayFast.packedGroup 6 0x540158e371c6a0e8444c86a1113a3f1445682d709b61d5c35896051f760d340b0823b1d4e216407b8799116e3ae415881b5075d0b5e1d088ad0e121c3471a8e37020e042408582ad1f7e226444e8fc5004603340678fb3002a03cc1b282d707920e0c7de831510de3b1c7f08fcb0a9238b2456ce351c6e041c084810b055a3efc44c889d1f8a199c93a87c91f85227635786b305ae1d5a44cc3a10046033406782ad1f7e02cc7dc810b0212041c00a802b1c6e38d4a4487070cce49d43868fc30f923f14456847708e2169c23c84d327ae3f1c1a684a909863c7c14247c98046033406780b31f72041c7d98015095e550c0fe8fb5008a197c79a471380c202141048831018a0d3405e83c907063f821d0c023019a033c1568fbf01663ee403081071f6602140858109002a03cc01580291c6e38d43d987c90f9a1d5c7e5820907423f1425893290b360314414886d017a23a445d8fe10bce0e0c28f83af059e3eec9ec86670e0a1c3418a8fbc875f1a843208465086a0f747e143a18d5e22b216bc7c906ca501a07cc0f91cad0ab638980bd074217940838fb3040e0e8c0598fb9010a042c0848015005238dc71a82ad0cce49d47e1886b1f760ebc16b86a10d663f2c7e284b50b365862435c207002a03cc015823b070a4f645f581bd095e21642cc8fc50f3211dc35082b085af0ebc35886b30df61d5c3c295e912690ab601180cd0e2602f41d085e5020e3ecc10383a301663ee4085810901e600ac01484db055a3f1444e83af08ee3eec2cc93b2855b00ac1d088cb10e63f0c2f281071f66021400a820701663ee403081090216008c06684db105222ec413886b074600a41ee8899075e3eec11d82ad0d8e0b5a44cc0611c6e38d435084650b3224d43ab86b1113124d63e385490bf1232e1d085e5020e3ecc0428015040e02cc7dc8061005604240858023019a136c41488bb0e2602f41d180f3005238dc71a8fcb11963f142cd8fe1070a3eec1d786b10d421d5c23283dd1f86152c21a48cb9f662274456c47708e217142dc489d80c21a843598899a4423eea26dce371c6a136c7e584b509623f0c7e28825886a33ac98f44db9c6e38d44398fc309523f1c26d84af1f89136e41284d309b611c49ca86f10eae15242fb48738a8e10d2389c3a10bca041c7d9820701663ee403080850216042400a80231c6e38d440780c5019a1c4c7e588730952129c7e18fc50a8e49d4aa348738212042c1d0880f020e3ecc1038085002a02cc7dc80610bca031401180cd0e263f2c439885d074600a471b8e351f7a0c54386962b1f8612bc7e288250cce2fac7dd86b3075d209638287090d5e1f1c3ab4713895612d4b158fc28bcb008c38943a180461c4c7e781071f66081c0598fb900c2021400a83a10dc2209c0628eb924ae23a475888990a3e17947e186730856005c41245e58a3e041c7d982070046151c29d8fcb1f921ed445685e50b32166c7e38fc51d1a46f244cc0b31f7201840838fb3010a005410386e11d723ac44139257005610d47e1867306a20a1e91c82868dc3042408384b9096e12cc7e58fc31f8a46fcaa343a19f9e02cc7dc8061020e008c33386e10f0a1dfc3c381690742226425c84ad1f963f1c8be85f691331a843338fcf1f66081c0428015104e0314475884f0dda1ed47e5816d040e008c06685f70bf608b410e8fb48743041c7d983a301663ee4084801500520ebc7dd835107411b863338fcf020e3ecc10383a301663ee4030810b021200540148e371c6a1d5c32083af1f7608ec1c286e105621aac7e293d910d300ac01184ad08e23a347e346e1810a005407988690f3202f441081bd096e12cc2cc8fc323763f121d7c39b059d0e8610383a300c20214153838511960e84640885d01ee227475c86e125510bd6413889f1e1902ce011871305ea3f0c03181071f6602cc1b08fbf040e04240858e371c6a0d9c3ab834d010a005444c8fcf126a3f1c2548827113e081c00a80291e1a0ebc7dd83830d6239f249ac0b300461164aa9489980c6081c0428015004600a425b8827113e21d407180cd26063ed47de8ef3253e0b447868383058a3eea17ac0b30212042c71b8e3506ce1d5c0b0802b0cfe10d2059c10b021200a471b8e35052e02cc7e181af8cfe1a1c3ab40b39c6a38dc085810900520a5c33e8fcf004603340598f3501c603b47e340b3804603340678e351c6e042c0848029052e19f47e784b70cce041c7d98085002a38a401180cd03fa3ed474b9302802b00a471b8e3505d2396c49a8fcf002a0a5c0598fb10212042c33e40b385d2008c0d789351f9e00a472d8015052e033437d82f51f8602fc07980b300fe3cd40bd85afa7d2054c7e5851f0a4a17dc7e486150c2203c20acd1d902a205647e5851f0a4a17dc7e48615101902ce17481af126a3f3c0148e5b002a0a5c37d866705ea3f0c06180b30056007441a91a91166203c21286530852001c1ee83d91f96147c29280731f8a3f042fc85f71f923cd42d785b32a7a563c14c93d480df3f1c98180ed1f6a3cd40ba8e56802b0cc41a689351f9e06bc72d80bf016603cc71b8e351f7a0bac1778fbb1f7e1ac41b083630eae3ec40878fb300de3cd402282991f6a3f340bb801480df05ec03742f5835e396c71b8e3505ea3f147348545805600a497a86850d5e0cc444c42f59ce2))) (q (ReplayFast.packedGroup 6 0xa442f2423787921ecc37588a1019a033c4144209821a043c0d741a386023ef47dd80db27b1054e0598fb106aa02c205ac0b101663ec429580b51e6a008c03f80cd06123f3c21f961a816b02cc7d8817b02a602d472b4153816202cc7d881531f8e129c7e282cb0411054e07980c101663ec4405837f02a6147c0368199087a3f247e685231f963ef411b84d727ba17c42fb81a3117a3b644a7855b0ac22a3211bc81110ea202c8d780b5033208dc7dc8685108508de0cc8667016202cc7d8802306b22facb008fbe833302cc7d880f3005610d428f82ad1f8e10f421f8f35263a08dc06080b502a609540cc42379f7a0ab47e3843f1e6a3f340598fb10046036c11b81ff04163ed47df9303164a118c7e742ad805610d40598015075e3f2c29a82ad1e6a4c7424280c11f7a3cd406e8fcd1cae1c7c408881310ea231c18886d3098512160158435075e3f2c29a80b3055a3cd498e80dd0a3e3ec407983ed907e054a156c02b086a0ebc7e585351f92147c0598fb101e6011421d82ad1f6a3f040ff860302a620d44638fbd0d3a13021d7c0dd097600ac21a84f50a3e02cc7d8805f002a03cc2eb820d095608dc79a804508820ab47da8fcd1f92154431088231e66389c2ff877b015a1a644e74237805610d428f80b31f62005407983af02a608dc41143af81661a7a104c3551f7102c605980b12352203c1048f351f7a0b5c98e8439253a3f0216bc0db1cad066621e843703310b2e05980291c6e38d425684ab1f9e3f2c97a8545066246cc1f68110841302c441a88c7008a10fc21d84411f6a3f1c7e08fc90c0613042908fbc83334c744874155a536001414040b181663ec40158e371c6a06647df82cb0162030410681ff040a3f2c7da8fb3008a04340878f3504123ee40aa843505ae49d498180bd817a3f3a0aac0b31f6203cc28f8535263a055216bcfbd002a00ac71b8e35086a199c93a82851f9e218438c88c71142131437585fb234d0826058830504110b2e0598fb101e60544156882a833302cc7d8801501e600ac105848502a2147c21a8667055a3cd498e8175087210f47da8fc11f8e3f340cc803901ba0b2c7de8fb90e3e1a14726872705262672165c67b10610ab6022844111fe3ed211bd1a90002540a104c023019a02cc7d880f3005638dc71a820d03fe08147e58fb51f6601142d8810d1e6a06bc21a851f0a6a4c74ae88e56836b02cc11b40df907a227c93740b3802a03cc0158e371c6a041c084810b1f66021405980df036a3f3c1848303060e3ef47df8fbb1f72036c1c28061055a08247e188731f9620947e28fe10962296a104c0b3036a3f3c1838fb906123efc1818fbb24aa02cc0da8fcf060e3ee403081071f660c247df83031f760e1411d8fbd01b6037c042801501e600ac42c80f70f323b1c75c82b1037a12bc3508208855b02cc0da8fcf060e3ee41818fbb04763ef406d83091f7e041c7d9810b0212005471b8e350cce49d47e1886b10be0a0a0dac1b51f7908262cc84771f8906d60da8fb904123cd402e81071f6602cc06d80df010a005414886e1104e21d406d85271f99082605981b51f720c1402283cc836b037c05981071f66021400a81b51f9612e41d080db27b23eec18094051f7d06d60da84ad0cb212dc3708fc71f923f0c3338437087e3f0479a8fcd0e2e4a744818810836b018406d80df020e3ecc0428015104e21d40da8fbf04123cd40228fb528ae08d638b8fcc8413037c0838fb3010a005401582091f8619cca0242098a8e10d4333881e836b036c1658fcc81bf02cc06481071f66005401180b1018207f41038fb51f7e2c9402283051f9e3cd47dc80bd28a23f0a05ec4631f9902ce01180b31f72033406781b51f9e08247e280bd1f6a03bc7de80df0bbe3f3206fc023019a02f47da9303036a3f3c7de8719095a033c1568fbf01663ee40838fb3010a0ebc79640bd846a3f0c1048fc5036a3f3c01180cd019e02cc1d780bd09721b844348fcb1f7a1904350854724d656442fb40bd820e3ecc0fe83af04123f140da8fcf0046033406780b31f720184042801501e600ac01480c5104e02f447582d727b21bb47dd86a101bd0ebe0da8fcf01660e847dc42d7820e3ecc0fe80b31f7206d47e787b305ae0e863378fcc85af02cc7dc8061020e3ecc042801500460334067882711d6031405e82091f8a06d47e782ad1f7e03cc0158831069a0f241c181bd0b3211dc35096510dcd08d60da8fcf0046033406780b31f72041c7d980150ce612dc11a4209836a3f3c01180cd019e02cc7dc81071f66005425982091f8619cc11ac2351f6a07f4aa14235819e0114a288f3484130b5c3d981b51f9e12cc01180cd019e0ab47df80b31f72042c0848015005638dc71a8209086a199c3bf87570c823f34b0a86eb122203dc14182351f79082616b87b3036a3f3c2598023019a033c0598fb900c2041c7d980850212005428f91bf1f9608242cd80c511d2179a16bc1b51f9e12cc01180cd019e0ab47df80b31f7201840838fb3010a042400a80f305ae3f0c1d08161237e0f247e583830412296c7f043a185ae3f0c0da8fcf0966115c01180cd019e0ab47df80b31f72041c7d9810b002a03cc01584350cce1c4ca548fca85af06d47e780b31f7219cc3e441b58046033406782ad1f7e02cc7dc8061020e3ecc042810b0212) (q (ReplayFast.packedGroup 6 0x1c417f8fbb010e00547de80db01663ec402f83051f7e082c41488bb060e3f3c06c8fcb00063ecc0588fc301be147c2928fc90c2a572c2f88fc50b3224e206fc0451e6a01c47de80db01663ec41828fbf04160bfc7dd8087060e3f3c06480d91f96000c7d980b11f860054079882302da4c7477286151d2e07047e3918f10aa17c2038c0d91f96000c7d9810f021a02cc7d8801501e6008c0148e371c6a1794038806f1f9e19f40a98297019a0d3400581ff04163ed47df87cd250a08c42fb406f81be01ba062c17b1cad01c603780b11f8601c40718fce80e302cc7d88071029a053c06c8fcb0bca000c7d9810f021a02c47e1805f002a03cc0148e371c6a19f40a98297018a46a40ac87cd0f060db2038c06f0bca000c7d9810f021a02cc7d8801501e600a471b8e3500e23cd40228fb503fe037c7e7867d02a60a5c1a68ea881bf02c40718fc280e302c47e180b31f6214947e4851f00de03647e585e5002a03cc01480df00e207fc1058fb51f7e066474b8fce83331f3499840df81b23f2c0018fb3005602240008fc51c5e16cc23788130be211e44638e9880e3017c75488291d960d344598007052e199c48d406f81b23f2c2f280031f6602c47e180b31f62017c00a80231f8e11647da80cd03fe03b479a817500e2147c2928fc90c2217c42d98fc5011223d4405806e80e302c47e1801500e1036611b80031f66175c06c8199069a00a406f8fb9060a0a5c71a8e37021e043433e81a31f76021c7e780b31f6208340588fc30a52005407980231046038c7e3817708b23ed20d1d2b30fbe4e1a0ccc0df1f72036418280b31f6208340588fc30a52000c7d9810f021a005407980291c6e38d48ec8835116617940058087011200447dd8fc508560e54333897f052e1ad41b1875681b308dc7df80b11f8603cc0598fb1036a476441a88b31dde037c7dc820d0a52000c7d9810d00be0054014800b01b200447dd842b05fe199c0a982971f9e0db44cb87830f6a26f206fc0df1f79054e0018fb3005600a404380891f76054c7e240df81663ec410680b11f8614a400a80f301b6037c79a80451f6a068c7e78199037305dc41141998052021c0448fbb1f8a06643598e7c8347036c0598fb1041a02c47e18529002a19cc05a419980063ecc0588fc301663ec40798383072a3efc1ac91d91dc64a7a06fc0db01bd054e35982cf038a11da06fc0b31f62005410682aa816b4ac4aa0842a800702c47e180b31f62017c00a8085040a3ef40d180db0cce000c3ff8fca800706647df80230346000c05981ad299602c47e180b5095e3f14944868e816b02d47e781991f7e1f347de80df0046036c0598fb1040a02140d6805f002a03cc015801d10423b1c0a9834d07920e0ca3b81bd0222166427a85f882a73ef406d815283333ef40018fb901663ec41ac8198834702cc7d880031f720d547de80df00063ee40588fc301663ec401181a3095248d406693031e6a24847da41a39f7a06647df80db016a3f3c0598fb1040a02140588fc3002a03cc005851f0a5214947e58fc924621f34a0885f70c261caa0ccc0df01b602d47e780031f7202cc7d88205010a02c47e1805f002a00a40d18821104e24dc0cc8209116e227c28f85291f760e0c7e582cf0d421acc7e283dd08ca16642fc87b30769068e0588fc301663ec401184a9019a3f1c07693031e6a4f847da40df81b602d47e780031f7202cc0d694cb1f6208140588fc301e600ac18483031f7e3eec1ac838501be06640de84b5095e12a42cc8fcb1f8a3f1c23b86ff0bf217d427a81b8816b000c7dc80b31f6208140588fc3002a19cc25b82551f7a036c05a835903463efa12ac5e501663ec40018fb906aa02d60588fc3096e02cc7d88205002a021402f88291166209c92b80031f7219cc1434003846e06b405a800301663ec412a82ff060a3eec7df83530331095612a8fcf010a02cc7d88205002a017c0d680b5000603148d480b11f8603cc0148297069a0cc4071800b23b204447e3851f0a4a3f2c27c8fc90c2217c212ac08501663ec4102801500be06b405a8003018a46a4a6580b11f8603cc0148307052e0d3419891d91f9605643e6836c800702c47e180b31f62008c01484b7096a12a47e78fcb1f8e0c1c22c8297019a0cc407681111e6a13e427a80030bf1054e0598fb1040a021400a80f31d5220bc0bb8864816b06b405980b1016a09547e38153060a17940598fb1040a02140588fc300be0054079802308b203347da806f01da202c79a837f11ea05d425a85af0f9a3f2a12acfbd02a60c142f280b31f62081404280b11f86017c00a84a9104e21d47e6871f062908de06d8fbc841302cc7d88085040a005402f9296833302cc7d88085040a005402f82f482a73efc0d680b11f8602cc01180b5060e054c25480cd260633d47da4153816602c40d680b5060e17943338fb1040a02147e1805f002a03cc4138829018a227c45991a9036a10941ee8fc502a61ecc0ac4153a5520edc7dd83830d6625fa05ad4cb2be21a243a88110816302c405a81b51f7d02d60598fb100be02d471a8e370332054c7dc82091f66081400a808504aa209c47588211d8e3f343428fcf05221a1c33f866701620d34079802b003a008c0149615046e0e0ca3b8e67035e13e437586e70d4246ec3d985f90e1509560cc81531f72) (ReplayFast.packedGroup 6 0x3ecc30b85f5056250042cc8017127a3f1205dc3071f9e0bfc7dd800d1e6a036c25b8fc3086e02ea06ec00d1e6a036c35086ab1f8a51ac7e0803900e6204443a82352a9900de01b82d31e2502ee7e0929d102221d4aa6408980d2544a03cc4bb207e398c1ed96270dae202c451846080c317f492e9626808b58b47d8400f805e0f7c1f38fc120da3f12006cfbd001a3f1c21f800d1f8e03b406d80451f6a01940018fc300c2003c03c8fcf019a0c1c18183091f723eec7df808704762fac100939f10ba12bc25a884f1f8a3f2c10d81cf27d63bc47d940799f8600347e38fcd0e2e01e422280fa80f300347e3829923423ee2007c00d1f8e3f0c03085fb001d01860768fcd00ca19c4336896e801f3f0c0078fb1001a3f1c076806500f2018404380ad1f760334a8983030d1901e60768065000612dc0668fcf060e0c0c7dc8fbb010211145f581651f82218428f88b3285101860228fb500c23efc10082ef00c603b406d8fcd00ca13ec43685271f9e033418395431f71018603180ed01b63f340228fb500ca585c91f8fcf0cda1c5c17884b7011221bc43688b7116a23d4375820303fa1ecc7e58fb30bea50042cc883b1f8a24e47dd400f808a0f340228fb503fe00347e380ed01b63f340329617001e3ee4a21867106aa46849798830801f01940769648801b01147da800f1f7201847d881ff02ee01e40068fc280f33f3438f80db008a3ed403c821d109a214477788752a9a515c18b85271f763efc1688fcf048e3c144f28eb51f6501e60228fb50c065912006c00f1f7201847d882991f6e3f3403283d7001a3f3c7df807f164901860228fb5001e3ee47e6871f000606d404081632c760d847df82ef28ae037443b8fc3118e12a4b11400f9f9a1c7c0228fb500060bb40078fb1036a01847e1808910ee231cb118e271f96151c0b5807902c9022606d831480c30bb425486712c46230c75880f72479003e17680db1f9a01147da81ff001e3f0c2549570801f054cb22800f008a3ed40ff82ed00c23f3438f80db00ca397c7e5807f0876022425684a71f9e3f1459283451f7e5554462408985da01842aa400f808a3ed40ff82ed00c2036c7e680890176003c7e283e708823f240bc962311863ccc07b851f22fe0a0a0a9c0451f6a07fc7e685fb0c02180c7e58fc902a6022404280bb1f8a3ecc2d985f10a3e14d49f18fc282a701147da86031f9207fc17680611f9a1c7c06d8441062a3f0c78a886c802312a40ff81790a4a054c0088ee882a705e40a9418d81b6087206ecfb501ba12ec00181650a76151c7e48fcb0c420634255895f12ba2e220dac0451f6a000c3008603058e3f2a0a9c1ff0a4a33ba0a6c20d041e58e2087c10f1f9201a402e8fbd029a10d42a38fb1263a0b5c0578153019a056600a8fcc82a7037418282ff060e3efc7dd8fcf0416021c480414d87be3f0401c83e71f8a398c38f8fcc821f10e429a8fc12a8e00e47e28fcd1f7a1c7c7314015802a203c443806d0192063cb03834d1cc90056067801481bf09241af829681b3000c28f85251f620d840b540b385da036c00180af01ee395c0aa816d263a0d340b140b18976036c2d140719f62082c749406f8c76198a00ac18f1cad004e6e88f34800738dc71a802b01623f0c0018fb3021a043c00984b7096a12bc2548fcf1f963f147e385b308ee11bc35787570f8e1324a004013802601bc7e781530bca037c0598fb1002a03cc0388fb503fe06e2038c01300de3f3c0a985e501be01c47dc80b11f8602cc7d8805f002a011479a8fbd1d2a036445888b324ae204c0aa814b1cad03660588fc3004601bc7e780d91f96011479a80b31f62005402f80df002617940a98e95019a000c7d9802b2a22108c7e283d90b6611bc7e08495044d01be037801381be01c47dc80b11f8602cc7d88015029a08dc0ac8fcf0ce6004c7df83011f7a3eecaba8beb1f8e2184459932f2c263f148c68fc082b3037c0388fb901663ec400a80f306120c0c7df8fbb04160d6475f414d81be01c47dc80d91f96000c7d980b31f62005407985b31f8a022411b814d1f9e0c247df820b1d1d053611b80031f6603647e585b31f8a166406f80711f7202c47e180b31f62005433980131d463efc35583011f75037e11b80b11f8602cc7d885251f92147c0388fb901b23f2c00a80df03fe082c7da8fbf008a066479a94511f9d037e0598fb100e23ee41aa81591f7e02c47e180b31f6214947e4851f01b23f2c00a80f301be05347e7815303322034754415981623f0c0598fb10a3e01c47dc835901be05347e7815302b2068e3388fcc82b302cc7d8801500be3ae407b8eb100e23ee405882871f8505360388fb901623f0c0598fb100be0054339814d1d723ac407b8286829b02c47e180711f7219cc36a80d91f96000c7d9802b010e02240568fbb1f8a16cc23b85f90d6a1a4a06fc0711f7203647e580031f6602c47e1802b01be021c0448fbb1f8a0c0c2d984771f9e17e435a86730d2602b206fc0711f7202cc7d8805f002a3ae407b80df1f9e0c0c38040df81623f0c00a8673050901c606c8fcb00e20bfc7dd83071f9e021c00a8fbd01b602cc7d8805f060a3efc10588291176053447a884b104e227c07980df1f6a06e4105851f0be217e42fd87b3043a053c1da414d80063ecc0588fc30b3216cc49c8fc481bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cd40188fb502ea004c0618005019e3ef407882f105d600547e78fbb1f863bf410c86670d063f1494a93a12a1d000e01b8fb9000e3ec40068f3500623ed40ba8013000a033c0018fbd05d60bbc7dd8fbf048e395c01c880b1e2e3eca01cc395264e27940e685c703f500de018801300060be41798fbf1f7600dc7d98395264e4b8c0e64037800e3ec4002800d1e6a00c47da8175019e22aa018c0131f7a0bbc7df82eb1f760bc47e782ed1f72030c05f80071f62003479a80151f8600c440596350a3e03642948fc903323f2a018c005001a3cd40038fb1019e031200ac01305de3efc1758fbb05e23f3c1768fb9018602fc0038fb1000a033c0068f35000638dc71a86851e0a0d6c1b187c502f6147c48696351015004e0068f35000e3ec40bd8005019e3ef47448070801f08fc7194007801e001c7e185471f9614ec7e4800d1e6a3ef40098fb90166213446180151f8e12ac2fe84c6802b003c0038fc30a8e3f2c29d8fc91f7a003479a800501de3ed40c582030bfe0632003cfbd00263ee4176800f0a3e001c4058d91235e068c1418017084d001e0068f35000a033c00180071d0e058a003c00d1e6a3ef40098fb9001e147c00280cf069a001c7e5853901f1001e176800d1e6a001425a801504063ed4981962702aa001c9368860802b001406781a30169004e7de800f0a3e0014067800d1e6a0174001801302c61e241b0835f1f7e0bbc0188fc3002a202c48688af03123f2c7da84b5029a4c0c74a80012c4d00560188fc3001a3cd47de80030026058c1b08fbf05de003c28f8005019e01746c88fcd006e00547e48e211f9612d40a6942c806f000c14981628063003479a80030026058c1af800f000a38dc71a853b0a863f240d7815880273ef40078005019e0324063800d1e6a000c71b8e3502be00dc7e1853b0a86152c2a38fc904963f2c14b92f508663f3c0178fcd097200c438b8061002500de0b68005019e003479a92431b22003c0af851f006e3f2c0068005019200e43339606807312d46c88428806f003c28f8005019200340018e371c6a15042a4927d04964c0c14b84a92c65003e00280cf018e003479a80031c6e38d40b58165069a05b403e800f1f863ef401b8fb906c20d9c1af8fbf05de2434405880f1022225c720888710ea0e04186831500723edc11f8e331f824a5434c8fcc80730b44177816d069a0014064800d1e6a0b4c3f88fbb2c76091c1628fb5070608b48d383b0806f003c7e181a31f7a0bb40068f35001e3f0c001816b02ca01f400280cf0cbd003e0018005001a003c05d80f1087a003e0018165000a00340078013a60606aa007c00d0976000c0b28005045603c2002c039006e3f1c0098fc300d6003c7dc8fbd001a3cd40028fb104163efc41d8b251f763f3c38c804501ba38c2022c0131f86003c7dc8039000a3ec41058fbf00d620ec7dd8071101646bca8d4005808a00dc7e3806700263f0c0358fbd001e3ee4176800d1e6a000c0b58165069a05b4038880b235e3a9c14082851f7600143339547232e03347e28fc1060601e47e74071801a3cd416b8fbc808b01147df806700263f0c035800d1e6a2c9405e40458072004c7e1820b041e011201cc0711f76019c0098fc300d63ef40078fb905da003479a80db00ba00e475c80cd06063f3c04386670cf5021e0078fb9074202b2038c0671f7a003c7dc82ed001a3cd406d805d010e3ae401cc00d1e6a3ef40078fb9006e3f1c05780391f82004c7e18439016500e601c9626806f019c0098fc300d63ef40078fb905da003479a80db00ba01c406683031f76021c01b8eb9015e038a01bc07100263f0c03580cd06123efc1818fbb001e3ee41078207040200dc7e58fb31f6a3a9c0e9899a80e33f3c0098fc31f7a003c7dc800d1e6a036c21e80b31f9a21c4293406780263f0c0358fbd001e3ee4176800d1e6a036c03380b100e24c747df883b1f7603b47e380c11f9e10dc7e080391c5e202c7e691af0cde2faa076cfbd001e3ee417680db001a3cd403380b100e23efc0098fc300d612b4b2040c19f7a003c7dc82ed01b6003479a8067016201c47df80131f8601ac59240b180263f0c0588fcb0956591a058c0131f8614d4b23800d1e6a03040098fc31f7a003c7dc84a71f8a02c4aa3406780263f0c035800d1e6a3ef40078fb90006019c0b18165069a151c7e584ab09723f1c7e780cd06063eec75391af1016038e94e84d080cf004c7e1806b001a3cd47de800f1f72036c001816d00fa05ac2a38fcb09723f3c0668e57247e0c0c4058fbf24c23eea009c00301c6030400980670a3e059403e816a81c7003c7dc81a31f7a0bb40068f3501b6197a06ec34d000605b40a596368177065c0b240678026019c0668fbd001e3ee4176800d1e6a036ca288fcf1f9a0c0c3388fbb17d621848d788b31016109c003929a80273ef40078fb9001a004a01bc00f06a23ee2007cea5060e3f3c7de80bb1f8e1c6425682ff1f76021c1828fbf05d201a406d800d1e6a000c01b8fb7047e038c7e1800f1f96043c3338431052a05ac7d8820b2c79003e0068f3500ba000c10786dd11ea00c445f800e81773a947de83071f9e08d417483071f9e0bfc7dd83051f7e037406d80bb01da21b4aa640ed810e036c0068f3500ba096445188b511ea13ec374820f040e3ed43d983a91f96) (ReplayFast.packedGroup 6 0x2dcc1ba8a2081a306c406848738fb6541a437c86f1a721b4c5f0486f8da21b3c5d2486b9aa2348a29dc53b0b4a162c238818f28a9094615d864904a121a6277813c875f10241d748658b1602f2430c58b24fd217e3b585db0f75217610a856923f917fe4478893119a211c472920703b617fca3d48598afe54da391c6ef0e4521462b39206909f062c579484d881601ba425c5db0709210e13686650e56126c173483f88ae1aea41ec6c1106b1b14611482f8d8212ca415cb012a562cac08a8c349053058408848278dfa4a62412c1b309c647dca63438583660e12411c53d1045075612e826b005d023e0ea808e90471e249298b628317062c540811b1459164e2748592904308440ed481f903e2ca408b81151865207e5468a07023628e20acc15915a5206640c90d50e2e43a240cc71f0e2a436a409c6c918451ee63a983310f71203685890af217a415c4908f708fff11ac98747f18f7a27a490847d799a21b0c66f47c98f922afc3618acc8f931b243608abc8f8f29cc3648a788f333bf414b83072a111cd644083408e271d243a0874f0eaa220a385c8b918c51c061bb84b282d704240b546ed8ea61d243a78755049a25fc73e868a8dd7071c2de46e989ca178429646e7874a1fea370c3a524211b763fe877519d11ac66c58dd68ca70484098802e8a77170c29d44c58ed61312156c785055908b6198822c896b12d4329401181c20042353c76d1d011a8e23392ac8d3f0354aad408f840e023a2a4c58b0a911a763f4958885d7019417542358fb608d20dac78503691a4e2e78bca8d0b1904ac8467b806655b2337c5752b15197e3c28b3e8cb31ecc6c645fb8f1a17ea2d2c5c30b490b2e0f682ca8c6f13a4ac046238f421e7cab287f28c4303bc4be449b81d2126a309c33128f118462568c2e83cb04040f2437387860dca301c01d1e3917f62e294868bf71d8c6d245f98b961f5a2f3c0e71d3d1796274920b29ea07222efc055242516c609e814100ae3b7a1b3c36707d516be09b81251329168e2e584c9114915562ee94e6896712cc2aa459f8c5a18dc3514397874a33ea02dc39700b651da2cdc7e92b5512ce4c588c1096642222ccc4bb0e55155663894590d9a1b2c5b792cf1841153626c854b88aa465c22945498262104428c454787fe14522a2ce8b0f25150e2e58efa8a8310c43c284e90a9914ee76f946b0b4914e692f8b251d5911fe23f85928a6b08c4314452b8eda138429688db130d149e21985239dfa0e62290c11b0a05076e08d81da89b70ddc66c41b18362382c36f8e1083631b6436d8e0681a3383c70b86d71c290176041805d01a206c2268c7850aa5131e99d812f242d131631986df0ced0806101820108b9130637d92988973190432282ce866f042419b44b39c324bb4258c0ef164912be23595a109f204fc02b804f26ed12ae98886bc890b173c28a448181921c2438387a10cf911fe30f84810c4511f62a980ff1fc9119618e834088c74d5c4da4461853610ce18282968857487c7f695348853139423e84870b3a47d49df44278bb64892212c3b9065a4be2211c5ef09e2433a1eec0710ea254f21edc6a729f50f662ad808687af3be435e43b78d92380a1dac4a912450ec629c8168875f13ac23595a10a3501ae31d807100de4ddc120805105ba01aa1d0cadf26e605849904385a43a0d2649f888d11521cd41c443459f3611fc7cc43159fa6421a188c1350246265217fca0105fe045c08d8a3285ff2a1c08a8c2c85f3039c05442f5894a171423b849e85e71fac9c54195832a0da2175c0eb10750ba6082897285af0a3c1df9336859b10b43c484e90eba104421d853d06264f9451a824b005d0b2e07382c7809e0292158c7ad0e550ab62bf8ed085571bc43c087db0fa10a562ed93350b3d0a1e35e8b8f05c90a0e6c58dee850300b416282cd06064ffa12cc46b24b109562b0876709ca45b42ec88e1111623643c982478cda14b211dd4c91df508de2bf8c74846b1bc43e8422d8772260c083836c844f1e843d8421da9be2ba4963936d2321086e37980cc8433198c3a983488413105c9f741fb8c72526a0e9d54524c906f621881b985261a320dac64308661a220d1c0550096069a0ccc4312745063e0158021027906360c6811702322bf20c6cb27022a30c20c5c18b163e0454613418b822e04645794153a7ea054c2b5856d1a9901a6034962882f356d46b14007800e3fcc7f482d31fdd05665ac811518ed054e9fa81531b290556264919882a74fd42b48d54829b3d8c38a8f648297052c80781851eb9052e0b9817b1e95043e2ec8dae81f736e44e18dd481f34ffc4e640ed81da2adc546855b153903b60768bff150503b62b3881881c7038c831817b1ef1038e0c481771ec103763a3875506d9036e56a837b18f103663f283ce801f01a400740c58a6a17da061cf5f1eed03062749596817b1024ab440bb8fd249ea059c7451fcd009e272802681630aa41c3408789c24d4a03ecedd034101e615e86bc80e311ac35e406b8146032407491d10591019e3d6849d0946018607480a2808b3b5498980398202473201bcd8b0f6d00c63a9874506d5005613693d480273d340bf818f1e810036032844726a9001e003911505b243da003c2db05aa43d2002c0532959000e0038fb1000614ac001834d006e3ee40038fb1001a)) (q (ReplayFast.packedGroup 6 0x1ca01ac04120ea403c84a80350e2e4ef2020c4ad0082403480a90130e2a01ce33686011bc5010601a818100e63932008c0bf0a220b44020801104da1c9c2c58589002e080c80990931ec2428484f8181041d005e82f90671eaa416c00b9004808302fc0ff820d21ce4364878901d002e3de2008c0bf0022080c83c901321263d8485080178e32020a008d05920be419c7aa905b200a0104102400b88f2207406380af000a02d42e184f900a6278406380af000a11e440e80b5117a03fc00580f300660f84008801701d203941368730802f031c0578005103a02d445e81032296503c27c849705c203943d080c90d6a1d5c3e583c906c60a6a008c0e901ca031c06492af019e0b440618017002102d698b8ed6815f192415d86b88023039487d80e9018e032495780cf015e052c05a80b70196021405c90c72196004485740b7a2a23e7c8aa80b721c1032e0658157040e45820abc4a9040e43b48a18ef509f621b2065c1d7030902d6899912d1f1e436c8948525076902be07290fb01d2031c06492af019e02d4042820b019612dc057911d20ea3e1c89582fd0a4a3a52057c4b7015e41c47c190d102ae447a057c4b705fa2404057817d1f12092c86b417d82fa416c7ab824baac6395a0bec52500223a547b940cba1f6032c8928f852236449c0be8e491201082e04280e521f603a406380c9255e033c1788611041612dc06591391f3a437c8858ef510ea092c0be914e8497033c0648e3b1c4643e41a693f88417021495e40b5a1f602d410582f10c22414c7b690c5218614940be84b71dd1082e85c90a5216e413c7b490bb095a055e2928922816b02e405a90b9214a42dc8278011217502d600080b9016a43141028f6e816b02d40ab90531eda081e292817d07d9055e00080b90e324ef47a980111ecd02d600080b9040d005e16880b502ae0bec00b8001015a19cc85b8207a1863dac102c7192779055e13f90bf101a0d6482b40b5810a005c0a580b5226644b4ac69123257244a205ac2ed016a06140ab913f21ba00448a141859f4e3df40088faa82af0d6449093d102fa43b205acf9f22764f848704017a1f60b440ab80170ce602d43088184816b3e1488d90d32ac64f4200bc2fb016a12b430888311c7a4ac41ac80172236246c7c140b5816a06168a791391f3a05f49e840b585f612dc05a88310a4a0d6489e415785f643ec16880cb0ce612dcaa140cba1161844839400b81d2039406380c9255e00cc23c881d019e465c98b8c07294e002c15140c3818608140ff820b214d030e06181fd040e4172061d0512099002e1f0847900a6107445e85c30a3e125c3d080cb049600144f08653052e03cc0b092d325be0d3490a86b50186002c0ab818520ce07f482b4185840a07fc857415782ae08140ff90ad041e42a20abc157041e41540fe90648017030c23c81850016055c10790651ec602dc84d420f8e2a2afcae98ad282af41d484a90910e2e3c3a005c157106646a4444880f1cae002c7d18e651f49002e0ab883310ea01cc2568eb300160bdc7bf41858186052c0ab8833235221d44078e571f4e3e047d58f8f1f5e2204aa6414ba12e419c84e80b71ec9032e3a287891dfa1ae2019c3e108f220743d080c7002a1904019807f087210c4065849700a6107445e814b25160aec16e8005053e1a1c969414b802a1a041d988b7053d032e06586b305c5032e94582bb103a005432087a1018e032c76b952105cd032e21c807f018e1d7420888bd295a4b4c34382a28067190400a83e108f220743d080c9018e01fc7848033092e025c02995a7083a1414ac7850d0ae252042fb814b0792032a0a5c0c727ee16b40ea40cb87c211e400a803300a6107404b807f2b4e1414286881d1e1215c4ac785f70b72031c24b947d2c06032c37784810545032e03f928b05ba0a92041c035277901ce4af84bd12c500ce784807f0c82005433383e1103a033c06480c705a222d417182e705761acc9d0826b04d207540dc8e7b14fe1d1c20e80f30792170c45c84430a22162cac781690bee43ec02e80cb006605ec039820b02e6000c7a28f5101061842039c17b02e63d1a019c033201606147ac4033a1f6083c0398811015e21d40a592a300660c5c7e8407380e619ec01a8002841f075c7b08f571e6e083c04195228197032c0578eef1cae502c1778f651ec21ed47ac42ef8c4e3e549f48f90819743ec438814b254600cc17780cb1016395c79c8f83062f020c48042efa0f241c43da940a81970dfc6c88627223612d489040339fea3e3c894913720fa00cc065414b9d660c3418b82ef0e3e452202ec14b00ba22ec438830d05e2205245dc0af1dde395c7ae86271f25017688e912d25463fc47c3912505fa12dc02e48b9818e114c4f084d70bee503a45bc0c704d6075420e92d3117922d615e82e2916709a41a543938726580a1d8ce210c260ec2458cee107aa08ac59248af98ba178461c48ad9c3a3782455c6470c92194a352d1d10d4a433a157c75d055d019603280492b4907ce08e81f2914b13c42a848a382e6426a450c003205a0b54818489f97c21b245f9489d831a281408d8a369133226444e8a510aba290a44ec55f0ad632c244cca41192e15946524897a2c21c5c895489399ca470c63b48818f22576438a871f02fe41f243bce0f1c2e1a5470141b1970e) (q (ReplayFast.packedGroup 6 0x164e2b7859288ff4d242b7847e914b17a4452493d8142174c0fb491385220f223dec1d10f791f6e37e80cc866b0ef43c19343066a50ca155d2630de20aac4898ee728110cd619a89e2836f1f6c0db49398f0217bc3e947e383661f8a49bc7050fa124d62e791ac924748a40c0447b841214f21a2c3451e7e11ec2448f3c92433ea40bd909a923708ac066423b8bd608ea078d3b101e106069d8818081734ec405c40b5a76202d2076d3b101d9030e9d880c2816f4ec405b48b1a76222c2455d3b11155177e9d885de83ab4ec40ea4653a762194a411d3b110451ee69d887b88a734ec429c45afa76216ba258d3b10961131e9d884c680b74ec402d42cda7620b32174d3b105d124469d88994921f4ec46be4311a7620c421d0d3b10741086e9d8821a921b4ec47194905a7625482481d3b116c523fe9d8947c91eb4ec4a4048eba7624b1a0dbd3b1036d23a69d8956e91974ec4ad448c7a76255da15fd3b1057d23169d894d6917f4ec4a6d48bba7624cea45cd3b1216508769d8821c916f4ec4a5d48afa76252b2453d3b12701224e9d88e5c91134ec49aa4881a7624d8229ed3b10a7921d69d88e8c90db4ec4709483ba76251da419d3b126d920c69d89292905b4ec441d4819a7624aba22cd3b108b120569d891c090234ec459240cda7620332406d3b122f900be9d8802e90174ec48b941e789c215740f342598bd6433a11ad3b10fb61bc412c8235056e47fc06642358de211ac12c93cd049e1d1418082348f971d7c11347c1a4ee16ea3dad3b113be11649e5464f8c9e195c9ac471f874653fa248d3b10de21ed4a0491ad09a61244a6b871f0d6d1ed69d886f10fb61ce439e82352b3e5412398c2cf1cfa0c043e8468585261a1238fc74504690f5e4799444815702ac0a54095a76254f40e2846b072a0f5c35d8b2509a602549874717857a37a403c471581564dac028806e8e271a041ca953c8d0311ac03886bb0c8248c233dd0cf289e1d44313c5c508d601c4aae85ba8c234ec405a9531005d18062e085eb0ea21d142db86af064516b63ab859fa7623be2292c5751179146608f850c89cf1bec273450da7622ed2285d3b104be384c32380b8847751cc39c943f038a08ea282c6fb270d13ee27c81c6896b0f0480844978bde15420f9c1bf03e5122e201848489030e540e543fba76204d4a0643ed81fe05921e5d47502c90d161a28f3a876b1f941ea43b39ec60624832437f86f612ca1acc17b02ee3dea191c5eb119d0c5e2e592be862b1fac68342fb8976502217bc323123d0bbe2b091ce855b1dbc1d289a884ff170c7ee424b8a52409a11cc0a105cd083e1938bec841b04e4a51957a84174f343a890ce840f18d42cf42058aba4efa101c5c91d9907fe8eb86b88303535c63f40bf8b1604cc62589050eaa060405f41d78d6e1af4181955e830b0c0438940bf8a924cec1ff80be83030ca4482417d881e16248f787ad260905d608b95f882e33af45db855d1755008e0158023242e4704932416f8e2a1c7c899415792fe0b820a9cc45115e311a0a8c4ad248905366e185db1bbd00ee84f90ef200200ec823414b811a000a083c52102361cd2081c1b316a503ce41688a707f503c68b9851a81db34cca6840e582a603b2065cdff0d8237ea063c42f2be1030e329851881731e8c05c40bfa2e62cf205cc757016b13e405a40b7855a13cc9b340b589ee00ba041cfd3062a3f54244908c80bb05240ff90fd041a42aa008c63b104e12aa005c50b2345000623c87a1018e20741f0800100ba004417182e705761acc35a826d04d609a4005875d0ae2386c6039381116e194c3bd86cb11261b3c3f3401180020b9c23c881d07c2000402e80110f4209ac847800a80bb170c173826b001500d68ba8deb1b5a156c6c140339dfa0a6a00bcddd1b3617747004011802200cc8cb800107c211e440e80cf018e0b4417182e70d6609b4135826903aa1074079807f180e562400b85f72afa22f42c584430b1203c41e5805d0d9601cc02980350916000c0b98fda80a71b3c6ff4035806a01061bd8c62806b0dec736401785ce09ac136841d0eba46b2008c00107c211e440e87a1018e0b8c35a82e704da09ac0ea841d09f2041c084875d281e5624008875680174c5c20e400180021abc02980e5018e0324957849700660f8423c881d0f424c5c20e82a309d6581c29e87570f060d8c9318708800b0a2c14d400180a60394063849708f220741f080af000a02d42e1800b0002503c152826d2b1e15c48d685f680231f042fb40018066002c21c8479018e02bc00280b5103a03cc07480e501924abc2d981070022039487d851101d2031c06492af019e0b4498b8c070ae2162c2c18589002e000401a8041010601cc0b790091e9e3d2c7a486110cda02b2041c0831f1a1c647d240838e2a1c5c7c340738d9e2afa020cfa71f3e3e3c7a88fad1f5e05bc294871f153500d605780e5019e03240ba8e5710160dfc0a8834d2109000600090e11efa43cc80f90f1103205c42948a9a800343ec02080012032542c01a40419eea3dec7bc88190cda08e2000c00121be439c80d8529006b05c41f6400185e2184438c80012779005e01a906720b60bc400b4035806a405c85090a3212e41f47b2818129561c7c55a4035808200d417890752012083c83d40419ec23d8c7ad8f5d029a) (ReplayFast.packedGroup 6 0x2afc2b28787052636ac081860318c5010655f80410f461e1c3af832503a6485c41882930c0516c6093802e894f565423180010fd608bc9758d01094e366c0118b471c0208bc3f585910b6237042f0886307091b961bd8c5e88c71a6423180010cd22aec1bd890e8cd3164432f880d25ee465c597465f877e25da231d5950f0e118c1498dab2bfe180c4bc45b18b82203431444a7877e0f32231c023000257fc76982930f0e36ac301865f0b62129c3348c4908c6304a334ced3020615945518a5f08c706cc23141039da619a41d188e706f6040c55146699da61d9c4fe814906f62a8c52f85e103662f7232fc787052636ac3018767048e129c2d8865f074619a45188c2b02ea2324387935a8cd31b94334478f86f62a12372c5650aba2a12334ced306f6297c542831d0e6a094cab5465f8f460a4c3c389fd06d600c43a083ca8b632bdc1bd89fe894f27cc63344638e1e1fb21f4c5e109ca0dac1b783a302922eba140c7510d1509561ff8652848f17043d1875d0b0649fc45e85b102024b4c3208b38841f0cc4a6741e780822afa011c3150003008c0008ddd0d32376414a89bc80470004231825524362afc2b69217004649940898135102a04e46b781e72b2a38041238d01077234a41078dc0848f4b545ef8383048e37042ed92ef08ae1b4c4e68d370b3e0a0435e4247a5aa1e24192875f0a1627320f3c46304aa00041f49217027235bc0898df30eca486c55f856d064a366c4da81e709c223244a088d52b2a380400b82470d4d0fa60008255052b1e1c90d8325242e008c9328293102a0dbc32f816484ab118c63189011be61e3c231800104aa159c2b08d6f2416366a12ac08108c60004aca82211c0227944e78d6f04aa21646cd4255844205b44eb89db039e13843348d010772260c9a081ad1b820a545a983e90fda095407084a70dca206a4e7c081025a162cad74669863a1d9427089cf0292068408989b5119245e4a7b8669279d273e4b5852f0cd23c62480c46318c657fc3c7c37b157d118e00084630d32485c96a9265102a36ac480446388c61a643c78c5f06f62aea3c7d5950f1e26de14984c7037a1904ab280308f1f118c3c78979952a0dec61d478fab2a1e3c10b8c6691cf0dec52f478fab2a0dec10b8ac288c70004aca82210d3257fc6fb8081042e21646cb43c78eba1e8c473906881db04940784001800203b46ee86991da63762076c3c7168e000419687a508c6318c3af92d51e064c4c5ef826f04be27343698d372b2a260c70081ad020226742cf93ff07fa11a407686d500ce366c3f693c11b81118e3c8832d06f62afc1dc89e32b2a4be44bc8e011b36005c6f98463057a0b0c1608bdf0e121b4c69b93ff0f1e35bc32988648f1f1e3c3c8811b09c226d4464917911aa091c9e744639bf2499c1e6894504222d121e3c0010d321b343608ed317b65704a0f40c59b560a4c3c3807b00fe14f41b5836f078e214a000c0c500021e1c1498dab08c6180e19292171caa2672231d45906f657fc3e440c5818a00041d7c6c1283d03166808001018a1e1c1498dab2bde020403d8abf0a7a0dec1b78c6325aa4994301899c818b1e446f99595139a4b546318e011bba37e41bd8abf01022794933893f128a21ec479860704220a8c15295530342094c08984648003000434c89cf0f1e1e44aca83af16862d2c3c386410526131c34594bf165a1b5420f85dd0d4e25044a288d911e61ba429694451666137c2708b1b219e2c84062927e875f273c1d780008857184ca5043afab2a1a643d0846308560ebc320890f98be4b54480c6cd17b50ebe34c83af098e573c62f935f064a4d14b0744c7852652621d7c791075e1e1c1498dab0d1626dc36a8c3b18ce28c42ee8a890d4d118e34c837b08562aec56187870c820a4c34594bf0daa10c454a871b28a510ae04095ef075e0b5e2bf815f05ae28021d7c6991bee365c10bc71b0e1e514a000cb472b2a00046319217022649940e983250ebe273c68087910f421e341a692d504be243c5ef821701da0ba4323859f098e04040938abf1ade21746e0953d0da646d210bcc631c022d1c68080171b36085c55f8215244a10ac47886d31b82079c69b8d6f0753173c1d7421798c6275c4ed816d017e0df46b7888503ce267c47889410752181c30286a7042e2402000ce01139e34043c7879106f60c7455f808113ca0004315875313d235bc2318d9b0afe54dc97c8211074626a24f4c7510b1622ac2a481a702b6167a231c4e10236118a000c0812bde020415180811a020c74147828b13d20a94129826b0002296e2bf815f1403488c066400181021e346cd87090d6e551c39a8d6f0b16202c915845308a246d400084dc8e6b138408d87350a0127a68c389e093cb38042eb85db002e3fdc6e049e18e121ae24e7c7a11bba1a646ec82931b561e1c32089b7137b314c1bd95ff155d26de3af8613133b21b4932499b83aa55aa4cbd56b0c260752487c75f0f421e1c3208dab25a621b2352c3f30d490c4698983272372097c13792d70ebe1e941748997121e0c443208127023e261a4cbc2e9136d2656279890e931708c41ea4987864e46e41378927262625f6080813e92e711a4033496f91260afa1a4c3a529a6176c0d9834892c71bbc460495f9c324bb44aec919046511fe27485c908fd253e1d1821124c5)))) (q (q (ReplayFast.packedGroup 6 0x280634c89ff8d821b345f249f3876200040eb82d710b609b41bd89e9959a1b1c50f48838d821b2c69e485b800227cc4f4863d0e961d44000821d02c2199420981d70f121d6c411885b110625224f9c3b1000257f40eb8ba093d3198400049e5ab66359c2b68a8a90c7308c259845b1899075e3c4875b0f4218ec961925b10c64c54574899b120a24341f1832d03ad26f631c84c6936f4f544cdcae904e600ba4cbc7092a11243e20584c90b46496c8dd844a9203102c69f42198cc6086431e863f01bd1b9643a86e5089d216e6dd866110b61d1411648f59c0a1b1c5f348e781921372456d1fb09b9218e3ad87a10c764d7a1d8d0890762386242dc83311d6472242ccd2f0ace5242406c6c509651cb69ed80a28dcb551c24f468592960b8a33fc41525fe565a334d2ed118242242588e188c9f15d406044d389a60332322d3e5005d011e9b5804708a9180e8f1935e84ab162c45e82551dbd177e27085dd175e267c4d4811302924f122d8c91f11b219ac39645af955e159c54245ab98de0dec56544a7a5da12c4395400180024c94253453587621caa253ce190001118e4568db2849f093c35d443789d6170c37581010b790fa6556837b02a50f1e9bd928d2bc90ec61df8246870b1d743ab87a90a2d0d9e3ae87a309d61d5a1afc58b0d161a343a886450c8610dc061431f8eba202c47a404988221154024851c848f13640664213a9de24fa09dc13b0e4d07761f993be8373353c6b041758eaa0d7c2ab413b9d3656dc33e4103864a059407f834681bf04ec2d840db8b9e034e06285170a2a100c32940c58b9e13b44058653082e147202cc7510cfe155a020c7ad0e49008e27583c68003010400086970d36008c16b80c48083008c2d584c700b226dc3a5857f03b9008e000869b0d2e01040118669018b031434b869b01a502b640685350199008e3c380010d360a4c0dc802301be3102011c1b92bfe000434d8787052636ac3018a370aca036c0e78041015a040c3ae8247189a05d463c879f0782008c96c941882071e1c1498dab0c0630c4081831906d60dbc1df885303bf01fc15141b980021a6c0dc95ff06f62a6a0dcc37b0371008e6d582930f0e0f0401192d9254e177a0eec2930f0e0f049a189fd00620ec20dcc7912bfe000434d8ed314ca0c7406d8339039e0a4c3c38041015a040c5458247155205d456a86850f9105d6272878707d217843a981b881b70a4c3c3804100021a6c06d831515fa037e6d5860281b757fc000869b00820c541bd8a04815b0774783404180021a5c34d8041018a000434b869b008202b4069c37b158d02b600086970d3601046f18da1015a031673692d501a502b6000869b0d2e03145a7808102da15843b380ad2b6235dc18980db04560a8c14780cc81b7162c04081ab035204c409082a3051e0a2c06f802f07fe0d9c22840d38da22f9a056c0ad069a138408d8175136a342446488d310ae260c8bc88d5109223bc0d6959503be076c70680d304261774a0986a70c9e14bc17e953f063e3aa2062c5610ece1a5c34d921b1cda273c6bb84e102ea34241dc95248083000434d95ff0f0e0a4c6d583851b560a4c000869b2bfe1e1c23180c501b61d746d5829300021a6caff80410f0e1d9caca8603094e08541bd8c790bba26a436883a316e24a9c4cd44a78f0e0a4c36887c9143e1e84320899681b736ac14995ff0f0e000434d80db070b180c1c240db9b560a4c000869b2bfe1e1c06d84639536180c1bd8c4081b736ac14980010d3657fc02087871da65654301846318f2036c61844638d36118c1bd8a8a88c71d9c34d84e106f605d45324295865a0ee45ab898282eb0c7432740db89c217742b08787052903163c380010d360a4c6d595ff018a180c06d8a0506f62bf206dc787052636ac3018ed30d3601041c281750eba174406d862308c6568c1b7836b0b5e552443381f488c717443aa853d08224b2a1c2cc5906f62ad20bac7630f0e1a6c0ba8c31188213842ee829583721d4c018836f07460524ac241b98ec61e1ca5f868b083e1b54296885b279d05d634d837b14ca2a6c545831d0207138432740db8ba20a4c3c381b90d161d442d78517087255ea062d5ff00021a6c062959516b50316000869b052a565406d40418082364c2b28ab4808315b42b08a9a80470a4c06282a0800300040208789020615dc0118b47272e380423183850b9213a4a328e1b0c6e0ffc29e8863027a00a40ba4385957e2d1c9cb8e010aee1e241bd8c63064a49940e992172c1e097c17481758742058411685d70bd20db468083851b81040e02080010d3205d408184a7157621642e494651c360ffc3728863824e267242cc699272e37dc55d8577039e1e241bd8c5f064a49940e992172c1e097c174802b02c208b41d088a5120633f42eb8dbd070b0e8c1c244a780820004231c577010208bca9b41758d32000408183151685040e02080010aee01662188789052636ac2638c5727a600bc03d845100b20a7a020c4630206118c6cd84a7157e15940208df300462d1c00088591b82218c46481751ade0dec631926503a6485c093825f101626741ff8ff890c717843b3917911aa4f3c33686e890b32afc2e087a306f64afc63148318102083c150890d005e206e1f584508083118c0208103ab2a3802020c4631b36129c0118b470082) (q (ReplayFast.packedGroup 6 0x1a5c66c4237893614ecafe866923d608dc0008a0122e2218e71c86c727bd14ee11b86691741136e08d95f8893719a411b89cc869f216c5b8428d970a1b4c6494237851a08dc264840c846f08dc146d18b0936456211bc7910cd208dc146924b28390a36146869b097600041a784b318a630ec62384db18cd0d3e146869b00020d3c26dcc4b0fcd0d3e34d800106ee3354661821719550a3611b875d0cd20004385834f0b9e46b426d8e6d18120a347ef44db8d2e1d742e791ad000219a426d8377051a2caa1a7c669046e12ec473834f18b23104431853b08b2464c2fb4863989a218ca2f434f8cd2000411b834f06ee2cac625c7df12450d3e3348001097617dc29d8377198e324c66f8caf267232f211bc791081a0d3c11b86990d36312c0008c5f099a1f9a625c69b0d3200043f38377099a333211bc34f081a19a4000870b189639b46048785046e3f7a625c6970cd200041bb8cd9165613363c28236869f1034266834f03021a6c3608ddb1bfa085c6cc434f881a133425d81810cd200043858c2d17fe12cc62c8c41181230c463c862f09c215542ee8605069e4e9a5ffc66900022ffa623c6d928a51036334941c846f10c411b8c5707fa1034017815d016d311626b843124be17b47568577247e153a61acc590ace30c2617c7670ed232aa616c7670ed232ba611c40f231530860d580ff03510a362c588652456048427681d505190d7e18d8c82851b1d1c329828d273251841af453b8b8614ea5ffc6c31c712fb62b8930c97d710242524be79016151c09e802f07fe03c22a3c58b0a2e162c2a38652934f10c44744463934e118a5eec43f27352f2e2298455085e10720abc157053d2ed600f825d29e12ebe015801d057e0ad40664bab80fe2e7eb0382a28aa3154421c8556820f041c5cf800113472dec70c807f11722cfa0dcc9a303712ce63b28b38973f041c3f488c129120f3a3e2d2f7010215fc3e24b8f86ee319a471c4cb2496173c20488e3094a2646aa389908e5b014439645afa0c216ba5c4c08116f70a9415193f9060e23025bbc393028e0d1a5b7c5d124162602106c139041a0d1c5adc41107fe22024c0c785086215c4274847d1c350a0634684990501041e083898116b52db63aa832b1fc92d8e6658567194d04d68dc834b026a22025adc10700360004592cc3f0def38641e486f705224774a6642818b6e1d1c1404987819208941e49262922722041fd834684074e3451f4107820e000461f92ed1c32244c12f826f16c6261c101880b0466032426c807f16b5261e70c92ed164a261c4ae4b638fd2020491482a316bf0a440664b5b87920a8c193813a964b386426a95b9299a261c1e44913853a3c0c4894107968a47ac4a68b4527aa094c9ba840108260fcc8f594310002166c46086f71e4641fc4b78377164a2d6c2b3810696b72dec3698c88894f01042538ee08407135410194cd046203325abc58b1dbd2d16871898c967f0f0c310c2470e4d06663c28198808f509c02340bba5da38643f488c10c4202ea59cc7670ed232b2342c68505c12cce07382e2965f10dc45e4b2d96560ddc7ef4b2b98120dec5274b2981d2252a593c0df068d2c965bf86d319151886310872a96430e8c63f4b1f8282000a580d3ed18992b1e08d8002820f2b1c0834ae996d22d9c5af834915b1041e64084b3020e2c3a563c6c716ee2d7456d8107863a041a544c22b25d929e620291c893ff11bc91949f3a5a604fa4dbc09b09410006aca800091eb00bc4758d328f7327fc47a465f910638143628d3e843308649ca8f3087bf10548e442198bde4a3a000c00107be197c207925b043212cc360800107be103c10c83b124b6197c4f9421984e2086232fc7b90d320f7c1d88001081e496c8c5865f13fd1ee600087b924b6103c1ef49019ff21994276883589de266a295c40f0102162c8bb937e87bf000441a92c304e218ec98a852b12021a644db800107be20d2480c001120220d60009533106a14ac4174835800254cc00083b10a5612cc4f9840b106927ce259918b106126de3668b6c9203496c96182710c764c541d8852b16e2102c42dc6d3184520c63638b708a5714ac418885b0002496c31d93150d32102c36686cb173d216e00083df8c76496c3d0875b0f0e0a4c9d183df0c2626da418c52b15121a64441869900024b3c4ff465fa8961e1c14995652b3514ae1bd80010f72496c31d9315076214ac5d8840b0da6346a295c8310f7214ac000925b0762102c31d93152586197c50f86d314f1197e3f5822f0cbe4bac991899690631ee4000925b0c764c541d8883117ea102c3698d4a906300043dc925b0c764c5429588310762216c8ba83f31e0e102c48093bf119245e44f985dd0d4e19b48f449f397aa1b4c6984901977e1b4c6924831876200045f386d3120114ae000925b258609cc574863b0f42216c1d8875b0f0e0a4ca2593a30daa107c21c83df0a7a02e44188aa915362a2c56a85e10aba14aa3dcc37b076200043dc89e904da27ca3dcc85b15121ee41d8800126c609b45d047b9810200043ad840b15d21ee410e91c902b61d2c3a2836f051e21d43e2c7c5089d2a261d880012896559400087872b39243e487821d02c222924f9cacd0d8a57f453c485b8002075c1d8885b04e227cc25986c122e127ce000885b04da27cc00089bd03ae) (ReplayFast.packedGroup 6 0xa748c391b924ca0a9403d880906520cac69a8297139a0c1c4df4d35853a01fc5af40378ffa362c01b89450da223cc3038dde9a671b047034d2f858a2782691c9bf1399340622b89f593ea329e13a8ca70d922f1c5e88be3175a4ba45f04ca797ea2f545d8919f179927d655f8a0d13ea283c50c8a170692288a55fc6cd0da22afa13ac6cd0da22d1c6ee8d011ade21746e0426393c2273209ac13504c609d448947cba626006c0f787ca804300843a987490eaa52e42ab94010bea171c23394668d7f461c5c983070d7d321e2349232962b321c58a8cc114a647f465344a78fd2129a355d15d0d564462688cb491b86340c8fe8d70811f44c486491192282410c0478ffe9a131e843208cfd9cc226540174cf5903a12aa490d03f207240da46bcaad22c906267d481891242064c87544b187aa12c41e7460d8ebe183446b494b8fe61874917894a807300e4a154cef864e183469a4ceb8d7e0c24a034b93a6461af2576c2a312ba2e7c21987eb193d1f8e5108bcf170e2e4c5eb8bc10fc62bb264fcc7107992c9e4408b26992f173c2514c7588d21ee2623c89323ae1af2566c303058926fe2cf86b88c37186c78843b387660d541a89080876726fc883435986b20eca50ecc47124125f656686cd14391aae355916883a7485c0e9897d130531c6064823298df1d7c19380b890ab426c887835510a9311e0b3832516d91a7e7ff91190d3e44c25d9c3090791262e1aa8f2492bb0a8c21983ce88c311841e7471987aa25741e7450d9b3a370c2f08e02890b1fac4c542098b9e1c2c24285170806049c104850c821f05bc8b491310e32457a07dc10f01f5270e9068c1485530aa45d940fb9b2637b42f080fa821f270c08780fa988b03bc26e4b6da3720d1c02a919a920310c43c28b6d0aa646e41a384f52c190766207890080a3076420a85cf2966479402880f12bbe028c074847723a5070623381c1005d1f4618387d097ff4a0464e4b458d9e2fe224bc4f10f02125a53cc1d9082a577c13c80f08b43170cafa41558b2247ac20585a309920554aa3830b089909de13b85a12372100420988809403577c062959692e3105413f49618c1a0e7a4a8ca290ace28ba2fec4050bf9242e20a8ede91d7345425e8d60824b04dc09288ea91771d1ca11489da79622bc9a8486d802a09b4a9382e08dd3326c64f8ca710be326236ec12503a9063644e818d151518f63a48b6d085a2202104c75504111466193851880b31d1402c41758e9205d21f1c7670db90e463b686e8862f1e8418b400b87c6002a1aec63d14f106161c8818482d70d740b5469389da1a4a026c3252c1d0036026800c8faf3a0c970453b8fae1b2429d4167aa7253640b3419b92e222cc96b826905c225fc0c2829b03360f3221bc471086d185e30b886c912f1e1421884e90ae23f92436d34d168a2732380c7011ff104ee11980eb01de04ec15144598dea0f0c22c872681bf037c436834a84130ca406f82091101215688c8f25221d040e19287870526040c1b747b9910222ea385c75509de13b4286470188220ffc06f880b2831197e218878509d211f498643af84da0a920d0c8c510a905be0b7889680fb01f42e981a085cb04b42e881f482af4b5c00d405782ae0b9402b423786f628fa02bc00102ae1a6c02b853a825f17244c0405780ae197c09789cf046d04be02b80bf0cbd00966c38024816f1b64353407d844201f202bc05702ae1b04380405780ae0ebc32f812f0cd2000405b46438c8610bc1fe84f72ae5197e0ab869b0cbe1c2a02bc3af0cbe055c02b869b0e171b041bc8abc875f197c1d7815683430884a3f81a1014e3c0491487ad28cd197e0ab82e58cd21a6417291eb0e150b9632f92cf0f71079653585651a21055e334800102ae07943eb415785ca19a40ab81e5139a4c6c095c37728b102de4b0832b0256020411080b702d606820f2c15705ca00041108081043a04749f8947f03ca4bec0fa41578cd2242c11b82e50102055a45dc8bb005214320abc9cd25ae09a40ab490ba69a08da419ce010d2e3832172c0010cd220cc17287c891070de46494833a69a19a400088332772293a419c66900020de41bd8c0890131d4c194832b1066350a383c49b06f2574c55f45418ae21502376c9cd0c2f1d7c13492d712e21bb417042e586f21f5a02bc5910002020433482e5010216446bd878508622ea42668ed7188a523448894c31216015c30b927c8a33146498942e5845e0aca097c237025e18e40fd8d431012100444040b79752133447387850862315c3e280b712221c1c9fd412f846e19a41728081283a27344b888b3065204bc45d842f1d5d0b9611b866905c91c1e38387df11591f1613790e485cb1d7ca0e89cd04d24b5c4b888b30eaa1d4c194832b0dda04bc01782e5085e0ff471f83f08bf316444a841fb84e607ea29dc6c1199d10363f5822f0bf108de11b882f06ee1f1420682370d361a64000853b19991f1620682370d3600048f586c11c11103611b8699110619a4206870b802a2e8211bc70b0eb608dc3348001140230245ff840b23d647243a587530e8a1f147ef4bff940212cc334883c94031c2c50091eb0a774b3c29d4b2b998e159c6514a018cd200041bb8c930d8a337a431c58b25ed1c2e3349459000219a45ff870a8a7719a400087b90d32218a24dc00119a2))) (q (ReplayFast.packedGroup 6 0x176c50b40c7956e2ad455c8cfb156102e6032827104d2492c4fa405980ca0d0c134825f0ebe016487187e925da386416580c70172073c1fd81390f96261c0f781e323ae0f2437b85f7044e20443f78b7b0e4e11243ce80e50f16270499e81df0506041c89891191ffe1aac2f140b980b24bb4032834304de097c3af895f01721e943a38751101627ca063c05925da1fa4871806504d20d0c137827104be1d7c17480b903de089c4c640b9846631c409d8baa80b3031c02c806504d2097c1fd80b9068609c43af816f0f3a1e2c5ce83fd036a471407c41dfa25e456c7fe91672a9e445a0dac3cf036a1e9c4e040e38c8e038a0dac5d3079a07b4251416f818e016409c875f0b2e1f942bc83b5079e1d0c0f78866818f0194134825f00b20fec13782e9018e006c0b7846d1c8d05be02c80c700ca09a41a1825f07f6048c0b180b90a4e10b4138816f0bea153a0b7c01b0c8e10b406f83112971031e02c80c700ca09a412f83fb085a02e4138816f292a273423684aa82df171c1348123068609c44e6826f04be1d7c28585370c2104fe3638e0681c71adc35e83031725037e22382a2818f019413480c704e22732063c75f00ca09bc12f82e906860164091859f0f421d5c40a80b904e209a40ff842d079a200c06391a50a9d031e21680c7088e241435f82a2818f0c441f840b980ca016440a8123041a0d0c12f826904de1d7c9b48911085e02e42cb80c70f4a006c06f80e30e8e0eec24a89050d6e19f40ef87da818f1d7c032826f04be0d0c02c8123102a10bc05c80c70b8e13dc321813f1a6a078c1e685f717660f241828280827f171c2fb8610818f016410693690ebe0194137825f0686048c40a842f0172165c48882690c2e10bc3d080df01c6475c0638905039a33aa063c747085e11441f8844b00fe031a071c3cd044a1f6c5af868c81bf10bc1f295f30d1d02e64748d09291606d202cc0650686097c138826f0ebe016406f813f020a040407184830f1605bc05c83ef23c60e7c35a85f70b7d05be02c80e300ca0d0c13780df027e0404241878b04e2097c134875f091e1e94677839f13e61ad437a875f0f161e944f9862b027e04041a1839f23be00e41dd83a301ca165c015811304a618341f9841d0d6221d407d8aad02de0de466e892b1252215c8bc85030dd118364fa84dd80ce21d439d849e891f016406f80e300ca0d0c137813f0202120c08980e500ca097c1388269091e475c8e2883e891f019413880e504d20f3463893231a7d120e032825f0fca0ed41e7871912ba0bac1cf40e380ca09bc06f813f020201641a1827104d21d7c9b4859701c60fbca15892702020e7c18087a3020a1904a9e92d31dae12521f7c7190f5a17dcabe40e381be01649b480e50b2e0194137813f02ce0d0c12f827104d21d7c2f983ef05063c9c8979165090600e467783bb02020e7c9b48597020a00ac089864125a6038c24784959a9a1142241c71d0e0d0fbe06f805926d2165c032826f027e0404082802b02ce0d0c089827104d21d7c30b87a10c824b4c1f78039073e0eec0718483091f107443a929924ea53943ed448381ca165c228807f0616123c3ed849f021e120a228c2a30d0e1142247c07f0fb62f72241c5f301ca165c07d8ffd22b64534a0a84831105038e1d187a10be64da407285972a1a137420e8495091e219c087889300fe038a26ec3bb08de21d4449807f08a90fbe30b805901be0194138936901ca044c1348d010c82209c5c940df80b201941a1825f04d21d7c385812701be0ffc48083ef0f3a145476f878b0f5a1ea438c87570c8e18321f7c059120216243c5850f024e019412f80df0e160d0c138826904de13741b383ef1a9f17dc2db44dd8ebe13743d285ad0c19137638c87a709ba1d5a164c3cd257600e42fb8c710c220b22480c12700ca097c06f842f0e160ffc137891107e209c41348617062311a44fa403980720f3202cc05900ca09bc480813f020250ac1a1839f06020c4412f8aed1a9b01fc0664d438da22fd2029c0531a9134f63698d4092030194137825f05d2049c06f83ff0ae234f42168edf0f5a0f5479791ab1ae91bb613889f480b3019412f87190f5a34f4134827106862db402c89010dda2e7425789cc8ddb1c643d68aed061617d42a7843f0876350a0ffd1c503fd016638c806504e2097c134805915da35344fa40598e32019412f87ad1a7a09bc3af826904e20d0c5b686ed00b135363d6830b089233f622384a480b31c643d687a70bea01641858d4c80b32bb4151805919f9353622484471a8712944fa4d3f8e1220fa69ec12701be0ffca324a8795962a5c4cf8a869a532e8c4fa498b8be62ab484c9117131644325d1c3fd10ea113a376c6ed095e27d25cec06504e209a44fac9f50d9a1b2c3648b9c93eb27d45ef86d31a6d27d636786d1174520fe4e6883f13e92a2e55786951561038e07d80e315362b54545899f1569202655f8a1e8e0f2d646c18dd31a1e2b4c42e8dea8deb227c36686d11bfd1ac635887070d321a6c6fb8d6b1bb234a46de46b199ba117449588f910ae19742818d7289bb191c4e640c788d21372032c75f24ca3c0c1a591b90e9e1d243a98329054a01943588e19053a10cc37b86f5018d1ac693282a500fe202414e82e116be3bf2141cd8b05061ac42ec8db09a6b17dc2dc48099e06) (q (ReplayFast.packedGroup 6 0x8601c89c7004100e60108045134200e40ab92d70f8a1464781931300560c9c49381c9131a119c1fe80e300ce00fa022c021008a485c08f926500724b541929533010227349768e1906260a8c0ce83630171011601080390336008401c804d269a273201cc0210ebe00e402e804513c60b0448d948e811f34c42b38d1a808b02ec3ce803900421464323802d0f8a0204047804518de11b43c5842f08a60acc35b88c70d79011604780bb0072008496b8081008a0acc115889281c70ff426e4045864e0e641cd82c11e0201140d4408f8072008428c864713424b5c21680e308da023ca5c40e380720084193851900564c4c0f592d70f8a07241cf839b0602038c1fe8c7509b9038e01c89a125ae27d206fc8330d321a6c6fb40bb80724c4c0108519005a26840f592d7064e1e843e280810ebe15fc0ce8595079a0eec05d85270f16037c4e0860c817710bc69440a795c63712047c3fd13e900e63af803900bb1fa425382268073008401c9217023e499412f87c5005e00e496a8021010201748c382a280bb00e4323953325aa016606389f48073008401c804d81022c945bd4039807200849a6834b11661f143dc80e318ea27d201cc0210f8a1ee4323802d01020164134803924520f3c1ea91d7033a031c4568c4707ce095a01cc059009a0d0c13480210f8a1ee4323802d0f4202043af87e501c60f844e0878b08a200e415191d70d061ae2026c34300421f143dc802b0f421d7c4ca842d0afe09a401087c50f72191c016808101c631d41f0804d089901669b18020809b239c6974039833a0f32010c0211e4600e498488b3139a00e445980212612016201cc03904d209c44e68021007209a40264059862e27d2026c3170dd900e6010875f23721d543a787490ea60ca438091e713e601ec15240378ad60792010c33900ca097c134826f0072485c1a393130e9222041958579006e438c3f492ed1c32257c11283a323ae08340b186f70792029c4088b7b08664ed439384bb088a112421f802101ca0134083805d00b2017e3638ace80bb2f045eb8b8717ee1dd42aa4059914205cc7ec907705aa41ba026c8551146410a01bc039068e00dc989921700ca09a4137888104be475c02691c5065609c4691404d8ea61d2421795f1291a1bf41e4403780720d1c195806504d209bc440931304e200dc1e68ee1044a2734071846d08d2029c42040378072485c02c8167068e1d242bc832b00ca09a413788810ea61d54989827104be0ce464f82c500ba013414b805f079a3b8410881c70bee145c2dc80e50766262c58a8013061600dc047405f993e2782026c7530e9210bc026948c80bb00e402c83470e9215e43aa859716b63b8428d403780ae034401b87e280b300e41a3832b00ca09a490b826f11024c4c138825f0c7a10b402c805f00ba058c06f802080bf019412f826904e209bc01c9217068e4c4c440832b00b21d24216875300be27343a98163004222bc255405f885a1a3c026948b14fd01663a4842d0ea601648eb805d00be4714691405f8ea61d24347405d860a0f2202cc9cd193e10b4697804d8d1e0a648c386bf079a031c1f08c45089d00e601c92ed0fd256ac11981ef017500e602c804d00ba0ee49a0803880bb01649d6806504e209a40b7806500b20134091813900be040c9d6859701ca03e402e806504e209a44e6405d84d2097c8eb83bf04de017207cc123069a09a419c914101f2461c1b840f9a23203e4438889b1e1a43240f4869e81f303dc4428ea706fa443c14c818880bf019412f826f00b20134091805f077e03e413491d704e201744e641018f421c0c00440f98862131c14992870d19017e02c8789009a048c032834306d60a641e787a70172019402c878906860dac1e787a7009a09a4149828f230e0db4091826f04e2097c3af853300ba192c1f281b51739017638489be809b01649d68065068609c4134825f0ebe017c02681d316da0404082805d0206165c07c83bf23ae049c3d687a902760a641ea861b0a95049e032826900b2017c0e9825f06862db40268101020a017407c91d7077e4eb40728597020609c469a816f024e04ee1b7874504c5049e2f980650532049a07cd3ad01ca165c08181d300ca09a4a6283690532461c1478ee10bee278438485b9024e000407c4127943a235a02fc05900be0ee4385813b00b20ee4093806504de09a412f85710a1e0b2202fc05f04122e7209dc127133a0ffc770851481f30a0c06891668173097c3af899d121a206a02fc12700b20194288850f173a017c3a180b8818f11a435e40b984de09c4134875f139a1ec44b9899c80bf016402e8065068609bc134805f077e05941b78299133a13741f38ba280bf0f340c9836c80bb0164032834304de09c4134825f0ebe1e242bc80b9009a2db401584f510460dbc1b682c505320a4c02e8233062603bc301805f0ab22b7c2c084550d02107202fc75f00ca09c402c8789068602e45b6836f052601341b6826904be09bc2bc83130c0647141d1802b10460b140898b9d095e05bc35d8457194e2afc0638a23113e03e422e405d809a00ac41182c509ea1e243af83d50f4e180c02e8adf0b021a044fa405d874600ac41181010ab227d4257887502de42d409d85f5238a427c89a916322d6017c02e815082df000437a413b86b2031c55f80f99446) (ReplayFast.packedGroup 6 0x25604a87130cf5149e08d85fe8317073c0c5400d87fe003228dc6cf1025144636786c91a95039e9768e1901ce20b2253c75d094d14161d186d529d5129e3d085a888a729cc58d83eb1a41104e5b586d3183d0fee3f4822687df1a444fa43d3abc6270212dc7eb0af62c5a026d60b009a28420bfc14907b905e636a9500828b36149df8dae818713a42ba80c2824b08841ea40318ea20494abd4007800e4b0c2538145231625246dd8511082600c20a2d2c3094e114c9618e191741001e253800707824c2c9618ba10a220b82003c26f000e129c3c6814502f24d8c4de80e482f3001c96184a702f24d8c0bf81878b3608cc931417f8f061f7c64f893682f3051400392c300420fbc0bf814102f24c2c4f2870304b6440c8258187067e254212dc0b90db61b5c1fd417f800e4b0c0a28081075e21620a2d363258600841f78527054a20142824047810254ba01ec1450355001e13793d52586129c77583b90fd6001c1708e510c7e12bc33140078042129c96183d30ab23bac1e089c702824c2c38183b907de1934926829d008e001c74e8a13202a412c001902f204640cc0bf82f1007a096c46f8a228a333c8c5d043d384de0f4a229c3c126162e821e9d2c3094e1d6c28c859108a6146c17083d3077e1ab21e9c7eb07a61fcc30c823127e5114e79184528a4f57b415245198fd64b0c25385190a360b8418992c9095e3b84331863f1ca11466961802107de271c282c29d008e475428c4437965e22f476f83e1086d112e27585c30a090d9e27585c308960d9a28dc7eb121114660a0911921fe3ffc82182d9142500c64bf86611b763944018451789d215d43c4815f0b0114461df83b90d59143e1dc8e50832b065414d450b8bde4d0a0cac195079914163eb8d3483cb4de49c285aa806f079401b855d14d9137636986cb17e912be17385e707a9129e43692c329264b0c01083771299123e3ad920e851b123c14644138826100445b446d960230c21a7c46d069d12562f79496891f1b343658b7889071b2c3668b9a88db1b2c3668b6088b31faca04862908ab08c410d4453a5862e82228c3771821113e3c693e71819112eb018d34885323141e6441d821235921fdc56b15a10fc6a2e8b830d9a337a1f7d2c300ad0fae2b18c1487cf1e842d643e593d21b044be437387ca0dca1eec7670a890ece43a84a4858f0b1c074844c86fb1beca8441ef88ce07ba1b9c24524e50dc637f80cc86b307b43658d2c86974e1ca4f85f0868710a4302432b925e547a194c6f128110c9e3cf824d0e610c963ef83c329c50c5e21187810bde3cc43e983090e090c461c692b5054e115c91942a98efe0aa2181c7df0be21412154c6fb09820aa48d642e98e4235c2165c46b0b8a54f42dd87510f864f32164c6cf058b1b2464942ab85561bc459f42c1858232c43b88cda85831dcc3ba8da283032a240c0405192e20142159c40f00dd0aa62d388ce808322e40204281a4b6015a0ffc1ff174a1b2c5f9427f86e64c8a0c4c107031109d64489462816b02d423385f7247509c63b6876b1b2d09be207866484d30a2c1478d2e84c736746b889b51bbd097e35e86b70dfe4c8a12cc29708661f4212bcd710ad2377a104cbef0d862f820ffc6d30d9a35220f7c3fd250507b66ee86cf1a6107ae099921683d3086c35c41e38ece1d946cb41df8c5a19da0e9c7db0d1506d6030849c835f1b445c2419b99a21a6466641938d92041c3688567176106266ee86cd17a105be2f5860104b2189c45d4103820620220b3c6ef0c82527a0abc6cf0da22e6a0a8c92f1a8904ee23584aa824f175c36a820a8247190435c91870d15047e2e78226820f1b443648bd482072afc3648a1a81f31b243688aea81c735fc1548cec817302e47398e7881bf1d1c3a283f081931e8c9d44053808a014a05dc0c90e1102e66c289af1b01019603286cf0da22e52039c3e70955019e36486cf1a9100ce948803280cb2eb43698d1480bb1af456686b680b3037c43b404d8da25822022c6cb0d9234e201cc7c70d9601ca010c0210fbe564c0108039090a060201cc0391896008201fc8ad089500e6010803f0efe0194134803904e201145bd89cc807f00843ef80650072097c1378271238e1e7c3af8c7f0786013401f802f164e244c4408597008a0d1c4f9810523c6016443a8453035e0a8a02ccbcb048e22b201fc0210fbe00fc026802118fe0f0c3ef91c7008a01642cb805d07fa21d422683e7093e20641ea405d80ca09bc02c804d0042471c2cb87df04be011463f827107aa231402e84590a9901763ef859715da22b45e54059804201943ef8039008a013463f83c30e160ffc02c83470d2609fc3a9805d0be21f3c5bd870480bb10bc23983f080b30ffc01087df0f3e1d7c1a183eb0f62143c225861b07a9013601080650072097c13782710ebe0134017888109ea359430b91e2809b008463f806504d200e4138802b085a13cc0b1855703021f3460389cc807300843ef8923007101163ef807f118a0f3a01cc0210fbe00e401fd4bd030100e601080651a3231fc5bb826904be475c138875f00ba00e40108c7f00ca09a412f8d1923ae09bc138875f00ba2c9c3238058807300e41ee803f0d9a1b2450d8b8d175a2f1c5e8885d15cd00fe01f8275157d00fe50f8aeb17222ec45ea885d179900e63af805d1739))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc07d86b108aa04a436182fb0d55115611c936f04821f7c68c83cf07aa0bec728442f885e03ec11092ed0a3603ec110842f25da15ea217c6b101f60d7e110835f0253174c05081f702520f321afc221232507d62d38b4506f21b3c51341bf837e04740fa4073885e01ca17dc22526de0adc0664129a5664dba04ec129013908de2358e46846b25442b5856d185106063d085d308d6513c0e18e448257132c34640fb804204ac02b869b046e03ec2488c4b165903ee11b812b0d36060407d8669165a4d8c2c5886504ba05f432940fb830208dc09580570f221a6c3408b2d081a1024925858b10c217cc07d86572299060611b812b00ae1a5c34d864d0d6219a45969363081a094c1358181057a031c0d7c83b0c2d0606596879100ae06041bb85f118f231ac62c8c170d060d24626418180ae17fc6418c091946126c18e84cd0e6a32ba095c02103020ddc30c812b035e1f7c3648923165906be0958491046d04ae0c0837702561b243348c78830304ac11b81af03020bec68c823486531b2467342fb830234640d7812b089e332c36186c919c6339c4b182fb23963372162c46b165d08d66658b630ac2492c659418183020b143ae8935046d06060d782c503021f7c11b86c30652124465d8cc5194232042598b0f1c3206cc11a43298d9232f46638c8319462c4460481b305870f3c11ac5270e3d060616282c30c9a08d40c0853a846b1b2411b842308d608d465784c11906328c6168b111812136c2708cd9063a2cc2162c12b0d9219a467342c38256113c36187f7046e1b242488b2c835f04ac0d78237081a08dc095844f065215520d7c6c30c6d04ae010812b046e193436184b306ee1152095c021035e0ddc245823706be173c3ae812b0d921b4426782c507f625045968c5915fa3134445834926f2305c2ac82c2899f2dc470f8ae8858b0fec16242c390ca48ac3aa82c3018906be245823706be173c3ae86c9035e0fec6638561249632ba0d7c35f046e134c70f84cf035d134e9bc893311e61b24245812b046e0d7c2e7875d07f6331c65e8b1119062374aac884a89170d7c314823685f74bb4108822b04360bec3054455a1c614ea1afc35f0cfa14841bb868a86bf008411b835f08aa438c325823706be115487184d288ab115411b802109161ab4267c2bd27ee031c96d826b12dd122e70c83a3077645ec36a848b01990d7e22a8237004219941af86ac88ab008422a867d099e134c325c3770d9230d2269c6c91655133e33e812b08aa00849bc86ad125245e426783770d920b12267d379125622a409586c91906331c65e8ca3162211660d9933e88ab08dc3f585cb0f424adc1e784850e7a204441686b886bf172c267940908b21b5422a8559290a45ea095c35f046e193401084d30c9604ac290468b80424e0a325c23706be134c010864b06ee1a2a325c23706be02540d744d38fd238641dd84d30e550d7e33e864d00420d7c1bb94590c9a08dc33e835f06f2192c3d985050c9a08dc33e835f06ee0de432580210d92305c61a869e8c971ecc4e3864b0f910d7e33e835f0a43193429d435f8c9a08dc33e86b70f661414010867d0d923024588835f19462cac08d9379125621ec42b83410cb6148235bc7b30c9614ea358c67d0d5b1ab41bb863c8d5b19f40d7c6c9035d1aaea3884b28c871fa4321469f874a049e8bd812708b9034e2e7858b01a51a4693f85830a091a3620488628d171b24368809516e11a1e3168e7e86971bec32093cd06951a0e2e2846b104e4a643ed8875136d0d2e37d864106950b0e16189608d031fa439188e28cfb438c11b467b835a54f2314c4090c5119963d085cb256e1d0430b464b8b961e8495b873d0fd64614a9e813b279a01c4959938f0fb5190e2e2846b13721cf49e686f30436134c4db463d8d921b445b846379332338a194c4cf065118a63f591851ff1186eaac89ea82f3561c0bc9370812b11ac03c87170ea2025230bc2bd2582169696d88928a0b11ac92585f70b490b1657e8c4d18b20d24ac394d30a0a305a0e8cafd189a30c462c856710a2176c99f81d10c0d08de32680210c2e1b3c11b8377058908de30b83770c2e1b3c3618c9112c62e2411b46178c321b3c30b89630a9d185e5fc83790c2e289a30cc6c30965185e5c4851a8c23258c5c4460d987e2e221afc31d06bd180661094208bff2c344b18b108be32be44b18afc8bc7115c9b845df851628d2166c2cd0b25091e12392f6898f190426345bf80421f9a2d6d5cd06ee066a2d5c37b14e516a61bb8a3c83db1b240f645a78d9e08de1bb8236833700040cd458196d60dec50d42c7858e0b9a209c6cb1919023e36786c9011d039e9b180e70826001c01c40e78826001c1bd80e70099104e00380210a9e0084003858101ce104a2c0c02101ce15722bdc3770591153e28d854e81cf0b9c07382e08acb046c58c41a9845e1fac97580810b2206a44bb8e9d01020a8201cc37b007102a60018485015102b62c185c90fd6164c31b92fd07fe04f407f88230159157636886cf16c1155e0108b2c8aab1b24596454f98c61b2c60f454b86f20dec2b28bfc89db0de41bd856b17f505463268150823f1d7408f448b8fd247fa1f1c51f07c5031e32380c682fb13b424540b3816605f22a2c76d0bbd0b36166866e8a6f008483445338f5a22c219ac3351305) (q (ReplayFast.packedGroup 6 0xa0c7d6913727fa412207cc86501da0354006816d069a0e04443880f139e56542c58081274a22f40d585f305060be4af7870301a23eb4928900281db03b44b1858b01024e942a6821b118103b643280d501bb003403340db8c82037206ac58d24290216042866f085a00ba049c24d05c1019609081310ca6075429e825080c70cb41e292c0809b173c0da8c968047170418a87eb0f1217a496f88a52ace4a34429828f28790036010800d004618f4871855c80470034011864d06f60134871810280c30a4c2da405daa9628bca228a26804700844e3802280ab0f044bb402788d647449bb805d003e0182011c00d0c9a1b44011802702e24e949b1808500aa09f2013c2d700461b3c36886c9012605b400680010c9a018c01393791256215c06d89ad01aa438c5cb864d0aba136c03240db8da21b2407c863d177e136c5d84063836e50cc1e089cd0dfe036a013cba721c62fd2011c6cf0da2003432680630046009c076812b02ad03b62b0812b172d009e36886c9020e15845df40238c9a003403186d10d92024c0b68001004657ec076937902020cb44d68bbf004e2f32080d379125622a436880d502022f145db8b8b0bc25382080c763135603de30d845c81db1b4436493bb02562fd2011c75d0126003432685c3004603b41f789ad0d222732076c00d0c9a018c04980230b16112a06acae515ba259c570896501a903763c3829303a5036e066822b0799023e5f28bd322262ef2011c7831a320f0401180e70d46023c0ca828b01b503569bc893311e624a48bc87630ff6177435383a713d61814a9f8da881270c544e7822125da003400080d50ec61b24368863d03262ec49bc892b0126196c32a84fc81ab088497684b5001a1b246a1409391f2215c27f85030e664f22042c32f0bbd018e92584e90aea07ac3ae815f0f120b3407380230346145c3cf8536809711ac2558751007717dc867400f902226fa006c0210a2600ec031800f001a57bc168804b0526199c000878d069a059407285971e563ca4898910f05da0a1407b8871061a3bcc06a90eb1d563ffa006d56b2bde067c2e88dab001a03b201dc0632bde00ec025c431037a01fc40895e68077003c334803b0282021201dc063001e55acaf7804b0526067c3c3880b012600ec4d384310ae20584268409390164a442e78839081203c41988e54807705941df956b2bde012c769819f2b2a1d743c382d100020d34171861d09720c7c1e583670bee0bac0c783e90075018e03180e705ce026c2a380cc80c7018c0e7800f0cd20b44000878d0c9a565412e826b01ba11e42e980a126de04040fa8a030e060894049850f079e1e9c3d58603028622740ea81f902ea1124ad6887482eb13cc066951d07420ff40e685b32505024e0728597226245a47ff82f101aa024a080c26b04ba115405085d3019f10249e583b3089256b2031c669001e0974aca80dd00c6050406780eb079a0f54aee83b9077e04043d68709019a026c96d8e5127fe07549af86b50eed03be27a882881d709ac12e95950cd231c438480eb079e3b843d387ab02ea026c07784a509420f844828161120505d663887890c1e214c1b6890306d210b40ba40eb98e209741dc823310324b6c07780eb1ca20a8c9ff836106b6075427a81110ffe1202067c00f028219a4042c0010f1a03942cb86c9031a410a031c0dd24960374334800f04d60974aca82d10002202c41c802b033a0f341dc8205019e4b6c05d85f7086a394410583e9039643bc8b59157226a433425b82f100c602140fe9246840b14241e6419d8b9e31c4066809b032f03bc5f540dd801e19a4267400f938e003a047c3cd033a065c06e847b06d9003eaff80812b5a296c9b1825d041e020415195ad0626023c10281250442549405087ab13be0d8c1ad86e5023a003a102d5950bf656b433480010c9a1b248ba8793125624a44998857115245e447984ef09a63104a2c8c7903a221d49808204811f19a49b1825d041e5654260808f2a49083e040800504aa03141b2419f8516067a023c7870526083c6d581d5008d151e147829c81270c3440b80928a430ffc0ea451b84361882288c7e924e1128e976822b0d0911a604f83b288073b4c7288164816b073405a802e82cb0a4c3c389fd254e059216ec7e91c3248a428441ed8b9e031c201846905ba128a047c3a30102193436486cf0a22023c0f68d250a8a346a289c4850fd60f3c284c3bf0199134e42b86c909a618b427e865b067e140a27ec85710f623e432e8b35067a13f448f44ef9b0a354c6b385dd0ff6556430344d39b422d3c26d8d76899f193401c851a8983565401080010d921b3c288851b1a362c742b28d24893700a4197828b29410016040944d0b16274c20883ff09de001444443e7a45621a405e436581ce09ac12e95950b16145c0adc2cb02b605ae405854682b71d743d68ee10a12144c91483b9034e1a140b5836502b60f9c72842cb8b1609ac12e82cb0f5a3b84914882d0d090b2e4058514818b173c20480810b16219428a817d02420314002c1d5000908de32087db293d03b612e826b01da07520c0c1810ba61e8416592e7046d0b2e0e182ca89230084094448b88d20ff4323827a885f0284173936f056e07d420492830f6a11a436e41f581420b9c2e982fb140504a6217812903e911560be88888253) (ReplayFast.packedGroup 6 0x23c01a86cd02e1023e0af80010f2624ac494885722f251040478d931ace03dc6f3408f8d9a120c5ec92e5011d05160a2837b18b21b345b4414594321b3455a413783120376aca83b101b9040e3b185dd16324f1c4f540f783ba496a06ec0dd033a03dc0eb82d70206048e25986c1106212ca081c37b07c903de07b810318f21b345ba4103833a037407b810317861b346d7410386f601842fd80010ac21e4c495885702062b540cb814507e604da081c4dd00c217ec00085610f2624ac42b837b0206065c0918137a4b63732091c3f308164efc68f41038d9a288a07bc19d01ba018408180f718821b345b240618eb61e1c6d591eb128e0a4c31c944b00c2001a081c19d06f6037408180f70d9a1b4c3638d2525ca369a081c00101ee2efc50a8bbb032e1b6c75e8bc913561b04365813681ef1d8c00085610bba03da06ec10321c603744c64103833a4eb409182d7001a160408186cd18c5048e0ce8001001a048caff81b7036906ee6318c671876271462f41b7801a06dc3668e00836f003400081e30d9a1b4c00b89db13ae366c6f9856108ba2f244f5838b05fa1b8c1008e84836b2f7c5f18bb9138a2f6a091c19d00024eb40068157004a1d8c3c9892922f2040c6318c3b222617743538c5f0daa1e1c769812328d212ca0cec3b10339042e63b86cd16e50186030836b1336188c0859236835309a415141a38f0e251c14986392896188c215419f8816496c417419d832a4eb4760925b081607fa0cbc58b0a5609bc4008dab03f618e4130831e832b4eb437a4193874603c20c7c6df096506362e2846b0dd5061e0c3837b15ee109c624418795462aec46e955910bd055e0ab8c6683071e4c49588a90306118c07b41839b3e2d2c6828b071b8905d60d6882082c3046c978845880cf119c033415f8ece1d946c741038dea0dec08141598b5634e20abcac306f6380a095c5dd025504de5cb8bbd06ba4b0c01d84f9133504ae30289a5228d041e50986cd031903fe5a58c67023635ca033c4f70b8a353a025c9b5241a0faa006c00d1e46019a006c0670fd6341c9d6804b0042003407f86c902b103fe0068067275a03fc3f583cf07720f5410883a30042570c08386c91a1d041e08086c916b10406080846504a60b9c170808b054e078496691f8820321e443f845f108e47e40f082a701160b8a07fd3ad020d019e334806681d7174c050928301d63b0c0fc40eb8b8e4dbc0508239250609040fc826b0381019e033800d0c9a4eb413a406780ce03763f480d78e56230426c821a80cf00349d6806701ba035c9d6800d009604aa06ac3bf2b8213c4285802102821e24235953d019a4a34b0195bf01aa0dbc07580fe81e354f4946960306d90376aca80d70096037400693ad00ce03c408083cd077e21d4066809b2c5d03c62638c710042050438493ff020203ac15282e105d656fc1738853013e240a06ec0f101ba1fa470c94bd0a11037609b93ad01b904de02580d7275a03c4006812b8042193409b40f18256055c07887e90a6a0f320abc3c1079903c600693ad00ce012c07885f708d6171486785bb0e8e1d443aa95490c4e0db2095c04b18e24864aca804b18e2035c9d680e50b2e00840a0800d103e39dc07885f700ce1e842e2820b10ce059438440f181ae012c9d6800d0c9a03c409592ed00ce4bb4010813783ea1bd2095c0f1044a04ac2848e18825703c49d6864d00ce4eb417d86f481e34eb42cb80e50042050440f80f12b2a17ca078d34305064102076c3b901b1035e9d683b101ad02160c7869280cb1e1c2e78021093610240428be700ca03c206bc00d0c9a035c13a40db85c60b9c120850e81af012c00680ed0256438c0ab815f07460f0406b924b01b6251447986c91bd62b4c70b8dad07d62d6206dc283026e1b2470b40d78c821e843c382932b461d543ae86130b9e008441c80d701b5057e2e783cd18e208cc40c819682af1d741d48095066a1a4207fd1c5049e56fc14c80fe8257003402580ed02560efc90c8066826f19643dd412b830e019a07fc1832b8d03b6006804b01da1d742e883fb0042193421786f481db1d742e883fb00cd008e2bb802281ab0a4c2da839313f902b60108315015902760be8889082e04dc28e408585261e1c00e807b0822528415087550375019619880ff00c1012e032804b045e015401083150102164403ac1a90c0206aa031cc770d2a31b2025d5950cd2019416b95ff275a0034042804b0d9237aa025c021001a05b41a68381275a041c1688081110e203c44288710c9a1b2403382751c2e36b401a8e0b00c657042ee854507f2343c1d3804b00ea0c3c2f98f8a810b00345a0407784420272039c2130d4d018e316800d1b0637ac63b864d006a36b42708771277e232446894f71a1e0cb437a82750e6e018c960833d2786385a032c9c705ba03b4006816d069a0e04443880f139e04ac0629595024204c406a816d00ca011c38180d10102021403982830be644dc03b8fac80e7162c12a84370572278a032d595115601942c5808107fe01cc16582c682570354083c00d0203193437a40f98f5a0f42076c9cf01da03e443287e9020238642519229176a143a080c0210c9a162c0409363054656b41459393048d03e607680d5001a05b41a68381110e203c07c959502da011c2c58081274a1c0c06888bd0be6))) (q (ReplayFast.packedGroup 6 0x336c4e38178823f047c6bc81951b9606cc0028cdb1bca0d2470780210fbe0b0c636411f832a372c0c4800519b6129c6f283491c1e1f7c08f8d4105561b2c7054195827e06246fa81950c861b3c6a041959bea064e3648e0a831337d43618e06830f05fc0028cdb06ea2e24564413f97d204fc0c38df517d24b9469e41878da22fa20c1cf4329a505fe0108c6c81631dbc058417986ea2b220b9c703060e3bf44f0416f82de17ac2e587dd0e7e1ce42dc83230fa60c24066809b12d20b8a023c5dd042e011a0b8c0050fcd05962ee93af0d4d057e53e8ad5097a2ae20adca3114661a5451b41598abe156c517406380c631920abc01f2ac10516672812919a1049e8f091bd1ca5043e3ad879f0fbe4622081c75b11e903fe31d872f057a321c0d740f389ca178493440f1908600961368024816302c41d2946c81df09e447f40eb84f2099401740dd84860cda041c92102e6020a06dc0050921019603284631b3d03562b08974819f1b2466940c5a2961d4c03c40ad863a06cc056852708ae0e341539232817309942e781ed0ca629e2008d23300224c8a05ac2e305c2502435d8493165102b608d81b308ca21f495a40a789c21dac2ee855b0d4e01cc4b5893f1282251442b88d911e626d429686070086249421080f28143156c2ee84e10d4e25ac49f894510ae23cc1339346813b160c05e409389922faa03fc4310f0a11f203bc92b125222a48bc817880cb118c053406184da08e2005c50700161132002c0210009016631f82650cc501565998684808f4e742b08711071500e612a84eb048a024a01ac7a30b8a27c2011c04711b900163348513004600d4002800d84da005a002c00505ae00d400681e700aa00e42a74055801a0154360837f157901560119595000a015492581f480ab00343c681570ec6033c000924b098e05c44b685af100e079426f892b125224cc42b917911e6140c3528186806f085455140358046001401a826d0f12075c10e8dbb0a8e00da023d20d240d00d601a93ad00a500d600282d7004600149d6924b006a07d413a4035a49609d40068ddf15822d2410a82570f12570468880d509e203c2012c239000d00163348004802f57f40034005804600140128081075d001601289c700aa00940b6800d069a001403080471bba366c4ed8d371bfe00d46b7959500023c1c3c984e1002e38049ce845d12560e2c4f583dd05fa12b442b84bf040203f4754404780c2001402a80250046011c02c800d2b2a1b2c69d4059ab7600341ac800d04e2020402c81b90ab635c202cc5dd001a0164a9283a329ce15144754059801a01640328d6b000201fa002c025004600140308055004a008c03b80e700a501de2c5808104ba09ac0ad4061a9da009202ac025138e008c012806100a9016603286db00024e7202ac02500460314006804729da0204aca80551b36318c5a38dff1ade380408d80011631015600680591b3a367c2fd81b900aa1b046cc4059801a01640dc80651c050166a0b800d00ee380c6b980ff00b253ca03bd417001a019400087931256215c02a807700fe314c26d8b3680ff138408185dd02fd01de6b080b92739015600680010f2624a48bc95c100aa04ec09387510e8a064a032cddf18ca2d246b88df50236444c4c489b480c3174c05095950442549403b82e713be07dc1dc825d023a02d202ac46303060152012c513004600941369317043a36ec98a85470e8a00de4a4822d059d009601b8023001a4eb4aca80ad00ca033c03f809d004a01846ce407fabde059403f8508813b00340568157013a00048da8d9d1bea12f409540cf98a62abc1bd8dde813b02b40ab808912f24de40dd85dd12660f5c0ac40898d9634e2032d5950142174c217936f0472036c1208403079a1c0c1128065013a0224072810e815b079c6ff4089a6de21d404495ad056a0da422283ed01d501962e980a1019e165a030c5590ac6485456040378046565401b93ad00c209b44964061801a055c029800d0002079c0129379126623cc1ac86cb08a500de0119595001a00dc9d680e5259e25b40ab80611bbe36745a48ac11386098a030c00d000225e458c8170806f008caca800d259e4eb40ab8065006e00040f3802512f20794494893322f223cc0308505015a376455d8c15168502b688986c11bb5018601283e9030e01568a38dd8806f377c6ce8b49158237fc6fa83eb134a444a011c061138e56540308f2300c20c5403080ad0046015406e815f00c202b44fa85c1028a2e843f5890900021e3431d925b04d206a4223844508764c1c2eb80ef12861b4c01b40ef8282410c8a9910f1056277417f40ad81ba01844fa81890f1202b414a8141043a072c077418981ba27d40a28ba10c7633d492d415f80c203740ec89f481bb018418a806102be03740af807500c1057e02a800d02be079a0b8c78f1855057e00686cd0b0104b62e6812d082a560a077c33101dd03762bb8789121d03062b780c080ab018402a848d01ba075c7918ec081bb018402a848d1e461bd202ac0551e46018203ad1eb01b90156030819503b2057c11783150b22020402a807482bf051418a93ad01ba07fa0a2c75b034504de046800301ef0c2c67982a481bb13242d1840b13224662047c6cd18ed01861d8806105ae03740a2819c80c3037409b819d275a05140cb959500c2) (q (ReplayFast.packedGroup 6 0x1b63f5806d07aa084430a824b0321022e0028b9e81070014821866b0ce219b43fc9025208a0cec18393f92041004e01080051816045465882c10a6205240bd817703c2022c060954701d6004c21d843f01060352075c43d088210e41a280d5893e3252060c08b207a3d242248447207640d42449199192902a648a8021000a018c0ec8f2319a61b240a24075a02a19c48034063922a00141bc8375062a02e40108c43029e0304619881f028244242af88d3106e03545bd8021062a001463b8063036201d4612808d0151018e0108005075e05a4031901480eb01d43648c6481ab1fac036922703210306010837906ea24540ec8f232bad02e605c837506f2008457f40b9800a2c4c1bd802115dd019e08b811517f501460b88cd3181e3192026c05101d61e7c0338c4d0eb60134618810f119a02e48f38afd018228dc2b595f6818302e4a6e80ea8173043c466888b00a203540758103017204a46358067009a30d423680c12709043e06a8c1700a2040c0028c09064202e40758067189a0134618812d03662bf4087834e825b2384447831082530c940d140b980a24b3c05c410381d61e7c0338051009a06ec3ef810302464b244e392cf0ba9040e2598051004a20c2075c0eb16e231e406a8c17009a30c40338c4d00a2001460483a50d8e12cc0948c59186a040a094c04d1862019c62680eb16e231e406a8c17000a30241d286c7096606ec028848f15fa06cc4128b53069e175c62085cb04b5040e31d876300ee060c060879281d731e406a8c1700a2013407584b300ae00140dd8c09002a271c1d28c3518d103ae98b805081ab014406a84b301d609b49fb40eb96e201443d2875b01d61fac8c1885a81df213400340eb809a30d4028800518121da4075892b0f260a04205834e81d700146048769009a30d462c805101aa12cc31d8067189a30c442b846d07e60a043c98d1900ee31e206ac83101aa013461a86a100ae001460487690f2624cc479892b1152215c0338051004a074468c8c7881ab01443ad87a50fd6460c41e406780a2019c003826d069d03061f982808173014404dc26d000d019e03392e500a1019e0268c3100ce30d42b5840d146d019e02b84b30b8a014423c875b131e264c05c80c115fa0bcc9c58c590fbe31e49bc89290d8e45e45b88103181203ac62085c500ce0354094838f019a175c04d921105ce0e8c07740eba6f224cc479892922f21fec2ee939d1c4a0eac1d6838b2a7e39d206ac2b507760e72033c5c50eb60bcc0e280d5056a0eec170839901d61d4c202846704f6019a06ac1c50206171406a812911fe03ac95982e0825321d42fe41038eb6171417987a3065a260c4f183b9038a0ae415a80d511fe040c03340d5883211a2060c7a30eb601848f3817e8173305c0028c090642015c25980b918f24de41d2892b07b645ea05cc5c525a2014203bc4e300ed0136028804d01ce09b4026834e80df103c140404d809a01460948c62809b10540288c5900de01340358c4d01aa06f2037c9cf03750146028812d037501460608415009a01bc0dd80b902a9013602681b7082a3b7c2c381ba809b06dc0dd8051082a161c098817d140211dc02641b780a212cc57e81b7037b310432781ba836f31640db84150502173c3ae87670f2624cc36388f316e2577c06a8c4d235a31e42ee83eb0c0a28dc25d85fd0ca503563b3841505020bbc06a84bb08ae474a0ddc005165906de2b0924b188106be2bc81a98e8a39620d1c63906fa4c8c330419d800a2dea0cdc1a3033a1b04364870d035206bc0db8005199e30bc65584e1037a335401087df180606ec403819b138e0d2a0dec0210d92300c0dd8b190e1e1c6c4e39453198506ee089811b112a2c2a0dbc1a90d92001464e41b588ae01e20d7c40d037106a60d4819d0d9200846258b8e835306743648021138e182436480471a4d068e36686c900422dac0028e2a833b00843648170832f108431a867480c757340314193804230a40c9800519360dd44e88a82832735a40028c9b06ee064a0cacb7b08921caa0c9c021185106262f583230612508a0c3c7df286904f61ca8e50820b050409e81050a2904a6002812883031f9478d417f8302006a09fc28904b104965a68c76818f061c063411f975e03340e482b50739031e08f817e80b74b0415e80c700b60e7208fc1251c16047c685813f0d921b046fa8e070c761cbc96082bd018e20ea0bfc17f1c1505e615e94eb0e2e55fc4bd80bb81761a12092ce0b023e342c09f83bb077a064c6fa8d33057a265a08fc1791c161fa4092813f1086047a0bcc12516a204fc08f875b02f21e7c01087df18da1b043658e071a8218ec4dc8543055e372c6f28d79036602b4293910504a60a9c143806e82f3383c386812516a2047c0028cdb0d821b2c7038d410f4218ec09d8dcb069202446f24125827e047c092827718d904960028cdb02f2383c3ef8375024a2b220bcc11f02f231cc6bc4179823e1d6c0bc8dcb01921fa47058d33023e1d6c0bc8dcb01921fa470587b3263205fe3658d4082f3001466d83a50ede047c19084e302f23794a6985db127e2c2444688a9070e39ac15386a908ae48cc7034179823e1d6c9078e0702f22b2411186c11c1505e6002837519b5047e6fa819302fe047c0028cdb06ea5274564411f96a20084636811f000a) (ReplayFast.packedGroup 6 0xde40108c770d923194010808306f20dd463b86cb00c64b3c08540cf8da6018a01dc083002600ec060837506f2008462d40c1800a2adc9c48021145d00ee3ce8589010603041ba80130af21dec54991c715721e742ac876126d22ac418d8a8309c20364067835506a603ac0818ab300762ab408a88450f7e430455a4115927e16c44a04103863618cc36f8d57123a250447e87bf0a5219e2075c08301820dd40098a8301b2033c1a983550af21dec54984e1238e2ae43b0936915620c6c01080eb00762acc31986df255500ee04180c106ea004c002879d0af21dec3a39369238e1f9401d8a710d96065455a40eb81060dd40098005155a17cc88891450866007c014823f0286440419f904681b300142bc877b02d1033e04180c106ea004c2bc877b15262a0c270879d0ab21d143a393691562471c55c80eb156a1b6c4b58aad0d9629c472c803b15161c0c85140c1800a4da43f2879d032a004c8e38021010628bc9b48c550af21dec3ce80b98ab2162462e8c590db630e40a787e50eb2064c270896b02a603243a69109119245e406788448107004c0028083017203640608cc881b300141bd8021180103062bc87450026001405c80c10cd2331c36493151985033e1d180d88183004c00280b916fe03043688cc2818302e400980050da606bc64540b98042020c06080cf00ea040c2bc877b0e861f9400286c90cd232bc36480050cd20b2460482af0172328a081c79d0af21dec0028cab0206300c05c85891939040e00285790ef632ac9b48ccd0f3a15643a487e5068e16240898c9d136a028442b86db0f2e334203ac0c100ea03c6010810e80eb03040028074819f00840788103019e30fc00280f10042033c4d18102819f030400280f10042043c67280c1000a03c401080cf021f001424887e6820700142278ce881e3030400291c719aa0ca4075c00501ab4da43ce87e50329030601080eb018215e43ce874508864722060c083000a03c460580c101aa001c13686d316b903c6002808306f621b40d880c10da60352075c0c121120014436828c81ab00145fc837b192903068718083000a102c92d91c90e8a15e49678ec106f620bc59640b98ad217743b6943b011e215c0bb9332811f0694a1d403187be10540184083810600140478a4901723fac52640b9800a1b0405c408f800a0302041c0050026291c520808314a2471c9018a531486023c52480c18d9202e63348a4e811f1774270855b011e181447788ed10ae45e427f83f326ea496c52592671499023e326855b011e01cc1f9848726ea029c525408f89761b5438889b1149d020e010808f010502ae395800500ae0a049da8963015311145cf4083800a12445248083165a03c48718a0d0da628fa047c005092229243f48a4f01071b343658a0d259e28fa009c915011e020c0098a7b1ff62b4caed80130106023c53d8ffb259e2b4c052c6cd1441023e00989150106023633486cb15a5020e0108315000a03ec009817101060ddc04680e7147e09b4679938d03b227dc0a08ac7148102360418013000a0c541bb80fb02e23fec9678a4f0d9a2832041c315000a03ec0b880130106022e87192cf146e1b34505408380260c5400280fb02e201ee0738a2704da01b63698a0a80c700146868c248093207c58f4013802612340108315017200142bb804901f60dec1bc817103b23c8c0a0806709da2cb403190430d32066460240498026123401084850fd60c5405c806d06ea01242eb85ed0bd231ec62783cf0746224c60c81b30fe10126009848d004201b41ba804909aa132463b86cb1849012618a8021002612343f5800508fe050440f806d06ea012403d8577090a02e430f85cb184a0294001808d16e60f3c41682e280db1fac1e783a300261234010800500c60c5405c8c0b022a121414e82530a7220444498ce918c23214672846510f245e44228b99018d018e24287eb079e0c140664049890a1fac06683cf060a0a8a009c02100c6004c48a806d06ea01245b98669002a575a024c06d00c624541ba831501720b44024881f0282020c09b8c248107438c0474049862a17240418583099201241f34083922a01b41ba80630da63092036c063122a0014036808303b2334a041c64d0cd2129c13a406d800a018c48a806d00eb334c33486c919c901b618a8141000a018c48a8c0b017204540098015036207ec8f580ab1929018e0098315122a02e400280fb06f60de4031802118060504033801527aa47ac5ae8bf919e6052a031c02106f20dec18a800501f607646014013862a00140318021002603ec1bd8c0300da07645fd406d8042018c002801306f62ff460283150a96245405c910911a224cc9208f231659004e0108063062a245405c8005018e0b046058cb1022a02a444c8141194a138488488c911a645e446a8849002601b4041808b06320c7403a8c848117138439a87f904a618cc3168ce12586334a03ac00519620b0406380c119d20e7c1cd8efd074605a481480750ce614a43df4083822a00140d694af03b605dc80a406d922a031c00282c10042018c6058315017204540548899028232c465284e12212232446a88d31092004c04188370fd619aca7b8c850ff20c6403681ad244e076a036c0c70ce202e4010800518160454658839f07363bf4180806d011503069d58175122d)))) (q (q (ReplayFast.packedGroup 6 0x23bc49f86050e221eda094c85716aa4efa07ac047008900ae36d91130d9224fc4a08945111a215c454888b11e62c1c01583eb014e03d46958a7b1a7252d468e40f58db61b24889893f111a215c4a288f3014e0fac054806f0f39029e2ee855b09c2029c28087bd0c0d02a64e88a6a80871de4093402b8eda158410b8792803305240a18a6900861de4530801914ca021c52f80a914c61b7c319802a810f0524021877914c20064532862d218200ae0a480430efa28f40a1813702a61dec0158a6914b20084036831b0ec21a9c49f891f09c201bc52b404380864da40a440438292298400c857314c900660a981370056050c5348149003217742be8a588033050c53486db0ed6054c2ac81370056021c0a4895b12b2451c49f8941128a215c46c88fb11e61b2c037857d14ae29644da860709c24efc09480f5008625ac103891f0cee08f41ab801882a71e740a44137922a0522043c149010e04dc0598a5e826f021c0a4813714ca1a54530806f0f3504de0a4808700de3a42043c08714be04dc5318149035e1b1452a4143a38e0522043c149010e050c5324087826e298c3178a5702921f84010858500da28f43ca8a5909c22fc44688e9121c615640438a54826f054c52f8a5702920084036813714ca1f843ec858514d228f418d876f02b2296448a8155005505664f3814882ab13842ad879710ae247c32893be826f054c52f8695026e05220a9c0a902a62992054c0a90291054e98b86cd141d004600880ee8293299c010806d000a16a20a1c695026f4da4530413181b205c2096c4eb245610da082c1050a3902a62c2925b0fc24ed44b180a9211104a63b88196822b2ce41604103809a31da07ec5710cbd0386584893f0caa53ba05bc0b70cd23162060c3a300b7016c0bc40b7816e1b2462980c1001a316a060c0b70d92314c05cc94904da54a205bc0b718b61f9406080e118aa27449d687950f3a471c03680b91801038605b936918b5030605b8c5b1d22165401d40b781c202dc92d80c081d31bec3bf81870251038606d8c528183040c5b440b7816e102c60e40b78da62da2051c40126e901a61d28b5280570084608806919f227440154069800a31f4010845080572974002837518f900762f587dd0b8208ec05b80c1045222fc11887c1019a508c3ea80690dfe00843a3953b038e00a400e802b014611c4070861f01d2102c8cc40e984fa33f414d40e18bd6030411485c104761f043ee88bf0faa08c406686ff28461d1ca9d81c70056132423840c18c4a135c21440b78b8217ac3ee823b016e0c5427d85b701c2030411387390fa6062419180cd117e1acc31280e905c5038611d85c102de46b2060c5c10bd608ec05b84fb0b6e11c401581c6816f17ac3ee85c12a7616ec39f84f7230a089c23840ab8db20592037c06f0b12162c060806f0b12162c0558c23158102ae2c5858900de02ac3ae80b68183288436886c715823fac56740b78d9e1b0c53d8acf0b9e0fea055c06f0b12162c56995db00de16242c58ad3081e1b0492d8ace81370d04002831b14a101be2c5806f013600142ab409b8fd2162c07894310e5611240ce408b804201ee1bb806c80df160c2c4858b0182162c0378feb01e101be2c5806f0d961b04568875d126a29da037c58b0ab21d8c365806f0f2624a48bc807b0116026c05b911314ee47ac562409b8ae2162c3608a9881173fac03dc0db0ab21d8c0378793125245e449588a90f661b2c2b8858b14e62a549ce80b722261b5455e8abb25321a4422b8cfe80df162c000869b00de16fa036c06d00ba022c518406d80da28c402ec05d026e471c51c406d80da01ec51c406da38e01760368a3700ba28e409b8a31033e04c202ed40300ba289c03686cb146d01760368a3708f2026c51d805d240611e40368a37013728e409b812d1461017648a805c80db026c51d8f2300da017204dca3b00da026c51c813714623c8ca18840f2a96520c92d8a330502054a04dc0b30b12050c518406d93ce28e409b8a311e4601b42ac82350cfe103c513925b101901b64f38a39026e28c40368a29249615c420784070b42289c140925b145a11dc259845b22b901b63f490e3144e20344f38a39026e28c405590e3144e3c8c517875b0c76496c03b8115080228b4453809b00d902ae055937880bb28a451787b31456552c0ac84e100ba05243f081551462038427f88570f2d03863f0870d09c21db44ab895307ea0fe41fb8a27043e1e5c36a88570d4e05944b589b51282251407e88d911e653f430384a901c2130c4618eef0fea249431882f682ab28ac3cb8857277e0fcc9ba925b14661cac25984bb0dbe05920a9c18f1791052651c87e902a501760a48a31146e017423c812c829304dc0a48a3880bb28a451581590f6628bc513805d097a23bc0b288570db20f649df84b314620fcc92d4153945604dc518879710ae4efc1f982810b320e2a0a4c64d145228bc3d98a37240628acaa5876d02b213849b493ad1466056c512862d0db6444c4b5893f1282247c47d835703bd050e09b879d1471026e51c8491013628c209bc64d021d04c63658a26825b067c5134115a9621982067ca7b2aae281a031c16d000a008408a81b1019e05b48718062822b008406c8c650cd2570a081c6c7096503ae2188785112e15c4a9640d9800a21b2031c08306ea) (q (ReplayFast.packedGroup 6 0x21443c91f308be44141539233094e46b422b8ab725ba2b5a042c021011a02140388ac1082a0124129806d0136044c41a93ee809301c456082b3014a01c4560863b13b202340388ac10042033c38a8048812302943f5808d00e22b043ad87a1004202443d880cf0e2a172402440a580e20364560408d8cd22b4c0388ac1011a29ec03080a480ff01fc04bc08d14f501fe3348ad300e22b0407f80a480e319a4ae24055877a22d4a75809706e1014603780bc807f1e742ca806c80730084017c005005e0dd41bc806301aa00bc1ba837900c600e406c85790e8a39641a74039805e0dd41bc8063238e00bc1ba803f18c60de4031879d007205b40388051188217742c48c31254a153ca2c863d085e2bf2028c02f06ea0de49018062807f00bc1ba837900c61e749b486c918be00fc63380510afa30ea028c6db007200bc1ba837900c602842c48c2a807f00bc1ba8379238e018a01cc02f06ea0de40318915016d00be0b6808280130014274875d249615c40168039082200245b78785112e2604075843100521eb4a5781091a1200bc48b832705c64a44ad3402f800a00242a0802d025e15c4274807f117a17d2004c0210072103c01680050eba00fc02884910012037c1fd86c90176470c0a24009807e00140288491007210441ff924b0b86030c004802f00aa0542061c7ad018600e492584ae801300e42e185c90f5a03d401f800500a2124420783ff001215c492584e90eba035c3a280df02b20adc59d805281af035c1b981090bea2bd206bc0d700a503d6028803f000a124401c840f005a15c4925811901be0aac02940df800a0144248803f24960542061c0090a2200fc00280510922492c01c840f00a5014601c840f005a008401f800500a102ee3648102807f15c43bd9200807351945f69437005a1eb400280fd0b2600840ab80f512b900b601c9465249615c45f68b57005a11cc09087ad09d22cf42a4920b26c60f540ea91b7085a037c2a9402d8072492c5ab802d007e059c0028b88805b00b402a403f8072030c01c9465085a1eb42c98571249600fa02ac649025900e6088875d00aa0fec01c405581760444905924b000a1eb41ea85e700aa08ac45a82b702860f2205dc13d24c603e401cc11107fe13a42a4875d1c3646b4090859f005e04441ff920b0012492c3ae82bb015e056401c8785017504f61ff84e90a92482c92585e71dc2386c09082e305ce0904017412d85760562088c40f0ae2492c08880e70f3a0caa088c11107fe13a42a4812d057e0904770816a825b00241ff84e90a9215c43ae812d048a00bc329815d02aa069a096d20b0ae204b4290815d0242072ca6541118222020409e4111a49615c4088840f01ce3b641954111a416492c002811102b60ffc088816307fe194c15c82e082c713a42a4800505c24acc0c2830107920ae4a5b802e822304441ff816302de50bc0ae81d482df14949a485f482c70ffc09081d48223044421d813d87fe097427485490c890446002924b2416056c1ff84e90a9220ec0b18653005e0574088813d05c1058e92584e90a920ffc41d843b093200243ae802905720e7c2f2853f053d056e48c8e9f105a0b7a004d24b000a0024905894b26c500262b880050f3e1e843f9874309d21d3c3a5838500fe5224004415988de1af20aac43b088e54b20a9c82f020505262f783c729f1050e1b881a082331e043ef84f10a1617bc24b8f31284a51cca57842d078e0e3c995816308e21abc3d7841c81eb566497d40e383e24bea054c7fd07c636c2053c6cb0d9e3342033d5d500ce2c1408c8aee80e3008463c40378c0e0e8c108935c806b300c08d8b0a80572e042488b86804f1b2c01580270152011c9b4870d04e900ae053802701521b243608df0804f029c054802b0bba038c013803501ea23bc49f83eb0dc21b2455d94ed1999009e0718779005619040e78383006e1a0c0389187004e1a3c21c9200806f038c3bc8641015200dc0d98b070fda238436a88d90d12107c4aa8390806f27542ee876d275a1b2465b83a513a200dc4d440f5814e02a445486c9160e36f2071c02b014e011c06380a90e1a177407180f5127e1b843648137800a334a07ac04711521b245838dc281c71a0c37a40a7815200ac023870d039e0e0c33386db22261b2449f8945111a215c45488f3160e0fac05380e301ea35c46e1806f058903d607a8d5915464df43a3936481eb1ecc348813b150a1d147eb40e3a22624fc42b888d0d921b6c4a288f3014e22a458380a90056011c3608d6d1b7e40ac6fd40a9805602a401a80a900564b948f580e301ea06cc1a487ed0db24eb466b40f58d82371a071c02b01524b94059864d0db6444c49f8945111a215c45488f30d822c1c0538d5c815300ac8f5840b0c9a011c38687b3018e1b6c889893f128a223442b88f3014e02a492d8702815347ac02380c72226251447983eb127e22a4583888d08160e0c00280a9070e0a9ca84812901ea462c07141298d82373a07ac06f121502a665f8a51296a3292015c02b01ea073c2ee851f025202a437041298d924eb464640a9928a1b2447989d108a500ae07a85dd005602a40598d1713a24eb453a92a5191d02a607a8129016604dc3fd894511e60fac054413781660e949d68c8881eb011c07a802b018e04a4a188d1c825317743b6855b0252) (ReplayFast.packedGroup 6 0x4eb40c0879d13a215642c78029006632a40108375186d00ce008879d0ab200a407a80330076028403881648067004407a86d5006636e436d86d91b6a010c6db40338eda00443ce85590bba00cc46d88d9128a23c401b87ba8067177400880f50c9a012c02d86db0066357c6c491da80b732e49028d5a80971b543b6801101ea1de48f88127083e53f406f4029802203d45508a91155229bc25e812b02ca02ac55286d500862a9a00dc011122a008400d801113a200a4017805c805300444e88005005200443ce858913a2006c020804b00b600bc4c2405b8ede00443ce855900b6064c550814f011d016e00887e5010a50e402d80a5010d016e0079439002a3f8c3678a6e803700444e880391545004600d8015000a1244010802f0022291465b949d004a026c65e401180420ddc00a802f00da5274110800509223124008821d037e038c0f94011804200540128b6700021b1c259863b1cb2004440e925a8037006c69586cb00cd006e007801b1ba600542e983fb1b9e016c3638bce80b7003caf0401b801e1b246e1805b002a018403f87a523ce006a03fc04100b6373c36c80150d92370c0308bcf19e200140588cbe80b71b249728dc2806b1b5436d80ce806732dc07a8cbc805300bc5224015800a00a401a807f00b600a403f8035015a4b3c00a826d129200cc8ac407f8116003403f408b806a008404d83770d9a2d9a03fc0fb0042460201ac029006a019e3348dd2806b00d43348096806b00843348c4c80531e742c4858f13a215f4014808b0082008403385590af21d8401a804b805e2a4201ac4e10a02232446a80350bba267c2978353010500d63d9874d006a2a82014c041004200a4579403580960232015d5fd099639648f5840b06ba18ec39682f480531e744e885890b1e15f40368c27016e012c61b400f820e003c01487ab02121c92014d5b7001d007e01a8c9c801f0a8c08680cd000a3bf403f82e10eb61d643d580e908c20f3caee822b003e00a400782090eb21d6c015875f0922482203fc10d019a001477e87390f5601fc06a80d1027e03a448d95dc81a33bf439e875902e61ae406840d5819a3bf417087ab000211841e795dd003e0a246e480d4821b001411f80cd0f562572066c7ab052203a491480cc80ff01fc7278e4305a6392a068c0d11dfe3b141698eec82131eac2584107810203a207fc1b905d102661a9809880cb0a0c06d806481d31d7c017875b0eb2043c024404b822e012a070c5db09c62c2205dcb89022101ee8718274800f00e4024400181d2003400380010fbe0014790807a800f000497280e8800302ec074875b000200843cf80071a320014070863b04be0f4c23740e18a32038400080e9000e346413f80bb0eb600843cf863b04be27fc00283d281c30014070807a807b308401e40e180021f7c0708b3a8177346407480ff0002041c05d8006820f06a407440ff81fe1e0c010802f0f1a183403a40ff8f0601ea07ecb8913e903a662580f081cb51641bb853a81bb0ddc0a9400198960002053c0a7191900060788001000a1834002800d01ba03a403d40dd821a001c130800101020014006807b0f320a8a03dc021000500764cd80811841000e3c6815306ee0fc2000c7df0eb6032407f80fd003a1e3400085970a1612542f784f100061f7c31c807b21c60c5a03dc6390c761f7c49c83c31e621e0424a8219272a052421e82b10e09000e3c0875b00421e7c8e4875701ba1542000c0210c9a04c407e81070042050407f810d19e6000c000802f00f6080a000c0fd01ca041c01081410002410a083c02101fa041c326813081cb00743c6811901c9041e010810910e6041a088c02f00e904363ad88f68213284c363893a81ff1d6c47b800681fb170c96840f9804201be017806e81eb1f848ca87e10e56110c73740eb804203ac01789d1152d03ae0758021187903ae063800506ee32b2070c3c30df20cca026c63d16d61b3402640df9aba1b646af40d98f0a4d3c2188c572725035e3e685f681ab0a5c77e8249280d033e94580c68187380c5a48ddf0692340a052c3a506421dbc27085dd0ff6156c070403f805e00fa048ca89112502160178a80808302140488041014a374c0108ed90b2a00bc55440a5810a024402091c7010a30fc0108005005e2e24024406780ce213a020c0a501861e7c2cd804115f5030e010800509224602052c021189a025e00294488123021405280c301220034aca8491012d030e0528085238e04a498b805b8d92370a02ac3bd00aa139c02d40a5810a02448e380a5015902ee31d925b04be396440e40ad8d9a2f3a052c377000a026e3668b7c812f0ddc65b4091a38e008438686c902a61b2c624925b0816306a046c3751969019e0c5806706ea27ea045ca8106ea3262042c0851bae1e740108c51000a33040428dd70b2a27b2042c08500423142042c005276d01fe03f82d905b63b6a03fceb705aa3aea03ac07501160122038c1931a2612f46af406b805e0122031c76f28dd017e19c806280930294510805f0092024455b4049804201b403f80190092094c046806b103e119443f88d1140e2a340388ac10c761d6c3348ad3015a26d43668aab153a1b2c51084f114f609e4132953d031a108c09d810d1a1101ae04b808d140e01fc00c807115821d6c010806d082a173c0358aab0366))) (q (ReplayFast.packedGroup 6 0x45ac4023800237aa00fc0011c2d00760008d0e80370004672401780022dca006c0011b05001e00380010012438c96782748013000433494d4800f0004760800121c62722001c00700030084017800306ee01b400089c7016d000600e800d00060ddc3c686690206000406d80230012011c61d4009804a073c00b80e7003a09ac002802f00060ddc03680810afe006c004803c803b005c00183770cd20d3a00bc00306ee1e343348103033e005c00183770cd2013200bc00306ee00bc036800b0f1a19a4081800d002e5734266819a802f000c1bb802f00da103405b800b01b6003400f85670002008c3c6866902061da401281cf0f261b0425980170d061904014401781b61e340818c5f072e33ec0608c12800719a401280db000a000c00080f10102073c00b80370afe006c0d58c21003a002ca109362803b001400180db014d005e00189c701e1000e002878d001a005c0888003051a2e2484488c126ea028c22188cb0039000e002800d004a073c000802b25ca000a012c00501b601040128b0b001a2b6c36386d3161e4b9458140258082001406d802501e2527466886cd1702001406d80f1293a33441af8412804b00143c68025022252740228002808300bc3c6837700da0104021949d0d96040a021c377005e01b400280db0f1a010ca4e8103008a307c1af86cd16d501160028081044203bc0128273043a04749f8807c80870ddc017806d0f1a52740a9404186ee000406d8af7001a0104578802b25ca048a020c37701b62bdc00686d315b100d62e98050805b016400840278b6e0042011c02118cd007e0108c2a803708bc00d802d0016039c05f80d901f9006e010822101f611d40108221045603ec0008211004e2ffc64e8cd5003e1d8c00d8023171200442d68cd109e227ac36585d701ca433c646402780021da41bb8c2b18ce159c00d8b8918be16b4631937913d633ec49885d70bb61b2c1a888fd0022307c26284f1219e12ca00dc567175212ec11b860b00ae516c478400f801e019c4e38064801f019c19c80411bbe00d46ce80270022010c0078d71001621ba007c01b1a06019c0078e030ab605845a4886f0ba621ac02e86f48087009c0088ddf001e380c01a8d9d0bba006c681800519a601a437380c3035a251411082e5127a23cc6b880ff068634e2013c0351b3a377c033801b1a06003c70180851692009c6ff869d1ae2504c1d28136806b0014007801b19a600d4061801109e2010c0638b890036340c0078e031bfe011436d82750cf6018a021c4f10f46006c2bf806706721e149a5815d01024d3c02582a503aa036201ac01b1a06003c7018cd3074a1dbc6ef8067063a021490580111ae20384a6984e30c5624fc44688a923f24dc415386a908ae1af46fd401b80ce006c19c808721c601da00dc0070042010c01a886b04ea006c9764043806a032c3f48033065500d6021842519a600440078e03009201840a680350122386201acd7109c6003c6ef8c650636380c3b78dff0dea0af401a87b7127e22a448f93710c5606d2024c7eb2452224c4bb404380861bd4871886e80870084024804300f6021a021c0491bf600846328d9d0f4a003c701801100de377c0388043169209d470f8d7101fe046ca09894f0045010e0218cf680df017c0374049804231946ce800f000a334c18d80490a1a022c18a84a7169235c495289c71581022e00882bd001e380c3b68ddf00d61b5435d8457258a18ac0794089a9d60af42d2406b89ca1a9c3f6893f035a22a42f180c480930254043400f801e022c37a400f801e022c02a8274801f003c6ef89c700d5003e0458dff0092003c044404980423194681831d01161f7c3cf801100922d240d98053055e35c42938b210711012604587df0f3e0124029408b804200143068040810f0104042807710de0cac3f482bd24521a12042c08500b21fa437a4085810a021c020800506bd021e0f78134810b014c03fc7e900b101de37a8275012a014a038cdfb00df1b1469c406b80420102033c02118c9019619c804080c3002c004886e80bf172c018400f801e23da02ec00f07f5016e00782a880b3003c0644051801e089a027c00f2359012e00795508093003c8c44043801e351a019c00f1fc500c600792b68017500c010800b00de00c2005c033001603c2019c00b0092017c0194031801600c420485cf0a2a02f40828751083500ce035800b80160014021804b01b6492c019800106ee438c01b400b8096219409984090016162c02784cb25ed013e33f804c8097002c01990e30de900ce2c5867e8017003c2e791ad0812034c02c88650266010c002924b0016132c019827501b6037401b40338086492c00280330812016443281330b9e162c28a875109be0aec05786bd0daa115c025400ba496001401980430b9e1024069805910ca04cc2c5851509be127422b800b015e1b54025c00f00ca00441fd804b0152167447289450f6e0edc70b404b8022036c01b859d11ca25149e78b8e801710242e7849d249600cc432858b0a2a46ec040800a8087010c26485cf0bf1010e04e85cf0126013c2c1803100420f9a018c20d006200bc0284031806204e4204944d0083043c035403799aa33446618047195500ce07c927e805301dc008401b8456224c08f40158b8a004600892030082004400a801b0166) (q (ReplayFast.packedGroup 5 0x160008009001a008400389d1000a0044007800b0f3a156427080131056294c5658a09136a0c6c464873504a61a1c56180b92586288c3638ad0802700044e892030022003c0068021000e1f9400982ff120e2a1a009c0010012000c2bc874513a2001c00680210db6444c3648045127e0fcc42b91c912da26d2004c0010006274400380390d961b245358a8508160022001c0010cd22744002800b000e27bc000803913a2480c0028013001e0034005879d0ab22a6c5278ab515aa28144e584e1119223548bc85dd000500469b48000801f471c000400d8002471c00680010022003c1109203004200bc54f400d8002005400887e5001e08a40068033000e088410886690f3a156401c8a8f02be29f430586cf11de2b0c42b93bf0af20fcc4dd401180220056007822100750046000920326d2005400680ed001e08840b4822904221e742ac857901061d1c3a4801113520e8c2fb8523164500462eb85db00aa004200ac76b0eda03aa006c00f044208443348021062600bc01d8083003200043ce8559001a27c402585d315aa1b2c53e400f876a0002006c0010fca00b2005c001004200fa004c001137615e2003d40300030004005800680030004003c0070012003c98b8040800f010c01b803900ea0014308400381321fea000c05d0002001c3d0805700060054026800d005600f4270805f0046565402787df00a200d401481150036176400e802523da011a00ad0e3000601740008057001a00f4030802b000e1e8400b80150062016400a801f0056008c052801d011201e438b875101ae009a00bc01f0f42017c01180a5003a01ac36a80888007005c6258002802f004c02b90e3003e017401e80070916008c00b82bd25b622d404f896e802f008400290e300ba00f4003801706be07d200bc05d21c600f402b80050036008400b801d074a001c01280490692040400a805300b2084410a805b028e01d494689b280c3001400d405da5ca001a02bc6c90002001c98b805c809f00540274013938e004a008c057002101763868007007a4b9402140118b72004202dc5bd00210166235801080af070c00840558b8e0042029c4f1002101162ad80728053016c1814017802e040c36480010d9600a49678044802f003c00b86d10da6000400392e50051014602a804d800a471c0108c3f0175012e2ed82ac801f001c007804b056e146a025c00f000e017410d81e9016a1aec323807f0ba611ba007c00700ba1fa426c87290a66000a000c001001d01260008124808f000406340458002042a021c00103fd01060008052807b000437a403780022722015c0011b5900a60008c24804b) (ReplayFast.packedGroup 1 0x21005e00044e8803b0002000c4e89203000a5724000800b00122744901800d13f2046c2bc87450042001c0a080b91cb2285407b814b14d9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40645 : (runProg 6 (evenMask 217) (s40645,get4 s40645 0) p40645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h54 h64 h69 h79 h84 h88 h94 h96 h100 h103 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s40645 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,(R Z7034 u116 116),(R u1 Z4 1)⟩,⟨(R u7 Z713 7),Z4746,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),Z5320,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2463,Z5861,Z2463,Z2463⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3570,Z7261,(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z938 u20 20),Z4860,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u54 Z1930 54),Z5427,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2656,Z6180,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),Z3795,(R Z7564 u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z4951,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5574,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2869,(R Z6532 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z557,Z4235,Z557,Z557⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5216,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2278,Z5785,Z2278,Z2278⟩,⟨(R u121 Z3056 121),Z6828,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3384,Z7091,(R u65 Z23 65)⟩,⟨(R u96 Z796 96),Z4782,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1779,Z5369,Z1779,Z1779⟩,⟨Z2502,Z5968,Z2502,Z2502⟩⟩,⟨⟨Z293,Z3613,Z7291,Z293⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4876,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R Z1974 u118 118),Z5469,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2719,Z6272,Z2719,Z2719⟩⟩,⟨⟨Z470,Z3837,(R Z7702 u88 88),Z470⟩,⟨(R u57 Z1248 57),Z5015,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z5719,Z2194,Z2194⟩,⟨(R Z2903 u64 64),Z6680,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R Z593 u92 92),Z4407,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1499,Z5264,Z1499,Z1499⟩,⟨(R (R Z2319 u46 46) u61 61),Z5808,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6869,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z7167,(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4803,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1853 100),Z5387,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2544 121),Z6044,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3690,Z7373,(R u7 Z315 7)⟩,⟨Z1064,Z4892,Z1064,Z1064⟩,⟨(R Z2052 u36 36),Z5487,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6388,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z489,Z3883,(R Z7792 u116 116),Z489⟩,⟨(R (R Z1313 u30 30) u58 58),Z5041,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2228,Z5745,Z2228,Z2228⟩,⟨(R u121 Z2953 121),Z6731,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z632,Z4633,Z632,Z632⟩,⟨(R u96 Z1586 96),Z5283,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2377 126),Z5825,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3243,Z6893,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3506,Z7198,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),Z4821,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,Z5404,Z1894,Z1894⟩,⟨(R (R Z2608 u116 116) u118 118),Z6090,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),Z3737,Z7473,(R u7 Z343 7)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4928,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z5504,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2839,Z6468,Z2839,Z2839⟩⟩,⟨⟨Z535,Z4031,Z7845,Z535⟩,⟨Z1384,Z5197,Z1384,Z1384⟩,⟨Z2248,Z5768,Z2248,Z2248⟩,⟨Z3018,Z6761,Z3018,Z3018⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4698,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5301,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z5842,Z2413,Z2413⟩,⟨(R u126 Z3301 126),Z6926,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R Z7042 u88 88),(R u1 Z10 1)⟩,⟨(R u7 Z720 7),Z4750,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),Z5324,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5865,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3586,Z7267,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z944 84),Z4864,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1937,Z5454,Z1937,Z1937⟩,⟨(R Z2660 u116 116),Z6208,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,Z7602,(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z4959,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2167,Z5578,Z2167,Z2167⟩,⟨(R Z2876 u103 103),(R Z6624 u116 116),(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u28 Z563 28),Z4295,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5227,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u100 Z2282 100),Z5793,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z3060 121),(R Z6835 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,(R Z7105 u116 116),(R u65 Z31 65)⟩,⟨(R u96 Z800 96),Z4789,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1790 u36 36),Z5375,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2506,(R Z5988 u88 88),Z2506,Z2506⟩⟩,⟨⟨(R Z297 u69 69),Z3642,Z7302,(R Z297 u69 69)⟩,⟨Z1032,Z4880,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z5473,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2726 54),Z6292,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z477,Z3858,(R Z7717 u88 88),Z477⟩,⟨(R u121 Z1270 121),Z5019,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5728,Z2207,Z2207⟩,⟨(R (R Z2928 u88 88) u118 118),(R Z6694 u116 116),(R (R Z2928 u88 88) u118 118),(R (R Z2928 u88 88) u118 118)⟩⟩,⟨⟨(R Z597 u92 92),Z4571,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1569,Z5268,Z1569,Z1569⟩,⟨Z2325,Z5812,Z2325,Z2325⟩,⟨(R u126 Z3198 126),(R Z6879 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z7171,(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z4807,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1862 100),Z5391,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2551 121),Z6052,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3707,(R Z7393 u116 116),(R u71 Z321 71)⟩,⟨(R Z1072 u69 69),Z4896,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z2067 100),Z5492,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6404,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z493,Z3911,(R Z7796 u116 116),Z493⟩,⟨(R Z1339 u94 94),Z5045,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2234,Z5750,Z2234,Z2234⟩,⟨(R u121 Z2957 121),Z6741,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4658,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1605 u79 79),Z5287,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u126 Z2386 126),Z5829,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3255,Z6897,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,Z7221,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),Z4825,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1903,Z5408,Z1903,Z1903⟩,⟨Z2614,Z6120,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z364 71),Z3754,Z7482,(R u71 Z364 71)⟩,⟨Z1129,Z4933,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5508,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2849,Z6484,Z2849,Z2849⟩⟩,⟨⟨(R Z544 u79 79),Z4058,(R Z7851 u116 116),(R Z544 u79 79)⟩,⟨(R Z1388 u92 92),Z5201,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2255,Z5772,Z2255,Z2255⟩,⟨(R u57 Z3022 57),(R Z6768 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,Z4709,Z683,Z683⟩,⟨(R u65 Z1700 65),Z5305,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,Z5848,Z2428,Z2428⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z6957 u116 116),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z7049,(R u1 Z14 1)⟩,⟨Z758,Z4773,Z758,Z758⟩,⟨(R u100 Z1753 100),Z5333,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2485,Z5869,Z2485,Z2485⟩⟩,⟨⟨Z270,Z3594,Z7283,Z270⟩,⟨(R u84 Z950 84),Z4868,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1952,Z5460,Z1952,Z1952⟩,⟨(R Z2664 u116 116),(R Z6228 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z436,Z3821,(R Z7630 u116 116),Z436⟩,⟨(R Z1205 u20 20),Z4963,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,Z5708,Z2177,Z2177⟩,⟨(R u54 Z2881 54),Z6640,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z568,Z4302,Z568,Z568⟩,⟨Z1484,Z5232,Z1484,Z1484⟩,⟨(R u100 Z2286 100),Z5798,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u28 Z3091 28),Z6849,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨Z35,Z3427,(R Z7124 u88 88),Z35⟩,⟨(R u96 Z804 96),Z4793,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1799 100),Z5379,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2516 57),Z6020,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3649,Z7331,(R u7 Z304 7)⟩,⟨Z1049,Z4884,Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5479,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2758,(R Z6344 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z481,Z3862,(R (R Z7728 u88 88) u116 116),Z481⟩,⟨(R u121 Z1277 121),Z5026,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,Z5735,Z2213,Z2213⟩,⟨(R u57 Z2941 57),Z6708,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z603,Z4579,Z603,Z603⟩,⟨(R Z1575 u32 32),Z5274,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2334,Z5816,Z2334,Z2334⟩,⟨(R u126 (R (R Z3210 u94 94) u118 118) 126),Z6884,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3473,Z7179,(R u65 Z67 65)⟩,⟨Z859,Z4811,Z859,Z859⟩,⟨(R (R u100 Z1868 100) u116 116),Z5396,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2563,(R Z6060 u88 88),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z335 7),Z3713,(R Z7435 u88 88),(R u7 Z335 7)⟩,⟨Z1076,Z4900,Z1076,Z1076⟩,⟨Z2071,Z5496,Z2071,Z2071⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6432,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z514,Z3955,Z7826,Z514⟩,⟨(R u28 Z1346 28),Z5049,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2238,Z5757,Z2238,Z2238⟩,⟨(R u121 Z2961 121),Z6747,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,Z4675,Z653,Z653⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5292,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u126 Z2393 126),Z5834,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3259,(R Z6906 u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3547,(R Z7239 u88 88),(R Z163 u36 36)⟩,⟨(R u84 Z905 84),Z4852,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5412,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2623,Z6146,Z2623,Z2623⟩⟩,⟨⟨(R Z386 u88 88),Z3760,Z7487,(R Z386 u88 88)⟩,⟨(R u7 Z1139 7),Z4941,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z5564,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2853,(R Z6504 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,⟨(R Z1392 u92 92),Z5205,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2270 100),Z5777,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z3032 57),Z6778,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z693,Z4718,Z693,Z693⟩,⟨Z1706,Z5309,Z1706,Z1706⟩,⟨(R (R Z2449 u79 79) u103 103),Z5853,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3319,(R Z6987 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z7071 u88 88),(R u1 Z18 1)⟩,⟨(R Z779 u32 32),Z4777,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1757,Z5338,Z1757,Z1757⟩,⟨Z2493,Z5954,Z2493,Z2493⟩⟩,⟨⟨Z288,Z3608,Z7287,Z288⟩,⟨(R u84 Z999 84),Z4872,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1959,Z5465,Z1959,Z1959⟩,⟨Z2671,Z6244,Z2671,Z2671⟩⟩,⟨⟨Z456,Z3829,(R Z7683 u116 116),Z456⟩,⟨Z1235,Z4976,Z1235,Z1235⟩,⟨Z2186,Z5713,Z2186,Z2186⟩,⟨Z2888,Z6664,Z2888,Z2888⟩⟩,⟨⟨Z581,Z4354,Z581,Z581⟩,⟨(R Z1495 u94 94),Z5260,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2295,Z5803,Z2295,Z2295⟩,⟨(R Z3120 u92 92),Z6857,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3443,Z7147,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4797,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1846 100),Z5383,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2535 121),Z6034,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3666,(R Z7348 u88 88),(R u7 Z309 7)⟩,⟨Z1054,Z4888,Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5483,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2767 u118 118),Z6356,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z485,Z3875,Z7777,Z485⟩,⟨Z1288,Z5037,Z1288,Z1288⟩,⟨Z2222,Z5741,Z2222,Z2222⟩,⟨(R u121 Z2949 121),(R Z6720 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z621,Z4610,Z621,Z621⟩,⟨(R u96 Z1580 96),Z5279,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2344,Z5820,Z2344,Z2344⟩,⟨(R (R Z3233 u61 61) u64 64),Z6888,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z7188,(R u65 Z71 65)⟩,⟨(R Z885 u20 20),Z4817,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1876,Z5400,Z1876,Z1876⟩,⟨Z2576,Z6078,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z339 7),Z3719,(R Z7441 u88 88),(R u7 Z339 7)⟩,⟨Z1082,Z4921,Z1082,Z1082⟩,⟨(R u100 Z2075 100),Z5500,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2827,Z6448,Z2827,Z2827⟩⟩,⟨⟨Z519,Z3993,Z7831,Z519⟩,⟨Z1358,Z5054,Z1358,Z1358⟩,⟨Z2242,Z5762,Z2242,Z2242⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6755,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4682,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1663 1),Z5297,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z5838,Z2402,Z2402⟩,⟨(R u126 Z3291 126),Z6913,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3563,(R Z7245 u88 88),(R u100 Z182 100)⟩,⟨Z909,Z4856,Z909,Z909⟩,⟨Z1924,Z5416,Z1924,Z1924⟩,⟨Z2639,Z6158,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z398 1),Z3776,Z7547,(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z4947,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z5570,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2860,(R Z6520 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z553,Z4111,Z553,Z553⟩,⟨(R u28 Z1404 28),Z5211,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2274,Z5781,Z2274,Z2274⟩,⟨(R u121 Z3046 121),Z6790,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4742,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1732,Z5316,Z1732,Z1732⟩,⟨(R (R Z2453 u79 79) u103 103),Z5857,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3323,Z7012,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,Z7035,(R u1 Z5 1)⟩,⟨(R u7 Z714 7),Z4747,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,Z5321,Z1743,Z1743⟩,⟨Z2472,Z5862,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3581,Z7262,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),Z4861,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z5428,Z1931,Z1931⟩,⟨Z2657,Z6184,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),Z3799,(R Z7566 u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z4955,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5575,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2872 u103 103),Z6612,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u28 Z558 28),Z4274,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1447,Z5218,Z1447,Z1447⟩,⟨(R u100 Z2279 100),Z5786,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z3057 121),(R Z6830 u88 88),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,(R Z7093 u116 116),(R u65 Z25 65)⟩,⟨Z797,Z4783,Z797,Z797⟩,⟨(R Z1787 u36 36),Z5370,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2503,Z5972,Z2503,Z2503⟩⟩,⟨⟨(R Z294 u69 69),Z3620,(R Z7292 u116 116),(R Z294 u69 69)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z4877,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R Z1975 u118 118),Z5470,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2720 54),Z6276,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z472,Z3839,(R Z7704 u88 88),Z472⟩,⟨(R u57 Z1250 57),Z5016,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z5721,Z2196,Z2196⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z6684 u116 116),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z594,Z4411,Z594,Z594⟩,⟨Z1553,Z5265,Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),Z5809,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6874,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R Z7168 u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z4804,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1855 100),Z5388,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2547 121),Z6046,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3691,Z7378,(R u7 Z316 7)⟩,⟨Z1067,Z4893,Z1067,Z1067⟩,⟨(R Z2053 u36 36),Z5488,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6392,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z490,Z3884,Z7793,Z490⟩,⟨Z1322,Z5042,Z1322,Z1322⟩,⟨Z2230,Z5747,Z2230,Z2230⟩,⟨(R u121 Z2954 121),Z6733,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z635,Z4642,Z635,Z635⟩,⟨(R u96 Z1588 96),Z5284,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u126 Z2380 126),Z5826,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3245,Z6894,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,Z7199,(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z4822,Z895,Z895⟩,⟨Z1895,Z5405,Z1895,Z1895⟩,⟨(R Z2611 u118 118),Z6092,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z3738,Z7475,(R u7 Z344 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4929,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5505,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2842,Z6472,Z2842,Z2842⟩⟩,⟨⟨(R Z540 u79 79),Z4039,(R Z7846 u116 116),(R Z540 u79 79)⟩,⟨Z1385,Z5198,Z1385,Z1385⟩,⟨Z2249,Z5769,Z2249,Z2249⟩,⟨(R u57 Z3019 57),(R Z6762 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z679,Z4699,Z679,Z679⟩,⟨(R u65 Z1694 65),Z5302,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2417,Z5844,Z2417,Z2417⟩,⟨(R u126 Z3302 126),Z6927,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,Z7044,(R u1 Z11 1)⟩,⟨(R u7 Z722 7),Z4768,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),Z5325,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5866,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3589,Z7273,Z247⟩,⟨(R u84 Z945 84),Z4865,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u54 Z1940 54),Z5457,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2661 u116 116),Z6212,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3808,Z7613,(R u65 Z428 65)⟩,⟨Z1198,Z4960,Z1198,Z1198⟩,⟨Z2171,Z5579,Z2171,Z2171⟩,⟨(R Z2877 u103 103),Z6628,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨Z564,Z4298,Z564,Z564⟩,⟨(R (R Z1471 u30 30) u61 61),Z5228,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u100 Z2283 100),Z5794,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3069,(R Z6836 u88 88),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,Z7106,(R u65 Z32 65)⟩,⟨(R u96 Z801 96),Z4790,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1791,Z5376,Z1791,Z1791⟩,⟨Z2507,Z5994,Z2507,Z2507⟩⟩,⟨⟨(R Z298 u69 69),Z3644,Z7304,(R Z298 u69 69)⟩,⟨Z1038,Z4881,Z1038,Z1038⟩,⟨(R u7 Z1986 7),Z5475,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,Z6304,Z2735,Z2735⟩⟩,⟨⟨Z478,Z3859,(R Z7723 u88 88),Z478⟩,⟨(R u121 Z1271 121),Z5020,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2209,Z5730,Z2209,Z2209⟩,⟨(R (R (R Z2930 u88 88) u116 116) u118 118),(R Z6696 u116 116),(R (R (R Z2930 u88 88) u116 116) u118 118),(R (R (R Z2930 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z598 u92 92),Z4574,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1571,Z5270,Z1571,Z1571⟩,⟨Z2326,Z5813,Z2326,Z2326⟩,⟨(R u126 Z3200 126),Z6880,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R Z7172 u116 116),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4808,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5393,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2556,Z6054,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z328 71),Z3708,Z7394,(R u71 Z328 71)⟩,⟨(R Z1073 u69 69),Z4897,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u100 Z2068 100),Z5493,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6408 u88 88),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z499,Z3935,Z7804,Z499⟩,⟨(R (R Z1340 u92 92) u94 94),Z5046,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2235,Z5751,Z2235,Z2235⟩,⟨(R u121 Z2958 121),Z6743,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4662,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u96 Z1642 96),Z5288,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2388 126),Z5830,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3256,Z6898,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,Z7223,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z902 84),Z4849,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1905,Z5409,Z1905,Z1905⟩,⟨Z2616,Z6134,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z365 71),Z3756,(R Z7484 u116 116),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z4934,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5539,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2850,(R Z6488 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z545 u79 79),Z4062,(R Z7852 u116 116),(R Z545 u79 79)⟩,⟨(R Z1389 u92 92),Z5202,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2258,Z5774,Z2258,Z2258⟩,⟨(R u57 Z3029 57),Z6772,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z685,Z4710,Z685,Z685⟩,⟨(R u65 Z1701 65),Z5306,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2430,Z5850,Z2430,Z2430⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6967,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z7050,(R u1 Z15 1)⟩,⟨Z762,Z4774,Z762,Z762⟩,⟨(R u100 Z1754 100),Z5334,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2486,Z5870,Z2486,Z2486⟩⟩,⟨⟨Z271,Z3595,Z7284,Z271⟩,⟨(R u84 Z952 84),Z4869,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1954,Z5461,Z1954,Z1954⟩,⟨Z2665,Z6232,Z2665,Z2665⟩⟩,⟨⟨Z440,Z3823,Z7631,Z440⟩,⟨(R Z1206 u32 32),Z4964,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2180,Z5709,Z2180,Z2180⟩,⟨(R u54 Z2882 54),(R Z6648 u116 116),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z573,Z4303,Z573,Z573⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨Z2287,Z5799,Z2287,Z2287⟩,⟨(R (R Z3092 u58 58) u64 64),Z6851,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3428,(R (R Z7126 u88 88) u116 116),(R u1 Z36 1)⟩,⟨(R Z806 u79 79),Z4794,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1805,Z5380,Z1805,Z1805⟩,⟨(R u57 Z2518 57),Z6028,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3651,Z7337,(R u7 Z305 7)⟩,⟨Z1050,Z4885,Z1050,Z1050⟩,⟨(R u7 Z1993 7),Z5480,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2761,Z6348,Z2761,Z2761⟩⟩,⟨⟨Z482,Z3863,(R Z7729 u88 88),Z482⟩,⟨(R u121 Z1279 121),Z5030,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z5738,Z2219,Z2219⟩,⟨(R u57 Z2945 57),(R Z6712 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4582,Z609,Z609⟩,⟨(R Z1576 u32 32),Z5275,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2336,Z5817,Z2336,Z2336⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z7183,(R u65 Z68 65)⟩,⟨Z864,Z4812,Z864,Z864⟩,⟨(R (R u100 Z1869 100) u116 116),Z5397,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2564,Z6066,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z336 7),Z3715,(R Z7437 u88 88),(R u7 Z336 7)⟩,⟨Z1077,Z4901,Z1077,Z1077⟩,⟨Z2072,Z5497,Z2072,Z2072⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6436,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z515,Z3985,(R Z7828 u116 116),Z515⟩,⟨(R u28 Z1347 28),Z5051,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2239,Z5758,Z2239,Z2239⟩,⟨(R u121 Z2962 121),Z6748,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4678,Z654,Z654⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5294,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u126 Z2394 126),Z5835,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3260,Z6909,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3548,(R Z7241 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z906 84),Z4853,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5413,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2632,Z6148,Z2632,Z2632⟩⟩,⟨⟨Z387,Z3762,(R Z7488 u116 116),Z387⟩,⟨(R u7 Z1141 7),Z4944,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5566,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2855,(R Z6508 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u28 Z549 28),Z4106,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1393,Z5206,Z1393,Z1393⟩,⟨Z2271,Z5778,Z2271,Z2271⟩,⟨(R u57 Z3033 57),(R Z6782 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4726,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨(R Z2450 u79 79),Z5854,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3320,(R (R Z6990 u88 88) u116 116),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,Z7077,(R u65 Z19 65)⟩,⟨(R Z782 u32 32),Z4778,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1758,Z5365,Z1758,Z1758⟩,⟨Z2495,Z5956,Z2495,Z2495⟩⟩,⟨⟨Z289,Z3609,(R Z7288 u116 116),Z289⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z4873,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z1963,Z5466,Z1963,Z1963⟩,⟨Z2677,Z6248,Z2677,Z2677⟩⟩,⟨⟨Z459,Z3830,(R Z7698 u88 88),Z459⟩,⟨(R u57 Z1239 57),Z5006,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z5714,Z2187,Z2187⟩,⟨(R u54 Z2890 54),(R Z6668 u116 116),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z583,Z4358,Z583,Z583⟩,⟨(R Z1496 u94 94),Z5261,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2310,Z5804,Z2310,Z2310⟩,⟨(R (R Z3121 u92 92) u116 116),Z6858,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,Z7153,(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4798,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1848 100),Z5384,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2538 121),Z6036,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3670,(R Z7349 u88 88),(R u7 Z310 7)⟩,⟨Z1056,Z4889,Z1056,Z1056⟩,⟨Z2030,Z5484,Z2030,Z2030⟩,⟨(R Z2769 u118 118),(R Z6358 u88 88),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z486,Z3880,Z7781,Z486⟩,⟨(R u28 Z1290 28),Z5038,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2224,Z5742,Z2224,Z2224⟩,⟨(R u121 Z2950 121),Z6723,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z624,Z4614,Z624,Z624⟩,⟨(R u96 Z1581 96),Z5280,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2345,Z5821,Z2345,Z2345⟩,⟨(R (R Z3234 u61 61) u64 64),Z6889,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R Z7191 u88 88),Z88⟩,⟨(R Z887 u20 20),Z4818,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1879,Z5401,Z1879,Z1879⟩,⟨(R u54 Z2579 54),Z6080,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z340 7),Z3722,(R Z7443 u88 88),(R u7 Z340 7)⟩,⟨Z1088,Z4922,Z1088,Z1088⟩,⟨Z2076,Z5501,Z2076,Z2076⟩,⟨Z2830,(R Z6450 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z522,Z3995,Z7837,Z522⟩,⟨Z1378,Z5055,Z1378,Z1378⟩,⟨Z2243,Z5763,Z2243,Z2243⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6757,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4683,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5298,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,Z5839,Z2404,Z2404⟩,⟨(R u126 Z3292 126),(R Z6915 u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3564,(R (R Z7246 u88 88) u116 116),(R u100 (R u84 Z183 84) 100)⟩,⟨Z910,Z4857,Z910,Z910⟩,⟨Z1925,Z5417,Z1925,Z1925⟩,⟨Z2651,Z6166,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z401 1),Z3787,Z7551,(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),Z4948,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,Z5571,Z2131,Z2131⟩,⟨Z2862,(R Z6524 u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u28 Z554 28),Z4114,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1410 28),Z5212,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2275,Z5782,Z2275,Z2275⟩,⟨(R u121 Z3047 121),(R Z6791 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4743,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1735 u36 36),Z5317,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2454,Z5858,Z2454,Z2454⟩,⟨Z3324,Z7023,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,Z7038,(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z4748,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5322,Z1744,Z1744⟩,⟨(R (R Z2475 u46 46) u64 64),Z5863,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3583,Z7264,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z4862,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u54 Z1934 54),Z5429,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2658,Z6188,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3803,Z7599,(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z4956,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z5576,Z2164,Z2164⟩,⟨(R Z2874 u103 103),Z6616,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u28 Z560 28),Z4282,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1461,Z5219,Z1461,Z1461⟩,⟨Z2280,Z5787,Z2280,Z2280⟩,⟨(R u121 Z3058 121),(R Z6832 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,Z7103,(R u65 Z26 65)⟩,⟨(R u96 Z798 96),Z4784,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1788 u36 36),Z5371,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2504,Z5978,Z2504,Z2504⟩⟩,⟨⟨(R Z295 u69 69),Z3632,(R Z7296 u88 88),(R Z295 u69 69)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),Z4878,(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R Z1976 u118 118),Z5471,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2722 54),Z6284,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z473,Z3840,(R Z7713 u88 88),Z473⟩,⟨(R u121 Z1265 121),Z5017,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z5722,Z2198,Z2198⟩,⟨(R (R (R Z2926 u88 88) u116 116) u118 118),Z6688,(R (R (R Z2926 u88 88) u116 116) u118 118),(R (R (R Z2926 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z595 u92 92),Z4535,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1566,Z5266,Z1566,Z1566⟩,⟨(R Z2321 u61 61),Z5810,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6876 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3455,Z7169,(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z4805,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1857 100),Z5389,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2548 121),Z6048,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3694,Z7388,(R u7 Z317 7)⟩,⟨(R Z1070 u69 69),Z4894,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2055 u36 36),Z5490,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6398,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z491,Z3885,(R Z7794 u116 116),Z491⟩,⟨(R (R Z1336 u92 92) u94 94),Z5043,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2232,Z5748,Z2232,Z2232⟩,⟨(R u121 Z2955 121),(R Z6737 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,Z4650,Z644,Z644⟩,⟨Z1592,Z5285,Z1592,Z1592⟩,⟨(R u126 Z2382 126),Z5827,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3247,Z6895,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R Z7200 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4823,Z897,Z897⟩,⟨Z1897,Z5406,Z1897,Z1897⟩,⟨(R (R Z2612 u116 116) u118 118),Z6100,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z3739,Z7476,(R u71 Z361 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4930,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z5506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2843,Z6476,Z2843,Z2843⟩⟩,⟨⟨(R Z541 u79 79),Z4053,(R Z7849 u116 116),(R Z541 u79 79)⟩,⟨Z1386,Z5199,Z1386,Z1386⟩,⟨Z2252,Z5770,Z2252,Z2252⟩,⟨(R u57 Z3020 57),Z6763,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z680,Z4703,Z680,Z680⟩,⟨(R u65 Z1695 65),Z5303,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2426,Z5845,Z2426,Z2426⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6931,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z7046,(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4769,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),Z5326,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2482,Z5867,Z2482,Z2482⟩⟩,⟨⟨Z267,Z3591,Z7278,Z267⟩,⟨(R u84 Z947 84),Z4866,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1946 u46 46),Z5458,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2662 u116 116),Z6216,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3809,Z7627,(R u65 Z430 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4961,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2173,Z5581,Z2173,Z2173⟩,⟨Z2878,Z6632,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z565 28),Z4299,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5229,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2284,Z5796,Z2284,Z2284⟩,⟨Z3071,(R (R Z6837 u88 88) u116 116),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,Z7114,(R u65 Z33 65)⟩,⟨Z802,Z4791,Z802,Z802⟩,⟨(R u100 Z1793 100),Z5377,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3645,(R Z7305 u116 116),(R u7 Z302 7)⟩,⟨Z1044,Z4882,Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z5476,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2745 u61 61),(R Z6308 u88 88),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z479,Z3860,(R Z7726 u88 88),Z479⟩,⟨(R u121 Z1274 121),Z5023,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨(R u57 Z2939 57),Z6700,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4575,Z599,Z599⟩,⟨Z1572,Z5271,Z1572,Z1572⟩,⟨Z2330,Z5814,Z2330,Z2330⟩,⟨(R u126 Z3202 126),Z6882,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,Z7173,(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z4809,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1866 100),Z5394,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2560,Z6056,Z2560,Z2560⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),Z3710,(R Z7395 u116 116),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103)⟩,⟨(R Z1074 u69 69),Z4898,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2069 100),Z5494,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6424,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z500,Z3939,Z7812,Z500⟩,⟨Z1341,Z5047,Z1341,Z1341⟩,⟨Z2236,Z5754,Z2236,Z2236⟩,⟨(R u121 Z2959 121),Z6744,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4666,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),Z5289,(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,⟨(R u126 Z2390 126),Z5832,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3257,(R Z6899 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z141,Z3545,Z7224,Z141⟩,⟨(R u84 Z903 84),Z4850,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1914,Z5410,Z1914,Z1914⟩,⟨Z2619,Z6138,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z367 71),Z3758,Z7485,(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),Z4935,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5549,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2851,Z6490,Z2851,Z2851⟩⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,⟨(R Z1390 u92 92),Z5203,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2261,Z5775,Z2261,Z2261⟩,⟨(R u57 Z3030 57),Z6774,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z689,Z4711,Z689,Z689⟩,⟨(R u65 Z1703 65),Z5307,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2433,Z5851,Z2433,Z2433⟩,⟨Z3317,Z6978,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R Z7051 u116 116),(R u1 Z16 1)⟩,⟨Z771,Z4775,Z771,Z771⟩,⟨Z1755,Z5336,Z1755,Z1755⟩,⟨Z2487,Z5871,Z2487,Z2487⟩⟩,⟨⟨Z286,Z3596,(R Z7285 u116 116),Z286⟩,⟨Z961,Z4870,Z961,Z961⟩,⟨Z1955,Z5462,Z1955,Z1955⟩,⟨Z2667,Z6236,Z2667,Z2667⟩⟩,⟨⟨Z452,Z3824,(R (R Z7641 u88 88) u116 116),Z452⟩,⟨(R (R Z1207 u20 20) u32 32),Z4965,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2183,Z5711,Z2183,Z2183⟩,⟨Z2884,Z6652,Z2884,Z2884⟩⟩,⟨⟨Z577,Z4330,Z577,Z577⟩,⟨Z1487,Z5258,Z1487,Z1487⟩,⟨(R u100 Z2288 100),Z5800,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3118 u116 116),Z6853,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3430,Z7145,(R u1 Z37 1)⟩,⟨Z811,Z4795,Z811,Z811⟩,⟨(R Z1817 u103 103),Z5381,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2521 57),Z6030,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3661,(R Z7341 u116 116),(R u7 Z306 7)⟩,⟨Z1051,Z4886,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z5481,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2764,Z6352,Z2764,Z2764⟩⟩,⟨⟨Z483,Z3866,(R (R Z7730 u88 88) u116 116),Z483⟩,⟨(R u121 Z1280 121),Z5032,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z5739,Z2220,Z2220⟩,⟨(R u57 Z2947 57),Z6713,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z615,Z4603,Z615,Z615⟩,⟨(R Z1578 u32 32),Z5277,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2339,Z5818,Z2339,Z2339⟩,⟨Z3231,Z6886,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R Z7186 u116 116),(R u65 Z69 65)⟩,⟨Z873,Z4815,Z873,Z873⟩,⟨(R (R u100 Z1870 100) u116 116),Z5398,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u54 Z2566 54),Z6074,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z337 7),Z3716,(R Z7439 u88 88),(R u7 Z337 7)⟩,⟨Z1079,Z4902,Z1079,Z1079⟩,⟨(R u100 Z2073 100),Z5498,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2825,Z6440,Z2825,Z2825⟩⟩,⟨⟨Z517,Z3986,Z7829,Z517⟩,⟨(R u28 Z1349 28),Z5052,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2240,Z5759,Z2240,Z2240⟩,⟨(R u121 Z2963 121),Z6749,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4679,Z657,Z657⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),Z5295,(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,⟨Z2396,Z5836,Z2396,Z2396⟩,⟨Z3261,Z6911,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3550,(R Z7243 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z907,Z4854,Z907,Z907⟩,⟨(R Z1922 u69 69),Z5414,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2634,Z6150,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z389 1),Z3763,(R Z7510 u116 116),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z4945,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z5567,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2856,(R Z6512 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,⟨(R u28 Z1397 28),Z5207,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2272,Z5779,Z2272,Z2272⟩,⟨(R u57 Z3034 57),Z6786,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4734,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1720,Z5311,Z1720,Z1720⟩,⟨(R (R Z2451 u79 79) u103 103),Z5855,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3321,(R Z6991 u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7079,(R u65 Z21 65)⟩,⟨(R Z783 u32 32),Z4780,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1763,Z5366,Z1763,Z1763⟩,⟨Z2500,Z5958,Z2500,Z2500⟩⟩,⟨⟨Z291,Z3610,Z7289,Z291⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z4874,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R Z1971 u118 118),Z5467,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6252 u88 88),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z467,Z3833,(R Z7700 u88 88),Z467⟩,⟨(R u57 Z1242 57),Z5009,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,Z5715,Z2188,Z2188⟩,⟨(R u54 Z2891 54),Z6672,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z585,Z4359,Z585,Z585⟩,⟨(R Z1497 u94 94),Z5262,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5805,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6864,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3447,Z7154,(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4799,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1849 100),Z5385,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2541 121),Z6040,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z311 7),Z3675,(R Z7352 u88 88),(R u7 Z311 7)⟩,⟨Z1058,Z4890,Z1058,Z1058⟩,⟨Z2044,Z5485,Z2044,Z2044⟩,⟨(R Z2770 u118 118),(R Z6360 u88 88),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z487,Z3881,Z7787,Z487⟩,⟨(R u28 Z1291 28),Z5039,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2225,Z5743,Z2225,Z2225⟩,⟨(R u121 Z2951 121),Z6725,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,Z4619,Z625,Z625⟩,⟨(R u96 Z1583 96),Z5281,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2346,Z5823,Z2346,Z2346⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6890 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3503,Z7193,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),Z4819,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,Z5402,Z1888,Z1888⟩,⟨(R Z2584 u58 58),Z6082,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3733,Z7460,(R u7 Z341 7)⟩,⟨Z1108,Z4923,Z1108,Z1108⟩,⟨(R Z2080 u103 103),Z5502,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2833,(R Z6452 u88 88),Z2833,Z2833⟩⟩,⟨⟨Z523,Z4021,(R Z7838 u116 116),Z523⟩,⟨Z1379,Z5193,Z1379,Z1379⟩,⟨Z2245,Z5764,Z2245,Z2245⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6759,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4694,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5299,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2407,Z5840,Z2407,Z2407⟩,⟨(R u126 Z3293 126),Z6920,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3566,(R Z7247 u88 88),(R u100 Z185 100)⟩,⟨Z915,Z4858,Z915,Z915⟩,⟨(R u54 Z1927 54),Z5424,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2652,Z6168,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z402 1),Z3789,Z7560,(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z4949,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z5572,Z2145,Z2145⟩,⟨Z2864,(R (R Z6528 u88 88) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z555,Z4221,Z555,Z555⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5214,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2276 100),Z5783,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3048 121),Z6792,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4744,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),Z5318,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2459,Z5859,Z2459,Z2459⟩,⟨Z3326,Z7031,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,Z7040,(R u1 Z7 1)⟩,⟨(R u7 Z719 7),Z4749,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5323,Z1746,Z1746⟩,⟨(R (R Z2477 u46 46) u64 64),Z5864,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3585,Z7266,(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z4863,Z943,Z943⟩,⟨(R u54 Z1936 54),Z5430,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2659,(R Z6192 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z3805,Z7601,(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z4957,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z5577,Z2166,Z2166⟩,⟨(R Z2875 u103 103),Z6620,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u28 Z562 28),Z4290,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5220,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2281,Z5790,Z2281,Z2281⟩,⟨(R u121 Z3059 121),(R Z6834 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,Z7104,(R u65 Z27 65)⟩,⟨Z799,Z4788,Z799,Z799⟩,⟨(R Z1789 u36 36),Z5374,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2505,Z5984,Z2505,Z2505⟩⟩,⟨⟨(R Z296 u69 69),Z3633,Z7298,(R Z296 u69 69)⟩,⟨Z1023,Z4879,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5472,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2723 54),(R Z6288 u116 116),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z476,Z3854,(R Z7714 u88 88),Z476⟩,⟨(R u121 Z1268 121),Z5018,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,Z5724,Z2204,Z2204⟩,⟨(R (R (R Z2927 u88 88) u116 116) u118 118),Z6692,(R (R (R Z2927 u88 88) u116 116) u118 118),(R (R (R Z2927 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z596 u92 92),Z4566,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1568,Z5267,Z1568,Z1568⟩,⟨Z2323,Z5811,Z2323,Z2323⟩,⟨(R u126 Z3195 126),Z6877,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R Z7170 u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4806,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1859 100),Z5390,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2550 121),Z6050,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3696,Z7391,(R u71 Z319 71)⟩,⟨Z1071,Z4895,Z1071,Z1071⟩,⟨(R Z2056 u36 36),Z5491,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6400,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z492,Z3899,Z7795,Z492⟩,⟨(R (R Z1337 u92 92) u94 94),Z5044,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2233,Z5749,Z2233,Z2233⟩,⟨(R u121 Z2956 121),Z6739,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4655,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1597,Z5286,Z1597,Z1597⟩,⟨(R u126 Z2384 126),Z5828,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3254,Z6896,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,Z7201,(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z4824,Z899,Z899⟩,⟨Z1902,Z5407,Z1902,Z1902⟩,⟨Z2613,Z6118,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),Z3741,Z7480,(R u71 Z362 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4931,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2099 57),Z5507,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2848,Z6480,Z2848,Z2848⟩⟩,⟨⟨Z543,Z4055,Z7850,Z543⟩,⟨Z1387,Z5200,Z1387,Z1387⟩,⟨Z2254,Z5771,Z2254,Z2254⟩,⟨(R u57 Z3021 57),Z6764,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z682,Z4707,Z682,Z682⟩,⟨(R u65 Z1698 65),Z5304,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2427,Z5847,Z2427,Z2427⟩,⟨(R u126 Z3304 126),Z6942,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,Z7048,(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4770,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1752 100),Z5330,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2484,Z5868,Z2484,Z2484⟩⟩,⟨⟨Z268,Z3593,Z7280,Z268⟩,⟨(R u84 Z948 84),Z4867,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨(R Z2663 u116 116),Z6224,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3818,(R Z7628 u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4962,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2175,Z5584,Z2175,Z2175⟩,⟨(R u54 Z2879 54),Z6636,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u28 Z566 28),Z4301,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1473 u61 61),Z5231,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u100 Z2285 100),Z5797,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u28 Z3080 28),(R Z6838 u88 88),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R Z7116 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u96 Z803 96),Z4792,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1794 100),Z5378,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2512 57),Z6012,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z303 7),Z3647,Z7306,(R u7 Z303 7)⟩,⟨Z1046,Z4883,Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z5478,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2757,Z6328,Z2757,Z2757⟩⟩,⟨⟨Z480,Z3861,(R Z7727 u88 88),Z480⟩,⟨(R u121 Z1276 121),Z5025,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z5734,Z2212,Z2212⟩,⟨(R u57 Z2940 57),(R Z6704 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z602,Z4578,Z602,Z602⟩,⟨(R Z1574 u32 32),Z5273,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2332,Z5815,Z2332,Z2332⟩,⟨(R u126 Z3205 126),(R Z6883 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R Z7177 u88 88),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z4810,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5395,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u54 Z2561 54),(R Z6058 u88 88),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨Z334,Z3712,Z7430,Z334⟩,⟨(R Z1075 u69 69),Z4899,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2070,Z5495,Z2070,Z2070⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6428,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z503,Z3947,Z7823,Z503⟩,⟨(R u28 Z1342 28),Z5048,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2237,Z5755,Z2237,Z2237⟩,⟨(R u121 Z2960 121),(R Z6746 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z652,Z4667,Z652,Z652⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),Z5290,(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,⟨(R u126 Z2391 126),Z5833,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3258,Z6900,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3546,Z7234,(R Z162 u20 20)⟩,⟨(R u84 Z904 84),Z4851,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5411,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2620,Z6142,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z369 71),Z3759,(R Z7486 u116 116),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),Z4937,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5563,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2852,Z6492,Z2852,Z2852⟩⟩,⟨⟨Z547,Z4093,Z547,Z547⟩,⟨(R Z1391 u92 92),Z5204,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2269,Z5776,Z2269,Z2269⟩,⟨(R u57 Z3031 57),Z6775,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z691,Z4714,Z691,Z691⟩,⟨(R u65 Z1704 65),Z5308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2439,Z5852,Z2439,Z2439⟩,⟨Z3318,(R Z6980 u116 116),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,Z7052,(R u1 Z17 1)⟩,⟨Z773,Z4776,Z773,Z773⟩,⟨Z1756,Z5337,Z1756,Z1756⟩,⟨Z2489,Z5872,Z2489,Z2489⟩⟩,⟨⟨Z287,Z3606,Z7286,Z287⟩,⟨Z969,Z4871,Z969,Z969⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨Z2668,Z6240,Z2668,Z2668⟩⟩,⟨⟨Z453,Z3825,Z7682,Z453⟩,⟨(R (R Z1208 u20 20) u32 32),Z4972,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2185,Z5712,Z2185,Z2185⟩,⟨Z2885,Z6656,Z2885,Z2885⟩⟩,⟨⟨Z579,Z4351,Z579,Z579⟩,⟨Z1490,Z5259,Z1490,Z1490⟩,⟨Z2291,Z5802,Z2291,Z2291⟩,⟨(R (R Z3119 u92 92) u116 116),Z6855,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,Z7146,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4796,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1845 100),Z5382,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2522 57),Z6032,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3663,(R Z7346 u88 88),(R u7 Z308 7)⟩,⟨Z1053,Z4887,Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z5482,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2766 u118 118),Z6354,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z484,Z3868,(R Z7731 u88 88),Z484⟩,⟨Z1282,Z5036,Z1282,Z1282⟩,⟨Z2221,Z5740,Z2221,Z2221⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6714,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z620,Z4606,Z620,Z620⟩,⟨Z1579,Z5278,Z1579,Z1579⟩,⟨Z2342,Z5819,Z2342,Z2342⟩,⟨(R (R Z3232 u61 61) u64 64),Z6887,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z7187,(R u65 Z70 65)⟩,⟨Z884,Z4816,Z884,Z884⟩,⟨Z1871,Z5399,Z1871,Z1871⟩,⟨(R u54 Z2572 54),Z6076,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z338 7),Z3718,(R Z7440 u88 88),(R u7 Z338 7)⟩,⟨(R u54 Z1080 54),Z4903,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u100 Z2074 100),Z5499,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2826,(R Z6444 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z518,Z3987,(R Z7830 u116 116),Z518⟩,⟨Z1355,Z5053,Z1355,Z1355⟩,⟨Z2241,Z5760,Z2241,Z2241⟩,⟨(R u121 Z2964 121),(R Z6753 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z663,Z4681,Z663,Z663⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3263,Z6912,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3551,(R Z7244 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z908,Z4855,Z908,Z908⟩,⟨(R (R Z1923 u69 69) u103 103),Z5415,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2635,Z6154,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z392 1),Z3764,(R (R Z7520 u88 88) u116 116),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z4946,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5568,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2858,(R Z6516 u88 88),Z2858,Z2858⟩⟩,⟨⟨(R u28 Z552 28),Z4110,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1398 28),Z5208,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2273 100),Z5780,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3045 121),Z6789,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4736,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1729,Z5312,Z1729,Z1729⟩,⟨(R (R Z2452 u79 79) u103 103),Z5856,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3322,Z7005,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z7081,(R u65 Z22 65)⟩,⟨Z795,Z4781,Z795,Z795⟩,⟨Z1765,Z5367,Z1765,Z1765⟩,⟨Z2501,Z5962,Z2501,Z2501⟩⟩,⟨⟨Z292,Z3611,(R Z7290 u116 116),Z292⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z4875,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R Z1973 u118 118),Z5468,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6268,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z469,Z3835,(R Z7701 u88 88),Z469⟩,⟨(R u57 Z1245 57),Z5013,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,Z5716,Z2189,Z2189⟩,⟨Z2897,Z6676,Z2897,Z2897⟩⟩,⟨⟨Z590,Z4403,Z590,Z590⟩,⟨(R Z1498 u94 94),Z5263,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5806,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6868,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z7158,(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4802,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1851 100),Z5386,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2542 121),Z6042,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3689,Z7369,(R u7 Z314 7)⟩,⟨Z1060,Z4891,Z1060,Z1060⟩,⟨Z2045,Z5486,Z2045,Z2045⟩,⟨Z2771,Z6380,Z2771,Z2771⟩⟩,⟨⟨Z488,Z3882,Z7790,Z488⟩,⟨(R u28 Z1302 28),Z5040,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2226,Z5744,Z2226,Z2226⟩,⟨(R u121 Z2952 121),Z6726,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z631,Z4631,Z631,Z631⟩,⟨(R u96 Z1584 96),Z5282,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2347,Z5824,Z2347,Z2347⟩,⟨(R Z3237 u61 61),Z6892,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3505,Z7197,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),Z4820,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,Z5403,Z1893,Z1893⟩,⟨(R (R Z2607 u116 116) u118 118),Z6084,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z342 7),Z3735,Z7469,(R u7 Z342 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4927,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2083,Z5503,Z2083,Z2083⟩,⟨Z2836,Z6464,Z2836,Z2836⟩⟩,⟨⟨Z529,Z4023,(R Z7844 u116 116),Z529⟩,⟨Z1381,Z5194,Z1381,Z1381⟩,⟨Z2246,Z5765,Z2246,Z2246⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6760,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4695,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5300,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2411,Z5841,Z2411,Z2411⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z6921 u88 88),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3569,Z7259,(R u100 (R u84 Z186 84) 100)⟩,⟨Z917,Z4859,Z917,Z917⟩,⟨Z1928,Z5426,Z1928,Z1928⟩,⟨Z2655,Z6172,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z3793,(R Z7562 u116 116),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z4950,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5573,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2866,(R Z6530 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u28 Z556 28),Z4222,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5215,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R u100 Z2277 100),Z5784,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z3055 121),(R Z6818 u88 88),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4745,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),Z5319,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2461,Z5860,Z2461,Z2461⟩,⟨Z3328,(R Z7032 u116 116),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40645 ok40645)
