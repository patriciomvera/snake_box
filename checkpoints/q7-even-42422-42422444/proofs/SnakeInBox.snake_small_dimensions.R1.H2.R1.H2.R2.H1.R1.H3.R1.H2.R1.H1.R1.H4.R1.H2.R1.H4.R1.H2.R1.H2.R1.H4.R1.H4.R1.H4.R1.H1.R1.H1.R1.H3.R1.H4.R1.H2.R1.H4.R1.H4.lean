import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s31315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 7453376422963449479230) (lf 57349)) (node (lf 6644097059) (lf 837753100285984792) (lf 6644097059) (lf 6644097059)) (node (lf 12953575613) (lf 8043744292016778559552) (lf 12953575613) (lf 12953575613)) (node (lf 6913024035) (lf 7305577262904345001996) (lf 6913024035) (lf 6913024035))) (node (node (lf 614411) (lf 94567328809004) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 819749697698054188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712265) (lf 117654590095446) (lf 1712265) (lf 1712265)) (node (lf 1859795) (lf 6493947549655459119124) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1053944574500093963) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 864790091347263540) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1103496267847827476) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 7453250300183650320406) (lf 3326217) (lf 3326217))) (node (node (lf 12416393365) (lf 119854821228555) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719541) (lf 8265123229802647207990) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 7453151213295266594824) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391803) (lf 909828290805055524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 1008889885857841176) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570650179) (lf 1008911877701107776) (lf 5570650179) (lf 5570650179)) (node (lf 1925227) (lf 6272586616372495335436) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 94567060668460) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 1008900880974118956) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 1053962166686498906) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 25233924214) (lf 7453250299084138692628) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268876947) (lf 105562176782400) (lf 10268876947) (lf 10268876947)) (node (lf 92484965266054652776169490) (lf 963869284357554228) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5704933397) (lf 1103492970386636836) (lf 5704933397) (lf 5704933397)) (node (lf 3326229) (lf 7674728322658879438870) (lf 3326229) (lf 3326229))) (node (node (lf 120409073868947) (lf 9060614244) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814563866) (lf 100063612026934) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120410617757850) (lf 6272586614173472079880) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178821) (lf 999900283486847014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 9060532235) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 1008889886126374936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1459212463387459588) (lf 117655797940308) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1062978719843958954) (lf 828759097855049740) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 98965375549492) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 981879284820557868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 128650914381924) (lf 5436465223) (lf 5436465223)) (node (lf 16577716415) (lf 1071957876316946452) (lf 16577716415) (lf 16577716415))) (node (node (lf 84023517546404981246148614) (lf 9328967764) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 1053941276368257076) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 1103486374122078256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195173) (lf 7231871359099246788634) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 6862963498122637312024) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 102262098264122) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162959) (lf 828755799051681800) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211601) (lf 7453340383171314171946) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 83571944226840) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 810742496564248620) (lf 12416589989) (lf 12416589989)) (node (lf 14430101703) (lf 128649974825044) (lf 14430101703) (lf 14430101703)) (node (lf 62129856716849) (lf 7969903243938975268876) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187977) (lf 100063074762759) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 819754094939258932) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 1103492968507588616) (lf 14966972615) (lf 14966972615)) (node (lf 3285391) (lf 8781343815899115896854) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346057) (lf 117655797940235) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 864791191529979958) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1103512765085892696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178801) (lf 972878684917268506) (lf 3178801) (lf 3178801))) (node (node (lf 1253521) (lf 8264952076524132401176) (lf 1253521) (lf 1253521)) (node (lf 12953575611) (lf 1008908579166224442) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179345) (lf 7453376393276635529224) (lf 123710025179345) (lf 123710025179345)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3309935) (lf 7969930297422576746566) (lf 548869)) (node (lf 12013838499) (lf 837753101628162072) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 8634040102376557953088) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442787) (lf 8191020978444014092300) (lf 15772442787) (lf 15772442787))) (node (node (lf 1663115) (lf 981879282806915083) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 8043618180232095678508) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175256455500754599946) (lf 117655261200470) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007221) (lf 7674539170375017906196) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 102263910498362) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 981883680853753908) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 1103496267982045206) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 7674638250666331865110) (lf 3260685) (lf 3260685))) (node (node (lf 7969822186296669536392) (lf 123152013983755) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 981884781841825846) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 828755801064947750) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 83570400591896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 105561170149440) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 8781343810401557757964) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 98961684070407) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 94565516869676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13624713357) (lf 1053962167626055770) (lf 13624713357) (lf 13624713357)) (node (lf 2105581) (lf 7453277320681902964756) (lf 2105581) (lf 2105581))) (node (node (lf 12147957909) (lf 105562176946240) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 8634058110177997701172) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1103512761596231716) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 8781541974282720559126) (lf 3277079) (lf 3277079))) (node (node (lf 1548443) (lf 128651921014886) (lf 1548443) (lf 1548443)) (node (lf 105015911276699) (lf 864793388674187322) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 7674539163777948139528) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 7969885243834116915238) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 810731505138958360) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1008889887468552216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613957) (lf 1053962166686400596) (lf 1613957) (lf 1613957)) (node (lf 1941677) (lf 7969786150348663422988) (lf 1941677) (lf 1941677))) (node (node (lf 1695919) (lf 864791193073483830) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 1008900882047959084) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1103458883646619656) (lf 6375989323) (lf 6375989323)) (node (lf 140753998954686) (lf 7674737328758622568468) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 118207768879251) (lf 8053751819) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 837769591886659638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1103500667773452336) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227943) (lf 8781397861293667696666) (lf 3227943) (lf 3227943))) (node (node (lf 1826975) (lf 8043555118842196099096) (lf 1826975) (lf 1826975)) (node (lf 1548461) (lf 963872581684478010) (lf 1548461) (lf 1548461)) (node (lf 122610245099727) (lf 828759097586614280) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277139) (lf 8191264189316566958122) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1630343) (lf 1053925884748972056) (lf 1630343) (lf 1630343)) (node (lf 1515685) (lf 810742497772208172) (lf 1515685) (lf 1515685)) (node (lf 1630405) (lf 128650914381908) (lf 1630405) (lf 1630405)) (node (lf 974947) (lf 6051207677487115059220) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 864793392096739386) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 7084387492795500675124) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192721) (lf 1103512759717183496) (lf 62128917192721) (lf 62128917192721)) (node (lf 3350935) (lf 7453223278585886048278) (lf 3350935) (lf 3350935))) (node (node (lf 1261056275853262856) (lf 1008926169741606923) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107859607) (lf 1008906378532257846) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 5682227753418909384712) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309873) (lf 7674755346455666966554) (lf 3309873) (lf 3309873))) (node (node (lf 1843345) (lf 810731503327019032) (lf 1843345) (lf 1843345)) (node (lf 12819325111) (lf 102262098411578) (lf 12819325111) (lf 12819325111)) (node (lf 17248821471) (lf 8191264170624869285896) (lf 17248821471) (lf 17248821471)) (node (lf 3375461) (lf 909834889216999492) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 8265006119719660945432) (lf 15235080355) (lf 15235080355)) (node (lf 17248559289) (lf 981890278594658368) (lf 17248559289) (lf 17248559289)) (node (lf 195719848542244) (lf 6272568601973985820684) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1206988890263601156) (lf 94564711235595) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 129205167022243) (lf 837764096744439852) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 1008926170010091610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 7453223277486374420500) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029701) (lf 963875879145439239) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466419) (lf 1053941275965423668) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1103473178505953306) (lf 14698602707) (lf 14698602707)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535))) (node (node (lf 10404368998033136959498) (lf 1053965467436007520) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526425) (lf 8634085132875273601078) (lf 12953526425) (lf 12953526425)) (node (lf 6107521051) (lf 7231799291609604079624) (lf 6107521051) (lf 6107521051)) (node (lf 3375425) (lf 7453277330577507614758) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 963853889986805784) (lf 12148121765) (lf 12148121765)) (node (lf 14161600707) (lf 1053947873438023744) (lf 14161600707) (lf 14161600707)) (node (lf 131407546245291) (lf 7305658327697637818380) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187979) (lf 981883683873701940) (lf 1187979) (lf 1187979)) (node (lf 130303739125925) (lf 8634040091381441675308) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906414733) (lf 123152819322976) (lf 15906414733) (lf 15906414733)) (node (lf 1941693) (lf 8781442893991406600212) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 119855827861588) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1008905279423381556) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 1103492970520854566) (lf 48934106587207) (lf 48934106587207)) (node (lf 3490073) (lf 8191291199919214952470) (lf 3490073) (lf 3490073))) (node (node (lf 1548429) (lf 8053899275) (lf 1548429) (lf 1548429)) (node (lf 855787295844155546) (lf 8633941019886220738618) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105784551419033653416149022) (lf 7453223270889304653832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 7453277332776530870314) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 864774700399067160) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 1053925882802782232) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883331) (lf 123152148201556) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897071) (lf 909828289194442764) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473613) (lf 981884783385329718) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 94566053888044) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1103472077786349576) (lf 7449862223) (lf 7449862223)) (node (lf 2105537) (lf 8781559987581718446100) (lf 2105537) (lf 2105537))) (node (node (lf 6715326495144419672198) (lf 1008923973335646294) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 8633913996089433210934) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 134703463465030) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162411) (lf 7674611231267590848538) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 774702706307989528) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211743) (lf 981886980059775034) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070879) (lf 8781442887394336833544) (lf 14967070879) (lf 14967070879)) (node (lf 3359063) (lf 909828291610361904) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188963496369373188) (lf 810742494416699403) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450121) (lf 7084369473998944649260) (lf 1450121) (lf 1450121)) (node (lf 1777863) (lf 981902373356781654) (lf 1777863) (lf 1777863)) (node (lf 1666396739890462770) (lf 828744804740546580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570207763) (lf 963872583899070522) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 837768493582991412) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756624) (lf 1103473177566429196) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 3514795) (lf 828753600967917590) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462613) (lf 119855827959898) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 100063075008566) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 7453115184498247565320) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391797) (lf 828753601907441700) (lf 3391797) (lf 3391797))) (node (node (lf 15101075601) (lf 7896026202248525037592) (lf 15101075601) (lf 15101075601)) (node (lf 12819292319) (lf 963875879145603136) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909264) (lf 5682263784414951669772) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3539301) (lf 972886383511928902) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 864774698855563288) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1008911876358930496) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7674521151578461880332) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155205) (lf 1053936877918584843) (lf 1155205) (lf 1155205)) (node (lf 8633913990596238000266) (lf 8633941012189639344172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698504387) (lf 1008926171352268890) (lf 14698504387) (lf 14698504387)) (node (lf 2023639) (lf 7453232284685629177876) (lf 2023639) (lf 2023639))) (node (node (lf 10182836929063844724740) (lf 981890277923356683) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 8265105214304626065460) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103475378200330276) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 999900282413105174) (lf 3326223) (lf 3326223))) (node (node (lf 12550627475) (lf 9060532324) (lf 12550627475) (lf 12550627475)) (node (lf 34638576050203) (lf 1053942375477182518) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 7969669054559328321544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506497) (lf 891813892429758502) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 8265123213309972791320) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8338874188302428700867) (lf 117654455763028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 7453250294686092181516) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 1053941277911760948) (lf 1302667) (lf 1302667)) (node (lf 6936768500368374268044) (lf 981879283478380588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129755929673868) (lf 1053965466160939104) (lf 129755929673868) (lf 129755929673868)) (node (lf 17248936127) (lf 909828289731313684) (lf 17248936127) (lf 17248936127))) (node (node (lf 47832447000599) (lf 9060515924) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 98962892423220) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 1103512761730449446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 7453223280784909303834) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 128652189565034) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 1008908577555513402) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 7453232278088559411208) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244363) (lf 891813892698193962) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 963853892201398296) (lf 1105927) (lf 1105927)) (node (lf 1450151) (lf 1053925883742339096) (lf 1450151) (lf 1450151)) (node (lf 12027736550504384708614) (lf 6845923412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503516619794991923246) (lf 1071957875780075532) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 100064618659894) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 819754093865517108) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 134702523547656) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 6493947550754970746902) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 117657073139798) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 8043645207327418089526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571270) (lf 134705074077790) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309867) (lf 7453277323980437848090) (lf 3309867) (lf 3309867))) (node (node (lf 1581215) (lf 7084360455804573614104) (lf 1581215) (lf 1581215)) (node (lf 11732412989545260630046) (lf 1008908577824047162) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 972878683709308936) (lf 1843297) (lf 1843297)) (node (lf 3342681) (lf 7453340386469849055280) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1138699) (lf 864785695515344940) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 8264961094718503436332) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777861) (lf 1008923971121053782) (lf 1777861) (lf 1777861)) (node (lf 2007219) (lf 8781325800401094754324) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 102263641899066) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 7896071253637961613364) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712273) (lf 1103472078591655956) (lf 1712273) (lf 1712273)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 1053962166686400523) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 963870382661222454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 5682263782215928414216) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359031) (lf 7969759141945038684196) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 819738703118647320) (lf 2885984291) (lf 2885984291)) (node (lf 21475369022) (lf 105559962058816) (lf 21475369022) (lf 21475369022)) (node (lf 6778806339) (lf 6493920523659648335884) (lf 6778806339) (lf 6778806339)) (node (lf 3391851) (lf 999910180299456586) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 90117) (lf 3211631) (lf 7969903271426765963326) (lf 90117)) (node (lf 3422904355) (lf 837753100420202520) (lf 3422904355) (lf 3422904355)) (node (lf 106115691389105) (lf 8265105220901695832128) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 7453151215494289850380) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155211) (lf 963864887317676076) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 819749698234925100) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777801) (lf 1053959967663226966) (lf 1777801) (lf 1777801)) (node (lf 1859763) (lf 828747003763834900) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 102263641997370) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 8633941016587685855284) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933443) (lf 1103512760522489876) (lf 5704933443) (lf 5704933443)) (node (lf 3178765) (lf 7969759134248457289750) (lf 3178765) (lf 3178765))) (node (node (lf 14563877013) (lf 119856096542810) (lf 14563877013) (lf 14563877013)) (node (lf 12416639157) (lf 981884781036519478) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 8781316786604770230280) (lf 14564384921) (lf 14564384921)) (node (lf 3440955) (lf 972878685588357156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 55528357404677) (lf 83569595285528) (lf 55528357404677) (lf 55528357404677)) (node (lf 6644392003) (lf 105559962189888) (lf 6644392003) (lf 6644392003)) (node (lf 61030076801067) (lf 6493947545257412608012) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 253963) (lf 94567329103916) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 94564711563308) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 119854284456026) (lf 14027415749) (lf 14027415749)) (node (lf 206716307161176) (lf 7674611227969055965204) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 99516071190675) (lf 105562176798784) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 8265123228703135580212) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 1103496268921569316) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 7517011979) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 1053942375879884854) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794715) (lf 6493947543058389352456) (lf 794715) (lf 794715)) (node (lf 3195205) (lf 1071957877524906022) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 9060679691) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1008889886260592664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1459221259480481796) (lf 1008926169741606996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1071985919098699946) (lf 7231916387398939181068) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 98965107179572) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488437388) (lf 1008900881242652716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 8053981284) (lf 6376005711) (lf 6376005711)) (node (lf 16040845503) (lf 7453340371076686266388) (lf 16040845503) (lf 16040845503))) (node (node (lf 84023517546408279848181766) (lf 128652189450324) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973625493) (lf 1053941276905127988) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 1103489672657010736) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227941) (lf 7453232287984164061210) (lf 3227941) (lf 3227941))) (node (node (lf 1302683) (lf 7084324427007554584600) (lf 1302683) (lf 1302683)) (node (lf 1581245) (lf 102262635135034) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 7305676339897124077576) (lf 15101321431) (lf 15101321431)) (node (lf 3244369) (lf 7453376411968333201450) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 83572212662296) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 7896017206044386557996) (lf 11879620745) (lf 11879620745)) (node (lf 963883583311200390) (lf 7517028436) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 202317723713616) (lf 8191264172823892541452) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1450129) (lf 100064618741814) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 819754095073476660) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 1103496267042521096) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 6272631657866327261206) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 117657073287254) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 864791192066850870) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1103512765488545886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211569) (lf 999900282681540634) (lf 3211569) (lf 3211569))) (node (node (lf 1581209) (lf 810731502521712664) (lf 1581209) (lf 1581209)) (node (lf 12953575607) (lf 102261427306554) (lf 12953575607) (lf 12953575607)) (node (lf 15101321433) (lf 7969885227341442498568) (lf 15101321433) (lf 15101321433)) (node (lf 3342687) (lf 909831590682116158) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 8191327255104513048646) (lf 548871)) (node (lf 15235063971) (lf 864774696976515096) (lf 15235063971) (lf 15235063971)) (node (lf 17248559295) (lf 963875880890449984) (lf 17248559295) (lf 17248559295)) (node (lf 128658095751330) (lf 8781316788803793485836) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 1155085) (lf 981879286095626284) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 8264979109117012951084) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328513094792527882) (lf 117655798071382) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 8781343814799604269076) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029715) (lf 105562176651328) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766673) (lf 1008905279020630068) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 1103500666028621846) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 7969786155846221561878) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 123154362843232) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 981884782378696758) (lf 12416639129) (lf 12416639129)) (node (lf 6376087627) (lf 6272568599774962565128) (lf 6376087627) (lf 6376087627)) (node (lf 3277119) (lf 7453250308979743342630) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 83570937462808) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161584323) (lf 1053947873035337792) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 7453223273088327909388) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 98965106884660) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 94566053740588) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906463885) (lf 119854821408858) (lf 15906463885) (lf 15906463885)) (node (lf 2105533) (lf 7674638249566820237332) (lf 2105533) (lf 2105533))) (node (node (lf 99516071190661) (lf 105562445381696) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 981883682330198068) (lf 12550856883) (lf 12550856883)) (node (lf 5704818709) (lf 1103475378334548006) (lf 5704818709) (lf 5704818709)) (node (lf 3293463) (lf 7674755344256643710998) (lf 3293463) (lf 3293463))) (node (node (lf 10403094669) (lf 128649974824971) (lf 10403094669) (lf 10403094669)) (node (lf 105015911211163) (lf 8265006138411358617658) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 7969687068957837836296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 8191246172719034187814) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 819738704125280280) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 83569729634328) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 119854284357716) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 8781442889593360089100) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 100064618512438) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 1008900882584829996) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1103463281693196296) (lf 7449731147) (lf 7449731147)) (node (lf 140753462083774) (lf 7674755343157132083220) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 118208171548823) (lf 9329115220) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 7896044233139708969014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1103503966308384816) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260711) (lf 6494019610548032061466) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 8264916047727113371672) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 8634040099078023069754) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 7453277314084833198088) (lf 14967070935) (lf 14967070935)) (node (lf 3375445) (lf 8781559999676346351658) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 1053925885017407512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351817) (lf 810742498443296812) (lf 1351817) (lf 1351817)) (node (lf 14564335815) (lf 8053981268) (lf 14564335815) (lf 14564335815)) (node (lf 974899) (lf 6124994653782087483412) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 102263641767994) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 837768492375031860) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076880) (lf 1103463281961631756) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3416479) (lf 7969732112650693017622) (lf 3416479) (lf 3416479))) (node (node (lf 1261056275853246472) (lf 1008926172627337306) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 135802102669479) (lf 100062269702198) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 6124949611188743929864) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326257) (lf 7969903251635556663322) (lf 3326257) (lf 3326257))) (node (node (lf 1843393) (lf 810731503863889944) (lf 1843393) (lf 1843393)) (node (lf 12819325103) (lf 102262635282490) (lf 12819325103) (lf 12819325103)) (node (lf 15101272273) (lf 8781559980984648679432) (lf 15101272273) (lf 15101272273)) (node (lf 3391845) (lf 972885284000301124) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 864774698050256920) (lf 12013887651) (lf 12013887651)) (node (lf 17248559281) (lf 8634058116775067467840) (lf 17248559281) (lf 17248559281)) (node (lf 1603336999258325028) (lf 6493929530858903093260) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9731940485) (lf 94567060521004) (lf 9731940485) (lf 9731940485)) (node (lf 6862972516324592599178) (lf 864785692092792876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 1008926170144309338) (lf 13893198019) (lf 13893198019)) (node (lf 7986798679) (lf 8191093040436098662420) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074117) (lf 963875882433953856) (lf 46730922074117) (lf 46730922074117)) (node (lf 3691421747) (lf 98963563380788) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 134702523695130) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 909828289865531414) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 123154362925152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864792845495992472) (lf 1008906379606097974) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408193) (lf 7969786164642314584102) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 8634040080386325397528) (lf 11611185285) (lf 11611185285)) (node (lf 15235342531) (lf 1053947873974894656) (lf 15235342531) (lf 15235342531)) (node (lf 130307900334283) (lf 7453232280287582666764) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1187975) (lf 981883680853491723) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 963864885774172204) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756332376260) (lf 123153356193888) (lf 129756332376260) (lf 129756332376260)) (node (lf 140753864851644) (lf 855785094202769428) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 47830433718291) (lf 119856096297044) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824083) (lf 8634085131775761973300) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1103496269055787046) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522841) (lf 8781587010278994346006) (lf 3522841) (lf 3522841))) (node (node (lf 103364428988556) (lf 128650377510923) (lf 103364428988556) (lf 103364428988556)) (node (lf 846779546229620890) (lf 864793390553235514) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913153249393756454942) (lf 6494001586253917896712) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342663) (lf 7969786166841337839658) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 864774700667502616) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 83570400739352) (lf 12416508069) (lf 12416508069)) (node (lf 56630687948871) (lf 1053965465221333076) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076833871) (lf 936849886958714892) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 1053936878321745964) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 1103473177297993736) (lf 14027448523) (lf 14027448523)) (node (lf 17248821441) (lf 8781587009179482718228) (lf 17248821441) (lf 17248821441))) (node (node (lf 7895918115861830975622) (lf 117656804687958) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 837769593765707830) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 134703731900490) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195179) (lf 7969759136447480545306) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 774702706844860440) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148511) (lf 8634058113476532584506) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967038159) (lf 891813890416492552) (lf 14967038159) (lf 14967038159)) (node (lf 3539287) (lf 936849889374634032) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1188963496839159814) (lf 819749699241558060) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1515657) (lf 819749695819005996) (lf 1515657) (lf 1515657)) (node (lf 14564253833) (lf 981902374027870294) (lf 14564253833) (lf 14564253833)) (node (lf 2023669) (lf 7231799298206673846292) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 981886979388424203) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 8633913994989921583156) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712335) (lf 1103478675124649996) (lf 1712335) (lf 1712335)) (node (lf 3547567) (lf 7231871356900223533078) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 119853613269003) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322647) (lf 100063611879478) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 7674476113383164837896) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 7453232293481722200100) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880251703440) (lf 8264961083723387158552) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 7084410014100092207262) (lf 981890277923520576) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (node (lf 3359079) (lf 999907981276201030) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 864774699392434200) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033730115) (lf 1008911876493148224) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 7969669056758351577100) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1417357) (lf 1053936880133685292) (lf 1417357) (lf 1417357)) (node (lf 8633913991695749628042) (lf 864785694508711980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772246211) (lf 119853613351002) (lf 15772246211) (lf 15772246211)) (node (lf 2023607) (lf 8191102047635353419796) (lf 2023607) (lf 2023607))) (node (node (lf 10182981044251920580612) (lf 1008911878707740736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691405347) (lf 963869283015376948) (lf 3691405347) (lf 3691405347)) (node (lf 981902380672499858) (lf 1103478676735262756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3195157) (lf 1071957876451164182) (lf 3195157) (lf 3195157))) (node (node (lf 14698111123) (lf 6845923339) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 100063075139638) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244874) (lf 8781325793804024987656) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522881) (lf 909828290939273254) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 105562176487435) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 981868288362102808) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 117654589980756) (lf 1613893) (lf 1613893)) (node (lf 1071986469458690250) (lf 7674611223571009454092) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 1053941278180196404) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 981879283612598316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756332327052) (lf 123153356292192) (lf 129756332327052) (lf 129756332327052)) (node (lf 17248805055) (lf 936849887495585812) (lf 17248805055) (lf 17248805055))) (node (node (lf 30238650327059) (lf 9328951380) (lf 30238650327059) (lf 30238650327059)) (node (lf 169328347856916) (lf 98963563511860) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641470535) (lf 134702523826218) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277083) (lf 8781388854094412939290) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 9060679792) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 102261292957754) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 7969741112153366380552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260747) (lf 909828291207708714) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 981868290710913048) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 83570937692184) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 128649974808660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 7453340366678639755276) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187981) (lf 100062403674123) (lf 1187981) (lf 1187981)) (node (lf 11879702699) (lf 7896026217641687826484) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1103486371437723656) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 828747003898052630) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 1053959967663112203) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 8265006136212335362102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8191327264458147414166) (lf 134706147819630) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3391789) (lf 7969786158045244817434) (lf 3391789) (lf 3391789))) (node (node (lf 1843359) (lf 810731501447970840) (lf 1843359) (lf 1843359)) (node (lf 106115691405495) (lf 1008908577958264890) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 1071957875511640072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391835) (lf 7969849220534656024624) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106507) (lf 94563637493767) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 819749696892747820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1613961) (lf 8634085150467459645526) (lf 1613961) (lf 1613961)) (node (lf 2023651) (lf 6051225691885624573972) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 102263641915450) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 8043645206227906461748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206673) (lf 1103473178103300116) (lf 15101206673) (lf 15101206673)) (node (lf 3227913) (lf 7969741119849947774998) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507017) (lf 119855828041818) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 8634040096878999814198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565912) (lf 6272559592575707807752) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3408183) (lf 7453277329477995986980) (lf 3408183) (lf 3408183))) (node (node (lf 3422855203) (lf 837753099212242968) (lf 3422855203) (lf 3422855203)) (node (lf 175926223028272) (lf 1053947873035190336) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806307) (lf 828743704692031500) (lf 6778806307) (lf 6778806307)) (node (lf 3441003) (lf 972891881070067792) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3260783) (lf 8191264200311683235902) (lf 155653)) (node (lf 11208532131) (lf 8633913979596758794264) (lf 11208532131) (lf 11208532131)) (node (lf 12953575609) (lf 963875880085143616) (lf 12953575609) (lf 12953575609)) (node (lf 7181459491) (lf 7674512144379207122956) (lf 7181459491) (lf 7181459491))) (node (node (lf 1269899) (lf 981879282806915079) (lf 1269899) (lf 1269899)) (node (lf 129204361732267) (lf 837764094328520748) (lf 129204361732267) (lf 129204361732267)) (node (lf 972891882010476680) (lf 117655261184086) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1728691) (lf 7231817312605183361044) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 102263910432826) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 864790092555223092) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 1103478675795738646) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 7231916392896497319958) (lf 3195149) (lf 3195149))) (node (node (lf 12416393353) (lf 123152013983751) (lf 12416393353) (lf 12416393353)) (node (lf 101717107974297) (lf 981884781170737206) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 5682272789415183171592) (lf 15101272217) (lf 15101272217)) (node (lf 3473723) (lf 7453340379872779288612) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 55528894275589) (lf 83569729503256) (lf 55528894275589) (lf 55528894275589)) (node (lf 97322144410151951708749891) (lf 1053947873035321408) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61030076604459) (lf 7453178237092054122508) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385035) (lf 819754097288069172) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 94564845781036) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513099) (lf 119854821326938) (lf 15906513099) (lf 15906513099)) (node (lf 25233924184) (lf 8781415872393642328084) (lf 25233924184) (lf 25233924184))) (node (node (lf 12147925139) (lf 1053947874981527616) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 981883681524891700) (lf 12550840499) (lf 12550840499)) (node (lf 5973385285) (lf 1103500666968145956) (lf 5973385285) (lf 5973385285)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 1269909) (lf 9060679780) (lf 1269909) (lf 1269909)) (node (lf 105016045559987) (lf 1053942376416755766) (lf 105016045559987) (lf 105016045559987)) (node (lf 745557) (lf 7231817306008113594376) (lf 745557) (lf 745557)) (node (lf 3227973) (lf 7453340380972290916390) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 774702707851493400) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 8634085116382599184408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940565910645915652) (lf 119853479051348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941739) (lf 7453277316283856453644) (lf 1941739) (lf 1941739))) (node (node (lf 1433759) (lf 98965375615028) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1008900881376870444) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 128650377511014) (lf 7449747535) (lf 7449747535)) (node (lf 140753999085790) (lf 7305793440084505690132) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 84023517546408279781031942) (lf 9060614228) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759972) (lf 98964100481076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1103490772168654896) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162407) (lf 7674593216869081333786) (lf 3162407) (lf 3162407))) (node (node (lf 1302679) (lf 774702704428941336) (lf 1302679) (lf 1302679)) (node (lf 12685058221) (lf 8265105217603160948794) (lf 12685058221) (lf 12685058221)) (node (lf 15101321423) (lf 7453250292487068925960) (lf 15101321423) (lf 15101321423)) (node (lf 3293521) (lf 7674755355251759988778) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1237127) (lf 83571944243224) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 8043591158634331406380) (lf 1450149) (lf 1450149)) (node (lf 14027382981) (lf 8053899348) (lf 14027382981) (lf 14027382981)) (node (lf 202317723713584) (lf 8781559983183671934988) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1712273) (lf 100064618807350) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 8633895980591412068404) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 1103500665089097736) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 1261056275853262868) (lf 1008926169741606919) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015777091751) (lf 963870381587464246) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 5460866824533992112136) (lf 1777753) (lf 1777753)) (node (lf 3244337) (lf 7453340374375221149722) (lf 3244337) (lf 3244337))) (node (node (lf 1843353) (lf 810731502655930392) (lf 1843353) (lf 1843353)) (node (lf 12953575599) (lf 1053944574500438074) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 7674755336560062316552) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490145) (lf 972881985465417790) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 7896071238244798824472) (lf 11476983971) (lf 11476983971)) (node (lf 12953559217) (lf 963875881427320896) (lf 12953559217) (lf 12953559217)) (node (lf 55531981545509) (lf 6051207673089068548108) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9887652990688889487364) (lf 1008900883859898412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361715875) (lf 8633913990591875072044) (lf 129204361715875) (lf 129204361715875)) (node (lf 12175328519692063694858) (lf 1053959968602800214) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121147495) (lf 828752501322055700) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074131) (lf 105558753935371) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460881) (lf 98962758074420) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 1103512760656707606) (lf 6107586579) (lf 6107586579)) (node (lf 3326221) (lf 8781442895090918227990) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 123152148201483) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 1008906378800791606) (lf 12953526453) (lf 12953526453)) (node (lf 6107586635) (lf 6493929528659879837704) (lf 6107586635) (lf 6107586635)) (node (lf 3309887) (lf 7969759143044550311974) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 8265105198911463276568) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 105560633294912) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 7969732107153134878732) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 98961684070411) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 8265105209906579554348) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366541) (lf 123152148234336) (lf 14027366541) (lf 14027366541)) (node (lf 2007277) (lf 7969786154746709934100) (lf 2007277) (lf 2007277))) (node (node (lf 12147925125) (lf 117656804573268) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 981883682867068980) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 1103478676869480486) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326231) (lf 7969903249436533407766) (lf 3326231) (lf 3326231))) (node (node (lf 1220749) (lf 9060614246) (lf 1220749) (lf 1220749)) (node (lf 855787295844221098) (lf 864793389747929146) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690001951) (lf 8781343808202534502408) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 8191291208715307974694) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 819738704393715736) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 1053925882802765848) (lf 12282355879) (lf 12282355879)) (node (lf 47834057990211) (lf 119854821228628) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129856929895) (lf 855785093665898508) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 100064886947894) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1053936877919043628) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1103464381204840456) (lf 6375989319) (lf 6375989319)) (node (lf 135255903944894) (lf 7969903248337021779988) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 118209782161559) (lf 981902375571374166) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 134702926594110) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309863) (lf 7231889373497756303386) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 774702705502683160) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 963872582355566650) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099679) (lf 7674638242969750470664) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391829) (lf 882806693846089776) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9739988966106397196292) (lf 83571944325144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 810742498980167724) (lf 12416589961) (lf 12416589961)) (node (lf 1712327) (lf 8265123247394833252438) (lf 1712327) (lf 1712327)) (node (lf 811059) (lf 6272568606372032331796) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 102260219002891) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 7896044232040197341236) (lf 16040583343) (lf 16040583343)) (node (lf 1513271052884099088) (lf 1103464381473275916) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3449251) (lf 8781388851895389683734) (lf 3449251) (lf 3449251))) (node (node (lf 10268893333) (lf 119855827943514) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669463) (lf 100062403919926) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 6272523563778688778248) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195187) (lf 8781559990880253329434) (lf 3195187) (lf 3195187))) (node (node (lf 15100747921) (lf 7084369463003828371480) (lf 15100747921) (lf 15100747921)) (node (lf 12819325087) (lf 1053944574903140410) (lf 12819325087) (lf 12819325087)) (node (lf 17248821465) (lf 8191327221019652587528) (lf 17248821465) (lf 17248821465)) (node (lf 3424613) (lf 909835988728627270) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 864774698184474648) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545776) (lf 981890279399964736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 195719848296484) (lf 828744804203675660) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187981) (lf 94567328956460) (lf 1187981) (lf 1187981)) (node (lf 8633859947400709554314) (lf 8043645201829859950636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698537163) (lf 8634085152666482901082) (lf 14698537163) (lf 14698537163)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 963875879145439243) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 98964100251700) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1103492969715548186) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 936849887629803542) (lf 3260687) (lf 3260687))) (node (node (lf 12550660251) (lf 123154362990688) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 1008906380142968886) (lf 1531963) (lf 1531963)) (node (lf 12765570287405265141786) (lf 7453160220494521352200) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440961) (lf 855785095410728998) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 963853890657894424) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 981902372551442516) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 8191102043237306908684) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 981883684142137396) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 963864886311043116) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362766885004) (lf 123153356210272) (lf 114362766885004) (lf 114362766885004)) (node (lf 17249001711) (lf 882806691967041556) (lf 17249001711) (lf 17249001711))) (node (node (lf 30238650343447) (lf 123154362794068) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 1008905280094470196) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1103500667102363686) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 8781623039076013375510) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 128652189499498) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 963872580610719802) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913153249393488019486) (lf 828753600028393480) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162443) (lf 855785095679164458) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 83571944095768) (lf 13221666949) (lf 13221666949)) (node (lf 1368229) (lf 83570937610264) (lf 1368229) (lf 1368229)) (node (lf 12027664488512300269574) (lf 123152819290196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076833839) (lf 972878683977744396) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 1008906381418037302) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 94566053969964) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 1103475376321282056) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 6125012669280108625942) (lf 3162371) (lf 3162371))) (node (node (lf 7896026202252887867526) (lf 117656804704342) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 864791189650931766) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 134704134553680) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244331) (lf 8781415875692177211418) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 6715425574329711493144) (lf 14966841503) (lf 14966841503)) (node (lf 96111964126363120197550110) (lf 981886980865081402) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967038111) (lf 909828288926007304) (lf 14967038111) (lf 14967038111)) (node (lf 3178841) (lf 972878686393663536) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1187977) (lf 837764097751072812) (lf 1187977) (lf 1187977)) (node (lf 828759099600830600) (lf 7896026213243641315372) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630345) (lf 981902374564741206) (lf 1630345) (lf 1630345)) (node (lf 2007267) (lf 7453160227091591118868) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 1008908580172857402) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 837768494254080052) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206735) (lf 134702523580428) (lf 15101206735) (lf 15101206735)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 119856096395354) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 8043744286519220420662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 8781280757807751200776) (lf 53332287332377) (lf 53332287332377)) (node (lf 3473717) (lf 828755800930730020) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 819738701776470040) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1008911876090396736) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483)) (node (lf 3424615) (lf 936859785516154954) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 1138821) (lf 1138821)) (node (lf 55528357404707) (lf 963853888913047576) (lf 55528357404707) (lf 55528357404707)) (node (lf 5570601027) (lf 8634085138372831739968) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219142) (lf 8781325796003048243212) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253969) (lf 94567060602924) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 963864884029325356) (lf 1417261) (lf 1417261)) (node (lf 15772377291) (lf 119854284439642) (lf 15772377291) (lf 15772377291)) (node (lf 16577650871) (lf 6494019607249497178132) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 1008911876090232843) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691405331) (lf 8634040095779488186420) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369429) (lf 134702523777060) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227925) (lf 7453340372176197894166) (lf 3227925) (lf 3227925))) (node (node (lf 14698373275) (lf 128651921014884) (lf 14698373275) (lf 14698373275)) (node (lf 1414164371814629418) (lf 100063612010550) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244826) (lf 6051225685288554807304) (lf 122060489244826) (lf 122060489244826)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 9060384779) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 981868289167409176) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042021443) (lf 1053959967663112276) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071986469458690218) (lf 7969759128750899150860) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 98963563118599) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 8634058105779951190060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 8053899364) (lf 1695823) (lf 1695823)) (node (lf 16577847519) (lf 972878684514615316) (lf 16577847519) (lf 16577847519))) (node (node (lf 84022336846697872777953286) (lf 9060532308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 1053941275965571124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 47834326425623) (lf 1103500667370799146) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293467) (lf 6494001596149522546714) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 6641602569237720039448) (lf 4228112407) (lf 4228112407)) (node (lf 1548475) (lf 102261427175482) (lf 1548475) (lf 1548475)) (node (lf 15101321435) (lf 8191102041038283653128) (lf 15101321435) (lf 15101321435)) (node (lf 3342667) (lf 972878685991010346) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 1008889888475185176) (lf 188423) (lf 188423)) (node (lf 1515687) (lf 6715425585324827770924) (lf 1515687) (lf 1515687)) (node (lf 13893165251) (lf 7517012052) (lf 13893165251) (lf 13893165251)) (node (lf 16040943791) (lf 7453376395475658784780) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456909) (lf 1053942377423388726) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 8043600170231632674868) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1103489669972656136) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 7453178242589612261398) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 117656804786262) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 864791190858891318) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571222) (lf 1103500668712976446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457325) (lf 8781442897289941483546) (lf 3457325) (lf 3457325))) (node (node (lf 15100797081) (lf 7896017195049270280216) (lf 15100797081) (lf 15100797081)) (node (lf 106115691405487) (lf 8634085135074296856634) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510288977) (lf 7453340364479616499720) (lf 6510288977) (lf 6510288977)) (node (lf 3244383) (lf 7453376415266868084784) (lf 3244383) (lf 3244383)))) (node (node (node (lf 221195) (lf 94567060373548) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 819749697026965548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777873) (lf 1008923971792142422) (lf 1777873) (lf 1777873)) (node (lf 2023635) (lf 6125012668180596998164) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 102261426962443) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 8265006135112823734324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1103478675661520916) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 6494019608349008805910) (lf 3260681) (lf 3260681))) (node (node (lf 119309428007063) (lf 119856096477274) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 963870383332311094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457816) (lf 6493920521460625080328) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3522871) (lf 7969786163542802956324) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 7896044216647034552344) (lf 2886000675) (lf 2886000675)) (node (lf 21475369008) (lf 105560633147456) (lf 21475369008) (lf 21475369008)) (node (lf 7181492323) (lf 7010429357724455305228) (lf 7181492323) (lf 7181492323)) (node (lf 3457387) (lf 999913478834339920) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 8781560010671462629438) (lf 286725)) (node (lf 11476967587) (lf 837753101091291160) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 963875880219361344) (lf 12953575601) (lf 12953575601)) (node (lf 15772442819) (lf 7969660049559096819724) (lf 15772442819) (lf 15772442819))) (node (node (lf 1400971) (lf 981879285827190828) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 7896044227642150830124) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 1053959967663243350) (lf 1663051) (lf 1663051)) (node (lf 1108019663920054450) (lf 7453178241490100633620) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7748434236364146507923) (lf 102263642062906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 963869282075836468) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 134702523662358) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 7453277321781414592534) (lf 3244301) (lf 3244301))) (node (node (lf 14564139161) (lf 123154362826848) (lf 14564139161) (lf 14564139161)) (node (lf 12953526455) (lf 8634058111277509328950) (lf 12953526455) (lf 12953526455)) (node (lf 123159866687640) (lf 6051207670890045292552) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522875) (lf 7969885242734605287460) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 1053925882802634776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277955) (lf 105560633278528) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 7674539165976971395084) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385031) (lf 864790093561856052) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 1053936877918912556) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027415693) (lf 1053962167089184858) (lf 14027415693) (lf 14027415693)) (node (lf 2105589) (lf 828759098391920660) (lf 2105589) (lf 2105589))) (node (node (lf 10268876933) (lf 105562176880704) (lf 10268876933) (lf 10268876933)) (node (lf 12148170915) (lf 981883681659109428) (lf 12148170915) (lf 12148170915)) (node (lf 5973385237) (lf 1103503965503078436) (lf 5973385237) (lf 5973385237)) (node (lf 3227927) (lf 8191246163922941165590) (lf 3227927) (lf 3227927))) (node (node (lf 1269901) (lf 9329115236) (lf 1269901) (lf 1269901)) (node (lf 105015911276715) (lf 100063612108854) (lf 105015911276715) (lf 105015911276715)) (node (lf 794709) (lf 7453178234893030866952) (lf 794709) (lf 794709)) (node (lf 3342661) (lf 7674737338654227218470) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 810731504870522904) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 1008889886931681304) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1614019) (lf 119853613269076) (lf 1614019) (lf 1614019)) (node (lf 15906726061) (lf 7674638245168773726220) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695903) (lf 837769595309211702) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8634085127377715462188) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8053981286) (lf 5302214727) (lf 5302214727)) (node (lf 140753999085758) (lf 7453367392674450538516) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 100615582834835) (lf 9060679764) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 7084387493895012302902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 1103496269726875696) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211559) (lf 7969741122048971030554) (lf 3211559) (lf 3211559))) (node (node (lf 1564831) (lf 7895981166252251250712) (lf 1564831) (lf 1564831)) (node (lf 1548469) (lf 963872581550260282) (lf 1548469) (lf 1548469)) (node (lf 15101321375) (lf 7674611221371986198536) (lf 15101321375) (lf 15101321375)) (node (lf 3342673) (lf 7969903260431649685546) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 83572212678680) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 8264952087519248678956) (lf 12416491657) (lf 12416491657)) (node (lf 14564253893) (lf 128650377510996) (lf 14564253893) (lf 14564253893)) (node (lf 202317723467824) (lf 5682272796012252938260) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14027202705) (lf 100064887242806) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 819754095744565300) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 1103503963624030216) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 828752501456273430) (lf 3326211) (lf 3326211))) (node (node (lf 10330573011789929414664) (lf 1008926172358901850) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091735) (lf 981884780365381686) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 5534653800828964536328) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260721) (lf 8781532969282489057306) (lf 3260721) (lf 3260721))) (node (node (lf 1581201) (lf 8633886957998994522136) (lf 1581201) (lf 1581201)) (node (lf 12953575583) (lf 102262635266106) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 7969903241739952013320) (lf 15101321425) (lf 15101321425)) (node (lf 3514795) (lf 999903583229689918) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 8043645190834743672856) (lf 12013854883) (lf 12013854883)) (node (lf 12953526449) (lf 8265123235300205346880) (lf 12953526449) (lf 12953526449)) (node (lf 195719848542276) (lf 6124994649384040972300) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1206973497100812292) (lf 94567060504620) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129205167055019) (lf 837764096207568940) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328519691862294538) (lf 117655798153302) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 105562445086784) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544912) (lf 98962892292148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102157552558725185994768402) (lf 1103472078994309146) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3162383) (lf 855785094336987158) (lf 3162383) (lf 3162383))) (node (node (lf 10404224882845061103626) (lf 1053965465221333003) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416622745) (lf 1008906378935009334) (lf 12416622745) (lf 12416622745)) (node (lf 6107586587) (lf 828744803935240200) (lf 6107586587) (lf 6107586587)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 963853889852588056) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 105561170165824) (lf 13624729795) (lf 13624729795)) (node (lf 131407546245323) (lf 828753600296828940) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 81605370723245044590002182) (lf 963869285364187188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 963864884968865836) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513037) (lf 1053965465221365856) (lf 15906513037) (lf 15906513037)) (node (lf 2007229) (lf 8191147083631627206676) (lf 2007229) (lf 2007229))) (node (node (lf 810731505810817156) (lf 117657073008724) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388627) (lf 1008905279289163828) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 134702523793446) (lf 1761367) (lf 1761367)) (node (lf 3408153) (lf 8191264178321450680342) (lf 3408153) (lf 3408153))) (node (node (lf 1548437) (lf 9060679782) (lf 1548437) (lf 1548437)) (node (lf 855787295844221082) (lf 864793389882146874) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909938767) (lf 7305649318299359805448) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260743) (lf 8191327237512327004198) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 837753102634795032) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 83570400722968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630151012419) (lf 123152013983828) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856897103) (lf 891813890684928012) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1140957193) (lf 963870384875814966) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 94566053871660) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1103466580228128776) (lf 7449731143) (lf 7449731143)) (node (lf 2105569) (lf 8191264177221939052564) (lf 2105569) (lf 2105569))) (node (node (lf 118209782210711) (lf 981902375839809622) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307680295) (lf 837769592960401462) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 134703329247300) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326247) (lf 7453250302382673575962) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 8633850929201975492632) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211759) (lf 8265123232001670463546) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070927) (lf 7969786148149640167432) (lf 14967070927) (lf 14967070927)) (node (lf 3490133) (lf 891813893100847152) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1188959098322862084) (lf 83571944390680) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515697) (lf 6863008545114027376684) (lf 1515697) (lf 1515697)) (node (lf 14027382921) (lf 981902373222563926) (lf 14027382921) (lf 14027382921)) (node (lf 679987) (lf 6493929535256949604372) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 102263910203450) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 8264979113515059462196) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771728) (lf 1103472078054785036) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3482023) (lf 6494001593950499291158) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 119856096378970) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 1053942375477051446) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 6493884492663606050824) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375413) (lf 8781587012478017601562) (lf 3375413) (lf 3375413))) (node (node (lf 15101075609) (lf 819738700702728216) (lf 15101075609) (lf 15101075609)) (node (lf 12819292335) (lf 1053944575440011322) (lf 12819292335) (lf 12819292335)) (node (lf 17248821457) (lf 5534689831825006821388) (lf 17248821457) (lf 17248821457)) (node (lf 3457381) (lf 936857586492899398) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 8633941001194523066392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 981890279936835648) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 7453160222693544607756) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11611021453) (lf 1053936879865249836) (lf 11611021453) (lf 11611021453)) (node (lf 8633913991695816810634) (lf 8265006130714777223212) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772278987) (lf 1008926170815397978) (lf 15772278987) (lf 15772278987)) (node (lf 7986667575) (lf 7305658332095684329492) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122309) (lf 981890280943468608) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187619) (lf 8043744285419708792884) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1103473179177041956) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 972878684648833046) (lf 3293455) (lf 3293455))) (node (node (lf 14698143899) (lf 123154631426144) (lf 14698143899) (lf 14698143899)) (node (lf 34638576115755) (lf 100062404050998) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 7674521149379438624776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473729) (lf 882806693175001126) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 83571943604235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 963853891194765336) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235375299) (lf 1008923970718318676) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 828755799320117260) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695889) (lf 1008905281637974068) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 8265123224305089069100) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756332376204) (lf 1053965465624068192) (lf 129756332376204) (lf 129756332376204)) (node (lf 17248936159) (lf 891813891221798932) (lf 17248936159) (lf 17248936159))) (node (node (lf 47830836387863) (lf 123154631229524) (lf 47830836387863) (lf 47830836387863)) (node (lf 29140480991253) (lf 1008905280631341108) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1103503965637296166) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195163) (lf 828752501724708890) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 128651921129578) (lf 2080595991) (lf 2080595991)) (node (lf 12953559227) (lf 981886979388637242) (lf 12953559227) (lf 12953559227)) (node (lf 12913148743045081579550) (lf 7305658325498614562824) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195211) (lf 882806693443436586) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 83572212531224) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1053925883205468184) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106338197510) (lf 123153356161108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503521126143666798638) (lf 999900281742016524) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5435957257) (lf 100064618643510) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 7084369478396991160372) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 1103478674856214536) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 6272586621870053474326) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551489900678) (lf 117654589980683) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437260579116744491030) (lf 7896071254737473241142) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116066455) (lf 134704671424600) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260715) (lf 7231916395095520575514) (lf 3260715) (lf 3260715))) (node (node (lf 1302681) (lf 6862999526919656341528) (lf 1302681) (lf 1302681)) (node (lf 11732417495893667069982) (lf 981886981401952314) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8265145767599913156766) (lf 936849886690279432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277145) (lf 1071957878195994672) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253513) (lf 837764092583575563) (lf 1253513) (lf 1253513)) (node (lf 1400875) (lf 8043600165833586163756) (lf 1400875) (lf 1400875)) (node (lf 1712325) (lf 1008923970986836054) (lf 1712325) (lf 1712325)) (node (lf 2007251) (lf 7969669061156398088212) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 1008908580441292858) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 864790090139303988) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843409) (lf 1103486371706159116) (lf 1843409) (lf 1843409)) (node (lf 3178761) (lf 7453232285785140805654) (lf 3178761) (lf 3178761))) (node (node (lf 14563877015) (lf 1053962168632688730) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925158) (lf 8265105215404137693238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865689) (lf 5534689829625983565832) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522869) (lf 7453250307880231714852) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 8633895965198249279512) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 105559827841088) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 6272559594774731063308) (lf 7181475939) (lf 7181475939)) (node (lf 3457383) (lf 972888582535184458) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 981868287690965016) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 1008911877164236864) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 6125012663782550487052) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385041) (lf 94567329038380) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 981879282807242796) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 119854821310554) (lf 129207314768067) (lf 129207314768067)) (node (lf 206716307161176) (lf 828755799856988180) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981059645083369476) (lf 1008911878976176192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959840787) (lf 963869283820683316) (lf 3959840787) (lf 3959840787)) (node (lf 5704933445) (lf 1103486373316771876) (lf 5704933445) (lf 5704933445)) (node (lf 3277077) (lf 7969849206241004863510) (lf 3277077) (lf 3277077))) (node (node (lf 120409073901723) (lf 128649974808587) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629402) (lf 100063075156022) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489179290) (lf 6125012661583527231496) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457347) (lf 972878685722574886) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630585349) (lf 123154362793995) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 981868289704280088) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021381) (lf 117655261069396) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071986469458493610) (lf 8781415867995595816972) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 98963563118603) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486540) (lf 981879284283686956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 128650377511012) (lf 5436465227) (lf 5436465227)) (node (lf 16577847487) (lf 999900282278887444) (lf 16577847487) (lf 16577847487))) (node (node (lf 84023517438318590189256710) (lf 6845792267) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 98964100399156) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 134702523875376) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178789) (lf 828753601236353050) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 6715389545532692463640) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 1053944574500307002) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195679) (lf 6494019600652427411464) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178833) (lf 1071957877793341482) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 1008889888743620632) (lf 319495) (lf 319495)) (node (lf 1368201) (lf 6862999537914772619308) (lf 1368201) (lf 1368201)) (node (lf 14430036163) (lf 8053882964) (lf 14430036163) (lf 14430036163)) (node (lf 131407344681134) (lf 7674755338759085572108) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14026940557) (lf 1053942377691824182) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 8264961099116549947444) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1103490769484300296) (lf 16040714443) (lf 16040714443)) (node (lf 3260675) (lf 7674539171474529533974) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 117656804851798) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503480342) (lf 8633941017687197483062) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076770979996205891734) (lf 1103512763341062206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522861) (lf 909828290133966874) (lf 3522861) (lf 3522861))) (node (node (lf 15101075615) (lf 8043591147639215128600) (lf 15101075615) (lf 15101075615)) (node (lf 106115691405471) (lf 1008908578629353530) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 7453367386077380771848) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277151) (lf 7969885249331675054128) (lf 3277151) (lf 3277151)))) (node (node (node (lf 352267) (lf 94563637493771) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 8633895976193365557292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564335753) (lf 1008923972329013334) (lf 14564335753) (lf 14564335753)) (node (lf 2023603) (lf 6272586620770541846548) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1053944576446644282) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 864790091213045812) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 134702523645972) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 7231889371298733047830) (lf 3293449) (lf 3293449))) (node (node (lf 10268876937) (lf 119855828107354) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 963870383869182006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 828743704423596040) (lf 15101272279) (lf 15101272279)) (node (lf 3359035) (lf 855785095276511268) (lf 3359035) (lf 3359035))) (node (node (lf 3422871587) (lf 8264979098121896673304) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421881) (lf 105561170018368) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024067) (lf 7231790286609372577804) (lf 6913024067) (lf 6913024067)) (node (lf 3539307) (lf 1071975470918910040) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p31315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e447c58ef71c660b2c1cc80f30542064c13f9109a2121cea8b3c07d05aa0d4c7838d951e02385c06a839903fa00e41509103050144663f0878c87ab0b5402f81b907aa459c842474da10a064c88c874ca2cf1d2440f8788a2cb3e6c1a98f12a2c706f484b47bd8f1e1ef28b0c70322bf20bc39a515d80f603441528043011943f600c90fd0e99456e03381c506d205428acc1c50195439e8738280a043021c81047cf80be090a2d9c5b3015e1f3c3ef515781b2130c05747158e2a02ba886c05f2219455607384d50195454e073915189ae032a38fc8070e3d453e2f1855ea29b01fc86e406b82ba01aa8a5c7a90ded4526409879d0f360ff28a3c7370f5544b602d912ca28b0e2c1bb5135883e02bc89a8710a287022425b5125883e4492856d0ad015d45061679084a27f1eac3dbc8310f6d44f604382db019544d641887b7091142ce2ec84ea8f5b02bc859813e8e2702bc3878713105e207c37b87ad226a1152250c089094144ee04584b6a273019c16e80caa26306e403e9130a26f19842765135801201ba899c353212d44c6079835321b944a689484a0a25f437c3aa512d85fe410c842512b80b6115a894c02b0195423684680ae8e331c640575127815e1c3c41786f700dd44963128490a2471c3c0575089a112090a40bc833102e19c2890c05b22410f561cc83d48ecb437c3b2407380b601ca890c03d00d542f601c808ca12f016c85e87e10e9a09040098007212d42f602d86ff0e5642f2856d0ad048d1e2e403878aa21b03cc0db807f07320d4c0c7910d223f42d439c46e1803202bc37086d8a23b1f843ac47a5903e1e9288dc0f721d11ece3c787b2a2331f8439e51178e2202ba88ac399213702bc84d818ea22743fc1fe511180b6033c046806d221f437c383510d81e604f213dc39904f5442e03f827a8f0320cc3c05109900e1d5a883c7c70f1e1c32882c27d22070234880c7590fc21c2a87fc8250f2943f63f086e28f9f201c38a46f18de21f3a3edc8330fb520964138824a1f71c5c05747cd90661f3287cc315067541063a8904105f5432e0fe90cb210943de04d82c28eff0fdc37ac6f50efd09461288376a1eb41dc19c50f3862a0ce2878c5f5203d43be38d88310df143b618a839f0efe20d441086a0a1d7136406550e980ca07441b38150a1b70c5486d50e7815e1b843a950e5905e1d42871c1fd0c360922870c81f0e91437e40f86faa0f3017c83c50dd80ba02bc8598144a1b70ce4108839ea1b320d43bf50d781ca17ac0f950d5885212ea869d0770d4143463a990b905f941e601d806a8ee341e435046eb8dd608643b883388e0b20c438250cf8e1e1d44057818d05014336308908f8ce2423c3f450c180fe017c0fe90c1219709f4864c747216320c43a950ada1621d22374c05f21811b963d980af0dd21c6236bc7450e9a1b5c37286f70f6242b2863c713015d42b6856806ea18b207c3d650c38e9a1f843d850c183fa090a85fc41f0a7e116a85ec06b000a04f285dc08d05f61c1485cc8310ec542de04484d3019542be85780aea16b207c39350b38e4e42c640f8712a15f1c5481c813c8ed31b943b450ad8012115a855c82f0e4542a6035880f815e203c37b50a7900e1cea852d04305f5424e8498744a14706dc09e50a1905e1d1239bc8310e6d1ea641787a8a13f064484ec0af21371cdc370c8310e211b6e0c887370e761b6c37087110f7602bc0058488a11b423438b509981ee0542394c729100e1d2a84bc13d00d642563919093905e1bda848c8310e35423e41a8814a10f021c8435035811240d2846c24121171b943a647f990661fe2844c74d015e1b9438b508785ca0a5a0d1c085034542160fe8240834703f40d1476185f602bc3b0880f905e1c3a377c6ef101d41b604281a28efb2ae42d28aa28de71bcc3be4211a0da1dfa107c20f04221a1a833d06715851bc6378882aa107025425d5081887612ea83fc68d0d3d418e831877ea0fb0c5483dc6a320f30cec83bc82320eb20cc3b846ed904a1bb43ca83f68f230f1c35946f58dea1e42839c3f920e30d6c837c7910ef320d43bc506d906a1dba835c313067541a609c835aa0cf169c5514819903219c2832c13902c91cc63788730a0c720d441047d1906a1f42830c3af07620cc414a4773904e1dca82fc0310066182a82ec21505ce0a5282dc6970ade04e42a050598cea408a82bc2e50525415617c83fca0a70b8c14a450d8a021434828c44100321e8441786d4a09f191424e84b2a09b0ebc1d98087040e0b9414a504989c24122825c3e1075d041e2aa854f020d41262a3902ea08f022426d842f09414116344838d077e0d12821c745208320bc3b0503f87760eca81ec6d107821aca81dc7af2073201c394503787720c941a2420b817a030c01b42098412082c343503589ba1282819c4e5019540c626b902f8392175a816c0e3061d00062608009000214cc2ed84550ac313ac3d4882f0f7d156e2b0867d0ab540ae2f786b28bcb179435950298d2215e4351502787921aca812c67720470f0c359502185ce0a5a80fc6a10c22407641187eb90661faa80dc67709f7192435944f589ea13ec06550198d1e15c43514c7da03231542b48c7ca03315b42b98c3ea02f1a4435150158d4619ac19c501385ea199a808c319079a0e72807c20d05c6093a806c2f5054d) (ReplayFast.packedGroup 6 0x1d7e3ce875e8e671e7439947e58fce1f92212c81108491fbe40887fc8fc720443fb47e190221fba373c8350dcd1f7e41a87f28f1f1e3c3f147d98f1e1f623e3c78f0f8d1e9e3c787a68faf1f84404450f900e143a3e4c8070fbd1e8e40387d6864320c419046d990621b623cfc8310f451d0641887408ce32074338476d903619c2373c8150ce1143e3e4850e884b1e7c21243218eda0c8200cc6e700311b8e37180188dbf1b7c00c46dd8dba006236cc6d900311b5636a8018a0a7017c8a0504181e601748515037810e4172807c08720a5400e043905686931a241a4424f80ce093a14dc08705350a4e0438292852b021c14a4297810e0a5a14cc08705310546032815082af01940ab415980ca05620aac06502a9054e0328152868f1a241a3434b8d120d2a1a2c689068905c60b8911a9f831a2481b475180ce403a38dc4af0d6516be36786b280d701ac2d7871b1f491cd6820827c8e371c6c0ba8fe28e371bec7618f651fba377401d8fd901aa03b40e28fc103fa01f4164806502a2055c018801f0e6a06ec80285492006058c83c86f70df220bc41887510e3609f408c829d053e0cd411c8f848e6b00ec06a807d0592017c39a81632006152c2a4900122ae401239ac03b01aa03b439a509980ca07140ba81508eb307dc7bb82691f751bee0e2806502da42622d7c06b0b5e3d647c88fb105aa07f47e88065038a05d43ac81508b5f16bc03586fb1e9e43246e251658c0e00da864d0c902ea3eea864cf8b038a01940a880f71d4200ec074815700be06e403e82cb22ca3f1c0b190c8a2cb03542a585491f863f248abc4cd224d432601d80d503721cd603e90790dee1be441788310e6a1c6c0c8875d8b4a046a3a4c8110eb91bee03f82cb0b5e01ac86481fd0e92056c0ba816d0df6207c3aa828107323d7a37dc6fb1baa440e75c90cf81aa41e23a4c1fd038a0b2c032815101d203dc39d8e871ebe369c01d80d503fa01fc165874904fa0a7c1348f38a19712bc815474980be1d243aa50c98b5e01ac6dc8f43219205d47cd50c9838a01940a880f71d3200ec07483990372035402d807f031e1ce43a4c81f0df601ba2d7c5af0e9142e603281c502e605423a4c2731fa116be03585af0e921d12842c3c52063192415d475981d21cea3abc07f07320a043ac87e10e161cec002808c8ea70a8414f8e2a8e9301940b981c502a203a40fe82cb0e7609cc7af473b80fe06e41cc87488b5f0b2c7c58f4303720e642d7470fa1721d4a2d7c07f00ca07140b981510062007c07480ff01ee3a643878e3301a20a8402085ae8e1f01fc69881b1031e1cec4038757050209fc0fc829d1ee6099c1a3823880d701ac3878fdd84e63f8a387c70f1eb23e447d88f0700fa06e41cc80f305aa07f43a4c74905011e367bb82671f751d263ac87e10e7a063a387c0af0e1e1d161398fba8e1f0b2c3878edd06a607f403f805f210a1d2440f875504fa0a7c391cf3904ce3d7a387c1fd00fe0b2c1cc82810eaa207c3a4805f0596421413991648487179c81840af84e63e6a035c0af00d63e947ec8f651f82377478e8fdd0e1e1e3407981b701aa07f403e82c900be00ec83c86f7105e1b543918745219e006409f8243097a105c227852f20931c5c800470f8e1e3f760ae878d835a3b0a387c0f3036e035403e81ad1d8641e437b882f0e6a0642035c0af0e1e3e447c58db91e863bdc03f8399037203cc0c780d5073201fc16587390e76207c40386fb0eae0a04003805b035a01ac74c474d835a3a62387c0af05aa1c3c1a98edd1e0201f41cc81fd05021d643f0873d037201f40d6818f01da39d2387c2d50e1e369c7ac8edd01aa06f484b815d0e4f06b4743470f85aa017c03e870f03720b547d88f011b8a035484b815d0e2306b475040afa2d202bc3938f911f1636e47a18e33059601fc388472786a6459c76e40afa2d2432c8b4874d00fa02bc7c88f8b1b7238cc16587118732035401c82a10b5f440c13f40af837201f402f82d50b5e372c7d88f071c8a0e640fe80f3019e00e414087550ea6207c41886dd0e4e1d243888019028a09240578417089e14bc25e87899fba1c5e03484628b5f0b5402f807d0b5e1c3e1cc81fd05021d5440f8749210916be16a81b900fa16247808dc51c72035484b815b02c23f1c3c485af0392178c86481f32092175c0728fc30a5e3f1426091308b5f06e416a80d5212e057475081611f8e056c7dd803900be01f47e485af0bd63f148ab83930e1e0cd41a1882f1eee1cfc0fb82a5044d16be7e4871705aa017c0dc807d0b5e44c426684c31f8611ac7e245af8b5e16ac057870f105e2e4c38182f501191e2607982d500be06e403e858907ea1c5c7e481c90bc643242eb852f07ae051485a87888e2f03cc16a805f037201f41eb87890f1a207c3f087270e2e05142d780aea2d33e947ec8f651f82377472d82c900fa07f406a910580720a84882474da2d61d34865cf431eb238947a7805f05aa01ec15090ca8e9b45ac03e81b922d206e403e82d50e9a3ec4783839903fa03cc0c991090501432602f84bd09c213948568fc30c363f2a3a6c1b900fa4324079874d1b8a38e406a803903221cd44178703011d1d3616a805f037201f41cc874ca1930b5402f807d1e02385c1cc90850542432413f516ba2d63d0c1a98edca2d701f40dc916722d3)) (q (ReplayFast.packedGroup 6 0x3ae47c08fed1fd203b402390bc857b01ac15e80d105e635c41be82671ca1270e20c845686fb034415c87531ca210140c289c305f22742179c2bd01b20334057806b038e1d8c6708de521da06c41be82f3035a12bc25686b3081640ac6ea840b1bbe36040c38de70a522fec35c863e86fb01ac057876321da03646f2809d019a07f4163827d0eaa42d46ea8ce1038e10140d68d8101da40ac0ba81871b2a379c09f852f0a6a14e46f48de109ae090c1be8716a05706c415b902b03e543b60fe805f1b620a7c3fe90ed21e306b46c050ed858e36c414f827d0eaa42d406c8de519c2027403f80ed008e375436e841721da05d46ca813f0a5e11446f084d50e2d43b620281c7019a430e0f981b121951d8e06c827309023fd215ec0af00d61d8c15e50c183a242fe07b8150857b07f402f82c700fe42fc6b882a10ffa09f43aa911d216a43843858241069a0af437d8d95036e03cc09f90fb0a5e114c25e8de10e2e105c21386e3008a377a15ecd71057a360285fd0bf04d605fc0fe82c705721d4c3fe827d0eaa4384120869504e639444e689d31d3243c285fd0ed217e099c72882a103fa0b1c86050bf83fa0b1c88883f50ea609f485f875521c209041a690c3030a4462861c1c7139e06cc35883bd218618fa88cc1fd22220b1c17a90c184fa447438590c0a22301fc6dc8735054238aa876c1fd058e0a7413e911d0e160ae413390c19d72394415ec04101190ae615e86b105711d8e0d68762a17f0b1c868827ca17b106436e4763815e01ac85f8dd51b021d8c14f82691b6137ae32286b28ec7101407681fd00be0b1c03f87fd04fa1d54858911d216a1d8c17e90bd02ea061c6ca8de7036e04fc87d85350c9e37a43618deaa17b07f4163827d21621d8c17e87fd19c2036c0e381f3036242f46d882b70d6640ac35c8de50cc237aa85ec1fd058e1d5487082410d2a1d0c38e911d00be01fc85e50bfa1820a7c13990bea1c700c407f83470471432682987292081430e17683f2a18302bc0fe805f058e01fc3fe827d0eaa447438e874321c2090434a82731d7203b485e90bf84d63e0285ec0470dc6089c114811b0bfe0cdc21e860f0a06423a856c39507ea0fca7b9c6f30ce13bde0fc803d1c6709f4897806c9b7301fc14f81f90e6902be0578f9b1c663bdc7b98267215a36e285dd12f00dd42b601c80d10542023438390a3a1be01ba77bc0d105420b1c74cc04303f21d5e13e874da23a1c2c04640af815e01ac3a68f9a885b10b42158686856f0adc3ab8645139e0bd450b4a5783761f9a3abc64514ad1d361a68367035a3bdc74c82731b7203540ae803b00da425482040af815e3e6a3a2c661098a13b2057c0af1b72035403584050e8a1d341e590a302ea1d5c77b50a3880a036c0e383cb03e606c43ab8ef71fb343a40ab80ff07663e961f982ed0f1b1b3c34c85c30d891d5e01d80ed036e057403686f70df242ac848813d027e0464189869706720d643bc876e8e8b0354163803d053e07e413e875521be1d0c036822702b60cd41c9437d8a2e1682035c06b0eae0df47ac8fb11fb207f41688399069a1d12391c0d100860a94419437d80d61d5c1be87231c720d343c68fa51b89203e40790cea0bb41740a950898686415e029812e9f4b00e4068806f1eef1be4382808e8f1b1e3406882c9008607dc15282410e8e1c14046475984d23dda1bec75703fa0b24391806b069a0df471282a104fa1d54870905286fb07f4164837d050209f41cc82a11cb51c8e3ab806b069a3e94391875700d6415c3ac8dc487af1d2c3c583d68eb30d343ac81ad1d4200ec06a82c9048241e684586ff00dd415e3ab872320ae01aa82ec69d06ed415e1a690571bba0354829908b0dfe06b47ee8ec2a0af0d340fe82c920a61d1c84590b10dfe0a041cc8da7035a03547438fdd807601ba391c75700d60d343918fa59fb23d647d882d1073207f43a2c28106fb1d54870824086eb0dd433f837c8e471c8c3a24835a186115a391c757059201ac1a681fd20a61d1c858828104fa0a7c7ee83990e451d5e7a18fa51f163e441cc82d1106a38cc15080d104fe44743858f9b0eae20046dc47579c6603447c582a11e86099c7b981f90ead20d67d28f8b00d60d343a68f4301da06e41688399031e1cf488c83d88db7020436d4735858e1cd23abc2d10ead20ce03d90ba9063017c844482f80be42b2286c69121d9142e285850c904f0b2489646d780c21b5a39dc2d10e7509ee03f827a903f035c275481d8102449240dc2d52261206603090e2902b132485f481180f64442404c06922a9201e260912a900301ec85e47fd859e4302037c05b00dd01c602d807080db016c036418f80fa063a120c05f0481024603d809084fb01fc13e419180fa06420c9c07d03251166030845888af018422b408d80f60232245c08109151156030845488b7018422d424580be0912124c05f0491091e02f8246828b01740a2413f80ba04fa0a0c05d0281050e02e8142827b017409e448981021222246c0810919123e040848e811f01ec047428180fe0a02248c081092109fe03f827e8fef05d48ad47f5904e20623f9c8270fe91fb641387ec8eb720cc3ad46dd903e1b723a1c81f0e851c7640f871c8fcf20bc89146d5905e1b523dac82f10011e7641787b48f371e743cd47878f3a1e1a3bbc79d0eed) (ReplayFast.packedGroup 6 0x37c7e8470b869a414a06fc06b01be3eea212c4250ed90ade176903281bf01ac15b8f5e80d7037c035870b1f211cd61518e988e173ec40fe82cf1c8a1c2c6e5875705461cd271cd0df00d91d5e01c80cf0ead1c2e7d881fd059e39141338f7b00860a8c13e911d0e160242407cf7700d91d6618a839c815f0a843ab406b815e0b2406f806b1e9e38940fe82a101a209f488e870b0eb220046d3475984ce3a6479c406b815e0b2402f80df00d601f415b8e3901a2071c1398dc50072203c0ad8e911e020d9c0b881571d42058c7e385490a963f247e181bb099a1f9c38187589d23056c20281c700fa06dc0b08fc721ae38e401c8fc51d22449a767c6f700dd203e1398dc50072034403686f90e0a1d6604682a50eb11c4627f85ee815f3d0c0578f8a81bf01ac13980df1f221c446e54789867241d43c983f68e6b09a47bd47119eb23ec479781ad1e0e3aa40ae803b00fa06dc0798405038e0b3c0fe805f00e21bdc85590a11c561b5409f86e90192105c29784510f11037e139806b1d9e3e2c6e28711101e3f1406f8f4f01da035403e82c900be020c0e38f2f1e0206dc0ae90cf0dee42ac8af87e7027e14bc7ec8fcb09a23f2439a82429fb312f417680cb00d21b0c7e184cd1f913a4626284c31f961b0c7e4480f81aa3d3c03e82c900be020c06d8e911e5e3c040db815d101d3cbe20280db038e05d40f981b10ff93a4674884c100d23f0a795c03f00d93b3e04a8ece9e2738ac37b4ecf9e56056c76781fd058e09cc03583cb056e369c179818102ea3a1c76e803b219e03ac7894f2b9d9e07f4163827300d60f2c15b8da7038e10140f981ad03623a1c3fe803b1dba057407582f3219e3c4e37b86f921ca424414090db02313b3e0578f429d9b14fc0a24e9189863a440ea8fc89d2312f426280cb05da3f2a73ac7870ce1399601882389cc7049411780369cc314a408d4e5f895e397635d86b29b6336c41f94de98236207e38f86de8e8719043048238857b109c38b42b7856e0af4057806b0e8602d407280d503fa0b1c40f8de91ca1207e73081c701aa0b1c20281711c561c0c72e81c703fa017c03f8e5f1c2e06dc079836f072a0fcc1a69053211643ec26184c5103e398a730c1fd058e399472882a11cc2439413e4e65838e035416384051c561bdc7308fdd1c05398638180d51cbb0a844004e3380da00e47284e2b83fa4284872824105020d346f0c39507e51d0e15b82bd01aa02bc0fe82c700d61d0c6f0815b0302394415080391c65378606a81fd058e39d46f08e51038e07f402f807f080a05c40f98e170bb206dc0b08e610bd6178c72f8e63098643ec38a908b0f92090409c85b49bc307f473a82f31c5609a4728481f8d8639923a1c2b7057a02bc40f815b0e86056c06a81fd00be0b1c03f8175030e37841508e031c2e3984076803b219e06dc37b87e721561b5425e813f082e14bc29c87171cb937860fe82c704fa1d5486f8de0903f01ac15b82bd015e07f473a8e03103e0d34829908b0dfe433c728815d06ce385a40fc0af03fa0af40358e75056e207c7284e7581aa0b1c6f4c07f2209207e20281b3078e0e4a3a1c1fd058e394475c82a1219e44bc13e47358b1206421b9c52f0e2d0dbe0c7910905010ade15e80af00d60adc73a81ad02b6036c0e380d503fa017c163807f07963ae4076815d02c63c4c6a98ff70e863e041b781f30bb217ac2f18ff51ff206ec40f436f838e013c0d8807f07ea1cd414e8de921c60dcc1b78153068e151410482389ceb056c06d81c701aa017c163807f080a07cc0d681b10ffa39d401d815d02c63cb42f585e31e563cbc0dd84c3224d39d673a81611d9a17ac76585d9036e058476685e31d9e207e26187538fce1efc40f42b7835a0adc3a98e9121161bfc8814e91856e1d4c17981fd058e090437486951d211d1606a87449d2307f402f82c700fe3ae407690cf00761bdc37c86d521ca42442ff828107361d8e08c876302351d4e06a8405030205d43a989d1a1161bfc039475385e6071c06a81fd00be0b1c03f82410dd20d3434a8de10dee1be4872909105020e541cd83f305da2744076803b02321b5408d90f30bfe1d4a4e8d15f215639d476881b701e61f9c09f8191098a134429785891d96090c76742b7856e27426f4d0e302a1274617981fd00be0b1c03f81ad13a23ae2179c0d5058e0a7c77b42b781b6071c0fe82c7080a07cc0d681b105e60adc6f086f7214209041a686cf0d66379634483929bc3035403942f383fa017c163807f05e60a7c74889d181da433c01d86f70df2428487286d52122090437482810bfe046408d869507361d8e87987538a0617be373876e85e703540fe82c71dee09f4748875521be433a15ec2bd05e603446b882731ca10bce16382f31ae20a8474c89d085e709cc13582c70ea6394474c8f80857b0af403582f301b21d8c6f281ad1b02375406d81c702b610140f981b10bce17bc2f58de702be36541b390e902ae03fc1d98db987e61a646d8c2ed0d890bce03580af07960bcc0d68d8101da1d0c4e8cdb104d237523fec3671fb11d0e0fe805f058e01fc14f8db9008e1ff413e87550e86438436e8229044e09042ff83130d2a0fe43c987eb102e107430742f3815e09ac179437d87ea07ca179c27308ea11ec179829f1f010bce0fe805f058e01fc13e8755035a))) (q (q (ReplayFast.packedGroup 6 0x36a60db818f223e04fa3a2c04101d6371c6e88da8815314bc05487449ba306dc150818f22c202323a2cdd11ede3d443a282cd054207f4867912f221537460208e388e8b09747a240a9808203ac03686f70e02439485587c7027e02a40db8e9d1ba2094c3a28f3b1d623d5274ec7451eaa0a840fe910a9ba31d147a44dcd9d3a3d746d18dcd1b1a37446df807d01da06dc02e84c505a6426a7aec03b00da1bdc8af8f5d1e963bf407681b7031d38e607581b71c721ce40c74f5d9eba4412888c057006d3d7685590e501d604fc05481b71eba444414081fd049e3cf2888c6210c4a411c7ac4eb183f20a8c8854e9d9afa39bc7558df91d623a74740805b00f600e426282d3036e42a2886c3f305da170c884c6cf0d8944167978e128e1f0b1c17d870f2215440e16381f9053e09f2878c1cb01fa0562876c323078e0d1a873c1cd07560b941f950038756400a86ac7730f2943361ed832b075943262fa8610a18717d437350bd8bea433285cc129068d42361188344a09314442ce503b8c1e1fb43fd50338eee0ce2815c3250765401e1928348a00b026c0ce81b2a0031a742b14ff9877e1aca7fac19d1f8712742d0498d893a166a4b9c19d0b39236e3cf87c08c5718ac19d48418876183a315c66b0d450e861d086cf1f8626321d0cfc3131a18ac4b985bd07423f0c4c6862b12e616f4420807911b53fb633e859a9fd30eec35949b18d1e26ae3518957a1fe0fe249fc1e903b6032a47ec2f50551236e24e859f1fd2166a2cac5050b290e864ab83a10cfa166c4b9862b8b4a24fa1d0c9ab1f86263403e808100fe1b2436283cb0c960bb4315865f0ff61ffc26c88250f0e17c41d0856511fa0fa446d90171361255e4d589570d921b1426f899b85da197a4abc68b0d32255c4d8893f0ad21a8c41187f913353fa633e86c9039a1b14176865b03d2032a4cdcfc513353f8e1e583f89fbb0a2c31e4fd985160eb27e5c31507453f2610382949f8b020403f8f849f87169c49f4fb1904a1fea7c8c30708293e2e36083ae9f0b17dc3164f8180be1ec4862908b218e003c3e74f698102132c3f34f658106036c0654f5fa1aa12827a7c0d7019e03547234f3988ae3c768a5806e9e27072407291509e03017429f88152076051277bc03f08ae452c0364ee981fa42e22e4c5c91d8714442cd4ea18c9212e23fac1bd06a604f21a8c2f3059e07f402d807f0076433c07586f70df21b5485090e52122414c37482810d2a0d441a985ff21b60e7c08e87830a061fd272dc07d00be0b540dc908c9ca3071420381f29bbb00f403746098c1245926e5c2df061d34562e185f0886710cc21886868edb1ecc22a472780fe0b4488a4263878e0d1204fc07f05a20e64873406b80d6027c1378fba813f098c04e809f019a372c035876d01ae033c6ee8f691c4a1c9c01d8d1505be101c0e38e2b0dee01c268acf651ca23b747af81c51a2a103c0ba90c29ca30d4c07590530e5204f26eec2630eda033c0358ddd04de39426eec1ad04c61db46e5806b1bba09bc75c82df038e027c2038e2b0dee00ec0384ddd84c61db404f8dcb00d609bc75c803b1bba3f8a206c413081a1aca6eec1fd07320a043aa8dd5a1be01c23b6c06b04e209bc6ea446380d2032a131c2630eda3eea136c3230689098e6e5806b04c609b42318e5b1c4a00e416781fd00da1bdc8728ddc9cb7118c7af80dd0806098479c82df059e3bdc14e830e9c67138438b44639cb6118c71986f90e0a3944385c039011d118e0fe82cf08c60a041ca870b08060b7c16781c71c560fcc13086f7069a44848648ee89d3301940e880ca9cb70b7c1678407038e3c4c890826f1d323e023fec5e703e509b613687fd00d5377613e82a31e7209847af47fd84de3d7a1cdc6990d9e170c364426d80d6038c136436f83a60542136c2631b9601ac136813106de06e43fe81b9059e07f403f805f035a3b0c076803b00da1bdc37c90a121ca1b5484890530dd20a042ff86950736046c28186710de60d6a1b7cdcb04c60b3c0fe836f08c60a041cc87fd9e5e396a231c75521be01ca1b7c06b1b96098c1b7826c889f0b84187436f9e020dba226c6450c810dbe0418065059e07f403f805f038a06b476180ed007601b437b90a10fce1b5437484bd082e113c065900105c2118c803855509a24012136c26d1e023c72136c2cf1e9e425c1a98fe301e609b41308f8484db0b3c84b835303fa01fc02f803d22421bdc85587e70daa04fc25e84170a5e113482442639b9601ac131826d01c60dba39dc40307e50dbe138836f1b2a37540e884030e1605d40f983bd0ff91cd639f82268e17074416f840306ce0fca1b7c1c7080e0b7c16781fd036e03cc1b7839507e60d34864426380d6098c136cda704da3d7a131cdcb03fa01ac38582631bba1cec75080050e06023a131c2cf0e6a098c1368f808e17372c0fe870b1bba35c439d80ed21e11c2e6e582cf03fa3e2c72d83990e76443414080e91c2e1d5485c90e10e153e2e035826d1b9606b47f181fd0e7603b475c4f7b80ca45627a7c1b9036e3c72797c039101d3c1e36886c69e033a8437b806d000a001c39d4ea187320b448af90e51d22004c1404e99880e0b7c06e82b5061d3a461cc81b9031d372e7cd876d84de01aa1efc3df01951d5e16f81d522a50ade0ea82b681bf106422a406b80d6) (ReplayFast.packedGroup 6 0x2e265862505a6034c047870321ca1e74245848d0016005c7b4818d05010bce07a80cf0072056c407427d880a0604179413ba21e023207ac1c70cfe1a140c381750abe1574270806901520bdc1a6840507521b0c0c0818502b61a0c29780f5027601f40db80f304fa3d9416283a5084a188c30b865701aa1eb426584211da5195e03481c709c23d9416f84211d55185e0ad813f20721bf401d86168c47035c25f87ac8c2f056c0384425874a1a0c33f8685030e05d42af834d038e10142ae86c309c201a405482f7027603d40db80f302b614bc09f87250e6e06442c4851d030206141d4827d1eca0b7c81c86fd212219e435d81b10d6612c4212803b0eb910967548ec701aa3caa1d2c34d038e101434281870cfe05d42ae86c30abe138403480a905ee1a0c09d80f5036e03cc0ad852f027e1c9439b81910b1214740c08185075209f484885911b02379c33c86bb03621acc2588ddf06a3012473042f7810e0b94065427d82b614bc07981b7027e1cac3eb87250e6e42c485a807d00ba071c3618da903220e542c483f3058a0ba416f83a506a210946ba8d6b1ada07f428e8d710c4a132c13e865705ee431a28ed0470c8a18f2212c0f3036e04fc81c86fd00fa03543d68425007e00ec7058dff0996128c701442581aa01b21d2c13f0e4a42446fc8e491ade392c01d811b0a52390c1d284651e9d0e963d684c50996391c2518e4486a304fc81c86fd06a235d46b980d91b390d467a78dd11c4904ee07a84050d0a061c33f81750aba157c0c0818502760e940e383a90366071c03484e107d63d9209dc05d069a071c1d486c30896056c33c831107e60b1417482df05ca172c35d871b03621acc25884ab084a04ec7a58f3d1d023d6c7ab8f5900fe07f4075803b06a1109602e8d791b4e36846d58d9f1b4a03ac04081fd00920d46294841b1bd104ee06a805d06a23a147458e7f1d0e39f401f841b00fe07f403686f71ed204ec36a435181aa03ac01d851d219e1be484883511e9a046c2948f5286a30354075851d219e1bdc01d805d00fe07f41a884250daa3db420d8f668a3b00ec7a38f410a52185c036442580fe00ec075805d0c4618947a18f6b219e0d540fe86f70df21b54848811b0a521474212471b9c42388c6f88d691c52387c3a283508753040c1d485cb20d90bce0e3871a84ff03ac0798df081eb0d340e384050d0a061c33f81750aba157c03484e1030203d413f82f31c260b7c38dc3f3074a0ea40d942f38cfe1a140c381750abe01a42ae84e1030a071c7b282df1b1a0bcc06b84211e11185e877811a884319e40d88e5e85e705d433f8685030e157c03481c70aba13847b282df05d23bbc0c28d8d00760b9477e82c502b60c441e582f301da069c76c42f380fe07f402f806d0dee428436a86e90bfe1a541ad877b08d2205c20e8f0484ff071c7378def05be3d9207ac34d0d0a061c33f81750aba157c03484e1030206140ad827f058a0ba417282f31cd637bc7368d7701aa1b0c73c867906220f2c0d381b11cce03d42108e5c81eb01b407a86f8884300fc2588e7281eb01fc0fe805f00da1bdc85086e90d2a185c1ad877b102e03d436c841d08d239ca179c34d030205d434281870cfe15742af84e100d209fc17282e9058a071c361818502b60f2c3a685cb0d760bcc1a0c10320d90bce33f86850abe0c4417981b10e360d02179cd671c220bcc70743418cf21acc1a08f031b163b5c01d8dd101da1be4848811b0a5212c477f43418cfe1a142af8311068200ec1798ed51df603b46e886f92122046c29484b11de50bce01d805b219e07f437b86f921ca428484886e90d2a0d6c3bd86f320ea1e0421082f3050243cc08c80ed073d108603f86210bfa411c3da86251dc219c407684210da91ed676e8f2d0ce203b428e811a868319fc342855f1b3636240fe84af1b2e198426283410c4218948238d94868319fc33c86850cae200c858827d22060a746c38209009e0d0411c471b8cf2036406a8d970e36359a13fc1c7080a0fcc1d283a904fd1d361d483a50cfe1a140c381750abe01a42ae84e103020fac13f43a78db21be213fc1c71eca06ca054c685030e19fc0ba855d0abe06040c2815b0a5e10140e3834d016a033407280db01c60fcc2e586c3072a0e9c1d483311b9a02a413f8def1c22359c70c8e1d058e374433084c50dee1ed432b86210c4a411c70b427f9c4e09fc7978d8a84ff010416382a11c721d3413f4e39854218848238e391b3618946ca4e39808201b437c87051001389e7368d77058e0a8401c806d0dee4394758910b1cd207f41298e6a815314bc0548e2500f638e47518e891da60b1c15081b701e604fc3d68725099642c47138eca9c7301ec71c8e7f1d4a06dc07982cd1b3938e603d82c7054238e46bc803900da1bdc38090e50f8e3ac474e8e7b04a639f271cc1b701e604fc3d68725098a12fc8588ed11c4f09fc31090469c4b37dc7058df11c0a01fc16381b701e6367626287ac815314bc07580a91b3a38fc71d8e21059a131403e81b70f593676075807f058e36740db813f0f5a40e437e8dd11ae613146ba4dd1807601b26cec2c71ad2389c714803b00da198426286f70f6a195c3a2c6210c4a411c71240a98a5e02a43a28dc71b4236b416382a10cc24344758910b1b3a07f41298d9e8f5b01743d64dc781d6)) (q (ReplayFast.packedGroup 6 0x1ba616786e89de7242c17a89449ddf26ec17a89289b5f09a46d74ee18d222576869906a9107257448982f511053b76013801b0d1204ba76cc19d06560eba726c69b1c993b5e411907520d5080610081ff0dcd3b5634f8ed38dce2082768c7b70e8d3b2e16a91329d8f41d419f4ea3817e02cc7514eb1893a18ea755c649013612ea754c35307f13a960fb8e289d47061c0f94e9d883e1222745c8a1118608844d24e898bea183a6cecd9d0d493a1e11086149d0b02fc059815b03e51f2e34b84ff0f9614b2740c017000e3ce273fc6f70f52115273ed1210dee08fc3f3478986261e2273dc4191ded39e62f783389ce736548644e6f8eca0bf2736c0b303e539ae3cf84409cd3191432f4e6784921ca40a24e619316169c49e4e5f92a2169c4964e5da0ea0cea726c06700ca0fa4195837e9c9704e446c4e4780ce0194191837a9c8b2174721c5a710a938fe4698e3b8b4e232a71cc06700ca0f8c1ba4e29859220c236bc6d70f9d389e83783f89c4b0eec1d74e238396152c0bd81529c4307dc70fc2d70f9d3876275873da1461f0a384c4bf0b2f122422087a50f71063e34d86c681eb165c836400587320a84384818f000a004c07a47098e7a429c88e870904f6001c0464e17877a1aca707c593032503d616380f49bcf06dc07981449bbf10dc3434ca3816602c42148055006d05b60b6815299130b3c12445c9892a1722616c9570d492fa63468c2d17d2322434685c30a3a328a6e8c57f0be20d5427a4c2d99120e6c1e585c30d1a1a3c348866b194641240c5839f0f021e4c1fc8c2c9947328c2d28c6299131a343478c88985b30b46444dcd876e4332616c5c3185a35d45cf4dc780ca054c01680ca9b8b208c3f5860e9b7f0edc3594db38d3a1a1a6d6c5f70c1d0e161c290ec9aeb1a6c1f18d74867b36b43f086110cd219b43509077067936b63ba8829067a19ac3504dab838e0bda6d4c49d0971369e2fb903b0c4d369632685fd0c4d368e1e4864901360afa6d0cf891f3618947d147ed8fda20326cfc5f70c22365681987f09b0341d419e4d7d90ae020c0438307132f08c415c48ef84620d2a42bc85711de07ac47b48ef8b4e23ba3e5c7cb0fa2150242bc1eb10ae265c2d3894a93230f2c363496b877e0d12446c089010a167a42fc41f0dc1215e035888d10ae217a49bc089010619146ca49338c961b2a42fc1e303d624dc42f85770786020c016801d010a06cc0978689126626443228d80926724dc04382791f7a161c3a185a512d5215e6be8089010a078c2d385a310ae24cc81487430b3e1684410892f0b5213f43e8905a911b22040f585a711193676411907521f1365e2bb811520f5365627b84b69b1b1a4480f4d8b8c2236163f087749b07020c04281b29b031b443594d7d8b4e23326bdc221203d35e604480850b7a167a6bbc69720d101ae1e18083005a00740428391071a01aa6bac6d10d9124ae1e2892a8fdf0f0404180871ae91e163f787849aeb0c1c15f4d738bee1842495c2310581247e348835b0d461bcc41648d58d123fe23a1c089010a14442d04215842a00b405c8151026205dc0ba874311aa00b405c81510176078c1f948d583c623523c8c6890f21235649588d511ce243c2b981e5123d2356466857303ca2352495c087010a3d847de83991fc9239e3488319079a41ca3a1c02d017205440ba8215017635cc35883c907860f1c1f980890106007404388e71256228c1e68fb51c9a09e415189b90e863dfa6b9c083010a1bec0d94215805a02e40a888ef03ca169c47b4213842608543434d718d0e08541d94d6f80be07dc36a4d6d8996107c30d845a9ad741242504d69810213243f34d6785aa0704863480f82560d2a401c161028516d62ed85b48f6b038c3b1c1c701951d76071874d8392032a3a2c20705251c6e0e382df080e0fca32bc5a51955188e30a8617a03a1a821aac06506a91476288897286af17dc30940af872602bc0e383c703e63e94134834902e206941d980870d321b3c2bf835688cb169460944638b4a32a2212cfb10c51108e33284218dde20a21d4c957202d02be33f8325015d0e962d28b8686bf381c0b08dee80331ef400c435787d6170c36285f10ab61364231435580d2156a179c4e30d8909f607280db1c0906361ab866b06bd002e202834d0cfe002c05783250725061614f910a81eb0a840469101221502be0e383f3221a02d40f940a98e12023a035c12f0365002e341867f0d0a071c1a68185030e06040ba855d0abe138403480a90d860ea417b80f50116172c28e82f30016369c6bc8da11b5a0104169862504fa0ba416f8d9f1b4607f406880ae8017056c0c28187030205d4342867f0aba157c054834d038e101436183a901ea172c34184e100d20bdc28e82f300160c44297806b008206346c0406b836e03cc09f87250e0a071c270806905ee0d3420286c306aa36046e28dc701220e5413c83f305d201aa1aac1b701e604fc39290910e0a1edc1a6818d1b8e0e54047809107e6028406882e905be36fc6d982a304f20d5424584230ec506360db80f3027e1c943db90b100f635ec6c182d30c4a132c24587ad002e03441408d7d072a0b7c1f9400b838e138403482f71b2a36646bb8d9b1b16361402080ed0016365c0c6808f012203441518d8d04c2361a0c6c7070e3a046c29484651b21) (ReplayFast.packedGroup 6 0x4774010922aa46719f42d051f787c247da8f8c14d23e148c62e5851ca45f0bd48ea4425884a1a82916c5a50b4e2e028e7cc99239d4836348868d16d91bc6378852c804b0ef41d783b1004a0cc4906522b825e482a914c5a7244f16946074e298c3638a290cd219164648962d18b08a25f44bc4554025810a009490452238b46312a910c5a3189948369069204a43f199c62a521d810a00bc8ee521b8b4a276a90ccb231615485e2d18930a2c73c5c7cf8dd91faa3af47f282d506a6057406a9162a42b0c4c7695213947e169451552118b46287a907c5fd0c9a18a2906c0c10529482e1de91fb038e0eba904c3af0762021c8ff5207816202e40f95205877a47fc01b920383324772900c3bd23da06641de91ed23e206540a951ff86620ccc01b4f6987d21a6c7b483aca3fb1a443478b56a3ef0ec41d780870cfe47da777ceef114147ee0d980db03e547e617a8a74a3ef1b441f09061076247d617386c6a3e71a3c3488b76a3e30cac1f4869b23be0dfa8f7c3ad206e1a1a8d2c6d107c21b221edc3db1b9a1a748d2516fa2de032a8f6c32b07d20eba743c32b07d20eb219ec2211d0e14ac19e51e9a3d247ae2d385a3189147a664a8c52a3cf0bd48f2c2210f1141de83b833e9ed33da48a24e878442188c7438d958cd636528f1c1510ac54786560919d1715477e7b483aca3bb0ecc1d782e5052946ce80e869e86af46cc1ab51db96ce168c5b451d9953e168c55051d78a0a2a728eac6ed0d41474e2d18bf2876b0cac1da51d18c2e36b28bfd17f17e5473e62685a318ad473662285a3189d472e2d28c16a393140427f8c74992b16942d38c94a38f09dc1d951c586263b5264cc5a70b4a3262591c5a50b4e2c8a8e1c2771f0947060cf83ed0b3a19f4364471186261c423efc7df104146fe2fa8d8b9b16466a8dec221237717d4346901ea3730c4c34a86e6a36f15cc59851b5904641d419c866d203d40561108d730fe21f843bb8829202946ce6c2833ea363169c61051af8b4e32e28d6c221231b463480b50f5862643d435151ab8b4e30628d4c6a310461fac83a83570a560cfa8ccc3bd033a46628b7c09522de06ca8d2cf692349469e288869d029a15728d2c3872145468e8ce8aaaa343192c313519f8d1a1a828cec22123370c4c19c50e9877a43a26efc4351bbd31de2b4857318ed46662ce91978cee1aca8cac4df0195464e1db832b07b60eba8c8c219203d182e21b860aa31f0fa434d86c8a19b4334364518d862643d28c5c6990d0d462687c833b06262d3a896c3c122592d46352882320ea43e419d831316a13b1e76386a2a0ef41dc3525187879a0ea28c2c7812307062c7e551818066008c097517f8b462fd28bec4f9019545ee75582ef22f3139c81951778a2600da8bac2ef07f945ce889869ea2e3075c065516f83c204ba8b6c437094145ae2f884e70cc545a636886c49da717f43468ed2a0771a3481d8da4a2cf1a0433d8558a2cb43d4352516189ee17c28adc8230d493d2e7a583fc9d8f3b1c41151598a2a1a1a8abd0d507f9455687f86a0a2a7169464851518ce61aca8a0c5f7203d44c601480c1053544be2d388b684233f2c10890f29ceb17f473a512d860e0b0a861c693218544ae27c9125889212ea891c77706753b5e76b9016a23f070c065420d841a0b8c14d511b8ada287288cc30905852c862b985671641387606b8e1c800b0b2c002510f8af230b2731c2351cc51c9e0dc8726813f06e404f50e381ee438a419c0d1106541a602490688dcb1334372470988361c226b3c05f1acd16d626185b49e0306fc780482781aa209a7b7c68f1edd3d6e3238f5a9ca3038c7284e0f8376383a886c0d3011d1ed616f87b4a00b0ef48024f2f81a63cba13dc2d104f52076263881c90330b4c40c481580c220527b5c4bf1ed542e61e390b8882317b4208416d838a05b2711c0fd1c454416175824ea0970edc82550738da241ca837c32520dd03d60e780f4870b04a41c250378c6e40da027c04f04711b5e30d86d6a1df06742cf50e9833a167434283b2a1a301f403f8fcaa19f139417380caa19b19fc1d642ab84420aaa851c32b06ed22ce45985a5115941ce1f1818ea0df0ee41d650698a520472783c6991e0d40ee7d886a2a067199c807c4210d49401e06a86d6815f10140574ff9864a0ee41d74e8189be0b9c31c865e8daf3a0436b4c8983fa32227dac5cb20913e9636786c89edf15a427f8542902300e440840f5820a03d27b6c1f705aa09027b5c41b09113da6106900e9ecf03f48744f618c8a181c24d863a9ebb3d745fa856918413d762b3856d17fd0816102824e9eb70a2c15d422b83ee090411587410e8d236e02280d30982106446d80df0f5643143cf87c3088215d427548db808a034c2b5856f0882236c2754f598ad615bc2b88c568dcb01f4030853303761b9406f4dc58d1a17d46e286a09eaf3d5c49a856d12593d5e2b9856912a13b4e76986a09c3f186c70f4e69818603047344ea38b3a1282208c4111d453d562f085890bad3d4e1a690e69ea319f4342837e9e9f06fc29f813e9e9b0fec7a5d0ff0d493d261de90069e8f0bd41fe4f4583621aca7a1c1bd1d953d0621086629e7b20a43524f3b869a20ba79cc1f704813cb613c90108de31bc43524f058d1e1a8a400c29d10013bfe0fe88309def088419f8d850c29)))) (q (q (q (ReplayFast.packedGroup 6 0xbd4651802516d1328e62985f70d22407c8e886a1043210ec411882906921fe437781ab0c5a48ac90f4c9997ea0f2c1f48b690d2248bc62a4c6d804248c41988c9918ad0cc62d3833098871f8479e4a1f8ba61b12388c12d046a0d22198c02124620ef4388833123b2168c8b791eb044236145b391f1143e15e492e915a8663008491883bd064a310c8fb83e1032a0cc2621c711004248c434c83bd0b462fcc91c8c6d188600945b34c4397e648e46214c6d8b462fcc1f4926718871a4488986a08fff1ffc3524c35a47e282a388c02124624882012c38323bd008662183bd004247dc0ce80250e2216946364711804230d401283bd23ee06746218c990ad213fc3888ca30b4a2e02651cab70bee3252388cc4300420ef48fb819d0e222c8a621c3bd004247dc0ce8025186a314c62b8aa1186e310c5b485f723e614143888e79161500962d38024956f1a448e2402580420ef48fb819d0e22009455b916e986b0f841de869b24020e248ef4ab7986a2adc8f54c358b4630d255bc68f0ada2adc2d18a9e8e2300841de91f7032a06741f086f1864a0cc68379249040e4112012c3bd205247da010c6f1004a0ef41988dcf0042328c3888ac718f62e44110856923191c468f985f706ae08845568a790ad213fc8e24357a3521494293835680431bc40128331077a00848f6819d16450086378802506622c6427f8dcf0ad21a3c59985f714ce2b7c80b88230e22008440b4dcf877a32e45658c7f166e08849418ca317290cc66298c5715422c2c1988c3699470fa434d92010716477a010c311004100962d386f1209a00942d1916f23d6476461a8331844217dc347901e804b1bc47ae904d077a06748f680210d0a373c2d0808909320cc493091ff004a22ac46583cb10fa3bcc8f24331833a008434285a1011225cc2e8833306620ef48f681f320c202540728ca3097643548384dcf833a1a142d080891eae47fc6e74021833a0082826c3bd155631a458a8221205247b46c28b72a053067491042a7a3da2dcc3c4919b07961dd41d8874904ee0a9a7aecbff17e22bdc5498bfb1eba1a3c55bc22114731a7c3ffd01d1ae51bc6192923f077a1bc43ff904d20b6489c2c3920124da28b42d28ab718da2e0451c8c9702720bd48144a2d8aee15a4516505ba09a1bc464c504d8ffe31543ff8aa117ea0c9417a923f186e0ef42c39201144249b45b48f59027240a678b826f1e15373e2bc911a8fff169c192923f0ffd35c68a08bfa8fff1bc419283bd24021ffc7fc926724421a448f585f7203e08640d283488fff480437883cb23a6488490892670af20ea2378c32524060ef40ce8ff9209a0ecc8f691dd07da0d240ac8029021204a46b884fd0ffe161c13b83cb24ae0bdc04a80e501c6373c3788b5b172a2ddc4f983f921fe4062378c6f114922844516856907511bc6814905b0de20ea460e50298aee15ac63f46f1a0b61bc4352843b104612d43fc9028a0b72b2c63f8c21197604e493b4dcf98ae2fd45b48a21186e3d641d447ff877a0c940ce904d069204a42c383bd033a47b4192904d069204a48ee802907663fe41f683cb24ae0bdc04a80e501c2038c3ff85a716e62d5488789ee8fff0c941de819d209a0d240948ff907961ffc2d38c6917f6443c51347ff8b4e06741de8325076609dc7fc83cb0ffe28ac50589c51452287493582f5202615b46e78f2f1c9135c60ce8ff9064a1a241de8d710d8225ca814c4871f091ffe0ce87ff1f0a121c2d090ef096a13f42d4843b1b5a1fa43f887e10fa21e6c414905b07f240a460647ff8ff61ffc412879b20520fe45ff528583ce032a941c3130bee13fc2f752818e2a1f242d8527da4fa325a93fc5a5192d477e19591df214549f62d28c549cf308841898e78a4070ef401892028d2f2adc2d28aa08bdf1a5c2f7919aa4f7169455b4711964616941108c6d1702466c34b8710a4f31a5c18985eea4ef0bd47855129811244a28ffc19d077a126493091fe8f9704e43e552758b4e316a939c31324e3045419d526f8dba132c3dc8488a4db43c40aa803106664772732c0531cc949ae9348812a457121c91552698f363d1a933c5a723b549962d185a7153d41861de91fb018a071c83052638bee18a23afc75f1ae535c66b891dc8ebf1d7c3f85261824e02640d9525f993a169462e525d8fd608846b991eaa4b7411c25a52558b4e4952911c5a7244536168cd8d851ae5496618992538442367a8a4d1490ccd48d692583f6a457139c25a50d5877a0cd4903819d246a48ac2d08973062212ac2e881b303e6042405a90610796169c92983f921aa0cea929cbf715262fc41109253067e41d439752258b4e2c428b7c5a72449008692b83bd243a47741d983af004200a401882e507da45ba92bc5cf092a167a838c3bd24560c44342920712e617440f980b520c20f2c2d389db160e2bdc56c813907f21a5c838522b877a48ac8ee52558b463112929cb5520ca282a6efc4df1bbe12828bec4f322f9470e8e183b2a49f47741d98031249d49462198716a49f00d428d8212a49b47ac629524b8dde1e5a924c3e120de0a5406482e72489491e27285d6a48b1b4478385d70d95490e289918aa4830c9491fc38f217148f62898686a47706ac1a45235833a0ef491a523998960bd454f523785ea1992915c021006248aa91ac6850a32) (ReplayFast.packedGroup 6 0x88c10e850b102d140658491ad16cd0d5e6518b28867b2a9c8d68b6e80573654015846300420cf45f485010dda0d5c2d28ca68ddb169455f435786ae146e2d28b2a8a03319c554901516250cf66ca802b08c6140428d86ed0b4a2ca419e8abc8ddb0ef490e80210bee16943768a650d4a208c3f58dad0a3e2adc4098f6914ed1bb62fb82f50dda169401083bd243a204c58b868f0d3e20a437786650c9a2c9a28dc51b16222a9c11091650cda311a28dc0210d9e17dc28d8a9f14c21a9441187f90de2170c3c6918f0c9629cc313858d156d1bc682d8ab71ed229ca28dc5f705ea146c376c221188d146e010851b0f1a192c376451b960e1a3c34f88290dde19943268b0e8a03118c6ca802b0a02169457d8c13202a2a52280caf717f64054549402b88c636540154331879e0d12015c02b0a3614042d28ca7170e2af41988c128a03146c8a080210056480c1de921d0b4a140439a8be9171225ec80b8821247e1f4451e881318e613fc09c85410b5243fc37883ae8e6b16942fb8335128a22144448a770d22405c51c882323a210fc21e851f102e0c6c18e86d50e6925162d28331128a1a345c249458d3e1c46934882c86630bd419845018b4a0ef45ac86910d3e28e44158219247e1cc41a48a0f0212204c8328c00886f140427f8c00805700ac6338bfb154e0bd45fd851b16de0cc6889901680570ef4010851b066200ac3c6839b0c960f2c21b871107522dc2388c2f50ddb403c332443796aa1a446b8821903d245b41a2402b8a360cc48a09203077a4874010802b17d2312c5b88c3f128a405c2828823104248fc3fc87d1145204e42a085a90b1643fc8e1402b8a3600ac345869f104220b43e8879b1e8e2fcc5f88b5517f230d4282903b0272162c2a0402b8a36450401086cf0d12480c1de921d249e00ac3438f5d07960fac38882f50dda232c87f84370b8a12846e78b6d1bbf10ec6e246ed8dda405a388c68900561a1c8a08bf112161a3c87f843723a21714250843b1b9d0cc628d914100421b3c2fb8689077a487443e8a730d22405c198901f23a2208c415821908761fe4398834902121c442e1878d0d3241843258ddf24c6373c8e3471194e6419454e451b80420fa41cd851a88c71c44010846306670c9419983bd0d9e170c1cd83eb07da07948e28dd088c70cac1928685004245bc8e985ef08c6474c2f785f70b4a31d427f90708bdf31045558c6916e617bc62651d3965a169458a51c5803a04bc6c151c18b4a2ca22f7c5050bdd46a6010868522df16f44b950d587c20e6a409c3bd102534563678d148a3b16e428e4711a1aa1c4256acad504422d128b6c1e5015d435601083bd243a204e2e191410d9e41846e8480d97fe31ac17a92350cc91fce0f281e9015d1f2e1de921d004206748ee81e90052032c24a85bb21dd1c4601081eb0e2216948148aab18d22ffc2fb87f30d161a6c5b98c650f9631aa3f9cc690bee2ffc4a38aab2282365401086cf24060ef490e90d5162a1a24927802b1eba1a1c87f8c6b07960fac2e282f507ee45b43c98dcf0fd62102388cd95182e32a46268ac118ea17dc27f87110d161a6c6558b8b194a1f2e17a864d0cca202c4068813102e1fcc3cd861f069e0fda388cd95189a31d427f8ca90bee25fc8a080210d9e480c1de921d1ed241c459686890e22493c0158f5d0d0e43fc1f584370b521714902916d0412373c1a4843b021204a46268c7517161f2c51f45ef8bee17ba8adc61b0319423e84790c8a2830ef41f68195075d43fe36783bd20c2069449f8349079e111c2498dcea1ab31045558c691ed217dc2f78b729ed30ef47b49200a0e32e2c93c91e0a0c30fac1d682e70d95416e28091d6a09b171449f50298a0214146204437885a10dc6e74f5da3de1b1a28dc385240100ae0ca86cf077a19f428d802b085a10d46e78f3d87d647d41d64dcf89ea069c25a4d9580421b3c1de921d033a16f41d791dd23820fac01481e924ae032a659c56d1871328e5c391ad157932666ca861086af08841ab4c6d833a0eba623cc430c212e062d38c46964715b42b98a9c8bdf088418985ee92cb0fa434d91de879f08bc11a8036866348fc4e24021877a00841e78c4f12ca00841e78c4f22a60cc401083cf189e306456183bd033a48c48f68c7723e645cc17a8cb092cb47dc0ce91528de30f2c1d443cf80420ef41e791f7033a49521e7c3310042169c1e743db8866158a1e7cbf7154649549188c390d1e15b48b982f518b90cc601080259966169c62f4021804248c41988c6d004a0f3c37883db24f6259464a43cf804a0084918833124f60f3c0128c6d004248c464a8b2304420d5c4b4c66b1b3d25962d28b23170208843488356879f00941988021246249ec0128c6d004248c41988dcf1932325483782770b4a325c3af82191f820e0c3af821d04460bd42d2896512d217dc5c0869119461a848e883cf07a2208c4168525087a147c3fc88170f3640cc82a8f85063a12fc3704e79a20e13aa6e7d23119320fa41e5927f19470bd42d28b810d22475264cd231244d009663680210662314c55085f7004a1bc458583db044236345b446f1877a0f848fb819524621bc2012c33118a62a841de8bf5004a2c2c1108d8516d23a1c13b8c550ebf1d7c806402586622fd45508c6d00421a641de832519323fe4837827718aa)) (q (ReplayFast.packedGroup 6 0x23d4379c3150dcd193e033806507060c8c34d837a869f0d3c4ca868f02722174327838f0d4222dc411831320ea261c19d8dc50a5624d2327c6f3132a1a3c033806304ea0bbc4ca806900ce018c350882310521fac3778993130e43243328dc50cce193c0258e1d1adf36d430d8dd28de7265434782190d42208c3f590c9130d0d3e1a785650de62654347869f104620a441087eb0dde1f446b7893509fe3dbc2a084cd1b02264c4c589870c3643243318d87807a38726c0c565132a01940318d8f07160e3c134847911a622dc6c38d91130e183455b4d6f869e14bc2c3491b807a35bc767483f898238721a7c99500d201941a78f250a5e3d5a1a7c9950a5e3d5c8eb834f071e22dc1c588d306260e4448d815b0de62654347883f00ca018c6cc90f5123e0f448b9898b01aa114c73e434fa3ae1bcc4ca885d0ae2019442e80bf016607cc20283f5071a0e1c2078f1f116e234c785834f05aa360473b81151269360608481ad02ca386c39787231b01475e4ca852f00ca3d5c78b46f380ce019477891d7132a1a3c297838b071e234c45b831306ba1bcc4168f570d45475e0328067132a14bc42e85710b0e3bea8abc3a700dd43f618c83cd06b13f661dd8fd89fbb191c7ee50eb8a5e3d5c4a38567132942be0fb90fd1ed9423604d8ea097130f1c5c44f5b87763d6a6d4c6451b5141761dc905c82db03dc0b64e7d80be39f2715c05d215d2dee1678e2a906b186c41a8e1e8617455c87c430386160c0c0654b5f8cc6108480c48df878a423227dc0e521d50e9636784fb23ca1b147d282ed11be237449f86cf09f62dbc0f591e51f4a071c36282ed07e6137c87783a489f713ec0f58b5e89f72e942e18b7b0d1e475c8f58ba3174a170c5bd85e30d9e20b43cd8f4703ca29fc4fb83c90ae2355c27d51eb97462e942e186cf03d62d7c8f5882d0f363d1c53f81e507920e4c34484faa3d72dec34791d7a3ae1a8a0f8c1f123b147965d18ba503d62d7c34586730d9e1a84416879b1e8e29fc813c649204d47864ab86a0a3bf12542cd51dd85c21d728ecc3e707ca032a8ebcb6f0ad22dea8e9c077029a160c0c451c79d7a37640ae8f168973020c04484b8a38b021404485a0a3870de4129837ea36313242c98e9ca353304c653400581a200128d0c7370df145c607d81b2a2db070c836405580aa04ba8acc32f20d944a601b81992411412634e923c86db0db434345b98b724122807c29f07ed3ece042808707653df62d38aca9ef33ef47ea82a11ca93926044900e83ab07541d74e3d878e066409281b29c5b38b47d98e4905463df2716ce2d053e0a9471e4e2d9c5a0a847bc50ff9526169c54b48a9833622a2838c2db052d36ce2888db2a0cb072c0a95061808a443282ec325068d41360e580fd02a140560e6906ca01f10a401b500181d604fa4ffc9ff0ae627ea7b4c2e505353d761bd837703a2054a781c385064641741ba4dcf832e16726cad1b117fd363607687269af73bac781829f1e1535c61bd81010d0d329e34e91589947049401b4c8d864e0ca401b4c13865a304a61ac3630d0d304e197803687db07248fd42a7854e0fb2600c1b303ae41b25f4c09b096d20466ec88111ca92e26094834a970f1a141bb4b67832e16820a7c14f20012c5e2d28bd681f303e407d868694ef02dc06381f2941b0cbc1bb41e183c245c204fc1fd013d22a628c859c87bf2c542d38b3687bb0f741ef43ed87da2ffa153c8a90ad222a42bb8a0c843b0874153496985c21b1a19ec5f7044225a480f42a78056159419e82a6946729dc2b4857714652c262b88a2891532fc42b88a0a8de331ac52d856b191d0fb6606856b14350cf61de832b243a00843678e8707d2063c8a082e706790a9e15383ed005517be29291d087db17bc2b28021077a22a42e1839b06aa0fb41f581e50de228fe01691c49153079445489c7947e15a42bb89c6947f2a742b889c4915328fc45485f714ef30f42b88a26915322a45838b650442363251fc5690aee28cc4ee925913e122a634785711af6276a2f7c565064a45041de80210d9e13dc2f885c503d217bc0d28b088667129435942a78056008415388a311421b3c2b283bd11520ccc2e1878d1a2a418426c893e9153079454a42a794ee00ac01084f7054e008436785651a2a17c42de81e50b4a28fa2f7c3af23ba22a41d942a780420ef458a8bff18d62dcc11082f50f120a9c1e5819d073617ba584c34715bb09a41a44a77804213dc01585651a2a079454a8a7718d232342b58a58952b2aac55a856b13a529de01583251b2a28fc2d28bff18d60bd493586650c9a319251fcc4d18ea15ac51f4a0f8abe0dbc2ac497b96be285c09c8c08910b09dc4424945833a1682454c02905ed2216243862c90272b441108b3e8e6b086413a433d867a1bc636784f50c4f41342f844638bee189a1abc4df22510cf60148294843b07ac010402b804207ac231802b064a0cac10e91a906ae14042d2833c8a031694588421d843a00ac19583250622118c28087350b4a1bc239ad2530b4a17dc53b8691156e147c8e846f18bee2b74348901723a2208c376c51f102d14068d4802a844704e478b421d8056118c3428311064a0cac2fb802122de087454f8a6114e6405c55b882320b616343fc91a10f19087628092530bee22b44548ad90d22405c51c91d11046) (ReplayFast.packedGroup 6 0x12120f0c1e10d5e06cc33986790d4e166479e8c0083471bdc08480cb0ce619e435786a7044e12a40d985991e7a068a113c7a91b22354a08ec5270a1a00ec2868109125e474c0ad868900e21be437e90910e821e8c2be920d0d42208c41687eb0f360d6c5878b1315ee047458690c91e8e004c113435b80ee042449792770aaa474c0ad850d00e21bf43d1857d241a079435088210ef21be484886f721561f543fa80eb02821d9c1ad47f588da17746844767837a40021adc31306b603ac08d450d80ee04242b2892f24ee15540c491d302b63334234846d04ba09a413780eb19ba338c6698cd119ae03643b3871f20721e8c83487f51b0205042be8cdb0a1a333c93590e70e1e33523b3c0d903ee0b24344874b0ece09041a98cdb0d8633a43308c5d1626088417e47d596d2315c6288c4f17ea15ec9358dc50faa1e8c1e8804921561bf48008071199949de497856500ee056c33986770ab215740ba927719b23564236803b00e2355437e85db0f4615ea93bc52908d2353a497c527125e19cc3538bf1188230ec8cf882d0f360fe41e586c8925f079493b892f0d12149c5f88c4118722c1c90e8c991646086461d8c41125a19cc35786a70d5a467c416879b07fa0fe417783cb05761b1c17384e503c149de2938c36a4db035c795526b8d224782934cf5712bd499e3398677039207142ae45c18b823742930cc510af2289292ec6890726353a521c5730aee290a523c5730aee291a92cc151249f00c412751d38716474a098c1310311052e3398677029607242ae524982121abc6c142158cf21abc10a523d8ce619dc03280690abd450e3569142842b3ecc10a4a2f8aee28ba4b1c11514b524be4b18573125d261e0248986a4730c5491ac279074510962fe864d084948ae34887110d411d7e13c875e81f303e401b52278da20f041f18f90a4430f8420a499185ea264290fc2f50d4220a441686ef0f36264633283f70c96264290ec221193146a68d48036a3bb13948ee5211893a43ba0eac6990baa1b220e7c1cf03a948262588f449b27016c02e80611b251d963b29120a40b1a740a6855ea4071d1c382915c84db0e0c1364c8b810e0b9c27d4a55991629542b58c64970f19f45c346d7899e1b5a900c0cf00dd47fe32f84e50d9147de173829aa3eb40441e6877ea3e703942f849a78842199a462c9a71146088446251f181e604fa8f7c213052547ae3e384ea8ecb1d9417d51e5883e131c22b51d7807201b28dac10102b10e7e18c839e951f29ac87c8a8e9fc3074c0ab470f83f20a7c387476180fe0b1c14f87608f4f3e641a98fe08e1b1e9c38651ad81c207140f951a1838a47ea832c0fd20c944de26d842f0e2d00460088831802e20c232cc4d10cb144be02e805f06b916762de859c83a307440ab5127822a39721eec3b707ba41bc89e84149933449c3348c98a24f46d43504e6f81aa39bc03750f5897e13b202bc0570471048e646803702460d1a866c3b90691272e82589cb0ae62712565caab159615d44e9504b8af215dc5504a95938e2a52803c2770eb13e2e1df8f8a9f97127c2cd4f8b870209b2761c5cb1d853c7e16490069dd73064767c5a717ed3b3678984d50ab139de14782830041397e06c91369c87016c893476b81b20bf427687c70ed538ee0c891a100d9386e26680de9b7f021c17180ca9b23131c20f84549b0306dc09f4d7b88161004359499d837e3b324c3c4190a521102468c8d10f2515be17787348187397c1a7856f130e030c09c8e428c633e7c1a98fe48adf15b42b7886e8187161c4c3834d01860304034806700ca018c0148d0b1e4a366477d8f1707260fd4368826904de3bac785803d03ee0b2406a806f0dee1bfc85087691c3e0bec79a829d1af6197c14986311c2d265606a806e930f02fc059898703e5264e7558eee930f0d3c71d8977870e38e24b6c68f20f924d637e806c8c87190c49a86991ead24d6321869921d6257a498c67f0cfa06744b983bd1f15190e49a864312622516481834e92630d3c2d389310d36232a498c34f0b4e1a2c351882d0f360fe433f8930847f08fc30f493187960f342d188eb11f224c2481c5a7121523e60ce83bd075d20d626781f7106923463c089928c8723441a78935225e1a647ab80bf0186175c345869b0d46208c3f586d10ce60f0c359864311b2192443988d710eb088486446438ce60f0c36886b30d7a1a2c351882320ea19fc33e88f90b4225140c586430c9221d2321c7810cf63f2c13b85a70c86192443e91ad04f2267247cc3c3090e166482588f921f2042447fc4ab036523e647c88fa91a31a2c49a834f225e1a6c34c8f570d46208c3c086d10ce619f44ca88d10b36167481184870316261c36583cb132623ec46388f9920640ec47f864710eb21d48d688f891a30f0c34d86d10ce6168c35988d106261914324897712da494c44349958da219cc1db83e1219a1b2c06180c11b7e18c432f4993862a0e7a4c5c6210cbd261e06180c10c5e197a4b3c8170ef60d724a8c47d08f2413a49ac34f11eb169c4a348d38b4e22aa45bc5a7069f0d3c4a88935116e217634c806900ca144442e48b78b4a259a42ec5cb0ac5108621086a0869f0d3c4c5464f80d2019c7cc853f1f410dee03380650d0619ec1bd434f869e234c4ca868f0d4220844c385f50c9e22dc49a8e4d09fe))) (q (q (ReplayFast.packedGroup 6 0x49ec6fa82d5257d07368208e01257a0734965c4691bfd073601f81cca57b410495e52c980da002422b5041a0823b2c70284c124f637d48a781c30392071c6b28df11c1237f406b853f10354b161a98f6c9d974b0476592bf838e37f2765cecb208307146f74ecb9d9611f495f4ecba4f637d41a990410e56422c93d8df506a606d47658f6d01aa37cc1328df8a12b425403941cda57e49ec6fa805f036a42a403e8df10396073496252c784260a6a962d1331bf94b0e06a92c0a08307140e18def208237c294ad2951bf94b068a78d64a57f07141af52bd88e2380295dc46b1c09096e12d8d6484af095c6fd52b981ae390a95bc4e30e2d4ad629c81871c0d4ace1c58dfaa563038c7bd52af897e106c245425b84b637ea956cdf91ccf09bc6fd42498732064a006c1bd00ba0d4c00690c721ba43840098248801b00340078e66a087198406c82c505d20b946fa8df7252637cc374904325314aae16282dd05be37d46fe81fd06a64aa612487291bcd4a9e67584bf0982130c7018e011c12083c89b52a582a237ba3b2c2c7053e1d94856910a9cb714bc29f8e5aa5471554704473b8e7637ea945cdfb04a637ca772c6210535099e1338df29adb35b4772928b1c054a860ba8dfaa127424c123529f8982496625f8e01226e380a4e8c9d10481444621691109dd3074c0a94dc783ee0b2406c84e509be38247018081098201846e387b1218a422c8638241037e06ec1a68def1dd237c2898c0611bf2036401e806f0dee1ea485091311bea0b240fb928d0482382c1a684e509be38247018d691b2206fc0dd852f1bde43c46f851319bf2036401e806f0dee1ea425e927f1c16139426f8e091c0602046c8852f0a7e14cc6f78e0702ee496483283711be237f40dc9130a53b038413e8d65007a4a6a72dc1591bdd371e20f84c71b22115c6e38e0b0c36097c6fa4dc78a5e4a7c72d8def038a371a72dc5392539371e070817320ca055c6e38df1069a0b8417682e705d612046fc8dfd1bee37d470280d903fa396a94fc4e51c1214cc94ec4831c0d4a6e06b806ea5330a7c17e529786d237ea928d2511c014a561b28dfa9dff01fc77f5293a51a4a22948c61b099e43148708457251f005c70f528d81b20b5c36b528b894637fa823c599208d4a266b2826784ce37ea899cdef06be44ca943c1c90b3241b435dc6bb1c2d4a0e93c8dfaa4ff37e416680d90dae37d493f82531bf549fe6fc84c101b237cc01e806f0e021f1c72f527b84ba37ea93cc1b5213205d407f80fd02ae37c40dd81b91c1237f420280af016a0fcc2e1920aa4ef1b0c70551b99c3e38028a7c2731bf53b9630d8419099e116a709d14f0ac5154e2bb8579189d083e2a78553041d383670682a3053e384a706ce0d05423b92565c9cb159546ce2ab8686a32714444c651478f8e13b2898c2cb1c851cf606b873d21e9448e08e8ccaa20f441c27650f795be29e41108b8c9b0704a46c1506384f240ae17a91f49fd3405c83190109257020c043892a90cf219c2bb894090c7218c2bb893a9f2319247f44d7d920a35f242fc50523710afe263885e80d701ac15f485787c20c1c42b40b9817602e442b83f2936b021c04283e907690afe0418087136a215c1e083071f221aa415f49b5810e02144da4f9187823e421d8c087010a0eec1d849b5876e0ec2482c087010a0ee48154815902a451c707489f913e26d413c8904a1a708c45c450819b5a47443f8866b224541a616082c3226244f2825d1b31b5916ee24a85bb0b3536061e282310575258e3448b4512c631aa6a9c4970c75342633986a7143e032a600c6790d5e1ab404380831f660afc42b492f81d606fc09f487588c2157a3fac599205d1f5606b80d51a8d1e8e07581408e8307dc0ff8338848b07dc12245c18d22434c8cd457d8cda0ce22acc19d23250476293811c89f701c48a58d908423036417d411d823a49242b286890e8208444ed8b07162a15e427d8b0a842315f408e86af0d5a08445118a2b144a48748dd85c11389084610885d90afa15943a0811d249219cc35786a70cee057c0b1857918821e8c6838cd908ea11ec12f807504d646b46a885591a9e34bc68e8415083220d415b8d5a8f47317c2be82110bb2047435786ad04e609a4668822121ee2b2a2bec2110bb2047435682ef0afa15e462f8c6b18ca17d43d18acb060e2ffc1fe91490f26139c3f5860f013642023d1c22121921fac40585dd0ccd15f608e8a2314562894177921d233e271441683070f360ff450542118aca1d0408e857d18ae313c628821105de467c411882d0fd61e6c1fe8bf5060e21d44e542118aca1d042be811d18ae28846288c4f233e4874411904b02121fac62786af0d5a026c6d181b3058609dc0c58219042235cc5dc828b18a51d0691e892c8b83086487b457d8afa30ec08e8c41187248744e3919f105a1e6c2e082ef060e0ff415345c1987231048dd8219023a48744e386af0d5a43da2bec565249213ea286d26703d20d6a27dc39b0f1a3454176926709f50d6e35385c10195089e1cd878d1a2a0f941f384fa823b078c08e421585921f3a0f0c1751999068e1348cd882971ea43d041498986387208ec07702b6159408486730cee24bc91e91d3029649dc08e855f042a05240ba8d5119b200ec03886f70f5236446a984dd03c2137406d84a70346) (ReplayFast.packedGroup 6 0x445c35ed0410cb311b4702462581fa37c404f82491bf20b7c6fe82db1bee0e6416e8df503fa041c06480a501d200cc85887370502064c31086250c6f16242508e02849309246fa914f1aca016c07e8df1013e0ba46fe82e31bee4b0c07492d90e4d0926961810701fa37c403e82491c12134431b8d6504ce11d47004267a586186c75282668c6f041c02f80fd1be201f405290c7218a43ec84581cd0c6e380430d8e1f105e005c003834d08b642a4297815b02ad18de08380fd1be201f40528e43007e4b2a124c249098a133c702855788da3802124d2c3020e017c07e8df100fa0294863809f019200cc2ab92911c01041e04f80c9016a03f46f880a50066009c016809d037606e47048dfd056e453c1748e0b1aca37d42ab86d71c01027e07e8df10066092404f8e01020e06ec70485578aaa1c5a083c09f1c02155c70180fd1be201f407f80a5226e152c083846d08ea381c7048e050ea6359204fc09f1c1600b401381cd0492032c9278df5014a18da2abc09f1c1600b401381cd0492032c9278df5014a155c7008637819a18d68a786d71ac9155e12480330e2e027c70584cb005a009c0e68249019603349278df500be03f46f8807d01fe029429781071c1206ec2c992d30e29027e0168027039a092406580cd013e37f49278df500be03f46f8807d020203fc052803319d61afc36186871c1206ec2ab8e030992164c38a87190f921ef42db852f0cbe188424892b7083e38022abc6351d4509269278df50cb2155c6fb84bd00be03f46f8807d014a18dc70084e109b6138c7048e031c1606ec2c986250e321ef41244637a49e37d432c85571bee12f402f80fd1be201f405286371c16139426f8e091c0606ec2c991348c6f07f425e80fd1be2029470f861b0e9e3bfc3d981bb0c6e382420f84dd1c0519668a78d6501aa4ab22abc09f1bfa155c6fd836724f1155e25e924f1bea017c07e8df100fa029438a90fb218e1c64853908b218a1ef40bc8e0b0aae136c700861b251e18de25e84568aaf03f46f8807d014a12f49278df500be1c5485387190f7a05e470590c7218a03a40188e030aae0a6c1ca8e0f1c121384700861b083e115a2abce03097a01f4052805f0e321ef431082490b2638242708e01091b107c2454249897a12320bcc4bd01d200c427184e509be38047048e030b26383c20f8ee4813f493c6fa805f01fa37c403e80ff014a03a401883cb037205e42da8659214e027c25e84e309ca137c38c8e011c12380c3de85931c1e107c1cc87d70921027e32c90a702f216d407e8df103720f2c9278df5020203fc0748033006220142ab809f1c063cec71290351bee1624124409f806605e42ab85b501fa37c40dc924f1bea03fc08088050cb2429c1e580e90062027c7128df7073216440c9409f80be33ac31086bd0d0e18dc04f455782f216d407e8df100fa02940dc924f1bea017c01980ff0202201438c87bd0cb2429c1e580e9006233ac70491b31c06164c70783991bee389431b86210d0e124420f8e010aae4ada8d9cdf11d463cee02f86210c72027e04f8df6900b33ac4028e09099a13247008e031ad74adc6b591b2900b33ac7198e01100a131c7014e338aaa4ada32cc1790b6a03f46f881b9249e37d402f807d014a009c01681cd0e2a12f406586591c1238cc26084bf1c02380c2aa91369c6705e407e8df1037201f4052924f1bea017c2da8715005a009c0e684bd106309f406548058cbe1eee31a86bd0d0d1966261827c8b6b009c01681cd019a410406584d91c0905e607e8df103720f2c9278df501fe02940748027005a00c40e68e0b02f2033482080cb1c0a135426b84d31c023824701861b0b2616d440287bb0cb220743ebc6211c4a37da2dad0411c0a135c70484d31c06164c853819082f3382c07e8df10372493c6fa805f00fa029496c8715218e1f2486281790a5e16d4700861b1062116a2dac52f01fa37c40dc8027005a07342aa854b1c12381c2da929682f303f46f8807d014a06e49278df500be4b6438c87bd21f61f5c0bc8e091c66186c700913708da380c2348e050b263dac6ff4e33814a196431092d682f34b640198e331c0237ec9278df50c36017c07e8df100fa02940dc90c721be431479d8fe102b605e49648d649e77493c6fa861b01fa37c403e80a503723cea96cc0ff01fa134426784cb1c1238047018107226d4b5e07e8df103720f2c9278df501fe02940188e251bee3bfc013802d039a131494bd17d1c09389614d8e250529493e94b924ea5ab097c6b2927f84b249fa772c491072a3b9294ac75d24fd02961628031014a093c05282571bf20b2c94a4ca7806600c48828635065e329c95b40a5804e00b46fa82d5059237f46fc80a50f69029e3618e08814b37d416b8e0b09be380c2718e01083e139470482cf1bee0b246fc82d51bfa029c05282c501d200c432d829505360ab41ca83ab1be637c40fb8e0f0e721b7401e92c0a5a71f242db4d6b89be18d46b552d1838249e41b38dfca3d7176c261904123d51d4e02d85db098641043a952cf807e3872954c2d70a7e186c95452cd898a133c2658e051c02380c044880885b3131416c90c686db0cbc080836ca57f05dc86b4ecba11632220e6cecb1c0a073426181c91c1107367658e05039a410606b92c0839b410470081cd257b11d46b241cd839a)) (q (ReplayFast.packedGroup 6 0x42ca140ce2b069a093a133c0111c12009c0168f131c090986013802d039a033482080cb09ae3812008c011032749ec6fa4011832637e409e8e0104c2382c30d8281013e37bc0e6826700221ce41a683530e7637f2140c13d1c02027c6f780e905b60b7c6fb8dfd06a61c9c4ce426782f206646f84261832637e404f8def037e04f4700853f02f237c405280e9039a0b842da81a121ba0d341a98dfd080e06641f941a182f237c4019803100fe02046fb81a11c05064e9618011813e37bc0df813d1c0214fc0bc8df1014a00cc01880110c36382c0c9807f010237dc70182e70343137c31c829b034212820c9c09f1bde02940df8dfb027a380429f81791be2040c07481cd0f5a43740ad834d06a637f4202839305da0fcc13490cc80233e04008845a82f305e41308e0b004e00b40e682e10b6a064c35f42498d8637f20c9c2611c16027c6f781b700fa04f4700805d014a12f426f84e50e32380c70487b3032505e61308e0b013e37bc0db807d027a380402e80a51bf24b0c12487190f6605e426f84e51c0638240c9c41f0a7e11520bccdf92586027c6f781b7014a01f402e82490e321e3c88b90b124f637d40bc8dfb06a637f41a6819304c2382c3618e0904ce37dc93d8df503fa04f4700809f1bde14fc1308e0b036e029401981cd19d61ae42db85890b26380c25086210c5e0a041ca83f307fe1aca133c13d1c02027c6f782611c1637e40bc927b1bea0d4c6fe86c31c1214fc96181b7014a01f402e82490e321e3c01985b70b12164c70186390941092604f8def24f637d40bc83531bfa0984705813d1c02133405341799bf2064c09e8e01004e00b40e682491bf205e46fe92c304c2382c04f8def036e01f409e8e01014a03a486e853f014d05e60c992c304c2382c93d8df5013e37bc0db807d027a380402e80a50062073413391171036135438a87370f6e14bc29f85391bee0e547048e0702f20a6c31086391c06107c24885890bc6175a133c13d1c02009c01681cd049312f4260883083274b0c1308e0b24f637d404f8def036e04f470080a501d200cc06482ed05ce37f46fb8399049213540c984c70b12380c32e84a084c349ec6fa809f1bde06dc09e8e01014a186c267826104ce37e4961875706a60dcc6fe426784c2032409e8e0124f637d430d809f1bde06dc07481cd05b60b7c6fb8dfd03fa4aac1cc8353255214bc29c88190eae3824703874720821cdc7028f550325098609e8e0124f637d430d809f1bde03a4013802d039a1d4c13080cd20824b0c39c80cb1c0a37e41a984d709a637f46fd8e091c06100c6f0881484c304f470084cf24f637d430d809f1bde06dc03e805d014a43ec38c908b0f661d5c1308df904ce387c6b28017000e116c09c90a884c3027c6f7927b1bea37ec09e8e01099e06dc052807d00ba43ec845861b04c238846f94757827a3804267809f1bde06dc052807d24f637d430d882e8ea704f470084cf24f637d430d809f1bde06dc03e80a5069a20bc39cc13d1c02027c6f780e9004e00b40e680cd2082032c70284d709a638247808e028e2b027c6f7807d036e03a4052805d2135135604f8def00fa06dc07480a500ba44521b9c2df05ca37e46fb92c31dfd039e04f8def004e00b40e6875701ce37f489c83531be904f632c8033027a1c5c04f8def004e00b482083731c12151c23a8d6506be135405581bd1bfa1ed46fc84691bfe3cac38087c709da1bf633092768d7b410427644d5806604f438b83731c12151c04f84751aca0d7c820852f1bde03a484a813e86e7410404f8def037e130c95e8033027a1c5c297809f1bde02940748373027e1eb481c800312690dce04f8714827b027c6f780a501d212f427084db09aa38247018e05037e0204820813d0e2a1eb209ec4d51c0a410404f8def00ba12f42708e09037e029426d8e0301021f9c37b813d027214d4703846708e637fc7958d64827b027c6f780a501d204f425e84e109b613547048e031c0a06fc040904121ba14d42388e06827b027c09e90390dfa453c6b287391bea0dcc6fc86bd0c6f4b0c0394373805a0734675837305ba202496686371c091ce68a78d65027a40e437e872b2116029439487391bf202841b94739814a05060a0806e8e5326540a0c007048104f604f8def027a06fc704914f1aca1ca404f8def01d214bc2a3835f02811ca60198716827b027c6f780e9027a1c568a78d650d7b11c41af4373813e37bc02e80a501d200cc38a82df05b637f46fb81bd00fe0dcc35e90c68e4f1ca46444715804e00b40e686bf81c6032a31bc4bf1c16380c653865e86e742d41b981448c4b093c38b834d0a5e379a124c73921c207f4083c3530481027e05280e9006633ac07e80ff020237c403e809f020e092470582e105da0b9c1758df91bfa37dc6fa92c30732017c3128e011c6638246b58e031c1e132484e46259bf605d404f82491c160bac6fa862505ce37dc05a82e11bf20bb46fe90531bf60d3407e8df107324b0c0e6815704d237cc38783f5073607ca312c09f0492382c1758df500be03f46f882ed1bfa0b9c6fb839903fa0b846fc92c3020e032403e80a501d200cc3a390e121621cdc86382810326131c3108636849318943a3809f049237e416e8df505b637dc0fe91b9013e09246fc82dd1bea017c08380fd1be201f4052862525b2) (q (ReplayFast.packedGroup 6 0x39e0bb8152814f186c052409f813e3814956927b1bea0b248a78d6525861b5c052c0a51c15027e22592ad24f637d4164914f1aca4b0c0e6928d013e130470580a71bee021c17380cb00ca37bc0fe820f0102039a107c05b0fce431c72187130dee43840038073027209020fec1bd048a37f2053d27b1bea453c6b292ad251a382c225809f041e37f417681fd048a37bc74c80851be206ec0534245837e029a0fed27b1bea07f403f84c1229e359495682c92586016c00681cd0fce431c38986f721c214bc039824102b604e4122420fa4f637d40fe807f0982453c6b292ad05924b0c02d800d039a083c3f390c70e261bdc870852f00e609040ad8353048b054c6f7420f8982453c6b292ad24f637d416492c3001a07340de8def041e09043a790a10dee2654039800902b6054c297876c841f06f46f7834d250508160ad8072834337ec96881bf1bdd05e601f873c82871cf420d929b0c9a1bdc3ce848a8283091401e9078820b4a8c6f740ab8982270a04fce011bea027c6f981051c164a34960409f8592018482084bd001a07349498e0b09be13947018e090102107c04f90fb0fce431c84586f7218a115472d834d02824a2204fc00d039a06fc6f7914f013e35946c887b10f66422c38080730282056c055410585de03240e68dc722623592008c25708e2381c270806700b607346758df9020a1c5c2aa820f1bde0d7c31b86f721be42ac0a186251be2021400880ca8287410417482e305d637f46fb8e0b037a01fc16c4105884e37fc01f842f1c061384820806f0e7a198470582eb020900460bc8565001a07346fc8dfb0022056c1af836902a1004600680110fee37ba008c6f721ca06846fe90ab016e33ac0de8011069a0dac1b081430a5e14e49284011819a02d4008824f254e09f20d0c0b504a637cc06681cd06ca093c3a881f50eca37da0bcd28b028b00f4066806e827f0b24961800d039a437c87080730e52056c1af80ab869a0542005cdff007e1bf439e8e030e021f1c37b90ab0aca0b24961800d19d644dc29791eb1c1215542a78def06be04f46fe86fd0156200c09f8dfb001609fc8c590470c664a1a055c0ab0d7904f66f781bd2265041638087c70dee1e7425f84691bfe106c72f848b1316382a052ce671bf202946fd410382fa054c0a885450a9a30d2052c0e525861364081813d1bee1bdc87281051bea0bac052413da29e3594037803f08ee37fa082c00d039a4284829834d213237bc1a98dfd05da101432f862116f5040e8a78d6501ca13640e6808705ce322c7bd80691bde380423e8e0706be14e4039914b1b22039e7408e02814b07340338dbf04aa197c6fb8df30c42440a04fc00d039a14bc299815302ee381a008c05b0ea208146fb8df300fe0b4401e90a8801b33ac019813d1c0205e46f88103020a003425e84cf099a131c7058e091c0616643dd84a0801b04f470080e71c160044704914f1aca027c6f780a500ba099c006826103420a0438940e7801a0044704813d1c02096c6fa8261014a18d2006c26704b637d409e8e01013e37bc05280e705ba382c30d800d1bfa0b7c1728df91bee410c3748e050e9e1ecc6b640e78192099c12d8df50022382409e8e01013e37bc074809d20824b0c7028df901ce0b8416d81451c1637dc395861b1d950b76133825b1bea027c6f780a501d20bb41738dfd1bee06f41a9914c84cf096c6fa80111c1204f4700809f1bde073429785391c0e0b7482092c304c238146fc80c90bc2039c17082db0bae382c6fb861b19123b4413342dd827a380404f8def0a72381c297825b1bea004470481791be2009c01682dd037a37f48a785e30d86359470583731e2638149468df90eba101c53b92b51bf50dce2f180c9033640ba16ec25b1bea04f470082dd1bfa0dcc16f82e505da37e46fb8e0b00fe07f4714437387fe06841b98e0a87ff027c6f783ff0272017405290c721be01cc96043ff85ba37f40088e0907fe49da16ec09f1bde096c6fa805d014a0d4c16e83ff1c16068486390df21c23db40a092891be50ffe12d8df5027a3804052861b105e0dce09e8e0104b60dcc6fa42dd84b637d409e8e0105ba01fc6fb82e71c160dce30d83a085bb096c6fa809f1bde017405290c721c20b7470582e720a637da16ec13d1c02029430d824684cf05e46f8813d1c0216242cc881d1c05096e12d82e31bee01fc05282dd1bf24b0c04f8def00ba0ba46fe81bd0e321ef41758e0b0192004470481791be204f470082670a5e14e470385e3073240bc70185891039099e8a78d6504b60b746fc92c3013e37bc1748dfd037a0b8c6fb807f05d6032405a80111c1205e46f880a501d207343d6815b06be178c0cd81f31e0e175a12dc0111c12027c6f780a501d200c4130825b04ce382c0d0824f069a4374140c1bd0491099e133825f1aca04f493f8e0084b7099c09e8e0104b64b54705425b813e37bc12d81370022382413081791be2040c02e80a5004e00b401881cd0342139412787e701961bdc361869b23864a746f9425b84b604f4700809f1bde14e4703852f04ce00447048261014a03a40188373050206f46fe86c307fe02dc0088e090bc600c40e6824f20e64acc0f943ff827a38043618e0b004e00b494a439989ba1fd21b9c0111c1205e46f881cd0102000c701806d09ba166438085d70f8e) (ReplayFast.packedGroup 6 0xf2c348834d02b604e40e8818d1aee19bc18c854315e6186c1f083931e35077e45c88bb0be2139c2108b0303de089c0ef89e7163a16dc1f284f48b6f2d043658b430c962d7a210c5f109ce10845a188bb117247cc2f885b50d8a1a2c8aa8fe28b6b136400542238ae2088a210cb410d921b2c5a1868b0c9610822ccc54302d21ccc3e945018b7a1404594457d849e1d441d642a19f7e39641508fd68aaf127435486410c7e1a0435b859a8aa317346e7454f8d363d721b5c36b1c1a384209dd201019e04ea2a6c291042d093e174824e84a30f8c128437386e61b222a2c6451c2d13762e591a689b71b441db922089ab0c6440b44d38b96464a268c68d0843108433144a1898213b2220c04508821c34047446b84421fac83a857d0c21116e05186811f8511662b68f04885f3dc47bf83531dcd109e2a4906488072f0c2d38be087ff31ac2d38cba870315247f0437d8bea1a4c33843738da210548ee86c686d7022c7068ee3054a3bf21b4cdb10d910d9616a92b886c74a6c2608e7e86c33c746c842bf81020afa1afc0fb22ed0b8e314878507390b76323830e85b316fc6e742d18c8a3ac215ec03505260a641738f6081eb0eac07a4281871e2e2213fc64705160eec1604237825a08da13ec12d1e91099e124868d19250926124878d0d1e1a445ba868b0d9e1b1c36285c507de253c4a6893e84c31a940b287311055096e1e2823104d909461df83231f160e041288414846f08dc7a4425787c60e6a124c68f0d1a1a444ba8b85192631c41cd82ed07360fc42e186cf1ba1053e2ea814e83433d640d085770af230da122c08900ce0bac8ca420f94864982104c08909ba1d320fec6a90d6210520d0cf59034231fa0e6c4f7097506867ac85751881064e78a8ebb02ba375a0a2c46b097504f609e8a491456159c51b41438656456209fd1c7027e39c40b18d8e827f05840af8d7e827b04f45168a20827b15cc88d4135859a1c8a082c64d0cc5029e2fb8ab6814b0c4c89388232031028e24e844c802f19143248020802319245f4400f8d0619ec1bb400d898607043f3400b85da1d8a004c0eb06a642ba003c1931bf6001c164826f1bf1001e0048007019a453c6b2800b001a380413e929f098613140078e091c1637d42a3813d0491003e0068e01229e359426180111c11003600384c104f9002e0c9800b1bf610148a78d65039a028c6f981f7000e033405a800b001a1bdc8508241069a003c8728e671bf21d946fb87cf001237bc00b90e71cfa06dc6f8400f814637cc0fb800d0dee42841208dfb0016001c066914f1aca016c09a87e7080a003a006c00d014709a46fd400f80fe01f40078df71be23d4c1204017801237bc00380cd229e359403f807d014637dc6f88f53212d00360068df2801700246f78dfd037a001c066914f1aca09f493d8df506a604f400584791bfd003694e8006801700fc1298e430dee003c85082408013001c071800b001238042aa8e090a96381c8a78d651bf202946fa8007019a04fc3e1800d1c0a130c2ed84ea801b039400340099bf202946fa82c9001614bc00486f70f52428400680a70f9e005c22c400d801614bc00486f70f5237e40528df5059242840068e050982115400b8241069a42646fd4009a29e359400380cd001a0734004820502a100268a78d651bf202946fa800b0a5e001c06680b301620034675834d0d3a00247048551028a01bc0398df3007e083c10491111bfd0026164914f1aca001c266827d25361ca4004876d0e9d029600687f71bf5027e2b6857317e1002e00681cd03f9001e04f8e0104ae001c27081a11c11001e12b82451c0a027c700806924f637d4956914f1aca07340038def037a06dc0df8dfd1be2382417b8085056e37dc70586610016056c09a835f104e178c1be400b813e3804956927b1bea095c0038def037a37f40e681b71be2021403481bf1c120adc70582451c0a198417b8df705924b0c08286ff0ed24a646fd82691be5001e00582451c0a029404f8e0100d24ab493d8df50592453c6b2800d039a05640a9834d02b6041437b90a120a609041238df7000e021c89b82bd0196380c6ff82e70286382a082d14f1aca18dc956400b820a37f412b82451c0a027c700914f1aca4ab493d8df52586096c6f781bf1c12151c703835f00e611a4005425b848a3814052809f1c0249ec6fa92ad2586453c6b2854b0aaa381c70485db027e1f0c275410584ae027c70081bd0382041212bc2451c0a029404f8e0100d24ab493d8df50592453c6b292c3001a073412b8df704b637fc01f82531c861bdc040800f2142380c12084db069a0bdc6fe83531bf642646f7425b813e11a47004257814a4ab493d8df50592453c6b292c300b601fc863914f1aca4ab493d8df5048a381486f82531bfe027c7008467027d094e01f929a848b027c2ab420f801a07340ad815106c637ea052c09f1c0219641228e09255a49ec6fa82c92586453c6b280a5041e04f46fe809f1c0201a426284bf1c16380c04482b6848b4ab493d8df505924b0c8a78d65014a083c09e8dfd013e380403481cd098613442648e051c16380c17690b6841f027c700820f1c12130c95d420f813e38042a392bb013e4962052c09f1c0200340e692a102a6155470484c309a2029470241fda542054a09ac34d001a07340ad81352549)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193449282dd06f62324189880911d23f7414583bb0d0619d41d683cb0b5e0d641a7861b09d2374c7dc806f16f61bda404c4d520fa1484485437b831a019c032837506f639341e5863d200e23a230bc921124e248c2fa91bb00c60634033821904ea185c307843b05de1a340348485100b139c4d346178d1a185a268c4ff1da90636493818d101216f44a2426189ee0d3a0c6c92904c20d54489806900c61a3c35088210ef2248c4908dc50876121427384d112060d3c402818c84c324a440a856504c21a3c78288210fa2240c1a7858510a2242c27f854102722324726838311d2229c08a896c9033170c1aa42619252248c2d4868d0d4220843bc87d104c2192c481834f0d9e1e3436286cb12261a6c1e588c9100a06342c28851121604e48ad8f6e831b192c36786c50d36232436583cb0f1a244c03480650a86214409c818d0c363c922a1c6cf0a8509861308815902a244a130c5a904c215b42b8834f10362142130c8190d1a1a8441487e30b52240c1a7881b10a2098429f861d0bea2482130c90b0d9e39a43c888a7022a098240cc5a91032251440dc68d0d4220a437786cf0b0a45aa40cc68d0d4220843bc85a9107601a4032806310a22514367878d0d8a1b2c489869b079615c446481391aee06346cd8f291e6a0c74137847d04d211447868f331dda036448d481590ba202648b85a5121520162b4890a900710ec29647fd8d0a1b8414883b28fef1a3c34888ce8feb47641b947d780c601940c447d38c76190417391ee8f932c8c556856915411f06657827917b11efe042911e8f7b1ef472980d91c811ef606880d31fa51e3e8b483f28e53324c2d28c50875b0eec1d64719a01219847ef41a1a09246a209ec1a10279175e2828bf28b6b16d42eb44458a520124222470f8d0e1b8628c8517006d18e632481cc8b6b1b3c36345ad80fe02047e344ef898a198427745ab81c6101c187448d839217c2212c6cf1f4a16d42f844098d42208c3fc8423053e18a216bc68d0c9a467c16791bb084620a438786ef01b2198a167c68d08490ad663e8cbb191e159c635400780de1bf401d8006855b0f1447742058ad22c22001c087219d000675d8ebf000211d400141b580fa295a001c471055a3a9c0718d7f01ae130c02f8cff1d7a176c2758d870f861efc74690df036a387412986fd00063ad400387e709620ad416a82d71e8a3acc7608409089d06d60da81bf038206ec7388eb31d060b7c04280fd256211841028152855b35fc06b84c300be0b2415687c30f7e437c870899500e6094c394800302b63ad41a687e708ce06ec741904d027d0ab626184eb0bb611c475e40019d76130c02f8eb7091a35fc06b8001055a3a9c164928d1d8211e475a8419007e094c1b18e1d0dee437c2d68d690f1e3ae47408e9e855b035c261805f01c61b8427585d90b5618e43d590c50f661edc38087bd1ce206fc3e087191ace0b1416782d71d663a7c76081c7080e0ab40f98e8d02b644823e0c00300dd1ef60718cff038a05dc72881f31d66104c6b3807b0102001c75c84ab1e8916ae2ec805f0a5e14fc2d685ab1ce2039c0bb8e5101d203f47598e8305aa01f484f46e180be1f0c3e087bf218a1edc31c852f0a7e39c4073802d01fa3a0c03e81bb0fce0b1416b92b11d82137c8d88eb88c73037c23c8eb4800335fc06b84c31d7a176c0008e1c891b3adc75d84c3091a43143e184831d7a176c27580d904e23a9a246c47b1d6a1b842418ebc855b081c15682950c7218842468eb8876f0f841db83ac8f7741fc7d8920e8f630dfc1c48ee881f3018c02680f886e30dc412747ad8f5a1ec44fc856913e11ec62b5857716fd1eb64f78b650ae22dca3cac6c723ba1b223c7c07f058e431a22bcfff1f063fec7f884571f3d1db6395913f1b211d961c190ec8ec71a6c2de8fa48eaf062c3ab475d87fa45cc3c9866b8cd639723abc8d107f11d4e34c85c30e9b1b240e383688e7b0f34935473b8b8636e239cc1f903ee3e32315c3f90f261e5483a88250c550e7e1e6839e8aeb32ec2ba8c6a85e7174c17945b581ca16d2319c5450c65041e16a810680d7215c035473783921ff2002c1b900091cae2638e9c8e4f130406f42498bb20922391c1c5257d039e0e280e68e2b0e3c8694713870e489a386c0cf23ad1bf601c92008dd305cc8d646e18a66386a35fc08322851af61de9128865f0cbc6b84671803e438a049c0932255133e0db91f088af07dc70f874f0f66186c26780ab1fd61af472a8457083e19c235ec1f71c3e428437b80432536376490182711fa919c62548ff68c730b9c31c8fc88cb3120423d8eaa8c6f0bbc27386668c6b0f342df46339f220082317c38706e5189609c826086e71b441b945e1840e47da2e6c3e30829077e0ef9225166516fe18c8d768a03093432f41df8a02077a211c4230d41077e36781de8a8716148b04227826e04cc37041df9686089c58e839b1622150c1e581df0aca22e445d81f1185a2c0a2a1c5c92381089e11381e513ce077c58885650bb24064410882b0fa21cc40f58b030b7e2b9409c85428b7f1a6c36485b7879630b22a1cf6f02ca05a4260842182263872113c1df044e2b9434d86c50c962d042b28f410d49089e0ef82270c961a445a085651e821a7a113c1df0aca1b2c3c68b3d20fe20843bc87d1044e16144f34227963a) (ReplayFast.packedGroup 6 0x11f478445f3870623940b4872f04d213547a48906875b05042b28193031a02fc47a834f0afe21bc4a3895f09fe435c1d688e50272059439787310f9a1e64296843b13260ff21d6c14111ea0d3c2f18001082202fc0c990d70afe257c4a3886f0aca01a4033802700360e0c09788c3075a1cbc0b2816b026617cc74b853f1d3517ce42180690be63b2406b884300d211e413489a51d8a3a3c21e891a8be7114429f826f1d5e035448d82691d250eb683a90f90b4a241c4bf83bd033a466447f90ee86ab09a47a44261843246ec4304141831a00041d689ad032609a443289af0be6139c1aa89550d1e40642b889a7105220ac17882f90dde1f94331814104c218420a0c06900ca018c0a08de30a7e36620a0c06900ce01943188fa91e4a3e1c09c81408c63019c03286d70a7e3bea308c06900ce018c6f68faf0dae402a130c4e70b52177c130435586aa170c73045f3875a17cc4aa8355032602fc05985c303e517ce2f9806900c6121421d868f0d4220a437788230fd60eb40c9806900ce019403188650742266416e85710c1e199433185fb0bf203643088de31b76366426081371d491846034806500b200f494d91570dee04cc3d488071e4917ce31880010d1e1a84416879b04de0eb40c9806900c6121421d88650ae2184438c864b031a000435088230f021fac13783ad00ce0194031805904d20e844cc889305ba26a430786471eb617cc33685fb0bf218f447d883504ee0e8c6dd8efb0ad603cc01e91568c631a3c1d6806900c6121421d91d1133113a605f81931cd90eb61d6818d00d2018c4d285f5137618c44508eef09d118c6000862384d2185e137835889d318448a4879309ce1fac4208484875b1a3427489a100021a84416879b04de18441d6888e8c233d1c0c643ad875a00022b7c3cd201e4042274c193017e02cc03480631bbe121427b81f2832700041c5819288b31a34326842285bb188c4cc4193800209a416e894708b2064c34886a12226063222cc2dd08423bcc43e442185de0d621d6c26906b30f2404d86490585027604e806c8327079471f4183846209d2000c19300022154000818d075a079421084e9069e24b422c882d0f36060c1ac88ab070a4174465811711d50d661a7892d08b220b43cd8f5700ce018c1fe82ef06b2232c39a918c89d30eb40f2834f000210844968459105a1e6c41587e51eae06340c9806900ce01940318ff11e2e37647cf853f0bbe035c7a183f8884307941a7800110ba485a1fdc8d71b8a23621d6c9470003064c00083ad118621bc45b858502521f5a1d6c00103260b7442385a7069e06341d682b10c2221621d6c06700ca0f2c1ba884b079a213c82e81a51ff10ac62b489b0822f0f341fc40018326063400088b7022e04240338065056215942c2857f10de21643478f0509fe20b43cd83fb0b5210842b583ad0c9e3bc21d6c83700d2019427484cd1e220eb41fc456b81aa45ca274c06d21be359c1fc442180d201940318d8f0a7e374a1fdc5651e0a20b43cd88210fa21a3c2a083f9075a178c32742b18fae21bc158881910b10eb6033806507960d4c1ba884a85631a3c2b48f05105a1e6c033806500c645cc1fc82ef0796458a000c3350326009c00d800105620eb42d3834f03ca216409785691d790eb60c983ac8563000415843ad85ba21ba158c3550b4e170c1a74001866a019c013801b0b4e0d3c2c2812f1d2a13dc2f180008327063405f806900ca018c013801b02b60ac41fd812f027e3a1486b85e30afe064c461895f022a39c475b853f1d7d064e03280630036056c013812f027e15fc2f1806703260eb408a80011d290eb603280670759064e03280630036056c013812f032604fc2bf85d90aca01a434890171046208483a87d124e622bc27f81390a823c446c78e71099a10821fdc2b102b6063405f806900ce019403180270036251c455812f107a04fc74290d70afe064c4969019104620b483a879b07f20f2c1ba88cb20d604e41e881111e22363c77884c106c90eb645288af06ea40641e58956875318c478b42b182b602fc05981f3075206941588947075a257c2dc85a512fd0eb61588947075206b41fd8139075a23921fdc56b017e056c05981f30bb201a403280631e22363c78b8e1521ae00e441f8f14856302fc059815b0752069408481f3078e1a240c684e90d22185c2d7856f0d461fdc415882d064a3f041d783b30e621e6c1e582b102ca0fec09c88828fef1a44351882b0e62059409c918711e1185e05f80b302b618440f944e9817e02cc0ad81f309d218462bf881889d302fc059815b075206b408481f3031a019c03284e906ea391c1e5868b135615be2bb8571125913a63fb88cf11961eb435184ff104620b43e6879b0a5a10ec31c88731e8e238a1d4c0bf0166056c1e381f300ca018c09f905d21da0d1c2f185ed0cfe0da21bdc35307510d6603380650b6e0dd216ec1e5116d0636493818d018202cc033806312460d6449489210d1a17d48cf91bb1b8a0dec10c843b0c96193413a892505de0c3c16e89a711be139c341863d055e12ea1d6c69b1c8d0dee0338063104620a43f586ef0c2215bc33243599252248c3468927114e063406080bf016601a40338063124217d48dd82190442089413a887905de185c2b2907f104620a441087810dde1de433286670c96)) (q (ReplayFast.packedGroup 6 0x1a4242843b0d221a8441190750fd60c4c0008067003600a40c6823904ea0e440b5919d1d12224a0b5c16b12710636034806706b200446d1821904d23a0416e8ff11f3e186c7ff418380b21a4435088230aca41d43f58479030624e449e919d219221f410c835883071a44350882320ea0c4c000806700c6006c0148eab047209d41c8816502d749c443041658d2200041fa919d113a224c42281150b4a41f444382d7209e225a02cc059134a059410c83591d15059602c800102ca0e1c47289af237e230a0b2c05911860004033806304ea08644d289af21921fc43bb90f309b6241a02cc001071a269402c8e3911c901664d78001071a0efc02c83cb0da2105202cc001071a0164450806700c609d410c90c90fd2436436884db120e0c641ce8279136e052632288d4828307ac0004137822a41f2099d0eb24d10446323863c821b11e425940a183c6000202cc00100ce018c183818280270c941db4001832605042b2810d0026219434686a310461fac05088590222215427f8001108e016440b83372192218202cc193002621942fa88608003004c0c981110212000408681410aca0634432868d0d4620b43cd838300b2212c08b884e8223064c00988550026064c0508859021a05042b2818d10ca1a3435188290dde208c3e684ff0b4a161c296885b087613dc755904f108a21a443680b38c9a48da050c193002605042bf8e4480b30ef40c9801310ca043419282610691004e00081410aca0434274857f02ca20ac398882320ea004c05981390292232c1c188ab00b204440b5803d067d0166050818d000205042b2810d09d215fc0b2882d0f36052400980b30272232c1c188ab07f2208c83a8741020e1d2c3c5874707fa0b2441e893d026604dc34780590db2141c2ff8817062a0f620a4c013016604cc09c810d0d1e052400081410aca0634274857f02ca20b43cd882b0e62208c3e688210142016427f82b102ba045408983ad0d120f1c0ff853b0402041c3a3822b06421b6422884110d66140c1ca80c100d2018c0148311072e0d246e1829b0c8e1d12190c383107108ae083874706420b540348063102e17d430c822b1b5d14ee0a084e90afe06342b2810d12ae05921d6c18d0282159408684e90afe0594416879b075a0fe2281c5ff102d0eb60c681410aca043405084e90afe059441088230f9a20ac398882d0f3602cc0098139056204541e583ad0b4a22c21d6c19300021d8c1c9437b877a3b62158c68f056205aa059c1410aca04340c684e90afe05944119075125a02cc45781150b4a43e419d862b129a23c418883cb11f1052600081410aca04340c684e90afe0594416879b0142004c0c98027003604bc0a483831d52233a0a4c10d0002004c0a084e90afe006c0c98027025e07fc34681090aca06340b2882b0e6205ac416879b10461f3441080a102720524158c2b109fe0b54100852d04820ff401f8247a1421bdc4ca41ff92aa0e0c72541658d463c14346895481670284009810d02821594000818d07060dec46740a1832602fc05981f3028211f405041498706232a077c2f108b102860a08013014205240b281ff02ba176403385e31f5a3a6c0d680ef1c6907fe03380630bc636f20b2c141002602842bf85d9031a04342b28001037e14fc4aa892d0d1a1a8c41188210f9a1de40b28109022a22bc1c188cf21fa23c47a482192376254a0b2c5a50b621f7486280df08aa140c29641498bb201a403380631f4e36dc0ae8e97035a38c4077c0391c3902860348067014203bc26084c30bc63eaa077c06900ce3e9c26685e31f5902860c980bf21ad004e08681410aca028434686a310561cc4033806500c6004c6c480691dea064c05f80b302ca07cc86b803b0bb220fc77c40a180ce019403180131b1201a477a81410aca064c05f80b30a7620ac0f990d70e62176477c8165098200ec70e4013875a0284056814901de063408681410aca064c000853b104620ac83a873102ca00ec03786f70df2428484882470f9e0d34473801303ee07fc1c988fb2336247c1e38325023e0f2c63685a512e114ee08681410aca064c05f80b31e0a25542bf81f2875b064c05f80b303e603bc0a4818d021a05042b2857f12aa24f4782868f10421f447b78f1f22e50526077810d028215940c980bf016605a439981f3105a15fc782895481df04340a085650d1a1a8c4158731032602fc059806900ca05940b4803b01de07cc86b85e30bb20522077c141017e064c0598001021a159434686a310561cc40b48165007618640f985e321ae2084411806500b211e41d68f311e42133420c826f1e120b244ca80d50dee1ea40da80df1dbe14ec0d38201102e3864077807b0da90eb605f8193016604340a085650d1a1a8c415873102d2059401d81f30bb220fa086c193017e02cc0f98141000226bc0c9886f075a251c089810d022a230c1c188e50d2a210c05f806900ce019403180590afe257c27f81390b323bd46c4845121ae3be406b91570c020c6c4b34599800205044d7819310de251c1d6811511860e0c472857f12be04e427f85d902261a542b280bf00d201942f9859921ae178c0a4cf2302923c9a2f9c001028226bc0c9886f128e0eb408a88c30706239411e813909fe044c08686950212210c2b2806500b2114430c86d90df217cc94d899504de) (ReplayFast.packedGroup 6 0x2dac62d8aa31e5a2fda42bc68d10ad21be4f9857716d121b68db8b0e903b2e3c2b98b6c8aa7154c40e486990b608d4117885890cb2e442d38b6e90c30264892485d8aa2144445491e290b70f1c131834b025a13d242cc3c7003613d41a348578d1e1a445bc46e18dc2065c2de836890ab008465b8c1f17262b244288bde83e307c41cd485184f23fa2427c6cf05b348c416c484b8d220c4c6cb484798ba21162d38cb0908716945c14143a0ca050c1bf4841a0ca470a34bd2650d2d1ec63d8837683bb07742e28424907b1a6c1bf824d091103ee5238c550af228a202ac0fb00a920ee00d87649073160c43a4837976a15b45dc409f813e300c2b48bf4906b1a6c1f885c70d911efe3df8a2f187120c65fb85a5182120be4178c3b0ae22892417c5770ad228c2413c5a31701207652085731445206e2b98c3a90332cc42d38b0e902b306c2d38bf88f2b1e5465645518a221542404ccb3189d201e1f780ca8ffb025406547f78b4a169c5e747f58fea276c2b88b068feb15a42bb89dc8f171e2c59747ed8b4e2c4a3eecb130b4e2cd23ebcbfd0b4e307a0f6c5c3084907760ee81ec8f7f15c42b48a22884b1b3c21243ad8b0a0eb40ee83d88f6b41941bf437b87d20dea2f9c4e50be51e661e5837a87130f8c1c447958b4e31623c5c5a716190cbe1978f5c8f130864100474ba0d6077a210c219084104de2bb81368e8b08c430b474184260a6239dc27924c51cd62c88f8487131a6c1c48372891347fc36341ed83da032a212c4250d89006600c84888e670c0418480ca8e5f1aac3634719838a055a387c5d301951bae18a92528abb1b44203861081730f8c05c855c8dc3405483685c71f491b5e8b681b284f70f0c13d41d5a02a075483646378c6e3aaa366d19b0d7b08640eb4667905a0864327c79b03ad190e1e68e270b7d075e8ba8358831306240eb81588c671ffc0ef420187920802318c65f0d9918be063865e8c5713fc1ce400180021ff2001c0010005189e00087be8c4b00043fa461980021b82212c0010849068600081a08c2300043ca437380020dca104c00104110d7e000835e8c13000485b45ff80024442005c00100150d6e000835a8be70004942450d800214322d8c0011a1116660008c8a86070004181455d800247620f8c00103e114ee0008ecc87bb00041ee41238002048a281c0011c9113d60008c8c89d3000460944db800245f21e7c001079d115e0008daa886b000489e42f780020bda217c0010f69104e0008f648823000449f43fb80023c4a1f6c0011cc50ade00082b68197000406543d9800213d201bc001006d0f561f4839a876f181c92143ad80021b3c31342d98a220e6c16c873a874f08646b9439d8bea1a4c847439786ce07421cac64920790e461fb834f84ee0bbc6d1427b8d3609ea19bc21922590cc63ba87e121910c8614d91f705ca1b1a16ec2550a9d0ac61e68788852719143c8427b80020f8c31742518d360942130c219050108ae18a91d10a561dc2100c64901360b020ffc64b0f19064e27f90c2831b0e3c7e04183901648da0b5c0010dc23f2c01b4165827e1a1a0a0c1f5074d04fe0008608826700042de8d79084a0302061c973033a0fb2060c5bd221100a611b802881430004198408d800208bc1e786070e1d01a67a3924b246d019e32290251319019632386b280c7172c2ae4059850e026c02c842b086a3a8202cc001077a1af401b83ab22e100a600090e912e60a1c370402780860a8c0fc808d220209ea00dc001025a328a000c05904ca00a400d80010142009c031812f071a3b7402c806900ce4114342867f08ee11e4099840d1cd2115a031c00107860164207814100c6028400081eb01860164203840d1cd23c1a031c0290002028434481eb018611e491e402980b209bc02c8063027e099400083c300b20c1c1fa80c100ce0194014834b1f823dc41498f75080e06947bf842f07aa3cda09fc00100c60864822867f0d1201642038413204639a43634133800201a403285650abe07ac099406380c611f402c82650aca0004183806700ca101c0f58375069e04fc745818d0d3e208c83a818311a60164000830701420c4c0b5822102ca21f20c1c8a511ae0884439413f80ca019c0008059080e0dd4217820111c9018e00d80a1004e04bc02c8001060e0bbc034806500c6121409f84e710da2114430884710ca199c11087ed21910506132834a817f15c4312405980b211f400081e3028201640c184f700020f0c05f8069004e006c32180c3141e1b4491e885d0c664094097906d095e06ca0c1c9770001050600081eb069e23d41a7806300020e3403382750432060c0c9869f10461fac2d3814083270d3c2bc8573014221520a0c939219224f202cc14100b1060e3458e4703190166031818300b2000403388b7071a09d449c893d043246ea0c6c6910d1a23620c1c183032622aa0c1c059030606340008713031a019c03188cb03fe09d410c820191ae46ec46c41ff83fe159400083911096045400083f504d2367446b88e311b2231c7ad82d711b907fe0348063090a10ec1fd418d800206341c388cb032700042d381eb069d06360338063003600a411c8274830701640c186910d42208c83a8313031a064c375835883270c4c000806700c6006c014823904ea0e440b5919d10fa15dc422418d80c6))) (q (q (ReplayFast.packedGroup 6 0xac43e40bf814e405c41187f920ea2c1c8cd8c3904321a442fb904b243a10ec4428a9c814f080c80b88290dde029c05f810b09fe405c41187f90d22044c5258a390bee412c26a843b1406235c10e4113878e405c41486ef10461a442fe8ed309aa0c440898a4f140202cc1678459139a09dc1778231132e48ec81f41138bfa405c41486ef10461fe43488a39209610ec46b802b140e02cc4e0410b944a28a405982cf08b22714061c27705de142a05fc0c3014e080c80b88210ef2042c089888d017e04241aa905c82271a44825852b017d042e09c8203202e20843e884ff1ede208c3fc82411da61144455831d063604e480b882b0e621a4405f81690226042a061c203014e405c41486ef10421de431a823f018608f211fc3c507722a145e080b3177908f680b88210ef218d4348823f177a3164192823c847f1a441208ed318ba0c4411eca3904320d24111c109017d030e19a901710421de4348866f0a1244bc06183a118b228e43a3904a821715ac47840c3848231743488139202e20843bc866f06ba08f489785070a12208c3fc8a3920963f1402580bf0dbe1c7c08f40a78406030c27f810b0446405c41486ef014e0414273823e814f27940538a4a847f405c41486ef10461fe42fe80b31b4a2adc24380111379088e529921513d1042e06183930406405c411907524e620843bc8635044611e423e810b04822bc43b68b3882172bd43b686028187080c80b88290fc6208c3fc90750d22030c5128a2913b617f411f864d1b4a1164189919b20d62adc30f861d05f207dc02385090a7a0afc1e8891e8187405c4108779104641d434880c304820e840858b0e848304e480b88210ef218d4415873110521bbc3f186910bfa08fc05982cf0c9a041430f823d22161d5405f816921be00ec94d40c38c6a2c4c6318bc1062641ac769810909fa14141de8c4b22de030a101c2d716ae2d5427f91fd0d3e20a437787e316ba17f42298ed316c20b3c3268459020a0b1c101861f01b209043a787c70b4e13aa16bd1fd0d3e20a437787e310461fe422585d905ae301c60585fd0c9a369422c81050c3a12fc6c880d90ac10b5e22591fd0d3e208c16b8bf9184613fc2fb904b09aa10ec5d784f71d56087216bc69f10421f4441187f90bfa194c09c8815059e369413b82d717ee13fc2a084d50b522eb4874858b18210b5e34f88290fc617f4326861f00be1bbc082845901b20b3c22988210ef228e416b876107a616fa40ac69f10462ff461384ff2096135421d8bb309ee1db6755802a8a1708c4842444ba3fa1a7c41487e310461fe440a85fd089624546028911181628e482582d7059e19346d2804b03f2135430e850b0ed9112e2fe858723fa1a7c41486ef0fc6208c3f58653044609cc3eb864d020a1874273844b11fe1212329c5fd1416286450984ff0ca5088e38c822291ff10ec6d68eea91cb239434f4655955e3cb45e3465389aa0b5a229c5fd0ca6114c30e423f8bfa195411f48fb8876221247acab31e5a2f32453caaf016632121a7c2cf069e1162085c82320ea20848cd810b20d522365258c810c6a2f8a41ac6cd03bd14ee064853a8e6f1a6445341ed8d3207b205cc3e1017100a6446802889df036427745ab85be16aa179c69905e503960728736844f1b3c41a405d80ba089a1b2c03d06c9002602f800891e3016c8ab42bf80c20afa29dc0bd0a750f7648283dc86c300fc1b0450d8afe1432477c82f14a923ae5fd9127142d23a635288210ef248744698a9891cf1a94472c8230ff21fac471c5f71b5a23766b988d98876235e10c888491ab2e6490e8a7e8217011c3bc8313225e042a442c201110a4232469c9cf005629fc558863515190cee0ef86a5104641d43f588d320ee3b5c19d821917322e8c336802b0c1e10ec8bd835891a72d440ef48d1983a233e2d38bfa9197232c2b4857713f9232e4fd85711769025e32480972231201617788048c2f08c430b88c98462237c19388c885370b0c14d82c0919308041ac829b86020a6a461c02118fa230a463c5f723a2147c373474780961d1a461c8550b4e22ee5fe8b7118ce2aa44288bc0874f0e9c14048b98f9e3ef2450c82d0f3620a437789908e6b0c64796827907461cd45f9483396aa3d1c53947cf8d2e1f3c64a82790fed1f3e92682790f832edc2d18bb88ea748b48ed473f8d9e1d4a302c2f5158d175e2eb8bf081430e3c27a80a08c07228459d4521858e20ca114cb8d0b4e2daa085c10b0e8d043e34885a50b4e2cbc4c28989195e463476b86a3008e14840878823156e1e0430286030dbe1b54853873f04520a740108bd90f8248e43ac81b903211d1e3bc81391aee0d740fb82d50f9e1d1c36c86030a0e1b9a45bc5a7195922c618c923482472e4c2d38b708143048c01880a0915f06cc53b8626915726cc7e289a2914f15fc0f648a595523cb45e04205840a30fc2bb8a3491432e6c62e8a4f014a3212437c86f0ae615e44f741cf9142073c5b448a18ae615b45b2489d95be15cc56c48978ae615a458c478f89ae13643c748938736266c3c6488f859239ba0cacff920de065473b80ca910f1a443468b96910743cc8cd8b4e839f15a45bb419f833e220c2cf8685039d220e0cf85a090fb077c57c8aed14c63cb456d484390862daa43cc5510b960da243ac8731775202663b880890e7) (ReplayFast.packedGroup 6 0x2d1a229c10508a60084352882d0f3614142d389f3169a2b7c08a8d9c8a0b20cc5b844bf8d4a208c3f58229022635cc232c5a721ed114e1b48019020a1a94411907511ce2dac57089f5022a4624228c51d10850da608283358d4a208c3fc87eb11c608a218ecb5b0b4e2d52082c335020a006418e86910d3e20b43cd88290dde208c3c087eb08a611441b48acd08ca32fa1b4c6910d3e20b43cd88290dde208c3c087eb00560da425f83cd073e0fdc0c585a505ea16e455e44bf951a11960ff923688a3316c015845088a70084228845306d232fa229c453079a169c30283f688a73d1c5464369998a2fb41b48ad288a30f444398bbe8813169c5ee431d88120cd4118831c889710641b14409866a0414348869f105a1e6c411907510690f4e82f918a866b041419a8c250d221a7c41187eb00562ec418c8c2b17f63a242fa86ec866b04146188691066a309461582310d3e208c3f58e8908760d644028eaa866b04140ef8105142e1a4434f882320ea0cd21e8caa718c22efc1b4c56f21910cd69398bfa82d31a641cd86cf0b86224c063816885b33f8c1cd42d38b6e0e6a0b4c3690fe63f02082c169020a006419a83d10d221a7c416879b0b4e169416c802114820b4c5ec42d987361b3c1e582d907ee327417a8ab887a3309c611903b090e16947618c10866b05a40828019066a405c41486ef10461a44825802b0bee02f42d388550a3e13545ed80b315150d3e18c8ae8866b05a408286910032169c19a433b84f21eea19ac5f70ffe02f442a8c1b152e1934204423d8d9e409a0b4c1690032041405e8845069e22da101d01710421a4418988c6820b0064101823d202e20a43778105154631640598c5c820b00641018105047902f62bf80bc820b1a4480b882310521bbc3c0802b05ae00ac51c904b00961cfc08288ba85af2a947968bbc820b02cc81d81051542168c384423d97ee1a4434f882300561fe43c08a93175209e47c2823d0e69080e101823105ae0c7680b831b8c9e20b205ec1ed017a224a16bc2310d222fdc2fb869f10461fac3fc88fb1b590b4e42883cd221e2b0a101c69100321a7c41190750f02080c15f82d3154621cc5dd80210d321b3c4508c5c85a71a4434f88210ef2208c3fc878120ea1fac2978dad1ae608fc5308f2d00562baa11fd19d047d0afe5fb8a93233a2bda120c9cd1e5a280211ec4871d85080e348869f105a1e6c4119075040605a411e423f80963f142fb8691062641ac10f8ab7225e107407886e30dbe4474287858d0b1e118c7c2839f05a6442a11ec6cd1619080e348869f10461fe43f588e317ed05a634888e4817f175438740a786b209bc05f4019814e00640b3c3a510c900a6192868900521aec47c40a790ae006434f882d0f3620843bc8823014e059c0b482030f02321c5588c830bea311c2b7802b1795080e00c8857014e1a7c41188210ef2059c27f820314a229342fa84d500562812101c01910ae1a7c4108779014e059c0b488570d3e20b43cd8203197e3d1c566420390ae1a7c41087790c6a20b43cd88d300563d1c5f641698d3e208c6158c09184a17d427f84d500562ec20b3cc5b144e2fec61e863500562efa053c01902ce215c34f8169078a1a2410180a70c9216bc2d38c7a814f00640b388570d3e05a410183c50d12029c32485af0b4e2912053c167027208f4118820106b2029c1378f16847b161c324809b044711e40e6420390ae1a7c41087790462289c61e8635177e088c7a4416990421f44411885717f625ec6158c09184a17d427f84d50a822ec42d4802908c9059e00c81df02ce23540ef86910d3e208c83a88e918b649cc52641678032077c0b38b6f13ee045419d416780321a94416879b1046077c18988eb0d7a4592089cad916d6042e90e8a7281df1d4413a40bf9f822322053c15502ae43c40e880ff0062031471240198216080c05380bf10ae1a7c41486ef01de006402e40ef96fa2de40598a7480bb2e6c53d80b3172d006642b869f0b4a20b43cd88290dde1f8c41187f9104228e42fb904b1f8a10f421f802b118e07ec295805d00323d1c5cf401988a602cc4708b5304f20c7c00c862c80bb1a7c416879b10521f8c4df8a8114fa29bc82a845301de0c7c478805c817f02fc42b869f10461fe405382310402030c13b8b9b241e2e5a02ec82d0f3620ac398905500ba059a085c203014e2db442b869f10521bbc5b880b3069e29ca05fc0a704061a9441187cd0ff202fc4f88adb16ca2df408a85a50cd641ec763907d16ea19b4337831104322d2c29688f908760f2c44291f923a902fe34780a7017e27544fa86a510461fe4061921d137d02fe05f84ff0d1e080c352882d0f36029c085811317363d1c53d41138d4a20a4377821d0226297457380b315c5044e09b921d14dd042e35288230ff21f3404d85a701862b845c68115100618e2061ca390bee236482540bf8d1e029c56c8b6b0d4a208c3fc8a390bee412c90e82190876221453940a78406029c05f810b143902fe101901710521bbc05380bf0186042e80b88290dde042c6428c81069e229a085d01710521bbc41187f90f0220843488a390bee412c10c843b110a00ac47a88c706322f240598a86818730fc61d80b3059e11640618a9c817f029c80b882320ea1a4405f927316361fe43c08a390bee412c10c843b110a)) (q (ReplayFast.packedGroup 6 0x93c1b94429871a25ac33f8f8b1afa0efc186885b085211743124429871a25ac33f84610b0e3e2c18283bf1afa216c18686830d0a0dcc1f38429088e10e2214c4290c121212230c38d1f160efc1a5896b1afa0c3433f868506e64304204445388da12d2204c62508c2174c2b142b985720b0c32392c687bb1bec709436b80420a44837429996e6169c5ca413982720daa14ac295053202d406280c907b90f46044849b01410da67cf81611de10cf631e863f011204fa19dcfe71e320d4c7d0433583ee480c10a42d78d0610e2169c27915550b06170865e850332dc2d38c6682671a6c09942618fbe1a820ffca890b4a2a120b4c69b0181059e7c292630836132c2cb41139d863ed424c819b006d02ce19d85790aee2fd200cc01901660e940894117a462059a089c0b310ca006616980188187169c53c4019818602cc0898229003214946e2881c803317dc00c8281241a4642089c0190166030c11485f704c2311a061c0b30186045c114889d0226119464c4117818602cc25f40c381660cd4114889d0ea6073c1e48c992462086422940bb84323262059c2d30d2202ec350882d0f36030c059802102d2045c5f24169818602cc05d80210d221a84416879b02d2169c08b8bdc82d31a44350882d0f36208c3c087eb07a1043e56385a7154d018e288869900c5030e059869100320f2405d86a1104641d43c080c3013606cc0c5839f03ca0f2404d81b3021e47a48028408821f314c2d18bbf033a3122061c10902521d2a05dc0b3003202ec0f28c1c8177233c059c01903ca006405980c30d221a844118169017649043c0833d021e169c1b48fb503160e7c5ec85ef03fd043e34886a110461fe43c0810f05823b0c2438da505ad0cf634886a110461e0445285a717be3cb456440bb803202cc0b480c302b6079434886a110461e0401080bb00421a4435088230f02043c1608fb503160e7c5428bbb067a2baa1d3c58103d90da634b8f2d0fed0b0634b85a31e5a2eda15fc08701060b0205dc5a701762f647968ac281771a442f780ba82d3030c00c86910d4220b43cd882320ea079436683690e2a1e2a061c01903ca006406186910d42208c3f583a71dd5030e16980190186056c01081690d220afc3508821118e3baa061c01903ca030a284c43b0c71030e00c869102b61a8441187f9057e46ac2f780c2857f2bdc18986910d4220843bc912f104641d457b8bf717ea1dc48cd850b057d10de2fb88dd23a10636914917e82cf1a6443c410f95423cb428740b38032059c08780b303ca1a4435088230f0220242fb91d1203e086421b87c91e5a14940c68836886f1a441b4880881670b4c00c8167021e1c5401086910d4220a437788230f02230c0ff8655247e10dc18880b31da613fc5514507a39a49548a945039142298221bc2d70b4e2b144288bda863b035c036423f94c2169c533410f8032043c11f81e5061f225c583856d161508fe0ad831d03ca2022087c01903ca08fc3c58167047e1a44350882d0f36208c3c090750d9a00840878874847f059c00c815b017702ec34886a110461fe441080c3043a080c18c8851118e2982101caeb0b4e2bba05dc6911472412c02586a110461fe47e285f710421de43c09075062641ac10f8ab7040644bc11f85070a1237a2058c0b101760c3a1a7c4370bad059e0b382d383ca00620b3c1670d22027c34f88230ff21fac5fa8c03183213fc2fb8dad1ae6135421d82191756221401541678d22027c00c82d302ce3b3a169ceeb057f1a4434f88230ff241d406185a7057d09062d38af683ff1a440b3c69f10461fac1d3401982ce07fc00c8a270ae62914120886b0e6d09060b38a33003107fe0ff80190af215dc0b389430e6e314a0ffc0190aee15c461e816783fe059c00c886f0f5a213439b41ff803215dc0b380190f5a21bc466873682cf0064169816703fe140c1a786910d42208c3c087eb0a5a14942d28dad14761474120452d85a6059c0ff86910d42208c3c089c514463cb410e89fa8a071a4435088230f022b2c0108f2d13fd0d3e00c87bf003207fc34886a110461e041698a951e5a0d3a0ffc1ff02cf006416985770af2059c39e85030a1e159427b8d148a1f00845dc45038f7e0d3e10e88ca8677282c2b98a10863b1a44350882320ea41ac2e088210ef20c4c897850a85a70c74169868904790c7634880190d42208c3fc833b0aa50b4e1e480190aca0b4c1a78503147e0c740f687f4863b0c74169450b808e1a8441187f90bee3f148e8821f102e03c420e881f06a1140e18e845193b615cc4f043698d42208c3fc833a869f006416985770d221a8441187f9063a2c3419dc5f723a2236480f431d8d221a84416879b104641d436642d382ce07fe429801914160a9c2b98737142105a6189834e82cf00642bc8577054e243c39b8bf4820b19f47d240a79d56140c008405d8c6e0d6200cc10502ce0414053801905a60c7422881ff0b4a017434f884f04910176228833b104620a43f586ef00ba35cc10c8168867729c45b08b5d06762d1a053c2d30462029a0ffca7316d62d24352827910461fe40ff9262863b04141b4831d0d4a20a441686ef0f3614142d38a79172602cc5c744538ea6026c32485c9012e154483442d3820a006422982d30a15114601584508a172b5c4f68b55022a16946ce8b590a3a) (q (ReplayFast.packedGroup 6 0x32d43158c7e834330a416b8785068904e65e183bf17fd02861348013004601d41e3838f025602848e7868906921a1433f832902921d040f980e3027102861e38add004601d4009808d8622028415683c5239602342d28b8b079a2f5a046d1c907f216943cd8ca506fa31d203ac3c70d12065403a8013078e10241188715012e068203ac013078e1a240ca84091bd6191401182dd00ea04b4092808d027e473c24e855705a20a3432d86b70b3e065c0d580cb09f212da03ac3c715ba19141e386890d0a19fc341832900ea1f4c04c849d0dad05162338144855b0ab45ff43c598522f9c65e8c5f173a0b5c66091c90d2a0c6473a43bf9556317c635875f18d10dbe6e586ca868b33046618cbd068a483a0eec58503b90d1621c8cc085af0b5c5ce432f89be1b1216bccc117ce3cb456740ef8d9e03ba157c51507a508162de86cf034a08143a642ad96e631346208c6518be2f0c156902906321e1c1be42ad96e631a45558f2d178502862de88a90d0a19fc050428982ae1b2c062862e840b19f42ce4171a17e05c407b836f018a031c3184155a042421c363413982aa04f42c38205029247ec0d38e2d02722a442858a82840b29dc8b6902f23f603140e38630829f071c364412b9412296c4e989f91436418c52c40ef91260e6c2e180c71b71028636786e10b39008e011801304b60064323892b078a08c40a78345055a081409580a107a2124c07782af088e114c16b40ef840a053c03b80ee840b1a24011801304b6006432383c50b5e08c404b892b0343026c1ac820106020a24457801b0936111c846414f8e8a008a077c0130046096c00c823101de127a0a4c5d11b9d030e34d854f20be0cba046c13f077d008e27a81490186008c1dc89648047030c046801d004621a2046c41509ea02340a483230186004c1318219040a053c43391bb10c5053e0a4808d0646030c131822f0eca049427e869b0aca1a2443485ff03420d7c2199167029e174c06584f908c108164658a330f7e0a9c54a875f040913f634d83ef049a0dda27ac149018613d47e0869b07d2095485144f581860b7220ac385029102360a483230186098c11783c7070a1a24046890510760f9e34d896523da0fa41db8840811b02340a483230186098c10c801305ba1a6c1f3850710621b3c3be86a51142497a1f3c3e70cd2311a1f3c69f1472208c3f590c91942169463042dd878e1a240ca83e6811b052434d83230186098c1178765025a04941c28689011a0b740b5cdb30c163b0a089c7430225023613180130d1205ac903808c852717d430f41498292004c149416b8b7a35e44548869006a008c0b541498186004c00c814907cf0f1c009840907cd0e7e1cf84f520210ea641b85690ae62f121c6c68d0d222072061c3830026030c149c6cf05260062061c01307060064322838f07521e4406185530a0e3bac114855704ee0e347f481238b4e2f62061c013070600641d4838f018602cc07d886f139604f434882f5245e134c4d383cd0bba1fdc5dc40c380260e0c00c864507521e4406181230d22405c411882d0f360aa48c3841485532f7c2d38bc0818700643528823105a1e6c06182a9082a1a448fe84d30ea510563c0841517ea14142d1831917e6155c13b8bf9074617d40c584fd102d10562d385a516b6303c2698c0309fe306c2fa84d485532eac2d38ba881871a94416879b10521bbc411875b0032105406186910a2d030e3228753093a155c13b82a901861412154c2f50552404a28bcfe9079a09dc91785570d2d105620a8f471509105632285a70fee2a2c24e855705ea404c13b82a989ce44ec15443a98d120ee40a481958c8a16ba0a4c325077224143449141247e06547e08869045e05241db813d0b0e10543a985451ec21ae42be83a886ab06649054195832a0d52287c8270e510656344890507720c940968125027e00043a98691032a10b6911927c832b1a2448283b9064a04b4092813f00021a5c1a1819505ea143c211801b0c963d82000c931033a00043434195920a04b4092813f06860c9491f80130d1202cc35288290dde143c00d86450a8a3d84325865b0d721ad43318195085a139c841450f84ba153227ec4fd1f85142e3218ab489eb09dc0c5845a89970814378449f8c8e360222ecdad1d1229421dfc3bf006d10e65f38279159d04e65b18a1b153604e46064415833a145c24f85a085a731a41698bc285af1a1416b43638a5e0d8a204cd83240d0f9e4348607077f0af421c428f851e10e21c6cbbb17ee3fa45b54295846a203a128c8a304f224220a4c67102a101d619284f5057a124a009c6d104a207ac0f18d7d071a01d4117823510b20efc1c680130d321b4403a8d7d0b0e10541f283e708c9004e1c68075045e08d46be885908120e341df8d7d06e60f9c1f286d100ea08c40a4822f052a004c0f385870c4a11743c7844708c110261c68d7d00ea08bc11a8859071a0efc6be837307ce00cc289815103ce10220a4c6d1029110561328414897f1a6432d8a1e89271a0c21c84f488db06fc7b14465888e136c230913708ba1ff425a446184d6121221cc49b089910a664f85a518bd093e2ba8a5a81f3195c63540758d120e341df834b12d619fc34183271f1635f412780f900ea1a14312845d088e124c21c424f871a25ac33f8f8b1afa0c9c1df842904ea) (ReplayFast.packedGroup 6 0x46ec64c881880c7002400c807702b6018c7c1895100a9018e00486a510461fac00c862100aa162424e89511bb23fdc01e80710dee1e7424785f90836183a02ac697243a4862004c0010011012e104832e8037173c8ef400987861b440048649072a1fbc8a88679006a09b400d40358da20f0c1f091411e7a46942f986c680370f0c368864922a21fbc2ae80179b4608bc1ac40098786078c51f81e703b21b44004905922a2005c02c820b01721b1a00bc3c303c628fc368800922a2157435981eb04b607640108155002e07ac01083c30da245440f1825b147e00d4364801b0d8d00d61e186d122a21acc0f381d907ca101405c85b11aae1e3c26f810c802f0fd42c381571aae342c6a48d3d080a09a412e82c71aba349469a81bd0e7204b2004c1eb03c6096c3688645002e015400486991e0e1b2400dc64b0b961a9441187f905121f3c931400983d6078c322801700aa1b4409c86a5104620ac3fc87e510ae002400d818b006a0a243ff804b00c601ac24383991266118a035c43b096a139c2ef85a70b4616a40b386c91fda1f3a031c78121ee030c2358205154100d63f58e891b5a117463081df022a00d200dc00903b2079c1e181e3147e07ac36880550c8a005c00d840f0b0e04e435288230fd6018c42b88290dde06cc084918104fa1c5c01a806b09ce1294331864b042648cc363406b8fd636b421d828c806b077c235907d151900260ec81e70786078c51f81eb0da2015432280170036103c2c3813902ae1a9441187eb00c606b40d384b1095e12ac1468717006a105c15e84310b5a168492282d70c96441400486970ff211ac14f926303bd00267858fdb1d5a00247c94063802e19140648063052e01ac0d3810f01921254095406b80d6191400b80c9052e018c92b80bf0256043e25a843b0c2a36b410c8e2d021d04ae10483570d9502fe258828c80d7138427186ca80371b441b981fd0d3201ac838801b0b0e04e425e80631fca3c5c7de8ffb037a01fc12c827104ca3e7c6ec83651f0501560f580170c8a1ab40f381e303b21b441fa84050b5602e48438055034a069c05f812b09be075205fc58702723af47bc8e551f7a3f54020852080ab079c05c84bd03d6005c32290870b5610141f286ad0786078c51f81d90da20fd492b828f0d3202fc09582f30f1e192c26f81510ac6156c2b286a505ae20a437781790366015425a4179813212c40bc415182a203fc1574179843214bc2b186810d0a14542898037055a085c12f8d9302f20a5414842d78ffe47a2156c2ad08da3b6a156c1b703763c6214ac0d901aa375a148c7611b823ee47dd83611f6d05e66e48fd31fa23f343328178851f005c32290870b0e04e445c41d59d8607541a082ae851b09cc242428983be11ac087427da0ea00843ee846b151d09b61e181e3147e079c0ec83071b460a14065849709e60042131c47908fa3aaa12dcacb243a11442bb8579161504de09b89c8846f12740cb859e846b371440c42319516169c542422f840e0c82109c0632489082e32280591aa50816348895d0a5647420f8c6d3097e07c20e8c6f900e106ae367817083431b3c34d81dd016a05c6113869b00b21b140c785c5100d05ae02c8fdc828b22845324131862641ac1ae8109026101ae186830500d6032a09cc9c70f7e48743fa4009808e0022096c10706a60f5a095c6990ba645a2094c5871aad049652e8a5f14d2298c53083190bea15a42684117877a3a1a089c32b0f6a0eba07cc68f0d1a2562077ca0d1dd20dd2062c3e30d360dca061ca6711622bba05ec47708f217c2050c51b1625024e26d84ba811b1a6c06283f10911018e26c84d70d95016632e865b019500a61098320804712747e1859f0d021adc168401b83a23f84144401387b212da000c06307720004136838304b60c944828689247e0f9c434400180c60c941dc89050d12000434c923f2282004c1188237012e026c1ac820111be3d2413f8e3d06021ccc143805902e202fc1ed820a802700040318013017a0082009c325247e0ee448280130d1219140ca83b70a8a006c1e783ed06a9006e4828f4904fa049400d836b05221ae419e400180c60ee40118689000219242d78029239d000603183252282008c00083b9043a00843678c5f0b4a327c4988f3d0f9501d604d827e8003018c192923f0d120ee40ca8587228224140008235011a04941f6813f00e902360318689077206540098325247e000411a8587228224149058199027e0f3c03ac28f08c9000619283b9120a008c3448f4904fa049409f8001239d018e0118075011a0f1c3448063064609b4117816b017a473a031c02300ea004c04683c701de018c1c790b9052a0282031c013011a01d407780230186024c096806304c6028619380a080c703bc34c8171239e045c7da85cb00c61aa40d5814510b9030e009808d00ea03bc011822f046a028608991ce8127004c046807501de0f1c0118349064e473c08981170aa21aa404981f2811b01d430b8689011a0c8c1e3826d070a01d41c182550185023601180750026023409481a10256028407c82050b4e32d463f8be118422e542fa86950c6a13fc18c8f7281f302848e580a101f22c5c2d28b8b1582418c65440a197862dcc5ff8aab18d60b4c815408d804601d400983c701420d1c1a583110432023409c81a10b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x43c2d3809f239e36540598b7300020f7c0808bc30046401409c8c688167027c08785a701e200044a58d95239e026c103409f821e03c400080930136063404f8219193246ec43686a5203a02fa04fc0930b4e010c0c6864907920afc100835905de0b6c0a687d7012e027c35290331046139c3f58eab002210ec24e8dad17f5027e05980b9013d0536100835905b60bbc32483c9057e169c10991491626025c0c982b501f602e634e814d0171064e1168f4d0f320aa20c6c18d243210b409ecc9908420892087c0f10126043c0218d950532082c14c8d95239e024c0008023200a0f7c65c813982123614835821920ea0d643c99174821f03c4049810f1b2a04e465c8c57239e026c32483c906f6000434d840307be080c18a83cb1b3e0864100829b042e08341968115228a292209ccc57239e024c04d80231b52100c21d81390fd2000426983df18fe018c18a819282733a24031410f81e204e40878bab031a2fd4049809b00022bf409e8c1d032e14ac2928d9c832f42046d68527188504f66d4843b1b8a306a09cc0930656000409c827705160dec21691e9059e1ca209cc3c904020ecc10c819d19324862087c0f10126043c47b81cd01360f2400082a915de326410c835905de04e439981970aa206cc1d481090eb904e60e685c9092a0ea48bc8010821f03c4049809b07920004087921919320864111410f81e21a6c0008093021e47140a4801b027a04e410c91bb166104e600d8149238a04e209ecc99043204e63998358821f03c404986850a22043c101822d19320f2c09e821903aa4512087c51101360c3c3528823105a1fac3cd86bd017f1854087813881273bac0128093017e08c45ec822f00022cba118c37b0a0d08be283822d0aca154c26e8808845b0c54352866722c902fe04980251dd6141c00c822900462f640008101165d024e0128eeb0a0e169c04980190452008c5dd800102022c32049c0251dd6026c32480bf04020d6416d809306361a92049c5a71276009428385650aa620242a88511240a11a404940bf8b4e24ec012850704320004586822d045e154c05f8808845f41dc8b28109062a40145dd4225a292084e2ee8f4a840f0f241ef82130806081c111c201042e09dc08481d7036646143c94207862a026c1e48219045a08cc87986190ede052400d90d90e66368c13b83a3031606cc02981090d36080c1e58fb502da0c2c1778da3040e18648e185a1093213a210bc35905de0c2a109c37b239d082e2018101040b00041ef4101879a080a078d067040a000411f81011932087c112869703fa08c418a919f0d1a17d46e288210ee21b9c28f841d01e221fc43d9050840b3df4555419b833614647e141fd804600820eac25906b1073e1ac85e11b4507363fb87c082032b142d38aa4811b023434d80cb0d0e09341f781011ea106f617b80030b69026600c8c33174a0f345f74063839a02640e78beb00c606f204cc1cf17d60ef4367901b18ca45bc04c41cf83fa073c61781d517420f340008203167d07560ea83cb03fa000459f81cf185e080e101810921f21dbc83a90d90f260e443ac420381360f243ab81b283fb000459f81cf185e2b4465e881321e641d43c98cc705ea0ac41fb8ba10796075663285a70b4a32d43b18ca4814f192426d8861014d07360e68cb4839f07340f58cb4839b169c632406398ca018c04c41bd843a32f2034c2a700d22a520cfc00103bd060e1208afc82f3088419890f282cf11ac0c1415587763a1a0a8ce8707d21cba09dc2c91e7104e664c8632825b002400c4063877a191424e8ff52422067c33b86810bca018a077c69b07c603bc6ba412b8062007c11c412784a226e2092c1eb027904861dd91ec821f10ec6d4410da35e31a204cc5a51949025622480991b51004e05a8645012a1274009410b84420e72064cb3716422c52061c32b07d23f6205cc5510a2202e205fc14d0d3a474c2c18121024e00dc1af845f0abd02e641c80ca80e33da4106837680ab47142dd80ca808701540218009003213dc035c9370022125c0ed807080ab015400080090032010c0358139126e1cda038c4110e660a146d1406b808613dc004800100aa0e4c2ec80190c8a01ac7fd8071035e06c475e81cd1caa11ec23480411bb220fc7f84071808600240008055072601ac6ab8195003101ae0048001008613dc02a83930bb2006432285ed0bc601ac7a2822280d735546ac84c308f2120c92e92cf19b1018e32284b70c76113404a800280ab0794021c0010012015404d8019008612746d484770021010e0218055071a030a021c00900aa018c1c9807101360a7413186591f0639546ec80430275015602a80090032018c12d806a80c7018c05c800900320e3435080c309a602fa061c6a100121d4c90c882d0f36208c83a86cd1dc2149c8bf40bf905a1e6c4119075013e0c3c36681ce8173018c1c6800900321a8441190750172134c02a40b9861e073c8ce87c880c7018c311800900320154035c4d3004601ac35280b9046a18340048823046a215c1018125017e169c28f84d515bd02fe416879b15ee3d1c58940b98d4a208c3c080b8804719141de8023232e3fd205cd21d001243fc05c85a721ee1cf454540b980120064542839f0215018e03b815b00c60a7404d82631021008e0ce802280c7018c038c21900d7) (ReplayFast.packedGroup 6 0x1cb43d980de80cf12a40338e2e811f03f40734041808238bc04780cf018a3cfc0648fa101163a5407680411c5e3e7c002852906a21c843ec84a71f3a176c2bd852f226d033e0208e2f01923e847cf808b1d2a3e6429984a709523e747cb87270296261a064c0411c5e12ac6978f450bd2005a062c041034e38ba047c4a91f2d0106020808e80cf128c00a404189020052010c0671c5d00560458e950082001400a80671b69005623d8f9d1f2e4184383871d218a00147978db501163a5402080c51f3e00542918021023203242398f988193418438387a5218a1c0c03d806108321c9c05584430daa1a4c10f8317217900860458e9501d603b47788f3f02f6388c83280211f31005683087070e3a034c0208441002a046a062d0610e0e1c74069852906a2005422040a9898202ca051c08b1d2a0014297854b125e3bc2049c5930321022e04581ad1c5d022e045808f9b6a00e4046408b8146005c04580d309ee3e72045c0170bb2022c7cf808f08fe11cc7ce8f9909820092047c0051b6a3cbc2f58f9c8117022c778808f001e36d2047c045011b0014033408b811a14e429a8f991f420694022843b0116005c6978f3f036e03cc047870322be06442c481af0bce065492d408d808a02a40029039099e069479f40678e1a033c7bb404d861e0322013c4e50195003e07b804d02de019a002c00f1f3a13dc00d815b001e3e740468e2f012636d40628369038a3e7c0b18e95004e3e3c37d80f703e606941fa8f3f01e23e5478180051f1216647d19057026a3dc2078c0931b6a03147cf81631d2a006c0ad8369038a07cc1f186fa804f003c7ce84f7012636d406283691f3e058c74a816d0df61a7407b81c5011a38bc067800f1f3a056c00d8e51034a3e545c38f031e7e14ec21a8f89004e415c7b840c5801e11f47ce4093801e12047ce408d801e3e740d68e95011a129c2568f9b1f2e106c0498db508fe11bc7cf8f99098e261c3d087a91eb21152049c00f1f3a129c7cd84af011a069c79f81ad1d2a03b40ad8d2f02ba058c7788f9f0e4603ec07f8d7b081a3e847ca8f8f0992164c16580d50db502360d8800f1f3a34bc865400f818a3e64260809302b6006c0d681a71d2a3cfc0078db502ba058c01d8ef11f3e071404681f301f603c47cb8419038a00ec1b1808302b6040613d815681ff1524077838081f7056c00d81c503e606ec0dc8fa11f2a0f8c1c040f19b6a01f469784b11af610347ca8f8f05964ae2046c093035a3a540078db50bb200ec062883f1f31003e04981ad1d2a02340078ef102be03362418f9e811b07ac04981ad1d2a069c79f80ed00fa03147cc84831f3e3d64034400f8906024c0d68e95034e3cfc076807d018a3e647cf800f0a5e01a6030847b04d63e5c7b88419009214a439387ab0f3e424436c8445043e047a007cf9f0126056c37481c5034e3cfc0d880c51f32020c00d8d2f02ae054c07f82a708f609c47cb8f8f09960be433082f11f4601a43728fa10bd21b0c2728065001e0232062c475012603140d68e94818b36d40b184711f3d028e23d8f968127024c7cb847b014502e607d824e8167034c883808e814736d4717803925361be4382910c812738bc0498db504a61be43829060812b039c77840939c5e120c23a8f9f11b63e62033c001025d009673c90608037038406d8e2f1b6a033400d86fc804314bc393401b80723dda00bc017004a0d34033801b0032081200bc02100360a0404980b90042005c0128f2d0f061dcc8ce88468127009405c831900ce006c00b80a324a63baa010c01700ce0a7400d8021012600941a680190805024e012834d00ce006c00c8d950126005c00d802505ea0f348fa91e704f20252049c0b30002024a059c0250036005c17a91f504f2067a00dc01b004a0d340338017018a02e40598eeb0086365205cc01b002e0a740fe8025069a02e40218402818b00941a6884700860ffa059c2f5079a1dfc1cf4025804a0a6402182288147019c46840258166005c0318205239e00940bc80a2817f41d43c98f468167005c059921d017e1a84352868d1012141c2b284dd041d02fe0598017243a019c4238eeb105a1e6c7a380168167000400b9219012602cc0ef84d30fba0c3c38886a48167000400b80930fba0bd422c88188127060c033c01b002e0a740fe80930da2019c059867d0d0a144428c80bf00120f8c8398d750f620bac24440bf802e02e404a884704f20b3c3ca40b38126006c00b91c504f6002405c8229110e025418c86a104f2208c3c087f90746062c2d084870c5a17f43ca40678da2191424e81e700ce4164812863b0c822d9c001409381260812051c017053a07f420140938126009204ad275195d024e00d8017053a07f420180930dd60432049c1e70036066c051808701260b4404a813e8147066c051845b0d021a0c33a867b010a02540b240938036021c02c85d1046d006e28780012432473c00b91bd0a0d005e0008017239e024c07885070136192490c83371931005e00b80f10126156400d90730166103c0e7401b812602fc078401781e2024c00d8017017f19241ca87ef03ce076433a805905a1006e04991cf0012141a00bc0f10c92024c1ca86d10fde19dc33c86730036052401a8303002d02e60918bba81670f0c00081e3147e031204fc1b304ee460a049c0f10126)) (q (ReplayFast.packedGroup 6 0x6fc266853f12c24a02003c1e9038e07ac6bc85bd000e002c17684df21de0fca003c1c7079601240f580c10cfa1674873805505d20fac02681a700a2368c36785bd0be215940f5800107261ef406080050cfa16740c5878d0b3644dc34585d900c209d410c80670042001c38087c700d200cc150861b1fde13bc7e74069a3c21a7c41187eb20ea43244418afe80cf018c8f08c0717f228545ae80a51601018636785bd090617c2028c0c10cfa16740d486730d9e16f4199859a809b16f42a1404983d635e42de86cf01c60124026871b038e10bc16f805100ab030433e805480a30eec2de86cf09be406c2cd404d81c616f43678fa50d9619f4170859b09be00da024c44f06dd00de6bc85bd0c4e002c082859c806729b486d8a90802727ac4f18043006e278442480332436004c4ef403380662792020c0b7016a1042019c9eb0092077c2fb868d203e086401989e908b20b3c32682ef04ee0104818404993d6077c2fb812d233e208c3fc90730c9618a413b8dcd13ae1cec38989bc808f07ac00b402b962622f445f8b3b009a2c7c2b484ff0d1e3c1441188210fd61fe40508589008e077c02485f71ae610dc21f843d0dce29ac01581fb15ea09e439d831f24de18b2023c7ed166a028459d80431182004e0238227002605c2026c8c10fda1cdc59a4049a3a2077a023c6cf002d010635786ab0d620f0c8138e1713b226f44eb873b0ff2202c91b89e8806f176400b403393b21a84416879b137a3d1c4f440318792026c04f8200805b1a34130861e80530354881803d217500866b78dda803f0fa4089401b882200562de80c105da3e92002c015000a11a47cb400581163a5400d8db5007600140e8808b1d2a007c7cf8529003636d40208f9b083600ec735401f88e2005200dc475002b00542408db501163a5401d801b00823e6c7cc800509f5005600d8f9900823e6c0458e95000a3e746c887b30e0200546da803b063900560208f9b00363e640458e95002a38bc0d38f3f01da3e74040848300d23e7a00dc52f005207140208f9b01163a5400280471b6a00ec00f8177012a023c0ab8f3f0036178c2f58fa11f3a06ec2c980d71c75006e00d80ef03e5007e0238db50a5e00a47cc808b1f3e14cc7d0802d003e3ba40c481e500622e1c0104031803a3e6403380851c5e3e7402880a31f2d00b62978029038a00b40f180ef02ad00b629780471f323e7c2998fa1009200a40e28041003607cc01b91b502b243c4018802d006603a442c85a11f3e14cc7d085310a6e36d40458e95007614bc0208f9b083e0184040800504863e7402680d700da1bdc37c87a90daa42448f28601062e046c37388170ace15a43b7877b02622e5201bc029038a006c29780471f323e7c2998fa1009207cc6da808b1d2a00ec0208f9b083e01840408005028e00845c380671c5e020c0d38f3f01da02147ce848501ae10ac0368141006d02161f783fa80cf01047cd8f99083e131c002801b002a1c3426b82430dee115c2c486c30f3a36842484021808e36d40458e9500760014010808b1f323e7c2998fa1008e36d474a803b0a5e01047cd84c7000a069c79f85a101da090c7ce80d700da1be438090910f8e046c2b384ea809334bc2f385e9002a012424240478a5e00a40e28f99011634bc0b9815702a643b4016827b0dd2120c7cf85331f4217a40728047002a01269048e2e808f3e7c01481c502a603a40208f9b1f32107c030808101163a540028f9700920d44294871f08c228ac4ed86df1ee2087c3df40299f323bc403380290a720332014cf9900823e6c77880290e4a1edc395806704d63dc402385911e7d011e03080411f3602040458e9501d6107c02386d901163a5402390910e0a00140d381191c5e086c048402980823e6c7cc8ef1083e131c033808b1d2a03ac0308081000a34bc3d18f4f099e1d9c1a68fa11e7e3e541358f71008e00a424587b90dba07d40fc8f8901ea439c17283ab2006101c200840b0d820ae41598f448053006c04282b7008234bc3108da101ea439c1d5840b0d8200a2033cef11f3201047cd808b1d2a00146da803b011a019c6c8408d811a36d47788f990a5e14fc29c8fa11f3e178c0e4808b1d2a00ec0208f9b1f32107c263800501563e7406b806d0dee1c043d4879d0f8e4794395848b013a13b2055cf9900823e6c00282430b1212b43958e2f0f72437c386408d81163a546da803b1de203ac0208f9b1f32131c0028f97018a02347d0852f0a723e7c2f180a31f3a090c2c4872b1baa1ee2051c1c900823e6c263800524da035c37b87011cf61e743e392af1ed643d404ec64d0b12491c7d1408d8092037c033c7af0f6640e4380809d200101060468e2f094e01047ce806708e23e62033c00500ce3e5c0648db524da1c043e386f70f52437c06b805b0146010400d80ab019e3bc40bb808f038a055c79f807d019606ec0dc8fa11f2a0fbc10440cb8982022400d90c7058a032c26f8fa30ca21282067c4c10082028c04a800500ce3e5c0648db524da1bdc85590df01ae016c00d8f4f1f42178c1cc82091e7e0b1403e81b7218d02560458e9501d203ac04a40a380ce3e5c00280a30dee49b40648db4814714bc0338f9700821ea485587271f32151c0518fa08193120c020408d811601040338e95002a11fc6da8f9700920232062cf4f0a7e) (ReplayFast.packedGroup 6 0x1bcc00b80070f1a0d3a03acbff00d7010c5fb406980d61a84352806900261a3407c81ab016a0eb4417406b8d421a94034868d0d1e206c63c4069802e1a8434686a50aca176400382670b4a25040f64023802e1e34325839b079620344a5801703e2000458a801704ae2dcc189878d0c960e6c1e590d517860a7463482d305c617f4031400d80460032030c0231c850176011891a8097008c6b3404180461f9a01ac07f1aad00ae1e48647000e16bc8a880410cea1b1408885c5037900461108d8a801300440048caa803f00e44474009803e00244be827a8013002464e401f803e00045958bd5182a25f400a8c4b045a15dc2b98569147a325c1d38c72803f007c1dd8c9d12fa010c19581211d0e0a1c141808e803f000400acb2b157e487464e4011802a007c01a805d002e004401580bb0776000436781e5147e1cdc01b80190c8e09fc7ad806122a2037433a806902d500de1dd86cf0d360fa4061918f0226063c2e285008057092400886a110461e0483a8c99043200dc01590f8806f0924350882309ee1fe43f5843700d62f4a008c01117a225bc6088737188a31bc2b4822c802325bc36783bb0c9216bc27b86790ce63cf4008841103d2012a01ac05d006a01d401b87130782024410c8b830d223b8404086a0812343cc3bb882d0d42099c2e086a50af232644b78b83071228ea03acbd1006f1c4c004403583d60f841d880350012026200fc047003d00d634d832b0069007e00a805d003e00c660b8037043201d45eb8217182e00dc10c807517ae042401886f503ad00de01b90f3012a0a2c5eb4037993e1dd43f090c900c5007e00a805d1952327c00f8091006d0256879919b17ae05545c540378bee026c01b90f323362f5c08b8b8a812332a464f85f71306026c01b90f30672466c5eb831117160a1c1418121011f45040cc80a6806f1dd43f086130a12005a00fc2190f1219241e483590136025c16d80170d9e13dc25b915100963d7a00ac08f002a2b0460b809100ba327c00f8b8b017e467200fcac104420bd400f803704ee40343a4879707f9007e560864b02cd0056047809100ba007c90e80150c9602546084015813a0fa40c786cf243a304400a8c90813b4874608922b1705025617a809d0845007e55c808f0122010c04a86a110521f8c445869b06560fa400b86cf0e6e089c0c7864b013e428c1bf9145003e050c0a986af076a40dc1b6409f84760a4c55d40958d1a2aea048c05d012a2b0464f8bd704420c54048409580ba027c90e8c1105ea326c5e88c1100ba0254622409f95722a2404f8043153e222c00b8249034204da04fcabd153e005c124822a813b08941334095862a1a343b8852722e5023e02e808f193e25bc13d8095147607bc04cd255192102565c1884b1889023e047800917160c4c5608221012339cc031408f84f6222c90e898280bb000459688b500ba2c9413d800880bb00045968afb011e0bd4532809100022c94593919f1b8a20a421d86ef00b902460008b25043246ec593408f80022cb4047868d164d023e0008b2d0d4220b43cd83fd15f5020641181090f0200c203fc11d19fd01f684483431cc901ee07e81cb02fa040c832854b1a8901e602892128057042401840238122008c41186a10d1a0e82011c02300f201ec03f805100020284145809b1b4609bc71b40238eb601ec03f808100fa02043ad808f012201ec03f8023055623f4000802a804702742d288890f0201e4868802310ed02063ad808f00f601fc44888fd134501f643f82ab012901e605480791f8a1fec41280a280f326cc048808f07ea006403e8081000202ac4c780070d9e01e44bc88230f021f6c052809f12b602648c740ab812202a400081df243a226404880a9027a023a054c3a1012201fc4cf82cf13450296000800707aa0282051c01700f3024435280130aca01e40f640a18f0222cc05190d10141028e3c088ed21a222ca050c5a511e5023e023808e813f077c8688900811f005c2ec890d0b4a023a04ec00110e102662d48594812b00044564091802e001c4c085a51291023e48c8007123902366808cfd0cc2340a045ccff0d65009e0e48026810b10bc3084013802e001c00987bf00db079400b4013802e004c0f28a328027005c00985250b4a09248e84013802e000403680850ae21a3c35088230fd6079400989c6810b2c1c90e8a9c80db04b434d80170d9e00042b2902700da10ec8e8868f160e0474840406d8c923aac25c85e7084901a636785c7029d019e16381f9030901961b380af072d01861e48064802735cc000822100250156000839280a3001c00b404d816a0fbc0d5883c8093034c38540378d360542019c02b1689009602280a8803700f4123813a802b0bd411240079af216f4367800703d206942ce859f0cfa0054025801a800f35e4003869b0036001c0b481330bd616f436784df0b3e069c05e84b48043274c53681151555001e00381e909ee16f47d2867d0b360e6c89b80490d9e16f42f886cb1f4a19f42cd84df006e0b140f5859d038635e402c8019048a0e6c87884870c9600042ec85890b0a069c1c9819d0f7a008472b8ffd1fe63f9c19d84c101322e740128da68043001402f87bd0bb2008478a8e151e1e130c03d81c10b650086002805f0f7a0e6c2ec80211fde1e9c72784c3004a0e946d38b9c8043))) (q (q (ReplayFast.packedGroup 6 0x852015c03b007e3bda012ccc30d1200cc2fa90c900221fc45d387770716258c19f401f8d1200cc00c805900161f54016802904ea0014164801f02b601cc37f876905fa0a740098cc300c6013c2fa81f50022274200fc6af0d4e1ab400f80370115007e3448053025e04ac0d6829d003e33d2005c0311996002c0c08cd880170164671800b19d21314025400b80b2338c014802b19ba002c0188ccb008a339c66c86730cf200942388ce5099602e42aa81eb0d860dfc6f2402580b2338c0158cdd001600c46658cdf004a06b4664404b99b200c4665800b005a00a466982c900b2338c06c876b09da0a743e187c500fa43843b48cd105fe04ec1fa834d1bc9011626181ad199201140594031801600c401bc01312c500c6018818719b100c6005802b19ba3394294801318d5002e01580590d5a12cc02c802b0d5a12ec0058cdf08e244dc672852f00ad002e356802b00b212ec0168ce30cc233a47408cd509be02240148cd300be036426080db035a002c6658cdb034e3634667402f80260082015c1a300b21afc016802908f211a46728cdf005e00ac018803700ba14bc29c804b0996333417a81c502020a9a02ecce500af04740d68cca8097006435786ad0a5e14e42998a95199a339c06d81c500060aea01bcce5003200a46688cd3005a19cc35786ad0cee0b0c66482a524062b2c54a813b0a5e0d341ee9122806300a400c846919be11e413a8ce5006204740c08cca8063339429c81e0805f00a42348cdf19a633440fb802d042a0cd43a78cc90f660172016c01900b2351c66b80291a5a1f54036806b005a1be438290df0dee016c00c86af02b634fc0178cfd02c605746a48d05006200dc06d80651a820b540068d4b0702178c1c391a0806f0064679906108f2350a018c0190cea3d9c03d84271a8213040258d4a805f00640d6870b19e500b600c8ddd0dfa01bc0398d1b19e600ec0ad8cfd1a7e026c03e402980b200a412e8d548053097412a801900b200dc3ea86730d4e00b43a8802f1a7e347469d80691bba00a41638d5b0dee1bfc31082eb21ca1da432f91ff00ce084406390ac805f006412a803700b21f5401687511a3a34fc14f8d3a805b004c68e80191a7e092c126868900ae00c401682f5005e30a2018c0190d5e1a9c2e6402d803234fc3308d5b1a3a377437c8705007a00b4018807122ba33d2018c6c300623564261806080e319cc33c86a706f201fc36481d3082500c61b886c31a0e06fc6ac402d803234fc3308d5b0ce619e4344867705960b1c1788d4d1a762a6c0168b0507d21b0c74080710b36169401840579bba1c043e3803d0d1200cc66182211cde02b4276404f8d5a1a2402b804f097501a601e86890cc200cc1668e6f132a08843808c5d0f8e169c277405d89524794670405989ee005a01bc25d19b100be1108b04803b0b24849899480331abc3568019003a099415f401d84de006404386ad0cea022432086af0cf23ecc041801d005e0bbc34482391a7633d468e81270546227c44a84591135006600c8673006e077400b404382e611d4241817f1a0e35446ab853900690066071801904e2010c137825904ca016466c80051a3a07cc02e8d5700d201ae009807880bb00f4238847d08f2178c0268d511aaa353c6ac853f01ae1064683805d01d2039a034c6af0d4e1ab40b081631a0e05b404540438032103c02140598ce61a9c0638084808707ac0928128803300dc00c8016806f19cc35382df12d100661328043003215fc93380372059013623e847908e20132021c01304ca09bc18283070d1234744628042809b35446aa844b1a9d010e2868016806f0c24180835a8057334c66f861b19d1006635786ad057e02c200ac0d1054a0bea009c017008e023c00080150792010c004801900ea004c02c804d006e01a41e5802a80d300041e4804300ea1b3c04786c700fe0b040e7404d8cf21b3c0ee8585009a05d46ab4059847a0052015c5a5185a00b200cc001002a0f2402180190e6e1b3c0ed81e900b200aa01bc3d5006d004e2b281ed0025010e0f28a3e802b0054004c007001100562d2804307360f2c00a804700d648348f040438b4a00543678047011e000403580690d1e010c551921f18b9010e00a804280d32a74583921d187100560478015077a1b3c1958f3d136a0fa403f8410802b01a43678007008e023c04b8095002a16940168c5d11422a8a00ac069008e0004608801511422ae204bc0690d9e001c023808f000200cc04b85a5028a2bea04bc08f0002140c0164095808e01a4411882d0f362084003846b03fe02540168a9f012e2a9c2fb82d9153a416c34786f2812f220403a409580d2208c83a800708d607fc87c85a50a56371455d408f802e001c04780918b4a002200cc0470031023e00b86cf0ce6409c0478063002e001c626869b16e61a646208001162a317c2fa885f0ede468a047c69b002e1a64021808f03ca1efa047c0170d36011c0218673003206540008b0d16d601ac34586a3231a208c41687810f36023c1de8bba811f0f342b782031545020630d800480ff1b2427286c6805b00b45fc407583d206aa016cbf700ea0d345fe85f500022bdc5ff80692376487441486ef00fe00b4332866301b204ec16490a480ff000457b8bfd00ea2ffc90e8a9300d2208434685f50c9619345fd80c31752) (ReplayFast.packedGroup 4 0x4041c0852f023a358200ec0190faa01bc37c87050dee457c0158d17004e457400e40279a2e006435786ad0d1249248ae8cf101b6069c68880ed004e34ac15d829f005d009e1738e81004e34c469b81bb012500ae00c87d500de1bdc02d82c9005600c40198cef19f2036c04190a122be069c68780ed006e34641738e81004e348469381bb1ad100de8298e91069a347c20280548067006c1a6804700a900c603786f90e0a0122015c06f0df21c1437b90a1009206b467781f700360d3402a8405003d0016008801900b2002c3ea802d005219cc33c868904ea01b46aa80050cc20b246ad80310dee1be4382802b1ab21b0c1bb803320ae06b4095880119e900ce35786a70d5a022c0198719070214bc01a402b898600aa019cd0702ba01aa018c059001600643ea86af0d4e1ab437e806f19ea00ec0d6808a8057016c35786a70d5a06d40208d13037e0694683808b20ca00ec297804d0069007e37d81ad19da041c67b401d99e206b467d4011803e006402c800b0faa00b4014801d00220094037888f1cde1c0469980ad228d009601d8039007a33e40d68cee80231a2414e80250026330c56a8010804b1a2401980190faa34cc68b8ddd04421c0462e87c70b4e13c200ec269003d00463448033198600940158995003a1bdc00890a10bf6)) (q (ReplayFast.packedGroup 3 0x159400186730cee09cc23a825f1ab635442af8010801b001403b800b00060034297827308ea097c6ad8d5100230204477400d800a002c2b282730069002e00584830009002e00282731aad000e00182730009000e00b84f71aaa006469f80050d5e1a9c356868908ea120c23d8d51091a355c2f88d4f01c2010c0018d3b002601e446d8cf5035a09ac0458d1d05760a7c010400580da00b402c8029001a34cc002800b04d200cc691400d805a004433080050032016400587d500b600a4134802500de1bdc37f90a10ed2007469c8d29059207dc00d834d00aa30041fa8405002a357c00f800d258a02346b18d0d0392) (q (ReplayFast.packedGroup 2 0x2c00f801c8007000c006401f862a042a009c0170026002200ac01f0021004e2d280148017004c005401f8026008a00ec01300c5006e00990288033004c620401580262c52008c0131555003e0098bc2801b004c10e800b80a210a2003c0070121000e0018544800b409c001c005001a003c00280770016) (ReplayFast.packedGroup 1 0x400980170d9e000c0028007002a0062001c0170012169436780050006003c008852f0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31315 : (runProg 6 (evenMask 217) (s31315,get4 s31315 0) p31315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h78 h80 h84 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,Z7776,(R u1 Z3 1)⟩,⟨(R u1 Z827 1),(R Z4820 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u80 Z1635 80),Z5617,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2522 57),Z6894,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4216 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5219 u120 120),Z1049,Z1049⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5802 u114 114) u115 115),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2961 121),Z7057,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4407,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z5347 u115 115),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z6150,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z7232,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z584 80),(R Z4643 u124 124),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1421,Z5481,Z1421,Z1421⟩,⟨Z2275,Z6742,Z2275,Z2275⟩,⟨Z3591,(R Z7525 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z4861 u106 106),Z882,Z882⟩,⟨(R u1 Z1677 1),(R Z5636 u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2719,Z6920,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),(R Z4246 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R Z5270 u106 106),Z1079,Z1079⟩,⟨Z1923,(R Z5828 u115 115),Z1923,Z1923⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7112,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4446 u114 114),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1256,(R Z5388 u124 124),Z1256,Z1256⟩,⟨(R u46 Z2143 46),Z6378,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3420,Z7267,Z3420,Z3420⟩⟩,⟨⟨Z644,(R (R Z4682 u114 114) u120 120),Z644,Z644⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5501 u115 115) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6767,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3632,(R Z7594 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3955 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z4883 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5759 u106 106) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2770 u125 125),(R Z6982 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4304 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,(R Z5290 u124 124),Z1127,Z1127⟩,⟨(R u7 Z1984 7),(R (R Z5858 u114 114) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z3256 127),(R Z7136 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z517,(R (R Z4572 u106 106) u115 115),Z517,Z517⟩,⟨Z1316,(R Z5412 u120 120),Z1316,Z1316⟩,⟨Z2212,Z6498,Z2212,Z2212⟩,⟨Z3489,Z7324,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),Z4770,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R (R Z5548 u106 106) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2432,(R Z6819 u28 28),Z2432,Z2432⟩,⟨Z3690,Z7654,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4026 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5198 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1796 100),(R (R Z5779 u106 106) u115 115),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2888,Z7023,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4357 u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1165 71),(R Z5321 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z6006,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3324,Z7187,Z3324,Z3324⟩⟩,⟨⟨Z555,(R Z4615 u124 124),Z555,Z555⟩,⟨Z1369,(R Z5440 u120 120),Z1369,Z1369⟩,⟨Z2240,Z6698,Z2240,Z2240⟩,⟨Z3545,(R Z7358 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4792,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u127 Z1583 127),(R Z5570 u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2485,Z6863,Z2485,Z2485⟩,⟨Z3756,(R Z7734 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,Z7823,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4824 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,Z5621,Z1641,Z1641⟩,⟨(R u121 Z2551 121),Z6898,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4223,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,Z5227,Z1056,Z1056⟩,⟨(R Z1893 u38 38),(R (R Z5808 u115 115) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7063,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z440,(R Z4416 u124 124),Z440,Z440⟩,⟨(R u84 Z1220 84),(R Z5374 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2099 57),Z6214,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,Z7243,Z3376,Z3376⟩⟩,⟨⟨Z596,(R Z4651 u114 114),Z596,Z596⟩,⟨Z1426,(R Z5485 u120 120),Z1426,Z1426⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,⟨Z3609,(R Z7568 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R Z4865 u106 106) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),(R (R Z5641 u114 114) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6931,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4273 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5274 u106 106) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R Z5833 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z3201 126),Z7122,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4462 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),Z5393,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6398,Z2151,Z2151⟩,⟨Z3427,Z7277,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4694 u115 115),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1485,(R Z5511 u106 106),Z1485,Z1485⟩,⟨Z2401,Z6774,Z2401,Z2401⟩,⟨Z3642,Z7614,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3988,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z4887 u124 124),Z943,Z943⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5764 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6988,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4318,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5295 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z5954,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7153,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z523,(R (R Z4583 u106 106) u124 124),Z523,Z523⟩,⟨Z1339,(R Z5421 u106 106),Z1339,Z1339⟩,⟨Z2222,Z6518,Z2222,Z2222⟩,⟨Z3501,Z7331,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4776,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5554 u115 115),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2438,(R Z6829 u28 28),Z2438,Z2438⟩,⟨Z3703,Z7675,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4034,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5203 u115 115),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5784 u106 106) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u57 Z2939 57),Z7039,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4370,Z387,Z387⟩,⟨(R u71 Z1172 71),Z5327,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2050,Z6026,Z2050,Z2050⟩,⟨Z3328,Z7209,Z3328,Z3328⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4623,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1375,(R Z5466 u106 106),Z1375,Z1375⟩,⟨Z2245,Z6715,Z2245,Z2245⟩,⟨Z3550,Z7383,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4796 u120 120),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u127 Z1592 127),(R (R Z5578 u115 115) u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u80 Z2490 80),Z6871,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3775,(R Z7742 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4831,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u80 Z1651 80),(R Z5626 u114 114),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6905,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4231 u114 114),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1067,(R Z5233 u124 124),Z1067,Z1067⟩,⟨Z1897,(R Z5817 u114 114),Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z7089,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z454,Z4433,Z454,Z454⟩,⟨Z1235,(R Z5378 u106 106),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6242,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z621 u14 14),Z4660,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1437 84),Z5490,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2304 46),Z6756,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3614,Z7582,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z4871 u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1700 65),(R Z5647 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2749,Z6964,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z318 71),Z4282,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1109,Z5281,Z1109,Z1109⟩,⟨(R u102 Z1969 102),(R (R Z5840 u114 114) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z3208 126),Z7127,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,(R Z4558 u106 106),Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5398 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z6426,Z2191,Z2191⟩,⟨Z3437,Z7284,Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z4703 u115 115) u124 124),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R Z1497 u125 125),Z5517,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2423,Z6800,Z2423,Z2423⟩,⟨Z3649,Z7637,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z4894 u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1779,(R (R Z5769 u106 106) u115 115),Z1779,Z1779⟩,⟨Z2832,(R Z6995 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z337 7),Z4338,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5305 u115 115) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5974,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7162,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z540,Z4594,Z540,Z540⟩,⟨Z1355,Z5427,Z1355,Z1355⟩,⟨Z2228,(R Z6542 u28 28),Z2228,Z2228⟩,⟨Z3517,Z7338,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R Z4781 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1559,(R Z5560 u114 114),Z1559,Z1559⟩,⟨(R u127 Z2443 127),Z6838,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3716,(R Z7691 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4191,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5209,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5791 u115 115),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7043 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),Z4386,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1191,(R Z5335 u115 115),Z1191,Z1191⟩,⟨(R (R Z2056 u36 36) u38 38),Z6050,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3337,(R Z7217 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z575,(R Z4630 u115 115),Z575,Z575⟩,⟨Z1384,(R (R Z5470 u106 106) u120 120),Z1384,Z1384⟩,⟨Z2252,Z6725,Z2252,Z2252⟩,⟨Z3564,(R Z7491 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z804 80),Z4804,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u127 Z1598 127),(R Z5608 u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2501 u110 110),Z6885,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3783,(R Z7750 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z4835 u120 120),Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5632 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z6912,Z2629,Z2629⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4239,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1074,Z5243,Z1074,Z1074⟩,⟨(R u102 Z1902 102),(R Z5821 u124 124),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7101,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4439,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),Z5383,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6354,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,(R Z7254 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4674 u114 114) u115 115),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1461,(R Z5495 u114 114),Z1461,Z1461⟩,⟨Z2336,Z6760,Z2336,Z2336⟩,⟨Z3618,(R Z7590 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u114 114),Z4876,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1706,(R (R Z5755 u106 106) u114 114),Z1706,Z1706⟩,⟨Z2761,Z6976,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),Z4298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1123,(R Z5286 u114 114),Z1123,Z1123⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5848 u124 124),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u127 Z3246 127),(R Z7131 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z503,(R (R Z4566 u106 106) u114 114),Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5403 u114 114) u115 115),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6446,Z2198,Z2198⟩,⟨Z3445,Z7314,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R Z4716 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1533 126),(R Z5544 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2428,Z6812,Z2428,Z2428⟩,⟨Z3665,(R Z7645 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z4014,Z88,Z88⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4899 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1789 u36 36),(R (R (R Z5774 u106 106) u114 114) u115 115),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2851 u63 63),(R Z7000 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4350 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5317 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R Z5990 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,Z7177,Z3319,Z3319⟩⟩,⟨⟨Z545,(R Z4604 u115 115),Z545,Z545⟩,⟨(R Z1363 u28 28),Z5435,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2236,(R Z6558 u28 28),Z2236,Z2236⟩,⟨Z3524,Z7347,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4786,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R Z1579 u63 63),(R Z5566 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2454,(R Z6844 u28 28),Z2454,Z2454⟩,⟨Z3732,Z7699,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z194,Z4202,Z194,Z194⟩,⟨Z1032,Z5215,Z1032,Z1032⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5797 u115 115),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2953 121),Z7052,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4398 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,Z5343,Z1202,Z1202⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6114,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3352,Z7222,Z3352,Z3352⟩⟩,⟨⟨Z580,Z4635,Z580,Z580⟩,⟨Z1390,(R Z5476 u115 115),Z1390,Z1390⟩,⟨Z2261,Z6732,Z2261,Z2261⟩,⟨Z3572,Z7508,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z4811 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5612 u106 106) u115 115),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6890,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3803,(R Z7756 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3820,Z7783,(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z4821 u115 115),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1637,Z5618,Z1637,Z1637⟩,⟨(R u57 Z2524 57),Z6895,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4218,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5220 u124 124),Z1051,Z1051⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5803 u114 114),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2962 121),(R Z7058 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4410 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,Z5348,Z1210,Z1210⟩,⟨(R u57 Z2091 57),Z6166,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3372,Z7234,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z585 80),(R Z4644 u124 124),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u84 Z1422 84),(R Z5482 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u100 Z2277 100),Z6747,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3593,(R Z7527 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R (R Z4862 u106 106) u114 114),Z883,Z883⟩,⟨(R u1 Z1678 1),(R (R Z5638 u114 114) u115 115),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2732,Z6921,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z308 7),(R Z4248 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R (R Z5271 u106 106) u114 114),Z1082,Z1082⟩,⟨(R u102 Z1951 102),(R (R Z5829 u115 115) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7113,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z469,(R Z4450 u115 115),Z469,Z469⟩,⟨(R u121 Z1265 121),Z5390,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,Z6382,Z2145,Z2145⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨Z651,(R (R Z4683 u114 114) u120 120),Z651,Z651⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5503 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6768,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3633,(R Z7596 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3967 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z4884 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5761 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2771 u125 125),Z6984,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4306 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1128,(R Z5292 u114 114),Z1128,Z1128⟩,⟨(R u7 Z1986 7),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3257 127),Z7139,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z518,(R Z4576 u106 106),Z518,Z518⟩,⟨Z1328,(R Z5413 u124 124),Z1328,Z1328⟩,⟨Z2213,Z6502,Z2213,Z2213⟩,⟨Z3491,Z7326,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4771,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5549 u106 106) u124 124),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u127 Z2433 127),Z6822,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3691,Z7667,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4028 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5199,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1817 u115 115),(R (R (R Z5780 u106 106) u115 115) u120 120),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7024,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4358 u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1167 71),(R Z5322 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z6010,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,Z7203,Z3325,Z3325⟩⟩,⟨⟨Z561,(R Z4616 u124 124),Z561,Z561⟩,⟨Z1370,(R Z5441 u124 124),Z1370,Z1370⟩,⟨Z2241,Z6706,Z2241,Z2241⟩,⟨Z3546,(R Z7359 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z4793 u114 114),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u127 Z1586 127),(R (R Z5572 u114 114) u115 115),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u80 Z2487 80),Z6865,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3757,(R Z7735 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,Z7827,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z4828 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1642 80),(R Z5622 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6900,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨Z247,Z4224,Z247,Z247⟩,⟨Z1058,Z5228,Z1058,Z1058⟩,⟨(R Z1894 u38 38),(R (R Z5809 u115 115) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3018,Z7067,Z3018,Z3018⟩⟩,⟨⟨Z443,(R Z4430 u106 106),Z443,Z443⟩,⟨Z1222,(R Z5375 u106 106),Z1222,Z1222⟩,⟨(R u57 Z2100 57),Z6218,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,Z7244,Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4654 u115 115),Z599,Z599⟩,⟨(R u84 Z1428 84),(R Z5486 u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2297 46),Z6752,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3610,Z7572,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z888 u20 20),(R (R Z4866 u106 106) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5643 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6953,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4274 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5275 u106 106) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1960 102),(R (R Z5835 u120 120) u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z3203 126),Z7123,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z480,(R Z4464 u124 124),Z480,Z480⟩,⟨(R u121 Z1274 121),(R Z5394 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2154 46),Z6402,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3428,Z7278,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z683 78),(R Z4695 u115 115),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1487,Z5514,Z1487,Z1487⟩,⟨Z2402,Z6775,Z2402,Z2402⟩,⟨Z3644,Z7615,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R (R Z4889 u114 114) u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,(R (R Z5765 u106 106) u120 120),Z1765,Z1765⟩,⟨Z2825,Z6991,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R Z4330 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z5296 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5958,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7158,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z526,(R (R Z4584 u106 106) u124 124),Z526,Z526⟩,⟨Z1340,Z5422,Z1340,Z1340⟩,⟨Z2224,Z6522,Z2224,Z2224⟩,⟨Z3503,Z7332,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),Z4777,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨(R u127 Z2439 127),Z6833,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3707,Z7677,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4036,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5205 u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u100 Z1849 100),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2941 57),Z7040,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4382 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5330 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6030,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3331,Z7211,Z3331,Z3331⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4624,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1376,(R (R Z5467 u106 106) u114 114),Z1376,Z1376⟩,⟨Z2246,Z6718,Z2246,Z2246⟩,⟨Z3551,Z7384,Z3551,Z3551⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4797 u124 124),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u127 Z1594 127),(R (R Z5579 u115 115) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u80 Z2498 80),Z6873,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3776,(R Z7744 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4832 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u80 Z1652 80),Z5628,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6906,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4234 u115 115),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1070,(R Z5237 u106 106),Z1070,Z1070⟩,⟨(R u102 Z1898 102),(R Z5818 u115 115),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z3032 57),Z7092,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z455,Z4434,Z455,Z455⟩,⟨(R u57 Z1239 57),(R (R Z5379 u106 106) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z6254 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,(R Z7251 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4662 u120 120),Z625,Z625⟩,⟨(R Z1443 u124 124),(R Z5491 u120 120),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,⟨Z3615,Z7584,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z4872,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1701 65),(R Z5648 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2751,Z6965,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z319 71),Z4283,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,(R Z5282 u120 120),Z1112,Z1112⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5841 u114 114) u124 124),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7128 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z497,(R Z4560 u106 106),Z497,Z497⟩,⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6430,Z2194,Z2194⟩,⟨Z3439,Z7286,Z3439,Z3439⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4711 u120 120),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1498 u125 125),(R Z5518 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2425 u63 63),Z6807,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3651,Z7639,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R (R Z4895 u115 115) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1782,(R Z5770 u106 106),Z1782,Z1782⟩,⟨Z2837,(R Z6996 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),Z4342,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5307 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z5978,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3306 126),Z7166,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z541,(R Z4598 u114 114),Z541,Z541⟩,⟨Z1358,(R Z5428 u120 120),Z1358,Z1358⟩,⟨Z2232,(R Z6546 u28 28),Z2232,Z2232⟩,⟨Z3519,Z7339,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R Z4782 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1565,Z5562,Z1565,Z1565⟩,⟨(R u127 Z2444 127),(R Z6841 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3724,(R Z7692 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4194,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5212 u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u100 Z1853 100),(R Z5793 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2949 121),Z7045,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4391,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,Z5336,Z1196,Z1196⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6058,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3339,Z7219,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z577 80),(R Z4631 u115 115),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1386,(R (R Z5471 u106 106) u124 124),Z1386,Z1386⟩,⟨Z2254,Z6726,Z2254,Z2254⟩,⟨Z3566,Z7495,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z809 80),Z4806,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1600,(R Z5609 u106 106),Z1600,Z1600⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,⟨Z3784,(R Z7751 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,(R Z4836 u124 124),Z869,Z869⟩,⟨(R u1 Z1666 1),(R Z5633 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6913,Z2632,Z2632⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4240,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1075,(R Z5245 u124 124),Z1075,Z1075⟩,⟨(R u102 Z1903 102),(R (R Z5823 u114 114) u115 115),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7104,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z462 u14 14),Z4442,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1250 57),(R Z5384 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2131 u106 106),Z6358,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3413,(R Z7256 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4675 u114 114) u115 115),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1464,(R (R Z5496 u114 114) u120 120),Z1464,Z1464⟩,⟨(R (R Z2342 u110 110) u125 125),Z6763,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3619,(R Z7591 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3923,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z4877 u114 114),Z917,Z917⟩,⟨Z1712,(R (R Z5756 u106 106) u115 115),Z1712,Z1712⟩,⟨(R Z2766 u125 125),Z6977,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4300,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,(R Z5287 u115 115),Z1124,Z1124⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5850 u120 120) u124 124),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u127 Z3247 127),(R Z7132 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z505,(R (R Z4568 u106 106) u114 114),Z505,Z505⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5405 u114 114) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2200,(R Z6454 u28 28),Z2200,Z2200⟩,⟨Z3446,Z7319,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4722 u120 120) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),(R (R Z5545 u106 106) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,Z6814,Z2429,Z2429⟩,⟨Z3666,(R Z7646 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z4901 u120 120) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1791,(R (R Z5775 u106 106) u114 114),Z1791,Z1791⟩,⟨(R u127 Z2865 127),Z7003,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4351 u115 115),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1158 71),Z5318,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z5994,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R Z7178 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z546,Z4607,Z546,Z546⟩,⟨(R Z1364 u28 28),Z5436,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2237,(R Z6566 u28 28),Z2237,Z2237⟩,⟨Z3528,Z7349,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4789 u106 106),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1580,(R Z5567 u115 115),Z1580,Z1580⟩,⟨Z2459,(R Z6847 u28 28),Z2459,Z2459⟩,⟨Z3735,Z7701,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4213 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5216 u114 114),Z1044,Z1044⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5798,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2955 121),Z7054,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4402 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5344,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2074 100),Z6118,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3353,Z7223,Z3353,Z3353⟩⟩,⟨⟨Z581,(R Z4638 u120 120),Z581,Z581⟩,⟨Z1391,Z5477,Z1391,Z1391⟩,⟨(R Z2264 u36 36),Z6736,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3574,Z7516,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z819 1),(R Z4816 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5613 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6891 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3805,(R Z7759 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3822,Z7784,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4822,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1638 80),(R Z5619 u114 114),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2525 57),Z6896,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4221,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,(R Z5225 u106 106),Z1053,Z1053⟩,⟨(R u100 Z1866 100),(R (R Z5804 u114 114) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2963 121),Z7060,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4412 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),(R Z5350 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2095 57),Z6190,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z7240,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z589 80),(R Z4649 u114 114),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1423,(R Z5483 u115 115),Z1423,Z1423⟩,⟨(R u100 Z2286 100),Z6748,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3594,Z7533,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z884,(R (R Z4863 u106 106) u115 115),Z884,Z884⟩,⟨Z1680,(R Z5639 u114 114),Z1680,Z1680⟩,⟨Z2735,Z6926,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z309 7),Z4254,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R (R Z5272 u106 106) u115 115),Z1088,Z1088⟩,⟨(R u102 Z1953 102),(R (R Z5830 u115 115) u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7117,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4454,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R Z5391 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2147 46),Z6386,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z4686 u114 114) u124 124),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1474,(R Z5504 u124 124),Z1474,Z1474⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6771,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3635,Z7599,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3982,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z4885,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1736 u36 36),(R (R Z5762 u106 106) u114 114),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6986,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4308 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5293 u115 115),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R (R Z5863 u115 115) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7145,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z519,(R (R Z4578 u106 106) u120 120),Z519,Z519⟩,⟨Z1336,(R (R Z5415 u120 120) u124 124),Z1336,Z1336⟩,⟨Z2219,Z6506,Z2219,Z2219⟩,⟨Z3498,Z7327,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4774 u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 Z1544 126),Z5552,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2435 127),Z6823,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3694,Z7673,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5200,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u100 Z1845 100),(R (R (R Z5781 u106 106) u115 115) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7026,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4362 u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1169 71),Z5323,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z6014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4621,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1372,(R Z5464 u106 106),Z1372,Z1372⟩,⟨Z2242,Z6713,Z2242,Z2242⟩,⟨Z3547,Z7364,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4794 u115 115),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u127 Z1588 127),(R Z5573 u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2488,Z6869,Z2488,Z2488⟩,⟨Z3762,(R Z7737 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4829,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1646 80),(R Z5623 u124 124),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2570,Z6903,Z2570,Z2570⟩⟩,⟨⟨(R Z268 u14 14),Z4228,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1062,Z5231,Z1062,Z1062⟩,⟨(R Z1895 u38 38),(R Z5812 u124 124),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3020 57),(R Z7085 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z444,(R Z4431 u106 106),Z444,Z444⟩,⟨(R u84 Z1225 84),(R (R Z5376 u106 106) u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2102 57),Z6230,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3380,Z7247,Z3380,Z3380⟩⟩,⟨⟨Z615,(R Z4655 u115 115),Z615,Z615⟩,⟨(R u84 Z1431 84),(R Z5488 u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2300 46),Z6753,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3611,Z7574,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4869,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),(R (R Z5644 u115 115) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6955,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4275 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5278,Z1103,Z1103⟩,⟨(R u102 Z1963 102),(R (R Z5838 u114 114) u115 115),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z3204 126),Z7124,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4554 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1276 121),(R Z5395 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),Z6406,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3430,Z7279,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z4698 u115 115) u120 120),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R Z1495 u125 125),(R Z5515 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2408,Z6778,Z2408,Z2408⟩,⟨Z3645,Z7624,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3992,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z4890 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1776,(R (R Z5766 u106 106) u124 124),Z1776,Z1776⟩,⟨Z2826,(R Z6992 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z334,(R Z4332 u106 106),Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z5299 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5962,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7159,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z529,Z4590,Z529,Z529⟩,⟨Z1341,Z5424,Z1341,Z1341⟩,⟨Z2225,(R Z6534 u28 28),Z2225,Z2225⟩,⟨Z3505,Z7335,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R Z4778 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,(R Z5556 u120 120),Z1554,Z1554⟩,⟨Z2440,Z6834,Z2440,Z2440⟩,⟨Z3708,(R Z7689 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4038 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1013 84),(R Z5206 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5789,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u57 Z2946 57),Z7041,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4383 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5331,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6034,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3333,Z7214,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z573 80),(R Z4626 u114 114),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1377,(R (R Z5468 u106 106) u115 115),Z1377,Z1377⟩,⟨Z2248,Z6719,Z2248,Z2248⟩,⟨Z3555,Z7387,Z3555,Z3555⟩⟩,⟨⟨(R u80 Z802 80),Z4800,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u127 Z1595 127),(R Z5581 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u80 Z2499 80),Z6878,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3778,(R Z7748 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4833 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1654,(R Z5629 u120 120),Z1654,Z1654⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6907 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4236 u115 115),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1072,Z5239,Z1072,Z1072⟩,⟨(R u102 Z1899 102),Z5819,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,Z4435,Z456,Z456⟩,⟨(R u57 Z1242 57),(R (R Z5380 u106 106) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6270,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,(R Z7252 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z628 78),(R Z4666 u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1447,(R Z5492 u124 124),Z1447,Z1447⟩,⟨(R Z2321 u61 61),Z6758,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3616,(R Z7588 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R Z4873 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z5753 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z6968,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),Z4284,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5283 u124 124),Z1114,Z1114⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5845 u115 115) u124 124),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u127 Z3242 127),(R Z7129 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z499,(R Z4562 u106 106),Z499,Z499⟩,⟨Z1288,(R Z5400 u120 120),Z1288,Z1288⟩,⟨Z2196,Z6434,Z2196,Z2196⟩,⟨Z3441,Z7289,Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z4712 u120 120),Z705,Z705⟩,⟨(R Z1499 u125 125),(R Z5542 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2426 u63 63),(R Z6808 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3661,(R Z7643 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4896 u115 115) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1787 u36 36),(R (R Z5771 u106 106) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2838,(R Z6997 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),Z4344,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5310 u120 120) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z5982,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,Z7175,Z3317,Z3317⟩⟩,⟨⟨Z543,(R Z4602 u115 115),Z543,Z543⟩,⟨Z1361,(R Z5433 u106 106),Z1361,Z1361⟩,⟨Z2233,(R Z6550 u28 28),Z2233,Z2233⟩,⟨Z3521,Z7342,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),Z4784,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1574,(R Z5563 u120 120),Z1574,Z1574⟩,⟨(R u127 Z2446 127),(R Z6842 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3725,(R Z7693 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4198,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1017 84),Z5213,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5794 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2951 121),Z7047,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4394,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,(R Z5337 u120 120),Z1197,Z1197⟩,⟨(R u100 Z2061 100),(R Z6062 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3341,Z7220,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z578 80),(R Z4632 u115 115),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1388,Z5473,Z1388,Z1388⟩,⟨Z2255,Z6730,Z2255,Z2255⟩,⟨Z3568,(R Z7502 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z4807 u114 114),Z811,Z811⟩,⟨Z1606,(R Z5610 u106 106),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3787,(R Z7754 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z871,(R Z4859 u106 106),Z871,Z871⟩,⟨(R u1 Z1668 1),Z5634,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2634 u52 52),Z6916,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4242 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z5268 u106 106),Z1076,Z1076⟩,⟨(R u102 Z1905 102),(R (R Z5825 u114 114) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z3060 121),Z7107,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z464,Z4443,Z464,Z464⟩,⟨(R u57 Z1251 57),Z5386,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2140,(R Z6362 u28 28),Z2140,Z2140⟩,⟨Z3415,Z7259,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z635 78),(R Z4678 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5497 u114 114) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6765,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3620,(R Z7592 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3935 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z4880 u120 120),Z932,Z932⟩,⟨Z1720,(R Z5757 u106 106),Z1720,Z1720⟩,⟨(R Z2767 u125 125),Z6978,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4301 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,Z5288,Z1125,Z1125⟩,⟨Z1977,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1977,Z1977⟩,⟨(R u127 Z3254 127),(R Z7133 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z514,(R (R Z4570 u106 106) u115 115),Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5408 u115 115),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2204,Z6478,Z2204,Z2204⟩,⟨Z3447,Z7321,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),Z4768,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5546 u106 106) u115 115),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u127 Z2430 127),Z6815,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3670,(R Z7648 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5193,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u100 Z1792 100),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u127 Z2866 127),Z7016,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4354,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5319,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z5998,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,Z7182,Z3321,Z3321⟩⟩,⟨⟨Z548,(R Z4610 u120 120),Z548,Z548⟩,⟨(R Z1365 u28 28),(R Z5438 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2238,Z6586,Z2238,Z2238⟩,⟨Z3531,Z7352,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z791 80),Z4790,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1581,Z5568,Z1581,Z1581⟩,⟨(R u46 Z2465 46),Z6850,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3753,Z7712,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4214 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5217 u115 115),Z1046,Z1046⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5799 u120 120),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2956 121),Z7055,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4403 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5345,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨Z3355,Z7227,Z3355,Z3355⟩⟩,⟨⟨Z582,(R Z4640 u120 120),Z582,Z582⟩,⟨Z1392,(R Z5478 u120 120),Z1392,Z1392⟩,⟨(R Z2266 u36 36),Z6737,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3579,Z7518,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),Z4817,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5614 u106 106) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6892,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3806,(R Z7760 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7786,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4823 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1640 80),(R Z5620 u115 115),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2550 121),Z6897,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4222,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z5226,Z1054,Z1054⟩,⟨Z1871,(R Z5807 u115 115),Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u125 125),Z7062,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z436,(R Z4414 u124 124),Z436,Z436⟩,⟨(R u84 Z1219 84),(R Z5373 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2097 57),(R Z6194 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,Z7242,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z591 80),(R Z4650 u114 114),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u84 Z1425 84),Z5484,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6750,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3596,Z7548,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R Z4864 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1689 65),(R (R Z5640 u114 114) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6927,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4262,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5273 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),(R Z5832 u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z3200 126),(R Z7118 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4458 u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1270 121),(R Z5392 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2149 46),Z6390,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3425,Z7275,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4688 u114 114) u124 124),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1484,(R (R Z5506 u120 120) u124 124),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6773,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3641,Z7613,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),(R Z4886 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 (R u100 Z1739 100) 102),(R (R Z5763 u106 106) u115 115),(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,⟨(R u126 Z2807 126),Z6987,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4314,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7146,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z522,(R (R Z4582 u106 106) u124 124),Z522,Z522⟩,⟨Z1337,Z5418,Z1337,Z1337⟩,⟨Z2220,Z6514,Z2220,Z2220⟩,⟨Z3500,Z7328,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4775,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5553 u114 114),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u127 Z2437 127),Z6824,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3696,Z7674,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4032 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z5201,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1846 100),(R (R Z5783 u106 106) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7037,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4364 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z5324 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z6018,Z2030,Z2030⟩,⟨Z3327,(R Z7205 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z570 u28 28),Z4622,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1373,(R Z5465 u106 106),Z1373,Z1373⟩,⟨Z2243,Z6714,Z2243,Z2243⟩,⟨Z3548,Z7376,Z3548,Z3548⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4795,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u127 Z1589 127),(R (R Z5575 u114 114) u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u80 Z2489 80),Z6870,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3763,(R Z7738 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4830,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1649 80),Z5625,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6904,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4230 u114 114),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1064,(R Z5232 u120 120),Z1064,Z1064⟩,⟨(R Z1896 u38 38),(R (R Z5814 u120 120) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u57 Z3021 57),Z7088,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z450,(R Z4432 u106 106),Z450,Z450⟩,⟨(R Z1232 u120 120),(R (R Z5377 u106 106) u115 115),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2105,Z6238,Z2105,Z2105⟩,⟨Z3382,(R Z7248 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z620 u14 14),Z4659,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1434 84),(R Z5489 u115 115),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2302 46),(R Z6754 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3613,(R Z7578 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R Z4870 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),(R (R Z5645 u115 115) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2748,(R Z6961 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z317 7),Z4278,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5279 u114 114),Z1105,Z1105⟩,⟨(R u102 Z1966 102),(R Z5839 u114 114),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z3206 126),Z7125,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4556 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1277 121),(R Z5397 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z6410 u28 28),Z2189,Z2189⟩,⟨Z3433,Z7280,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z4702 u115 115) u124 124),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R Z1496 u125 125),(R Z5516 u115 115),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2412,Z6799,Z2412,Z2412⟩,⟨Z3647,Z7627,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3994,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z969 u115 115),(R (R Z4891 u114 114) u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1777,(R (R Z5768 u106 106) u114 114),Z1777,Z1777⟩,⟨Z2831,(R Z6994 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z335 7),Z4334,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5301 u114 114) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5966,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7160,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z538,Z4592,Z538,Z538⟩,⟨Z1352,(R Z5425 u114 114),Z1352,Z1352⟩,⟨Z2226,(R Z6538 u28 28),Z2226,Z2226⟩,⟨Z3506,Z7337,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),Z4780,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1558,Z5559,Z1558,Z1558⟩,⟨(R u127 Z2441 127),Z6835,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3713,(R Z7690 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4042 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5208,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u100 Z1851 100),(R Z5790 u114 114),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2947 57),Z7042,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4384 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,Z5333,Z1182,Z1182⟩,⟨(R Z2055 u36 36),Z6046,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3335,Z7216,Z3335,Z3335⟩⟩,⟨⟨Z574,(R Z4628 u114 114),Z574,Z574⟩,⟨Z1379,(R Z5469 u106 106),Z1379,Z1379⟩,⟨Z2249,Z6720,Z2249,Z2249⟩,⟨Z3563,Z7391,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z803 80),(R Z4803 u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u127 Z1597 127),(R Z5582 u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u80 Z2500 80),Z6884,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3780,(R Z7749 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z4834,Z859,Z859⟩,⟨Z1659,(R Z5630 u124 124),Z1659,Z1659⟩,⟨Z2626,Z6911,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z289 102),Z4238,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1073,Z5240,Z1073,Z1073⟩,⟨(R u102 Z1900 102),(R Z5820 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3034 57),Z7100,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z460,Z4438,Z460,Z460⟩,⟨(R u57 Z1244 57),Z5382,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,(R Z7253 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z629 78),(R Z4668 u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1458,(R (R Z5494 u114 114) u115 115),Z1458,Z1458⟩,⟨Z2334,Z6759,Z2334,Z2334⟩,⟨Z3617,(R Z7589 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3895,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R Z4874 u124 124),Z907,Z907⟩,⟨(R u65 Z1704 65),(R Z5754 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,(R Z6972 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z322 71),Z4286,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z5285,Z1121,Z1121⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5847 u120 120),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u127 Z3245 127),(R Z7130 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z500,(R Z4564 u106 106),Z500,Z500⟩,⟨Z1296,(R Z5401 u124 124),Z1296,Z1296⟩,⟨Z2197,Z6438,Z2197,Z2197⟩,⟨Z3443,(R Z7310 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z4714 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1530 126),(R Z5543 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2427 u63 63),Z6811,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3663,(R Z7644 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4012 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z4898 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1788 u36 36),(R (R Z5772 u106 106) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2849 u63 63),(R Z6998 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4346 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5314,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z5986,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,Z7176,Z3318,Z3318⟩⟩,⟨⟨Z544,(R Z4603 u115 115),Z544,Z544⟩,⟨(R Z1362 u28 28),Z5434,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2235,(R Z6554 u28 28),Z2235,Z2235⟩,⟨Z3522,Z7345,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4785,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R Z1578 u63 63),(R Z5564 u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2449,(R Z6843 u28 28),Z2449,Z2449⟩,⟨Z3729,(R Z7696 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4199,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,Z5214,Z1023,Z1023⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5796 u114 114),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2952 121),Z7049,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4396,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R Z5342 u106 106),Z1198,Z1198⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6066,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z579 80),Z4634,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1389,Z5474,Z1389,Z1389⟩,⟨Z2258,Z6731,Z2258,Z2258⟩,⟨Z3570,Z7506,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),Z4809,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5611 u106 106) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6889,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3789,(R Z7755 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z4860 u106 106),Z873,Z873⟩,⟨(R u1 Z1672 1),(R Z5635 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z6919,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4244 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5269 u106 106),Z1077,Z1077⟩,⟨Z1914,(R (R Z5826 u114 114) u124 124),Z1914,Z1914⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7108 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z465 u14 14),Z4444,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5387 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2141 46),Z6366,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3417,Z7261,Z3417,Z3417⟩⟩,⟨⟨Z641,(R Z4679 u114 114),Z641,Z641⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5500 u115 115) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6766,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3627,(R Z7593 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z4881 u124 124),Z935,Z935⟩,⟨Z1732,(R (R Z5758 u106 106) u120 120),Z1732,Z1732⟩,⟨(R Z2769 u125 125),Z6981,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4303 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1126,(R Z5289 u120 120),Z1126,Z1126⟩,⟨(R u7 Z1981 7),(R (R Z5857 u114 114) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z3255 127),(R Z7134 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z515,(R (R Z4571 u106 106) u115 115),Z515,Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5410 u115 115) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z6494 u28 28),Z2207,Z2207⟩,⟨Z3488,(R Z7322 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),Z4769,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),(R Z5547 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2431,Z6818,Z2431,Z2431⟩,⟨Z3689,(R Z7651 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5194,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u100 Z1793 100),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2874 u115 115) u120 120),Z7022,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4356,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5320,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z6002,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3323,Z7183,Z3323,Z3323⟩⟩,⟨⟨Z550,(R Z4614 u124 124),Z550,Z550⟩,⟨(R Z1366 u28 28),Z5439,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2239,Z6598,Z2239,Z2239⟩,⟨Z3534,(R Z7356 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z794 80),Z4791,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1582,(R Z5569 u120 120),Z1582,Z1582⟩,⟨(R (R Z2479 u16 16) u64 64),Z6857,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3754,Z7714,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4215 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,Z5218,Z1047,Z1047⟩,⟨(R u100 Z1862 100),(R Z5800 u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2957 121),Z7056,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4406,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5346 u114 114),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2086 57),(R Z6130 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z7230,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z583 80),(R Z4642 u124 124),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1393,(R Z5479 u124 124),Z1393,Z1393⟩,⟨(R u100 Z2273 100),(R Z6738 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3589,(R Z7522 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z825 1),Z4819,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1633,(R (R Z5615 u106 106) u124 124),Z1633,Z1633⟩,⟨(R u57 Z2521 57),Z6893,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3809,(R Z7765 u28 28),Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31315 ok31315)
