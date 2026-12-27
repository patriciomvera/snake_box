import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s39803 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 8560145011103226118156) (lf 90117)) (node (lf 55528894341157) (lf 1116992772475125814) (lf 7674674288259443916838) (lf 55528894341157)) (node (lf 55531042086981) (lf 954857684640268332) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 1103483073708097556) (lf 15101321425) (lf 15101321425))) (node (node (lf 1138699) (lf 3473749) (lf 8560036929110215540756) (lf 1138699)) (node (lf 26941055131661) (lf 1035944471588290644) (lf 8560289160376162697290) (lf 26941055131661)) (node (lf 129207314768067) (lf 8634058110177997701172) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076843046387410583718) (lf 1103503967784779846) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013723795) (lf 10201653259) (lf 7231862349700968775702) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1035922482496585772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206673) (lf 9150548933142830039098) (lf 15101206673) (lf 15101206673)) (node (lf 811091) (lf 891787497707929608) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 1116978477548142599) (lf 7453313352777456877594) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 7527082315773431414812) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711950489) (lf 9150593983432754987092) (lf 16711950489) (lf 16711950489)) (node (lf 3350935) (lf 6789068428839538032652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3522869) (lf 6051207677487115059220) (lf 1138823)) (node (lf 56628540203047) (lf 1116994970222805003) (lf 7305766430581369323562) (lf 56628540203047)) (node (lf 47833655337027) (lf 9150539918246993887276) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007363) (lf 1103509462121775126) (lf 15504007363) (lf 15504007363))) (node (node (lf 112709673787525) (lf 3244383) (lf 7231952420594004721684) (lf 112709673787525)) (node (lf 3288719403) (lf 1008926172627337306) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301387) (lf 918834384642572342) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712016101) (lf 6789032397843495747592) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108257235077) (lf 98966248185908) (lf 7305739397988488773654) (lf 117108257235077)) (node (lf 101717107859607) (lf 1116992773347541046) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 1117004865827602504) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 7674593206973476683784) (lf 2007269) (lf 2007269))) (node (node (lf 103914386137229) (lf 1008900883859898412) (lf 909818389160312864) (lf 103914386137229)) (node (lf 1432179320012849182) (lf 8264979100320919928860) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 121510733373595) (lf 9150612001129799385178) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 7231799293808627335180) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 693635709696950292) (lf 1409392645)) (node (lf 15637880997) (lf 125353386082376) (lf 1044946171204288560) (lf 15637880997)) (node (lf 8486466157489704943750) (lf 8264961099116549947444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099005867797004484) (lf 1103489671851704356) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 9961593105864873558022) (lf 3309929) (lf 8781532965983954173972) (lf 9961593105864873558022)) (node (lf 1071961176664260774) (lf 1117015860944044043) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436465223) (lf 8634031089679745056822) (lf 5436465223) (lf 5436465223)) (node (lf 130857656139946) (lf 7453151213295266594824) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 100615985504407) (lf 123155503964256) (lf 8560181045397803286550) (lf 100615985504407)) (node (lf 171531867463734) (lf 1035940074682630220) (lf 171531867463734) (lf 171531867463734)) (node (lf 14295802005) (lf 1035947767908483144) (lf 14295802005) (lf 14295802005)) (node (lf 2023607) (lf 7453313342881852227592) (lf 2023607) (lf 2023607))) (node (node (lf 4228112407) (lf 963869282075574283) (lf 1044939574134423584) (lf 4228112407)) (node (lf 12819292319) (lf 8634031075386093895708) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 134699301470216) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 7453178237092054122508) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3244363) (lf 1044916484389994516) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1026932874555457612) (lf 8560226100085774745656) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1053941275965325364) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643239) (lf 1103489673193881656) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9731940489) (lf 3424627) (lf 6789095455934860443670) (lf 9731940489)) (node (lf 12550824099) (lf 1117021359777448042) (lf 12550824099) (lf 12550824099)) (node (lf 14966972615) (lf 8634112154473037873206) (lf 14966972615) (lf 14966972615)) (node (lf 1958095) (lf 8191029983444245594120) (lf 1958095) (lf 1958095))) (node (node (lf 12416393365) (lf 819740903416971292) (lf 1044919782924877850) (lf 12416393365)) (node (lf 34638576050203) (lf 1035951069798908000) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430036119) (lf 8486466156383682871372) (lf 14430036119) (lf 14430036119)) (node (lf 16577716415) (lf 7674737322161552801800) (lf 16577716415) (lf 16577716415))) (node (node (lf 2617548835) (lf 1116991672695062580) (lf 1044925280483147812) (lf 2617548835)) (node (lf 13356277955) (lf 8486313016404165951532) (lf 13356277955) (lf 13356277955)) (node (lf 15101321423) (lf 1103466580496564236) (lf 15101321423) (lf 15101321423)) (node (lf 3178789) (lf 8560036924712169029644) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 7453376395475658784780) (lf 155659)) (node (lf 11611185315) (lf 918836587893719098) (lf 7674728331454972461094) (lf 11611185315)) (node (lf 125907840311491) (lf 1026915279751938092) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 1103492969312894996) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3408215) (lf 7231889370199221420052) (lf 614411)) (node (lf 1351106279510458380) (lf 981902375571374166) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058123378647646346) (lf 8634085131775761973300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66527500755045) (lf 1103503968053215306) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 117656804573195) (lf 7231871356900223533078) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 918833290231250996) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 8634085135074296856634) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 6125057697579801018376) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 810742494416699403) (lf 8560172040397571784730) (lf 1286173)) (node (lf 12685107381) (lf 8486313007608072929308) (lf 12685107381) (lf 12685107381)) (node (lf 136353804877976) (lf 9150639019429028773972) (lf 136353804877976) (lf 136353804877976)) (node (lf 3178761) (lf 7453151215494289850380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3277113) (lf 6789077440436839301140) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 112159514787912) (lf 7674737340853250474026) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 9150566939844758159404) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 1103490770692259866) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3440993) (lf 8560117993903508357140) (lf 112711552966797)) (node (lf 3154468903) (lf 1053962168901124186) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 1008906378532159542) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925227) (lf 8559919828922833928200) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309074) (lf 10201653320) (lf 7231979443291280621590) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 1116994972370796602) (lf 100617327796375) (lf 100617327796375)) (node (lf 8043744303020015894674) (lf 1026937269984591944) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 765686706665242632) (lf 8121147495) (lf 8121147495))) (node (node (lf 990895282651873428) (lf 1116987274648551468) (lf 891806189405683744) (lf 990895282651873428)) (node (lf 12819325111) (lf 918820090991411228) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867210) (lf 8634103170363527299168) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 8191029985643268849676) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 7305604288900155785236) (lf 4630683653)) (node (lf 127555698213028) (lf 128651921014856) (lf 7674728341350577111096) (lf 127555698213028)) (node (lf 57729796874311) (lf 837768491569725492) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1103486373450989606) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3441003) (lf 8560181044298291658772) (lf 1433745)) (node (lf 20401496110) (lf 1053967664244621323) (lf 20401496110) (lf 20401496110)) (node (lf 6375989323) (lf 8412679167994082541622) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 8781316786604770230280) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 125354527252580) (lf 8560226081394077073430) (lf 7895918115861830975622)) (node (lf 1515703) (lf 1026937273474383956) (lf 1515703) (lf 1515703)) (node (lf 52232641372183) (lf 1035951066443415624) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 8781478916191355863048) (lf 2039929) (lf 2039929))) (node (node (lf 12819095707) (lf 1008905279020367879) (lf 1044942872669356064) (lf 12819095707)) (node (lf 1556668) (lf 9150566931048665137180) (lf 1556668) (lf 1556668)) (node (lf 53332690034775) (lf 134699301601288) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 882782497342226444) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3375437) (lf 7305649324896429572116) (lf 581639)) (node (lf 102815948431523) (lf 1117004866834595916) (lf 8560181067388035842110) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 8486421107193269551156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805324288167) (lf 1103490773108179006) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1204243) (lf 3252619) (lf 7674539171474529533974) (lf 1204243)) (node (lf 29140480991253) (lf 918820096091717660) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 954865381221662778) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 6125012661583527231496) (lf 16040943823) (lf 16040943823))) (node (node (lf 32437673631771) (lf 918820095219302428) (lf 6272640667264605274138) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 1053967667331678308) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804653068439) (lf 8486511192379956658252) (lf 135804653068439) (lf 135804653068439)) (node (lf 16510599358) (lf 8191264170624869285896) (lf 16510599358) (lf 16510599358))) (node (node (lf 6644097059) (lf 837769595577647158) (lf 7674728330355460833316) (lf 6644097059)) (node (lf 13624729795) (lf 819749695013699628) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 134699570036748) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 7305676342096147333132) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 8781541968785162420236) (lf 548883)) (node (lf 11611185285) (lf 1008908580172857402) (lf 8191246172719034187814) (lf 11611185285)) (node (lf 125908377182341) (lf 8265060173910305767468) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 134700240994326) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 3359067) (lf 855765297221992468) (lf 1663115)) (node (lf 103915460059277) (lf 1026938372113596502) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 9150611980239078457396) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361843598311524) (lf 5460866824533992112136) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 46732801187861) (lf 136348502523915) (lf 7231889371298733047830) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1053941279052611636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151123) (lf 9150639005135377612858) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 7305649318299359805448) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 837764098019508268) (lf 8560181047596826542106) (lf 18143888187405)) (node (lf 1548461) (lf 819740898920677404) (lf 1548461) (lf 1548461)) (node (lf 52232909840411) (lf 8634085150467459645526) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 8781316788803793485836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3440955) (lf 7453160227091591118868) (lf 1597587)) (node (lf 8486322024707295297670) (lf 116557561364552) (lf 1044936275599491120) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 9150593961442522431532) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727339044) (lf 134703462531104) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7527046286980976582794) (lf 3424613) (lf 7674701299961603538964) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 1026943869403299936) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 1116992771199664182) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630363545428901930) (lf 6051198663690790535176) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1237015) (lf 116558434197588) (lf 7453367393773962166294) (lf 1237015)) (node (lf 135801968320663) (lf 123155503644744) (lf 135801968320663) (lf 135801968320663)) (node (lf 186922681647124) (lf 981902372551442504) (lf 186922681647124) (lf 186922681647124)) (node (lf 7986798647) (lf 8560054936911655288840) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302559) (lf 837768490630152203) (lf 108856349163552) (lf 1302559)) (node (lf 12819292335) (lf 1008892084880998428) (lf 12819292335) (lf 12819292335)) (node (lf 999919527894007962) (lf 9150639026026098540640) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277077) (lf 6051225687487578062860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 8559982885914686996500) (lf 11074084997)) (node (lf 127555698196616) (lf 136347495497739) (lf 7453376419664914595896) (lf 127555698196616)) (node (lf 44535120437257) (lf 9150422829054728552500) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808365607) (lf 134701583302698) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695883) (lf 3162479) (lf 8560199058696801173524) (lf 1695883)) (node (lf 3959857203) (lf 1117018061242564708) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 8265123229802647207990) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 6124994647185017716744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84122774184073) (lf 136349643374599) (lf 765696601867157530) (lf 84122774184073)) (node (lf 1515701) (lf 981902376712224854) (lf 1515701) (lf 1515701)) (node (lf 12618104422856248573974) (lf 1053967664244621384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712016057) (lf 8560145008904202862600) (lf 16712016057) (lf 16712016057))) (node (node (lf 14966841503) (lf 1026919677798285323) (lf 1044943972181000224) (lf 14966841503)) (node (lf 4765294659) (lf 8486529180390187106332) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 1103490769484300296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 999876089398689804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3490125) (lf 747678905225494548) (lf 1630343)) (node (lf 129205167022243) (lf 963886874261880843) (lf 8560181070686570725444) (lf 129205167022243)) (node (lf 113813212455107) (lf 8634031088580233429044) (lf 113813212455107) (lf 113813212455107)) (node (lf 127008828350631) (lf 1103490773510832196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570207763) (lf 3449251) (lf 828744798566613014) (lf 5570207763)) (node (lf 1387137825643986964) (lf 1026906487148806172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1513262256791076940) (lf 1026922976333332538) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 15973810384) (lf 7305604282303086018568) (lf 15973810384) (lf 15973810384))) (node (node (lf 85232590831888008332066826) (lf 981870490002604060) (lf 7453250302382673575962) (lf 85232590831888008332066826)) (node (lf 103916399648939) (lf 1117021360649863274) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711868629) (lf 8634112166567665778764) (lf 16711868629) (lf 16711868629)) (node (lf 3162371) (lf 8560289124092278980616) (lf 3162371) (lf 3162371))) (node (node (lf 15235063971) (lf 954863182198259723) (lf 8191291207615796346916) (lf 15235063971)) (node (lf 15235375299) (lf 8043600165833586163756) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 1103503963892465676) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 891789696731316236) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 8560289126291302236172) (lf 1138821)) (node (lf 125906229502117) (lf 1035930175722176523) (lf 7231952432688632627242) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 8265096202707324796972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772459235) (lf 1103489670912180246) (lf 15772459235) (lf 15772459235))) (node (node (lf 9887652997285959254020) (lf 3490139) (lf 936830091722620948) (lf 9887652997285959254020)) (node (lf 103365704237196) (lf 1117010363385823243) (lf 103365704237196) (lf 103365704237196)) (node (lf 1495239061920104460) (lf 837769591081353270) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15638257893) (lf 6051162634893771505672) (lf 15638257893) (lf 15638257893))) (node (node (lf 117108257235091) (lf 94568201642028) (lf 882787994900496406) (lf 117108257235091)) (node (lf 101717107957927) (lf 1008906382290452534) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 1008918473160097864) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 1279039888305586188) (lf 954857684640038923) (lf 891802890870751264) (lf 1279039888305586188)) (node (lf 12684992669) (lf 8264961085922410414108) (lf 12684992669) (lf 12684992669)) (node (lf 1558295504352788506) (lf 9150639020528540401750) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 6124994649384040972300) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3162431) (lf 8781325800401094754324) (lf 872488965)) (node (lf 12416508041) (lf 119852807815179) (lf 999906875724562480) (lf 12416508041)) (node (lf 963883583311200390) (lf 9150638997438796218412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108474425541) (lf 134705744511008) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 647179) (lf 3359079) (lf 7453367392674450538516) (lf 647179)) (node (lf 16040452267) (lf 1035951066443415563) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 8633995060882726027318) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407411962027) (lf 6789068426640514777096) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10256777044239291965446) (lf 117657945423883) (lf 8781532967083465801750) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 136349643374664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 1053959967663112264) (lf 14295916741) (lf 14295916741)) (node (lf 16712130775) (lf 936823494652854280) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612447) (lf 918833285130780683) (lf 891813885987192864) (lf 6375612447)) (node (lf 1564831) (lf 1116978477548503068) (lf 1564831) (lf 1564831)) (node (lf 14832853149) (lf 1103458883646619656) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 6789095450437302304780) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 891794094777696276) (lf 13221601413)) (node (lf 58827831877675) (lf 981896874993221643) (lf 8781541992974418231352) (lf 58827831877675)) (node (lf 12101532530700077006856) (lf 981883680853655604) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 108203214782563847118798918) (lf 134703730999344) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433759) (lf 3342703) (lf 8781587009179482718228) (lf 1433759)) (node (lf 12148170915) (lf 1117019159478976523) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 8486511180285328752694) (lf 16040730831) (lf 16040730831)) (node (lf 16040943791) (lf 7231799291609604079624) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268893321) (lf 774704900767711243) (lf 882790193923620890) (lf 10268893321)) (node (lf 2039993) (lf 1026940572009267290) (lf 2039993) (lf 2039993)) (node (lf 14967038151) (lf 1117021358502264904) (lf 14967038151) (lf 14967038151)) (node (lf 1810621) (lf 8191237149027105013768) (lf 1810621) (lf 1810621))) (node (node (lf 1297089471455674396) (lf 1035926879670681652) (lf 1044957166320730144) (lf 1297089471455674396)) (node (lf 5570617411) (lf 9150638988642703196188) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195727) (lf 1103509461182251016) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 6272640659568023879692) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188989884648439812) (lf 3342673) (lf 7305658332095684329492) (lf 1188989884648439812)) (node (lf 8633913990596238000266) (lf 1008922873824018516) (lf 8560199086184591867974) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 8634040095779488186420) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805189808295) (lf 1103509465208782916) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 936831191234117654) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 819749700382408748) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206735) (lf 8265060181606887161914) (lf 15101206735) (lf 15101206735)) (node (lf 1900752) (lf 747672307484590088) (lf 1900752) (lf 1900752))) (node (node (lf 120409073885339) (lf 1026906483658555403) (lf 909811792090628122) (lf 120409073885339)) (node (lf 105015911276699) (lf 8486276978811053899804) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711868569) (lf 9150566961834990714964) (lf 16711868569) (lf 16711868569)) (node (lf 3252619) (lf 6051198665889813790732) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 1026920777309929483) (lf 7453250308979743342630) (lf 12013887651)) (node (lf 55530505150531) (lf 7822257251347178405932) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510223393) (lf 1103472078591655956) (lf 6510223393) (lf 6510223393)) (node (lf 3244331) (lf 7305739392490930634764) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 7305793435686459179020) (lf 155653)) (node (lf 55528357404677) (lf 102263641669690) (lf 8191183122324250886182) (lf 55528357404677)) (node (lf 55530505150469) (lf 963864884029227052) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101305041) (lf 1103486372243030036) (lf 15101305041) (lf 15101305041))) (node (node (lf 106507) (lf 3490133) (lf 8781397857995132813332) (lf 106507)) (node (lf 24741897609229) (lf 1035944469373550603) (lf 8560289163674697580624) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 9150566944242804670516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266164902) (lf 1103509465343000646) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 100064618266635) (lf 7305649325995941199894) (lf 14161207443)) (node (lf 1499191) (lf 1053936881006100524) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 9150566947541339553850) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 909801896485847048) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 1116978478555529244) (lf 7674674281662374150170) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 7822230220953321111580) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136354475983060) (lf 8486529211176512684116) (lf 136354475983060) (lf 136354475983060)) (node (lf 3416479) (lf 7010429357724455305228) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 3359031) (lf 6124994653782087483412) (lf 1204359)) (node (lf 10846928735012479320070) (lf 1116994971498381370) (lf 7305793452179133595690) (lf 10846928735012479320070)) (node (lf 56629748359235) (lf 8265105209906579554348) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772442819) (lf 1103512760656707606) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 3277151) (lf 7305739396888977145876) (lf 95118293082253)) (node (lf 3288719399) (lf 1026940568519524363) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 954863182198407222) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908965) (lf 7231754255613330292744) (lf 1908965) (lf 1908965))) (node (node (lf 117110136316053) (lf 100065759780918) (lf 7674674279463350894614) (lf 117110136316053)) (node (lf 135802102669479) (lf 102264782520378) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 963886874261880904) (lf 14430134419) (lf 14430134419)) (node (lf 2007253) (lf 8191102041038283653128) (lf 2007253) (lf 2007253))) (node (node (lf 121506572181645) (lf 1026915282100977708) (lf 936839987327189024) (lf 121506572181645)) (node (lf 1432179320012783646) (lf 8486340029205837201436) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122610245066955) (lf 9150621008329054142554) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7305586270103599759372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 6789095454835348815892) (lf 2483134469)) (node (lf 15637717129) (lf 125351037042699) (lf 7305766438277950718008) (lf 15637717129)) (node (lf 44535120453701) (lf 8486322028001467220020) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099005867797004452) (lf 1103490771363348516) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1187979) (lf 3342697) (lf 7453376399873705295892) (lf 1187979)) (node (lf 167129056133164) (lf 1117015862219309152) (lf 167129056133164) (lf 167129056133164)) (node (lf 6376005711) (lf 9150539923744552026166) (lf 6376005711) (lf 6376005711)) (node (lf 130857655943338) (lf 7674512142180183867400) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 118208171548823) (lf 123155503644683) (lf 7674755344256643710998) (lf 118208171548823)) (node (lf 171531867463732) (lf 1117004867975446604) (lf 171531867463732) (lf 171531867463732)) (node (lf 9003002017000365523092) (lf 1053962166686400584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 7674674271766769500168) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375596055) (lf 981883683873701940) (lf 891820483057057824) (lf 6375596055)) (node (lf 12819341497) (lf 8265105201110486532124) (lf 12819341497) (lf 12819341497)) (node (lf 14832803997) (lf 1103472077786349576) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 8559982881516640485388) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3260747) (lf 1071938082556870676) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1035940071326973963) (lf 7305793463174249873470) (lf 90068884532267569981440010)) (node (lf 58829174300739) (lf 1116991671688036404) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407277777095) (lf 1103490772705525816) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 3473779) (lf 7010456384819777716246) (lf 14026940557)) (node (lf 12550824083) (lf 810733705034629148) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 9150620988537844842550) (lf 16040714439) (lf 16040714439)) (node (lf 1958063) (lf 8559964864919107715080) (lf 1958063) (lf 1958063))) (node (node (lf 12416393353) (lf 837755296490422283) (lf 6272631660065350516762) (lf 12416393353)) (node (lf 1414164371814629418) (lf 1053965468308422752) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577650839) (lf 9150548943038434689100) (lf 16577650839) (lf 16577650839)) (node (lf 16040845503) (lf 8191246156226359771144) (lf 16040845503) (lf 16040845503))) (node (node (lf 2885984291) (lf 1116991671687872523) (lf 7231952429390097743908) (lf 2885984291)) (node (lf 13624713411) (lf 8633886968994110799916) (lf 13624713411) (lf 13624713411)) (node (lf 15101321375) (lf 134699569905676) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 8781397853597086302220) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 7674737324360576057356) (lf 286731)) (node (lf 15369281699) (lf 954865381221548043) (lf 8191237165519779430438) (lf 15369281699)) (node (lf 125908377182403) (lf 1035922479140896812) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1103496267847827476) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3424599) (lf 7305676346494193844244) (lf 1155211)) (node (lf 1351104630041640972) (lf 981902372551442443) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 9150593965840568942644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 57731273498697) (lf 1103509465611436106) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 123154362793995) (lf 7305658333195195957270) (lf 1220629)) (node (lf 30239992635415) (lf 1008905282778824756) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 9150593969139103825978) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 6272631650169745866760) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 810742500255236140) (lf 7453376403172240179226) (lf 18143888236565)) (node (lf 12685107373) (lf 8633886960198017777692) (lf 12685107373) (lf 12685107373)) (node (lf 136354475983000) (lf 8486484176279750525014) (lf 136354475983000) (lf 136354475983000)) (node (lf 3211529) (lf 7674512144379207122956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3309881) (lf 7010438369321756573716) (lf 1335435)) (node (lf 15503515811) (lf 116553870278663) (lf 8560199070791429079082) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 8412724198492798189612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139264581) (lf 1103492969715548186) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 8781478922788425629716) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1117012563415990362) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301381) (lf 1026920777310076982) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076604459) (lf 5534689829625983565832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7822230218758660702340) (lf 10201686088) (lf 7305766419586253045782) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 112160387203144) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1035944469373550664) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 6789167505832317108232) (lf 8121147479) (lf 8121147479))) (node (node (lf 990895282651873420) (lf 1116987273641295883) (lf 909820588183601184) (lf 990895282651873420)) (node (lf 12819325103) (lf 954848888547246108) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 9150612004428334268512) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490067) (lf 8559964867118130970636) (lf 3490067) (lf 3490067)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 7453178241490100633620) (lf 4630814725)) (node (lf 127554490237064) (lf 128652189450312) (lf 8191237175415384080440) (lf 127554490237064)) (node (lf 44535120453641) (lf 7527109350565335220276) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 1103489671985922086) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 3457387) (lf 8781541973183208931348) (lf 1695889)) (node (lf 20401496108) (lf 1053967666459263076) (lf 20401496108) (lf 20401496108)) (node (lf 7449731147) (lf 8486466144289054965814) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833871) (lf 5682272789415183171592) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7896026202252887867526) (lf 126454038847590) (lf 8560289131788860375062) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1035944472729141332) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 1053965465221333064) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121032761) (lf 7231979435594699227144) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966579355) (lf 1008905281637974068) (lf 909835981346619424) (lf 14966579355)) (node (lf 1556664) (lf 8412724189696705167388) (lf 1556664) (lf 1556664)) (node (lf 53332690034719) (lf 1103483072902791176) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375389) (lf 891789696731185164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3391821) (lf 7674584206371291693076) (lf 1122439)) (node (lf 129205167038635) (lf 1117004865827602443) (lf 7453376426261984362564) (lf 129205167038635)) (node (lf 99740291233317385855918090) (lf 8633995059783214399540) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608413863) (lf 1103492972131467326) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 3375481) (lf 738672804677025814) (lf 1543675923)) (node (lf 31339638464533) (lf 963856092365504540) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 963872580610621498) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 6272586614173472079880) (lf 16040943791) (lf 16040943791))) (node (node (lf 50031738724379) (lf 954848891969896476) (lf 7305658335394219212826) (lf 50031738724379)) (node (lf 105016045559987) (lf 1117018062114979940) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804116066455) (lf 8634085144969901506636) (lf 135804116066455) (lf 135804116066455)) (node (lf 15973728446) (lf 8560199052099731406856) (lf 15973728446) (lf 15973728446))) (node (node (lf 11208532131) (lf 100064618414134) (lf 7674737337554715590692) (lf 11208532131)) (node (lf 14161600707) (lf 7527091331768779194412) (lf 14161600707) (lf 14161600707)) (node (lf 14967038159) (lf 1103489670241091596) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 7453250294686092181516) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 8191264172823892541452) (lf 548899)) (node (lf 15369347237) (lf 1008908580441292858) (lf 8560181054193896308774) (lf 15369347237)) (node (lf 1026937276964839618) (lf 9150503889449974857772) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913024067) (lf 1103473178237517846) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 3391835) (lf 882786895388868628) (lf 1155085)) (node (lf 103915460010125) (lf 1035945571099918422) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 8634112153373526245428) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361843598295112) (lf 5534653800828964536328) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10182981046450943836164) (lf 85772108619804) (lf 7305676347593705472022) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 1116991673835913268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586627) (lf 954875276826345544) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305635348) (lf 94567060275244) (lf 7674755346455666966554) (lf 1279039888305635348)) (node (lf 1548445) (lf 7527091322972686172188) (lf 1548445) (lf 1548445)) (node (lf 1558297154224275530) (lf 9150611998930776129622) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 5682272791614206427148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3473723) (lf 7674521155976508391444) (lf 1597603)) (node (lf 12416508069) (lf 117656804573256) (lf 891817184522125360) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 9150611975841031946284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134550210374361710628) (lf 134703730999328) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 7527046286980775231620) (lf 3457381) (lf 8191210134026410508308) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 1026943867054456843) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989769924) (lf 7822338321638029361206) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1630361895557480490) (lf 6124985639985762959368) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10256632915856606773254) (lf 116558433779723) (lf 7674728322658879438870) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 125354526933064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531270608053633044) (lf 1008923970718318664) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 828737101985349640) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846491) (lf 837768496066019380) (lf 122052099309600) (lf 2214846491)) (node (lf 12819292319) (lf 1026906483658915868) (lf 12819292319) (lf 12819292319)) (node (lf 15101305051) (lf 9150621013826612281444) (lf 15101305051) (lf 15101305051)) (node (lf 3293461) (lf 6125012663782550487052) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 765693303332274196) (lf 13221568645)) (node (lf 1400875) (lf 136348770959432) (lf 7674737348549831868472) (lf 1400875)) (node (lf 57729259970569) (lf 918833285130944564) (lf 57729259970569) (lf 57729259970569)) (node (lf 56631493189671) (lf 1103496269324222506) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302663) (lf 3244399) (lf 8781559987581718446100) (lf 1302663)) (node (lf 3959873587) (lf 1053968763756265483) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 8486484158687564480566) (lf 14027448523) (lf 14027448523)) (node (lf 16040943847) (lf 6272568599774962565128) (lf 16040943847) (lf 16040943847))) (node (node (lf 101715094462613) (lf 136349643497592) (lf 84665616826394) (lf 101715094462613)) (node (lf 12416622745) (lf 1035945572240769110) (lf 12416622745) (lf 12416622745)) (node (lf 14967038163) (lf 1117018059967332424) (lf 14967038163) (lf 14967038163)) (node (lf 1121531563521933496) (lf 7305793433487435923464) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999903581552459926) (lf 1026919680415924276) (lf 936859778536783904) (lf 999903581552459926)) (node (lf 5033730115) (lf 9150611967044938924060) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393488019486) (lf 1103492968507588616) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522845) (lf 6789140486433576091660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3178833) (lf 6789149498030877360148) (lf 1122313)) (node (lf 6862972516324592599178) (lf 981901276059746388) (lf 8781541999571487998020) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 9150539922645040398388) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941383) (lf 1103492972534120516) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812127763) (lf 3473785) (lf 855766396733489174) (lf 1812127763)) (node (lf 1387139475112755220) (lf 1035913686403563548) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1513262256791076936) (lf 1035930175722291258) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1949928) (lf 7453178234893030866952) (lf 1949928) (lf 1949928))) (node (node (lf 85232590957989897410068490) (lf 1008892087498440732) (lf 7674611231267590848538) (lf 85232590957989897410068490)) (node (lf 103916399648923) (lf 6715389547731715719196) (lf 103916399648923) (lf 103916399648923)) (node (lf 14430150809) (lf 9150621000632472748108) (lf 14430150809) (lf 14430150809)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 981884783653765174) (lf 8560289139485441769508) (lf 11476983971)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 1103509461450686476) (lf 6510338129) (lf 6510338129)) (node (lf 3326247) (lf 909804095509233676) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 8781695091172493295628) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1035930178205564986) (lf 7305739408983605051434) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 8412670155297269645356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 1103490770423824406) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887797112474035109892) (lf 3539291) (lf 999880487445331988) (lf 9887797112474035109892)) (node (lf 846771849111306380) (lf 1117010364661170262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1495237412451287052) (lf 7527109351664846848054) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712016103) (lf 6124949611188743929864) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516339626131) (lf 94568200896523) (lf 891795194289455126) (lf 99516339626131)) (node (lf 101717107957911) (lf 1026920780799967286) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 1026932871938015304) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 963864887317676076) (lf 936838887815544864) (lf 86322065875085)) (node (lf 1564735) (lf 8633895967397272535068) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 8412724223781565628506) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260685) (lf 6272568601973985820684) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 6051225691885624573972) (lf 1409359877)) (node (lf 15637880999) (lf 119856096297032) (lf 1044942872669356080) (lf 15637880999)) (node (lf 1035941177349128326) (lf 819754093060210740) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474425509) (lf 134706147213344) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385055) (lf 3408231) (lf 7674728321559367811092) (lf 385055)) (node (lf 12819226791) (lf 1035951068926492768) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989720716) (lf 9150503894947532996662) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407411765419) (lf 7010429355525432049672) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546408279781031942) (lf 119856969080922) (lf 7453376400973216923670) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 954875281389813836) (lf 1515577) (lf 1515577)) (node (lf 14295916693) (lf 1117010363385823304) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 1044909887320358920) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 918833289358835764) (lf 936849882931986464) (lf 2080595991)) (node (lf 12819325111) (lf 8486421093999130017820) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 1103463281693196296) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3490121) (lf 909808493555613716) (lf 11074183301)) (node (lf 58827831894059) (lf 981896878281670732) (lf 7674755362948341383224) (lf 58827831894059)) (node (lf 1663051) (lf 1008905279020531764) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 134704133701680) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695903) (lf 3482023) (lf 8560289130689348747284) (lf 1695903)) (node (lf 12148170899) (lf 1117019160754192486) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 8634085132875273601078) (lf 13893198023) (lf 13893198023)) (node (lf 1958119) (lf 7305586267904576503816) (lf 1958119) (lf 1958119))) (node (node (lf 12416393367) (lf 774704907143184412) (lf 891797393312579610) (lf 12416393367)) (node (lf 16711622809) (lf 1035947771264024666) (lf 16711622809) (lf 16711622809)) (node (lf 16577716439) (lf 8265096220299510841420) (lf 16577716439) (lf 16577716439)) (node (lf 16376365244) (lf 8560172030501967134728) (lf 16376365244) (lf 16376365244))) (node (node (lf 158336117121054) (lf 1053941277911760948) (lf 7305658340891777351716) (lf 158336117121054)) (node (lf 6644359235) (lf 6715425585324827770924) (lf 6644359235) (lf 6644359235)) (node (lf 15101321435) (lf 1103512759717183496) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 7231871351402665394188) (lf 3277089) (lf 3277089)))) (node (node (node (lf 145140366778374) (lf 3375445) (lf 7453232284685629177876) (lf 145140366778374)) (node (lf 8633913991695749628042) (lf 1008922874092453972) (lf 8191291226307494019142) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 9150548929844295155764) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266394310) (lf 1103512763743715396) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10134659219) (lf 3219847) (lf 999881586956828694) (lf 10134659219)) (node (lf 103915996881045) (lf 94568201125932) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 9150503897146556252218) (lf 15101206733) (lf 15101206733)) (node (lf 974947) (lf 74770012176392) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 1026906486276390940) (lf 1044919782925008922) (lf 120409073901723)) (node (lf 105015911211163) (lf 8633850931400998748188) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950549) (lf 8412724220483030745172) (lf 16711950549) (lf 16711950549)) (node (lf 3285391) (lf 6124985642184786214924) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 1053942377423388726) (lf 891803990382477350) (lf 15235113123)) (node (lf 46734412161093) (lf 8264979109117012951084) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 1103473178103300116) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260715) (lf 8191183108030599725068) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 7674728317161321299980) (lf 286725)) (node (lf 10773348923200854310916) (lf 102259413696523) (lf 8560118003799113007142) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 981879282807144492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 1103489670777962516) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 221195) (lf 3539285) (lf 765693303735009300) (lf 221195)) (node (lf 26941055082509) (lf 1117009263874179083) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 8412724202890844700724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870067985174806694) (lf 1103512763877933126) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 9060286475) (lf 7674584207470803320854) (lf 12013756563)) (node (lf 34638441930791) (lf 1116987275789402156) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 8412724206189379584058) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 936823494652723208) (lf 679987) (lf 679987))) (node (node (lf 8043618171440365453450) (lf 1116978477548142603) (lf 8191183115727181119514) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 7896017197248293535772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123159665344664) (lf 9150611997831264501844) (lf 123159665344664) (lf 123159665344664)) (node (lf 3514795) (lf 7231790286609372577804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3408183) (lf 6272568606372032331796) (lf 1335431)) (node (lf 10847144907794593103878) (lf 112155286896647) (lf 7674728333653995716650) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 9150548925446248644652) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772442787) (lf 1103475377529241626) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 3318163) (lf 7453313349478921994260) (lf 112710479126669)) (node (lf 4228259887) (lf 1026940571136852058) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 963870381587365942) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712016101) (lf 7305541231908302716936) (lf 16712016101) (lf 16712016101))) (node (node (lf 6641530511650192507012) (lf 102264782405643) (lf 8191183113528157863958) (lf 6641530511650192507012)) (node (lf 105015642841255) (lf 1008908581313708090) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 981901273039798344) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 8560036922513145774088) (lf 2007221) (lf 2007221))) (node (node (lf 846763051944411276) (lf 1035922479140667403) (lf 999890383049900064) (lf 846763051944411276)) (node (lf 1432179319744348190) (lf 8633913981795782049820) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610245066907) (lf 9150639022727563657306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7453160222693544607756) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3457347) (lf 7010456383720266088468) (lf 4630618117)) (node (lf 15637880969) (lf 125353654517832) (lf 7674701319752812838968) (lf 15637880969)) (node (lf 57729259987013) (lf 8633895980591412068404) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099004218327990436) (lf 1103496268921569316) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187975) (lf 3359083) (lf 7674737328758622568468) (lf 1187975)) (node (lf 167129056133164) (lf 1035953267681312868) (lf 167129056133164) (lf 167129056133164)) (node (lf 7449747535) (lf 8043744286519220420662) (lf 7449747535) (lf 7449747535)) (node (lf 129207784521898) (lf 8191020976244990836744) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 118209782161559) (lf 125354527219812) (lf 8560199059796312801302) (lf 118209782161559)) (node (lf 12416639157) (lf 981901277200597076) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1117012562409111624) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8191183105831576469512) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858207) (lf 981883680853491723) (lf 936856480001851424) (lf 6375858207)) (node (lf 12752224440) (lf 9150548916650155622428) (lf 12752224440) (lf 12752224440)) (node (lf 14832738461) (lf 1103473177297993736) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 765688905285763084) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3293515) (lf 6125057704176870785044) (lf 188423)) (node (lf 102816082665643) (lf 1053954472319729740) (lf 7674728344649111994430) (lf 102816082665643)) (node (lf 58829979639883) (lf 8043699249423435006004) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777063) (lf 1103496270263746616) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940553) (lf 3506547) (lf 7231817313704694988822) (lf 14026940553)) (node (lf 6863008549520194945170) (lf 819740904289386524) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040845519) (lf 9150639002936354357302) (lf 16040845519) (lf 16040845519)) (node (lf 16040943847) (lf 8781325793804024987656) (lf 16040943847) (lf 16040943847))) (node (node (lf 828746454143238280) (lf 837755301926486044) (lf 738675004505620506) (lf 828746454143238280)) (node (lf 1414164371814629402) (lf 1117015863091724384) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976631495) (lf 9150566957436944203852) (lf 122609976631495) (lf 122609976631495)) (node (lf 16510730462) (lf 8560181037701221892104) (lf 16510730462) (lf 16510730462))) (node (node (lf 2886000675) (lf 1116991672963498036) (lf 7305739405685070168100) (lf 2886000675)) (node (lf 14161584323) (lf 9150395803058917769260) (lf 14161584323) (lf 14161584323)) (node (lf 14967070935) (lf 1103472078054785036) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 6789167508031340363788) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 8191246158425383026700) (lf 548875)) (node (lf 125905692565667) (lf 963872580610506763) (lf 8560172046994641551398) (lf 125905692565667)) (node (lf 125908377247941) (lf 1053936877918814252) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806339) (lf 1103509461987557396) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 3473751) (lf 7674611227969055965204) (lf 1269899)) (node (lf 103915460059301) (lf 1008923973335646294) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 8486529193584326639668) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 1103509466953613406) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801122323) (lf 126452897726475) (lf 7674593214670058078230) (lf 46732801122323)) (node (lf 34638307581975) (lf 1026919681288339508) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 9150611983537613340730) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 738665108900970504) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 819749699509993516) (lf 7674737332057157451802) (lf 18143888236557)) (node (lf 12685107357) (lf 9150395794262824747036) (lf 12685107357) (lf 12685107357)) (node (lf 136354475966616) (lf 9150566962934502342742) (lf 136354475966616) (lf 136354475966616)) (node (lf 3227913) (lf 8191020978444014092300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3359035) (lf 7231799298206673846292) (lf 1597579)) (node (lf 15503581351) (lf 116557292929096) (lf 882806686598234160) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 8486511174787770613804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 16442064928) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7526974222789667537028) (lf 3375461) (lf 7305766418486741418004) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1117012562409111563) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 1035927976699035702) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098570) (lf 5682263782215928414216) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7822230220957683957892) (lf 112160387686476) (lf 8191210135125922136086) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 116558433779784) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 1053958868151468104) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 7305676339897124077576) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414155484147122316) (lf 1116987274916986924) (lf 1044928579017981984) (lf 8117414155484147122316)) (node (lf 12819325087) (lf 963856087936204828) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253801626) (lf 8634112177562782056544) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 8781325796003048243212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 7674539170375017906196) (lf 9463472261)) (node (lf 1044936279761125512) (lf 136347495497735) (lf 8560172056890246201400) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 8264979113515059462196) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 1103490771497566246) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302667) (lf 3506539) (lf 7674755343157132083220) (lf 1302667)) (node (lf 1466419) (lf 1117018060974129252) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 8634040096878999814198) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 675614713043927048) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7896026205551489900678) (lf 126454038880358) (lf 738675003700281370) (lf 7896026205551489900678)) (node (lf 16711622839) (lf 1053958871238656084) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672326) (lf 1117015860944044104) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1693419988264484920) (lf 7305766411889671651336) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12819095703) (lf 1008905279020367883) (lf 936857579513495584) (lf 12819095703)) (node (lf 1540280) (lf 8486511165991677591580) (lf 1540280) (lf 1540280)) (node (lf 52232909938767) (lf 1103486371437723656) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391773) (lf 909804095509102604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3440973) (lf 8191093040436098662420) (lf 1237127)) (node (lf 102816082649251) (lf 1117004867103031372) (lf 7674737355146901635140) (lf 102816082649251)) (node (lf 99740291233316286277107722) (lf 9150503893848021368884) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131407143526599) (lf 1103496270666399806) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 3408249) (lf 747680004065984534) (lf 1812111379)) (node (lf 1387139475112869924) (lf 981870490875019292) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12396644407632502292552) (lf 981886979388538938) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040911055) (lf 6789095448238279049224) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738740763) (lf 963856091224653852) (lf 6789167515727921758234) (lf 50031738740763)) (node (lf 105016045559979) (lf 1053968766843306086) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798001593970114710) (lf 8486529206778466173004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135255903944894) (lf 8191291192222633558024) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 11476967587) (lf 100064886849590) (lf 8191246171619522560036) (lf 11476967587)) (node (lf 15235342531) (lf 7822239236948668891180) (lf 15235342531) (lf 15235342531)) (node (lf 14967038111) (lf 1103490769752735756) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 8560054939110678544396) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 8560199054298754662412) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1026922976333217803) (lf 891806189405732906) (lf 15369412773)) (node (lf 954875284410613892) (lf 7896161321232462676012) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181459523) (lf 134700241125398) (lf 7181459523) (lf 7181459523))) (node (node (lf 42333143932933) (lf 3440987) (lf 891794094777827348) (lf 42333143932933)) (node (lf 103365704237220) (lf 1035945568885194763) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535388872717) (lf 9150620987438333214772) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257893) (lf 5682227753418909384712) (lf 15638257893) (lf 15638257893))) (node (node (lf 10182981059645083369476) (lf 85772107743243) (lf 7453250300183650320406) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 100065759264822) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107586579) (lf 963882476215304264) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 747672308155727880) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635340) (lf 918828891312324652) (lf 765702099425329184) (lf 1279039888305635340)) (node (lf 12685058221) (lf 7822239228152575868956) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275482) (lf 8634112172065223917654) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 675616912067182604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8191029990041315360788) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 117657073008712) (lf 891820483057057840) (lf 11208532105)) (node (lf 127008023044291) (lf 8634112148975479734316) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 134704133701664) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253963) (lf 3506533) (lf 8560145015501272629268) (lf 253963)) (node (lf 11745452199) (lf 1026943869671735392) (lf 11745452199) (lf 11745452199)) (node (lf 936861435992506508) (lf 8265060179407863906358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13355938164155175485482) (lf 6272559592575707807752) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10256777031044682629126) (lf 116558434230356) (lf 8191237156723686408214) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 126454038577224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531270608053633044) (lf 1026938369496236104) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040055) (lf 882780298319101960) (lf 2040055) (lf 2040055))) (node (node (lf 2214846487) (lf 98965106786356) (lf 127550328537120) (lf 2214846487)) (node (lf 1564855) (lf 1035913683047874588) (lf 1564855) (lf 1564855)) (node (lf 14832853205) (lf 9150639028225121796196) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 855765297221861396) (lf 10000375941)) (node (lf 32438747504683) (lf 954875280248963148) (lf 8191246182614638837816) (lf 32438747504683)) (node (lf 57729796874249) (lf 954862082686779444) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808136231) (lf 134703328297008) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 3285391) (lf 8191291198819703324692) (lf 1433735)) (node (lf 12282405043) (lf 1053968765970890854) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 9150566945342316298294) (lf 14027448519) (lf 14027448519)) (node (lf 1958123) (lf 675614714117668872) (lf 1958123) (lf 1958123))) (node (node (lf 10268893333) (lf 136349643374603) (lf 828746997589868570) (lf 10268893333)) (node (lf 12416622745) (lf 1053959970750283862) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 1053968763756265544) (lf 14430134471) (lf 14430134471)) (node (lf 2007261) (lf 7453367386077380771848) (lf 2007261) (lf 2007261))) (node (node (lf 158331889238044) (lf 1035926879402246196) (lf 1044946171204288544) (lf 158331889238044)) (node (lf 6644342851) (lf 8634112140179386712092) (lf 6644342851) (lf 6644342851)) (node (lf 12913148743045081579550) (lf 1103496267042521096) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 7231862344203410636812) (lf 3178785) (lf 3178785)))) (node (node (node (lf 145136138895364) (lf 3211601) (lf 7010510426915794632724) (lf 145136138895364)) (node (lf 8633859947400709554314) (lf 981901273039798283) (lf 8191291225207982391364) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 8265105214304626065460) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941351) (lf 1103496271069052996) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3422740499) (lf 3506553) (lf 882787994900365334) (lf 3422740499)) (node (lf 103916265447589) (lf 1053928084913078300) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573325) (lf 1053944574500208698) (lf 123709085573325) (lf 123709085573325)) (node (lf 1949904) (lf 8559982879317617229832) (lf 1949904) (lf 1949904))) (node (node (lf 120407194837147) (lf 1008892087766876188) (lf 8560054946807259938842) (lf 120407194837147)) (node (lf 103916399583387) (lf 774704902646890524) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950551) (lf 9150639015030982262860) (lf 16711950551) (lf 16711950551)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 1008906381149601846) (lf 7231889380094826070054) (lf 12013854883)) (node (lf 46734143692867) (lf 9150404810258172526636) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332689952801) (lf 1103466581033435156) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 1044912086343614476) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 5682272796012252938260) (lf 1335429)) (node (lf 1368103) (lf 1053944574500093963) (lf 7453313361573549899818) (lf 1368103)) (node (lf 1026937276964839556) (lf 8486457131592242069548) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789603) (lf 1103496267982045206) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887797121270128132100) (lf 3162463) (lf 1044916484390125588) (lf 9887797121270128132100)) (node (lf 103365704188044) (lf 1008926172358901850) (lf 103365704188044) (lf 103365704188044)) (node (lf 1495239061920055308) (lf 8264979114614571089974) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1908967) (lf 6272523563778688778248) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670547) (lf 94568201674796) (lf 936831191234248726) (lf 117108525670547)) (node (lf 105015777091751) (lf 1035927980054724662) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 1035940071326974024) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 7305658325498614562824) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914386186389) (lf 981879286095626284) (lf 882796790993436704) (lf 103914386186389)) (node (lf 34638576148527) (lf 9150404801462079504412) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350219) (lf 8486511200076538052698) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 675616913140924428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3277119) (lf 6125012668180596998164) (lf 2483101701)) (node (lf 15637733513) (lf 123154362794056) (lf 936857579513495600) (lf 15637733513)) (node (lf 1035945575395639430) (lf 7527091336166825705524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 125909316706469) (lf 1103475378200330276) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647199) (lf 3424615) (lf 8191237155624174780436) (lf 647199)) (node (lf 16040452263) (lf 1053965467436007520) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 8265096208204882935862) (lf 1695823) (lf 1695823)) (node (lf 129207851638955) (lf 7231790284410349322248) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 100615582834835) (lf 119856968712203) (lf 7674737329858134196246) (lf 100615582834835)) (node (lf 66524279136309) (lf 963882480644571212) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832804037) (lf 1008926169741606984) (lf 14832804037) (lf 14832804037)) (node (lf 2023655) (lf 7231952413996934955016) (lf 2023655) (lf 2023655))) (node (node (lf 4228112411) (lf 954862082686615563) (lf 999900278654697504) (lf 4228112411)) (node (lf 12819325103) (lf 9150503880653881835548) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 1103464381204840456) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 7231817308207136849932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 936830091722489876) (lf 13221666949)) (node (lf 58827831861283) (lf 1026932874287022156) (lf 8560199078488010473528) (lf 58827831861283)) (node (lf 50033081294923) (lf 1026919677798449204) (lf 50033081294923) (lf 50033081294923)) (node (lf 108203214755541699262988326) (lf 134705073340464) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695919) (lf 3359091) (lf 693636808134836246) (lf 1695919)) (node (lf 12550856883) (lf 1117021358502264839) (lf 12550856883) (lf 12550856883)) (node (lf 14966972619) (lf 8486529194683838267446) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 7453160220494521352200) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094446217) (lf 810733698323546123) (lf 909811792090497050) (lf 101715094446217)) (node (lf 16711622809) (lf 1117012564556841050) (lf 16711622809) (lf 16711622809)) (node (lf 14967038103) (lf 8486457149184428113996) (lf 14967038103) (lf 14967038103)) (node (lf 16577847519) (lf 8781532959386884407304) (lf 16577847519) (lf 16577847519))) (node (node (lf 158336117121052) (lf 1053941278180196404) (lf 7305676355290286866468) (lf 158336117121052)) (node (lf 6644392003) (lf 810742495758942252) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195679) (lf 1103463281961631756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293473) (lf 7305658327697637818380) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10268844169) (lf 3391829) (lf 7674593213570546450452) (lf 10268844169)) (node (lf 1417261) (lf 1026937272333533268) (lf 8560226107782356140102) (lf 1417261)) (node (lf 120410416439491) (lf 8265123228703135580212) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870068535266394278) (lf 1103492972668338246) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403094675) (lf 3416479) (lf 1044917583901622294) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 1008900884732313644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 8265096210403906191418) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 828737101985218568) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 1035913683047514123) (lf 7231952423892539605018) (lf 120409073868947)) (node (lf 855787295844221098) (lf 9150359765465805717532) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101239449) (lf 8486511196778003169364) (lf 15101239449) (lf 15101239449)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 1053942377691824182) (lf 7231952430489609371686) (lf 1351717)) (node (lf 55530505183301) (lf 9150422824656682041388) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321437) (lf 1103475377126588436) (lf 15101321437) (lf 15101321437)) (node (lf 3309867) (lf 8560117989505461846028) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 8560172032700990390284) (lf 548869)) (node (lf 10773348927598900822020) (lf 102263910105146) (lf 7305793449980110340134) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 1008900880974020652) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1103490770289606676) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3359063) (lf 6789167512429386874900) (lf 352267)) (node (lf 1351106279510458404) (lf 1117009265149542484) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478226456714) (lf 8486511179185817124916) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1908841) (lf 1103496271471706186) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 112159246352395) (lf 8560027923010472411158) (lf 14161240211)) (node (lf 34638441930775) (lf 98966247637044) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 8486511182484352008250) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 1044909887320227848) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8043618172539877081226) (lf 1116978478823964700) (lf 7305793443383040573466) (lf 8043618172539877081226)) (node (lf 1548475) (lf 8264952078723155656732) (lf 1548475) (lf 1548475)) (node (lf 1117015867253227672) (lf 9150621005030519259220) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3383707) (lf 7305577262904345001996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3424567) (lf 675621311187435540) (lf 1597575)) (node (lf 10847144912193109417990) (lf 112159246352456) (lf 8781532978078582079530) (lf 10847144912193109417990)) (node (lf 56630151028807) (lf 8265123224305089069100) (lf 56630151028807) (lf 56630151028807)) (node (lf 8634112179769926238370) (lf 1103489671180615706) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552868493) (lf 3342687) (lf 7674674278363839266836) (lf 112711552868493)) (node (lf 7449485359) (lf 1035947767908483083) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 981884780365283382) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040041) (lf 7453115184498247565320) (lf 2040041) (lf 2040041))) (node (node (lf 7822122132367603810436) (lf 102264783069242) (lf 8560117995003019984918) (lf 7822122132367603810436)) (node (lf 105015642841239) (lf 1026922979823222842) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 1008922871206674504) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543))) (node (node (lf 990878240020267148) (lf 1053936879865249836) (lf 1044926379994693664) (lf 990878240020267148)) (node (lf 11732412989545260630046) (lf 9150422815860589019164) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 8486529217773582450784) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 7674521151578461880332) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 7231817312605183361044) (lf 2483200005)) (node (lf 101166211170440) (lf 126452897726536) (lf 7305793459875714990136) (lf 101166211170440)) (node (lf 40136939708425) (lf 9150404814656219037748) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099005867796758692) (lf 1103503965503078436) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1302673) (lf 3391851) (lf 8191246162823429537812) (lf 1302673)) (node (lf 167129056133164) (lf 1035953265466703883) (lf 167129056133164) (lf 167129056133164)) (node (lf 5302214727) (lf 8265105215404137693238) (lf 5302214727) (lf 5302214727)) (node (lf 1071985919098699946) (lf 8559955857719852957704) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6715326495144419672198) (lf 125354526933003) (lf 8191291199919214952470) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 1008922874964869204) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 1026943867054456904) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 8560117987306438590472) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671579287) (lf 981883684142137396) (lf 999906875724562464) (lf 10671579287)) (node (lf 12752224440) (lf 8486484144393913319452) (lf 12752224440) (lf 12752224440)) (node (lf 1826911) (lf 1103475376321282056) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 855760899175350284) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3342667) (lf 738671705970737172) (lf 319495)) (node (lf 129204361732267) (lf 1117004865827602439) (lf 7674737351848366751806) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 8265060178308352278580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288199) (lf 1103489673596534846) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 114358941221000) (lf 3539315) (lf 7305604289999667413014) (lf 114358941221000)) (node (lf 1482805) (lf 85772108103708) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 918836583665827898) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 693629111553441800) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 85771235688476) (lf 7305649328194964455450) (lf 1269787)) (node (lf 1414164371814563866) (lf 1035953268822163556) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122609976533143) (lf 8412724216084984234060) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510730430) (lf 8781541966586139164680) (lf 16510730430) (lf 16510730430))) (node (node (lf 3422871587) (lf 837769590141796363) (lf 7674674287159932289060) (lf 3422871587)) (node (lf 15235326147) (lf 6863008545114027376684) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 1103475376589717516) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 7231889365801174908940) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 8560181039900245147660) (lf 286739)) (node (lf 12148121765) (lf 981886979388424203) (lf 7674737338654227218470) (lf 12148121765)) (node (lf 125907840311429) (lf 1116987273641525292) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806307) (lf 1103512760522489876) (lf 6778806307) (lf 6778806307))) (node (node (lf 1400971) (lf 3490135) (lf 828743699055116308) (lf 1400971)) (node (lf 95119232770189) (lf 1008923970718318603) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 8634103146174271488052) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738633) (lf 1103512765488545886) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004465157) (lf 136348770959367) (lf 8560036930209727168534) (lf 29139004465157)) (node (lf 65424633159703) (lf 1035926880543096884) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 9150620990736868098106) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 6789140484234552836104) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 837764092583575563) (lf 8191246166121964421146) (lf 15944730714125)) (node (lf 1548469) (lf 6863008536317934354460) (lf 1548469) (lf 1548469)) (node (lf 1794139) (lf 8412724221582542372950) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 8559955859918876213260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3391803) (lf 7305586274501646270484) (lf 1335443)) (node (lf 15503646887) (lf 116553870278667) (lf 891813885987192880) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 8634085127377715462188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727339076) (lf 134703328296992) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 7453340371076686266388) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1117012563684425818) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301325) (lf 1053942375476953142) (lf 121510062301325) (lf 121510062301325)) (node (lf 1630363545429098538) (lf 666607513789169672) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7822230220957885309060) (lf 112160387719244) (lf 7305793441184017317910) (lf 7822230220957885309060)) (node (lf 135802505322647) (lf 119856968712264) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681647172) (lf 1117009263874179144) (lf 186922681647172) (lf 186922681647172)) (node (lf 7986798679) (lf 7453250292487068925960) (lf 7986798679) (lf 7986798679))) (node (node (lf 990895282651824268) (lf 819754091852234763) (lf 107756703318048) (lf 990895282651824268)) (node (lf 1564859) (lf 981870486714122268) (lf 1564859) (lf 1564859)) (node (lf 990912328639266970) (lf 9150621011627589025888) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 693631310576697356) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 8191048004439824875540) (lf 10000343173)) (node (lf 127555698213000) (lf 136348502523976) (lf 8781532985775163473976) (lf 127555698213000)) (node (lf 57729796874309) (lf 8486340042399976734772) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 1103496269055787046) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433739) (lf 3539307) (lf 8191264177221939052564) (lf 1433739)) (node (lf 3691421747) (lf 1117018059967332363) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 9150548930943806783542) (lf 7449731143) (lf 7449731143)) (node (lf 1648378493358686254) (lf 6051207670890045292552) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7896026205551422750854) (lf 128653062135914) (lf 747682203089240090) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 1117009266021957716) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856248672278) (lf 1035953265466703944) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130745) (lf 7674701293364533772296) (lf 16712130745) (lf 16712130745))) (node (node (lf 14966579351) (lf 1008905281906409524) (lf 999907975236206624) (lf 14966579351)) (node (lf 1597507) (lf 8634085118581622439964) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 1103489669972656136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 936825693675978764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3457357) (lf 6272640663966070390804) (lf 1368199)) (node (lf 129204361715875) (lf 963886877550231636) (lf 8191246189211708604484) (lf 129204361715875)) (node (lf 99740291233317385788735498) (lf 8265096207105371308084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526567) (lf 1103509464806129726) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3422724115) (lf 3424633) (lf 82466593570838) (lf 3422724115)) (node (lf 1387139475112869908) (lf 1008892088639291420) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1513254010252525640) (lf 1008908577555415098) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040927441) (lf 7231817306008113594376) (lf 16040927441) (lf 16040927441))) (node (node (lf 85231410240267290920763402) (lf 981870486713761803) (lf 7305676349792728727578) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 1117019161626607718) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101255893) (lf 9150611993433217990732) (lf 15101255893) (lf 15101255893)) (node (lf 991329) (lf 8560226073697495678984) (lf 991329) (lf 991329))) (node (node (lf 12013838499) (lf 918834388870463542) (lf 8560181053094384680996) (lf 12013838499)) (node (lf 14161633475) (lf 7896026213243641315372) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 1103496267310956556) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260711) (lf 882782497342357516) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 8560226075896518934540) (lf 1106053)) (node (lf 15369281669) (lf 1026922978950807610) (lf 1044928579018031146) (lf 15369281669)) (node (lf 1026932878448541828) (lf 8043735273822407524396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504023779) (lf 1103486372377247766) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 3473755) (lf 909808493555744788) (lf 42334217805837)) (node (lf 95119165653132) (lf 1117010364392734806) (lf 95119165653132) (lf 95119165653132)) (node (lf 1495239061920104516) (lf 9150639001836842729524) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136904835916005) (lf 630578716770140168) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190675) (lf 85772108652572) (lf 7674611229068567592982) (lf 99516071190675)) (node (lf 105015777091763) (lf 918834389742878774) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430150867) (lf 981896874993221704) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 6789149491433807593480) (lf 1859795) (lf 1859795))) (node (node (lf 1279038238836817932) (lf 954857688062918700) (lf 855774093314916384) (lf 1279038238836817932)) (node (lf 12685058205) (lf 7896026204447548293148) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224209946) (lf 9150621006130030886998) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 6051207673089068548108) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3522875) (lf 8559964871516177481748) (lf 1089541)) (node (lf 15637733541) (lf 119855827861576) (lf 936856480001851440) (lf 15637733541)) (node (lf 127008023109831) (lf 9150620983040286703660) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603338648727093284) (lf 134705073340448) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385035) (lf 3539301) (lf 7305793440084505690132) (lf 385035)) (node (lf 12819226795) (lf 1035951068658057312) (lf 12819226795) (lf 12819226795)) (node (lf 990906280989769868) (lf 8486421108292781178934) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407411962059) (lf 666607514862911496) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10256777044238822162438) (lf 117657945825366) (lf 8560172038198548529174) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 128653061865544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186922681532436) (lf 1035945568885194824) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130791) (lf 891787497708060680) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 98960878764043) (lf 882806686598234144) (lf 4228128799)) (node (lf 1564847) (lf 1053928081825792028) (lf 1564847) (lf 1564847)) (node (lf 14832853197) (lf 9150639029324633423974) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 693631311650439180) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 882786895388737556) (lf 11074117765)) (node (lf 32438613270563) (lf 954875280517398604) (lf 8560181064089500958776) (lf 32438613270563)) (node (lf 12101532530700077023300) (lf 963869282075738164) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 65427854647335) (lf 134703462531120) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695879) (lf 3309935) (lf 8560226080294565445652) (lf 1695879)) (node (lf 12550840499) (lf 1117019160485757030) (lf 12550840499) (lf 12550840499)) (node (lf 14966989007) (lf 8412724203990356328502) (lf 14966989007) (lf 14966989007)) (node (lf 16040943823) (lf 6789077433839769534472) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715094462601) (lf 136349643530360) (lf 855768595756744730) (lf 101715094462601)) (node (lf 1515673) (lf 1117010365533585494) (lf 1515673) (lf 1515673)) (node (lf 14430134423) (lf 1117019159478976584) (lf 14430134423) (lf 14430134423)) (node (lf 2007229) (lf 7674728314962298044424) (lf 2007229) (lf 2007229))) (node (node (lf 1297089471455674396) (lf 1035926877187244043) (lf 1044949469739221024) (lf 1297089471455674396)) (node (lf 5033746499) (lf 9150620974244193681436) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 1103503963624030216) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 8560027917512914272268) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188989884648439812) (lf 3244369) (lf 7231871355800711905300) (lf 1188989884648439812)) (node (lf 8633913991695816810634) (lf 981901276328181844) (lf 8560289157077627813956) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 8486466143189543338036) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143297191) (lf 1103503967650562116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570224147) (lf 3539321) (lf 891795194289324054) (lf 5570224147)) (node (lf 103916265447573) (lf 1116978479696379932) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448525) (lf 1116994970222919738) (lf 14027448525) (lf 14027448525)) (node (lf 15973810384) (lf 738665108095631368) (lf 15973810384) (lf 15973810384))) (node (node (lf 120407060603027) (lf 1026906486007955484) (lf 891797393312710682) (lf 120407060603027)) (node (lf 105015911276715) (lf 8264916049926136627228) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101255833) (lf 9150548947436481200212) (lf 15101255833) (lf 15101255833)) (node (lf 3227907) (lf 666609712812425228) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 1008906381418037302) (lf 7305676356389798494246) (lf 15235080355)) (node (lf 55530236715075) (lf 837764093523214380) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510338081) (lf 134700106776596) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 7231952416195958210572) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 675621310113693716) (lf 1597573)) (node (lf 30239724199971) (lf 1053944576715079738) (lf 8560118005998136262698) (lf 30239724199971)) (node (lf 1630279) (lf 8634031084182186917932) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 1103503964563554326) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887797121271134789642) (lf 3211615) (lf 1071938082557001748) (lf 9887797121271134789642)) (node (lf 1433647) (lf 1008926169741606923) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 9150422830154240180278) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 630578717843881992) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516071190661) (lf 98966248153140) (lf 7231952421693516349462) (lf 99516071190661)) (node (lf 105015777091735) (lf 1053942378564239414) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 1053954470104891464) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 7453232278088559411208) (lf 2040053) (lf 2040053))) (node (node (lf 103914386186381) (lf 1008900883591462956) (lf 891803990382395424) (lf 103914386186381)) (node (lf 11732412989545260630046) (lf 837755297430192156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350171) (lf 9150593986731289870426) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 6789077436038792790028) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3309887) (lf 6272586620770541846548) (lf 4630585349)) (node (lf 12416491657) (lf 123154631229512) (lf 999910174259494960) (lf 12416491657)) (node (lf 1035945575865442438) (lf 7896026217641687826484) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108474179749) (lf 134701180649508) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647215) (lf 3457383) (lf 8560172037099036901396) (lf 647215)) (node (lf 16040583343) (lf 1117015861950873696) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 8486457137089800208438) (lf 5436465227) (lf 5436465227)) (node (lf 130857656139978) (lf 7305577260705321746440) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 118207768879251) (lf 119856969113690) (lf 8191246163922941165590) (lf 118207768879251)) (node (lf 171527639580724) (lf 1008918476918358092) (lf 171527639580724) (lf 171527639580724)) (node (lf 14832803989) (lf 1026940568519524424) (lf 14832803989) (lf 14832803989)) (node (lf 2023639) (lf 7305739390291907379208) (lf 2023639) (lf 2023639))) (node (node (lf 6375596059) (lf 963869285364187188) (lf 891817184522125344) (lf 6375596059)) (node (lf 12819325087) (lf 8265096193911231774748) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 1103466580228128776) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 7305604284502109274124) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 999880487445200916) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1026932871938015243) (lf 8191291218610912624696) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 1035926877187407924) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108608643271) (lf 134705744511024) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7600842271574581133446) (lf 3391859) (lf 6272586621870053474326) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1117021358502264843) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 9150611981338590085174) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 7674521149379438624776) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876937) (lf 810733704162213916) (lf 999883785980084250) (lf 10268876937)) (node (lf 1531963) (lf 1026943870544150624) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 9150539935839179931724) (lf 16577650887) (lf 16577650887)) (node (lf 16577847487) (lf 7453376393276635529224) (lf 16577847487) (lf 16577847487))) (node (node (lf 1335331) (lf 1116991671687872519) (lf 8560054952304818077732) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 8264952087519248678956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321431) (lf 1103464381473275916) (lf 15101321431) (lf 15101321431)) (node (lf 3326241) (lf 7453232280287582666764) (lf 3326241) (lf 3326241)))) (node (node (node (lf 684626317392527492) (lf 3424597) (lf 8191102047635353419796) (lf 684626317392527492)) (node (lf 26941055131685) (lf 1026937269984591883) (lf 8560289158177139441734) (lf 26941055131685)) (node (lf 129207314800843) (lf 8486484157588052852788) (lf 129207314800843) (lf 129207314800843)) (node (lf 8781695141208057757862) (lf 1103496271203270726) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403111059) (lf 3383707) (lf 6125057705276382412822) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1026915283241828396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 9150539925943575281722) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 882780298318970888) (lf 974899) (lf 974899))) (node (node (lf 6862900449933387776138) (lf 1053928084040663068) (lf 7305739400187512029210) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 810733699665920028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711852185) (lf 8634085149367948017748) (lf 16711852185) (lf 16711852185)) (node (lf 3326211) (lf 666609713886167052) (lf 3326211) (lf 3326211))) (node (node (lf 55528357404707) (lf 1116992771199516683) (lf 7305739406784581795878) (lf 55528357404707)) (node (lf 55531042054213) (lf 918828887084433452) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 134700106907668) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375405) (lf 7305766414088694906892) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p39803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c03a800504454db69b680c0a8230aa499a536f9096217e47d885e890f0244243484d8be617423d1c0c126de04d203cc0c10f3e1e8c47c88e90f12213403c842a89170244245540b837a0214a05540f89ae1bd2a06c06300f3001c03c5343861a4d0aa05c0f328130c349d0540789ce1bd2a02c6550f4d500e01c809ca803195436747a781821e9c9ffc8a511ae1b3a3fcd3a30ff14ff62639384a7f312fc03183d727f14fee03193f9889610b29fbc4cd0c9e4e129fac8f910e613ba409c8a510260b229f9c4ff01bd1ea63d480c0a7e303043cf88f90f1201e29f7c06302694fb6355846ea57317d495c5385889a018c9c253eb84fe0b0a9f4c79f01811e363c688e9101e0b229f3c36107454f9699b8224a7ab4f5406048df91fa237c38353e383da0a723cec79d0fe14f8615182c8a7bb018c9ee53df86c20e7a03dc06300f54f7601e8074a7b70a8c9a153d980c600fc2298076a7af17d4279534380c64dec45287f10446003c0029342a6f7018c3c887bd26f54db69b68226a7ab1e9441ec8d510794f4e2fa934581824d140ed53d18f721f129a6c01501824d343ba47fd914a1ff29a9c08f26a54f3e03681cf0aba0522429c84110a51f2645287c8a64f4c9c9da538ba71603023d0c7a101814d3e1b080c1269e05ba95cc0c109e64ae43cf53cda74a07529e5d3a30f314f260798132a78f14342e4859484bf021c12f482f91fa20ba9e2c063036a075409993c38f721f629e0c39b273d1fee46a87fa8f3b22943ce4b4d96222d340888af4a68f4d1c0ec47858f0a220a449c8fd112523be47888eea77f1e9c060487d91fa21f29dec2d105dd4eee1688364a7730ae437953b791d21fb499a53b585a20bb23f4c33b07991dce3b987e8a7670d241e253b189b2037a9b3c0e126cd4ebe0b5939ea75b01b40e6831f028d4e7e168939ea75703049a687f68feb23e43fa53a983a2037a9d3c8e90fd94e963ec93a391d21e329ccc06727314e8603280c126de04ea9cfc2ed263e0d92416c8ff10591de63f6877911a61b329cec2a727294e6e13087f7101a0b129ccc03b00e91e5e47d8796a72f18c499dc707267622b29cac0c10f3e1dce3b9939390160b229c8c8fb0fed4db69b687eca6ff019c9bf538f836606349c6c0c101364e2e3cf88f90f294e2614282c4a6cf022c02680aa8f03214c06087810f511df63f487f10ee61df43c4885126cd4e1e3d180c0a70b03043cf87a30ee61de43c4884d26cf4d9c03c538391d221329c0c7f1114a21429bfc1e504494df61eb854908654dee03a800302654de604c937785864dd63cb880d91f620329b9c09109a6037a9b8d36f01814dae9b580c08f7323a43dc536f8f724db647487a2a6d71e943338132858f0b1c9b4c77d10254d9e003842ca6cb08dc37947b591f21ed29b1c065007a4d8603a933181824cc43c4535f81821e7c3b9880b26bb0a9c164535b91aa1f1a9acc27d05854cfe99f87e8a6af06ec099535591f21fa23e1c8fb0f854d4e0f6827a909323e4424535181824d3e3e1934d91f61e82431c7c711aa218a9a5c7d503ad4d26033822303aa1fa447c87d4a68f03049a2d3310fa9060e04681828ef71f6c3bd881105911eee3dd88d50fdd4d0e099807526831ed499fc8f90f114cf63eb87ad91f61eb299dc8ff11b94b0e04892c2a6731df43f848c791fa231a99bc7f101821df43d3533583ca088a999c2c30182202c998c8f90f3d061e0468186a65f1b6c3b3531fa63e20b2996c1f503ee1c72974c39325d11e163c288f4a657029425d532982d6064a993c8ed103323f440c53238e4a4c8a992c72f08521532991c2d505fd4c860f88034904723fc411531f91fe205a98ec5090a614c6e2db875a91c32384383531989fe1bd298bc7cf10ff23c443f4891912223fc3e54783820e041438e454f8b2a224c3c188890a9d4c561ac93138e6a4c4638f86a70ea51e1e3c388910b254c3e2ca8365261b22644558834a61714bc2c9930990f64c1e47f8890a60b05ac1b453038ec60f22980c59525ff1c1c44a88f111c1221e47f8886a5fb180437c52fb86fe0e041708274a5f30bbc97bc81f0f0a220c29852f5870e4bce1ac83cca5d74bac38e52f18f9e206e478881aa5df0e1c1e452ed8a1a1652975c02f0062189a974c5c5014a06aa973c2b704e54b9615a8274a5c7170420684b2a5c316dc23d84b2a5bf141c29752dd803600c420a52db86fe0e0c04781ed056e09d2146c1ed051a09ca96cc3af06fd15962b3856502114ade1f492b6a5af024426d83e909154b5616292d38fd223e440552d187160e0a41cc8f910714b3e1c8875aa59b01c421d874308714b2e427866791aa1eea32fc65f0cce1c72964c38905ae0bf2963c0d101ae00d20f8c1ef03e21c72962c07109b610e2961c4dd09154b0627280dea57f16f425b52bd897e13c244ec8f911394aee2de84baa57323e443952b78122136c24152b58bfe1d6a955c09107c64aaa959c4d5256301c41f0843aa55f01ac26a843aa55b01ac072807ea557127c2698482a553135421c52a78e1a4a962e292a387321d6a950c70d07264a7e2e2875aa53b0ae413b529b83e609ca94cc8ed115f23f445752978b7a1d6a94ac4610b314a4e33b928ca523041c0c0528f8a36147401a528d83e60ad4118528b8b924a262868592a50f13ac942c42908ad) (ReplayFast.packedGroup 6 0xd063a58340a98307849ee933f04450b5616a82fca97f138422054bd8ac24aa2a5dc06d039a037aa5cc73f0bbe1da2a5bc05b01f60be40a98124a96b1ba43b2534b8f6a4d2aa59c6190c8152c636a86c2a95f03ac09987bd26725042a56c3050fe152ae01c8074a953037428154a78b1e05caa52c3990535528e1d680dea583074496054a187a210aaa4fc6d701bd52762b0814e8ef31de49bf549b807601d2a19c1cd00da50caa4cc15900fd525e2b08149006210e2a4ac1d70136524e3cb87d6a9234fec20c548f803601faa46c225002610b2a45c21b29131a8c1275487865e0c9c38e54858546193436643df87be1eaa960c2bf2581520e30c86c4a9031ebc3cc547f8f76089a9d2d3a503ad51f61f0947b8ab2138421c547985a20d8aa3bd0090c9e4052a3ac4d50a0551ce0d0875a8347038c0d184af015951c61f08414a8df00cc20b546d8e3e1d6aa35c16300fd4b56151864d25aa0892a34c5490275519e017821aa8cb062409653d1826a4f440b854638aba0532a30c6c50c32189410d545f87c21102a2ec27d015d516e3c68076a8b317043ad545783e2086aa2ad3a300ed514e27192b08ff30a8413f87f8a8a31dfc40b544f91564edaa26c73f0ec9512e15f84e301bd512631f8418a88f1534a22c88f1089510e3da93568f3706cc3cd87db03a951063c68074a87f4e8c03a542d81c612b4057542987c21062a05c055025e049405580b3005e038c971821a8ff3078c01e82610ff201d2a01c2c70f214ff69a08074a7f70f9c1f2871ca7ef01d49a09356a6b34d6405553ef85420b229f6c73f0bbe1d929f4c823102d4f96150827f03c64e6a9ebc5c327170e4c0d5537d85464db6021828526d94de6028807e8673158421c433386661c5419c533580ce4cd29b6c08326f14d8e041942891ff020c9c548fd80ce4f9247dc06726d923e604493fc91e30a8c9fb477d80d21df2474c1b526c5239e26193d691cb02249f648e3855e502a470c4c926f923760da942c91b706d49f748d9836a4f6a46bc4c127f52356041940280eb018c03a407780c601da0b7c08502dd088e0338222813b020c04e4261810e09820b8c08502e105ce0428172885f01a4217442d80d210b204cc083013111a60448468885701a4215443380d210ca218c069086108a60338228844f019c113413b80ca04ea09ac065026904de03281368273019409c413380ca04ca233c08908cd11ae044846a88db0224236409b8106026a04fc083013d098e043826288df022423748d191e2238245ec8f11179222e478888a904f23c441348b191e222c2435c8fd10d5200647e88008f9b23f43e6477791d21dda3f2c8e90fc91ebe47487ae915723e49f4477191f21dc242ec8f911a1210e47c885c906f210c41b482190862082404c84310111f4e42187d281f322ac07c489991562262447c8ab111d220e455888290e322ac438485b9156216a3e8c8ab0fa10f7e46d83de9197236c46548bf91b622fa437c8db10dd216646d88589167236c459477f91fe1dfa462c8ff118922e647f88b89083210446c48c39082230a453c841114d21e64208878914b229446b48c1914a2302415c8a510551f9e45287e691472354451482991aa20a23edc8d50fb51dd647d8774908f23ec42347e391f61f8a383c8e70e0d211647287068f57238c383477f91ba1c1a1efc84507bd03e63d580f8802b1dfc00a47778eee00523bac77500291dc63b88014a863018ca18543d86c206f4155839ea877018c0d9803b031650c2a1cc2b70daa0ebc13d541180ce50429abc0f300ca4d5aa17c1b3285d4b9604792e4a5cf023c973428d811e0a32954c0712551120e04884828167022c05940af811602ba321c7210c854a4e0379292890b0244242448981221222118c06f046109ee047827a84e7023c1394275811e09d213bc08f04ed4a6e047929a84f3023c13c443b80e210ea0a3c06d028d0536036814c829f01b40a740ad811602b2055c08b015502c604580b0829701b40a5414980da0522320c7210c81191e39086468c8b1c8432245438e46150a17fc72505fd0c06392830085fb1c9417e47538e3e1d4a948c08d25210606046818082ff02340bf4185811a061221ec071087910fe038843e887301c421c52c98e4a4b22962c3e925894a36037928ca86f0a4c3ad5435809a038403f5433857e4ec29cdc087273550c69e68074a85f0214076818b02dd4f7e3118034a7ab2074402c8db10093f3615282c8834f0e4414a41a5834e1d640d2480d901a06340c58f88901b3f340c7905a8fef20343fb53c9837a019c18693c88f3f18fc20b40c18182130c2fa879f11f24ede43984f08f8f02143e343a7a7aa0e9a220c07108811f1e0b987c704c51fee36a876a8f8f1fec3e3483f914a20fa3f8c2af00ce06f49db93de8f931f243f847ed8fda23a441d48679082219a3e0c8f90f814cde99b8228a66b4cd412c92d4a85b03ac099407f80d601fa9d5d3ab04c54a76047929ca55b014c956542b84fe4ccaa14c2852665089603382248183130c06047a58f4a0302a13c067061a4db2a12c4d501bd508e26b80dea7174e2c04e53b7a76e20ea3d8c8d50f6150860319360a83f021c9d0541d90921e229fac0c127ea1e7aa0dc7c3109550661529394a82f09041e2541591be22ea9e1d3c303b54fb61eb93eca827)) (q (ReplayFast.packedGroup 6 0x2aa60b58aa8904b00a4066814f2b7656b40458759011e0a6401480cd029e0244046882513e626344fe816b04b245c423089ef0ede16f44fb482582620b4c39695af104a1fa418955bb81220234adcc51f0bca16c2ad7c091105e0d941b1876f02d656bc12c8abd29c22aa2ad7c091133a53844d055ad8122023ca5855a38ede2af28aac76f13413eee7e38fbaa0ab00a40668147029e15dc0aa95b32b5200a4066814702b641540a785630ae615dc2ae83cb07361d940b586d50db656b4169872d06ca20c43b78a7b157a2aec284861111a1415601480cd028e053c2bb95af2b713f1ead19055031e3f1a7ddcfbb22ad410e045808d22aa3ee40c89042aa6b1c94a9a55b98ede2a82adbc1db2b6b50fc3ec55b38ede25d2ad8c02900321c94391812cab5f0244046851f0b5d055601480cd02aa051aad6c76f13ed4fa639682d3067a0bbc9f48312ab570e4c1e34155811602340aa81a4ab5300a40668147029e15e451185771425569e3ac83ccab4b1b5437a4a138ede284a7ddd04503223eeaad1c18b031a3e0aad0c73f0ed1567e9a08132ab3b1bec380854cab3707e40fd871cab33021c15093beab2f552c1cc80aca6df131c1eb843326de11baacac06703c21dc2ac9c4cb07ae1954219559181e61e8aac7c485091616dcaa7558d81121324455558b83920dec0bf55898d5209d2ac3d2ab0b5614f4301858cab0b138c21f558383da09ca52ec60b0c692906aba80df011a0e0a513ca41144e0ffc52e4a4188020fec52055818922123c7c254eba9d610aaabfc4e30ec955f615182a721050fb62ac83ed0eca19b421d557b8cee08c2abcd43f0f3155de9e58098aaeb023c15b80deaae703ac0798f74aae31dd43c547a380ca1e8aab7c28104bf079412f556d8722029c14c47f785420b0c3fb825e84c30a840f1827f04c155ae267864b08594dde1429377013955a60e380ff029d559e2ac956589c210faaa6c4db2a99558e81a8559205d4dc60da9371027155861bd92e6aabf15bc20a555d87520b741be555b8b8a02a40d755598c1218c2aabc5070a61555645c88aca72f18249cb55538b761d6aaa8c73b0d421d4aaa7c51f0b5504be07e817e825304bc00d8128aa9b0fa421d441d8c5e22c446444138826007c20e554b81c602baaa4c059094e551e1f18414aa8b20841765543912e21bc24d554185ae0e0aa9fc87d115e18bc380852eaa7b14642a1553b881a150aa9cc38f042a0c02a9bc87f0a5d0f9638b86430c82017c1f28414aa6b0e3c3ad5533871e0bfaa98c40d0c8954be98f93bcaa5b09ac968552b8c321afaa94c5b708f616a2a85c085011254242848ab9912a286643f8530934b187430d80348b3714642d44195aa1628642cd8195134a225a0cac195157217fc37a4a19aa16166c44d883714321daaa85c59b112e232ca85552787161d6aa92c4fb0c092a9e37186e101be2a0e280860494c71b8c06f459b832a2ae42cd8a832a161dac37a8a6310d220b450c4a83832a2ae4541859b119a21c43028a638112020c27384fb0932298a54ac8051065166e04280890b8e176c2ef8aa7152a14342cd55238222065aa90c8090515547e1b7875a9507021404485b30b762a9ca848a82aa3309ac3604ad98c32190a50cc085010e0e6c1b383af14312b4e135837c958f21bc44b4195aa32243404080850112020c043819515a61b543b287670b8e0e6c0e883af076e28641b38833106a269444c8597154e179c2cf859d01be3f044ebc0e30de906563b78ad90e3e02140438ac7119e20dc0ca875b070e0e3c50c89d712fb0b441b44195958e233444c80850112547c5419509154e16e42db897d032a298a563c76f15b2542ca8d8ac70d421bcaa8fd519010a022404385b50b82170c5538a6312fa0654a8586b30eca1d9c38087030b8e0e6c1d7930f1431065604280890106233c46687d310e206542fc8498aa3b07b413a551b8112021ca8955198e6a1dbc56c551791de23224d2c8cb121a02044d2871f0e122b643b78ab92a161d943b381d1076e545637a950d89ae140406f550b8112021ca8549a5aa1a4b3c4d255138c161acaa86c0870106201414588cb10de0224a8684e70932298c27d8ab90ede2b6439a875b071e275c1008ac72a231a84a87c3590ea5543604480870dea542e36486b10daa2b4aa84c5090b31541e033885127064ce4a82d3872a07002c11255018112132c45554ff8b6e16baa7ec3e108715056a0a865aa9f7016405652bb890e122c1f192baa9f30f5c22694eca9ef0a941cf54f58c3e1afaa79c2a5074d53c62df81aea9df00fc22394ed885a53aea0e8076a9d316cc2de8181003602b2026c04d0159539e28f85a8a9cb071c07f817ea9c71cfc3b35493860e04ca3fcc0992926075a309c1b72861142e0e0830d026504563fc82a903ca018c043803b273203ac3c4878b0ee24d543fa87ad28224dfc131873106120c2c1868613273e0d9408a88310a162342a70c51f0b66175c2d454df8aba053aa6ec17f0306041c2d453df8c4a4f7aa6dc66d0ce61c72a6cc5c30eb5535e1f683eb0e394d3e04382ab269d4eae04382ab06c24eaaa6ac5bd0965534e99f8224a9a30c349e487bb044552be18694aea99f4fec20a54cd89aa10eaa65c12b0b8606aaa39d4730155532646888950b25531e2f094c58dc21d92a61c6550d99) (q (ReplayFast.packedGroup 6 0x1a2c31749f78d9209644fb4a7b94ee0244045852f0a620fcc1ff810b09722b44a9c85c513ca04444c34a7781220234282850929fe2aba532c9ad019e0244047802b0dde1b0c570825922aa294c54380d1005a0064047869d0d462b6c21d8ad108320ffc91392230caa47d24f9c31312c227cc4d64a5b916220c252bc38f05f927de35786110db62b6a4f9ca6d150e2b0c06880c3011600b400c808f14a6105428184eb07f648948028281246d1ce639c931093df3e847fb83091fb525c6046808b1f2640f482183092b92407234fc0cf005608c434f89698e6e1d4a34fc0cf00561a7c1184961821e4c4a4adc313021e4c4c5004313821e256c3b78fc7062625844fb8969230227ca4b4c16b0116023c04695ad13fa09647da80972b4627ba189c0f9021e256c3b783131f8e25c44ba85bb12d125c6a3087231f8e25c42e08fe52b5a295a4b8cfc712e21d6a52bc0cf011600ac0468aa914ca025c52d4971871e25c452b95ad1579295e067808b00560234ae28a57012e571c52dd1151f71295ead68a6492e3023c04682591f3625c452b833d22da571452d4a57ab8a26ea4b8caa102d645d2189c0f9021e256c3b78fc7012200a400c808f011a45a44b88a57062656b455e825922ea05ac55085af0e1a1d6c1c7812d139e044419e90868627043c07c903f2b8a56b41898a77155209647cd4313811e023452d831314ca09648b64313867a0c4c4dd4a77819e022c015808d2b75295e067808b0056023453d95c5207e295c53b809702d645f288acf930e9608c434e8fc292ff02440479483011600b400c950092e3043c07c897512d3571481f896912e24454ad6897ea22b033c048808f00560964230921d222a1d2c184922b22aa47e28b4c10f2b4d3f9612c80cf011e00ac0468f9b14b645a27cdc0cf0116023c01580971f363f927c9cfb91f260c247d955c7ab5a2aa2addc09722fb45f47c9874b06123f0c8aa8fb2a2eb033c047802b011a09648b4d16d21be1d2c184917522d2455634e82309f373e6c1848fd904621d2c34e8fec9f8f0e4c1e649a1908a2676441852e932b220c422498d8da61bca4adc98d021e45544ad833d0626262a4adcfc712b61dbcadd876f134226548be816b133a46062d9903ea2fb0244045802d003202347dc9181092610548be55bb9342568e2de95c4a2ab24742be9154821f043cae083571239540620c84b8a2a71c8c3ad4fc7924245527d8c8b310393ebe109829688bf0b3c177410f821e117a490c39301160234add445f86ae249a087c35706a2043c1eac39307a9095e26587a682a354049c9410f86ae245c014835700320d44092827d0122022c047802b011a3f1412c810f2b96454c4a789212906086c4a482011f61043e1ac815106ae0d440878029003204947e2825901160d847e383c304ae571c4a7425782d624fa087c029003204947e2825704aa096407c810f2b5a568a087c029003204947e280910116020404695cb126a17048a98fc11f263ebcab98065036a24bc490810f08be518449f445f88ba117c9a65153850206448a955cb811602347ba8281208157260c890dcab472aa42d995a294b725a40b58a5aab8f0244047808d0b5e16b438b93030d8d5716048808b09f612daae1c60b0c6140fe048808d0bb616b27e2c08f207e3f140c6818f20a53f1681f808b011e3df40c58fc495532aa44bf55bb8b7e06aaad8c4610d5956a630582590d5d532e2308592a8c3024404683158b6a0c5249ac9171242044449a516585de3ede40f8eeb9106555a487c60b04b220a623086b2904b208444243d5811600a400c808d299606921a1c08b011e02347d891630502459218ac5190b5d055612c846122e105461ab895681f30334014814706ae0334ad48155104a570c014814f2b761cfc0a38579130e280455782d302d60d9441a889901f21bec37e87310b2a2b6c2e387650d921b9457095bf2b8226b207cd5a902aa20940668029029e051c2bc89872b762abc0b580f9011a023c0458fb5012200641e68fb707220e3c4d6827f04b23ec4a308ae081f356a441280cd0052053c0a3857914020b4cae18155130e56ec557816b06ca20d43e880f9032605440888573150d05460668029029e051c2bc831481f356a441280cd0052053c0a3857914020b4cae18155130e56ec557816b06ca20c440d819101f240fc0a8831593ca0c4e1c783cc82a3022c04782f103fa0a0c14b89ac81f3055441280cd0052053c0a38579130e0644ad48a0105a604c4ae195bb155e05ac1b28831104e0c5410e8835113221fc40d8837121e0244040808f011a05441898eeb1de60aa40f2834313ca048c54385090a6a1c1c07c859507aa01140dc84c926990d0e17881fd048d0c4e0aa95b1104a261c0c895a914020b4c09895c3019a00a40a795bb155e05ac1b28831104e0c54189881b0e7e020400c802b007201d43c4878f10520d0c17382f105ca04b428b871d0c0e234428985152b29453e2e38768a07b022c046914f207a06447d955c3873600a4066814f0aba158c3b455c1872256baadfc25906d21abc8a8c8cb10654156459862e904b4154412839b0eb20f2281fc08b011e02347da9151032240faa7cc4c729f120960aa8029019a051c0a788250ede15dc4ba55bd8eb256be045808f053128662848a1910612096ad4882520a9) (ReplayFast.packedGroup 6 0x238c7a8560fa62a57d4486806b0892112c2218f5b2c12578476380eb0a8a01bc79284e70de2581c0da960f055e1d8c7a8516d8892112c035931508863d6caf08ec72c1257d48b69606abc305842a0858ca2db06d42c780eb22da04d477a87b70b4e217cb138f6a921b01ac224806f08963c94b0484e70b16160c0b08ec72c0e03ac0da8f5d121a3d443b186f0921b018418682af26d6583c214890c9ebb1cf4af04eef8886112c27484eb262a035c069806b0046586479e8f591b9e5894b1485ef0a8a3d747778181030e170ca02c38d0eb53d76035806d1db201bc78d8061010a06ec4718f4b0ec63d741589404ac5301ac6e7806d1db201bc78d93150a3216d42a181610b161514b148eef11c63d2cb15c3c30eb558a60358dcf0046005c3ad82f7033a0492b12c06b088601b42258ed90b1a160c0b085451dfe57ec0da80eb026a1edc3dc885f0fb258942c7916d1dde169c7aa962787ae119ab12c06b00da3b640da806f1e36034c01196251dde06040c481d4ac4b021447195911e960ac43b18f5cac4706ecac8562181a6008c0c091f9030d587e2db80d3004653fc25b819f02fd586601380172c3258763518418ac371dbc56b56198a7a150422593152c3127864d489e104022b32b0cc7230eb6034c062806b0046005c7ed8391072602ac0bf96152c2f3b9c7578e91031a3ab2773d6171d2e063c77356178322062c74a56158ede260ab09c2010c6d520604d94810225584603580830112241c75084a71e81583e3d189090ae62402b06c2a31e65582e038806b1d8e112475f54ed80260014a76560980e201b40358ee308923b6ab03c07100d63c1c2248f00ac0b1cd43a955e5871a5792b01c6090c5d58062839324abff0e441e655fd8896114492355fb80e257ec2258451216d57ee038806b1d7e110c75e55f98e7657de1a68752abeb01c403595f524fe11547b155f5889611247b855f3a7ba1e2411088aaa9df0f44a775451a8a20bb2af8c29b2ab157be0118017024e0e5c09547f180da01ac755806f1d6603540698023004a0e441c38393078609cc0bf8ebb1d6a3ab418687f0abdb08a43dd813aa637035c062931b0a0557ae17b95e987260492988c3592621579e39d8752aab70e64aad55e58b7205e40d455e3861a4702af0c07100de1b6c34155df87121d6a94fc397253d57761d792eeabb716e43ad55d99f6e4ef2aebc825277957564a58929085224da989c35d2625574e038806f0d03185c34054458e5e5114992433380de01b41da8332aba31e3c427844b281a10aaae7c6bb0d7a19eaa7bc1b729ed57369a08138ab970a8ca8355c9854623f23bec77d0449571e13d827505ba57161c5837eab771584aaec1590291551e0f0954585620892a80c4ed29a7515443b53d1a58e10ea997c4e308754c0625383e30905489e3a08766a44b0a9c9c352238b4a061a432c4690d9a2294432521d815602bc8fcc38d253d47d62c88172a2fb01940e193be8a4314848bac3f10e3945ce2d392b6a2db06ec079818b27a145a632a86ab0ef1458e0ce812ea2ab13f43025115873206aca7890df81fa061a821c4df0d6e0fc4242503f9196225a81ec3872ab918ae40b88210efe23dc315874c96932c34578811116912be657c809715c93f96169816b26013f6e1c3875a9f731b6c7cdc73d0ec93e4e3a3871c95870ffc55ec60b0c5d1bf637e86ff25f129de2df860494cb1d041da87689437147c2d4954d0ad9285e1ff953e8a5b1c042968634942706ac0d48055015d282623d84b8940f1a2c304862f092e27de43888b493df190c320805f2a8d27a6437849c883b182c20e86ac9323182c45688c50d5925c61cc80a90531259602c80b292c3493c7a4844724b1256e0fe86308d3f182c318829baa8a22da10cc08b011e086414d45f3841e0a5a1a1d5c101f10c4ea69807681f317cc01580cf01f208c4087c6db0de503e62f9810f0626258451189e913220244045808f049207f407c9483042a287c37989b30d920b3c19e82ed103a232c36d8a1b0c221abc34f868d140d03e6087831312c2288c4f4899101f20d0a34fcffd050248c22f9c10f0626258451189e9132203e4067802b0d461a7411883439426281c50b808b005a006449095a312ca282420b809707fa27ba189c95b06860c4c49085f30b02245a2f9c10f0d3e248407c85f302d600a400c857b0b02049c4b845f38b0217cc2d9893e8be740fc2c0893e86270d0c490895b0626043c4d689872b4603e406780910116023c015808d14da025c2f9825915c24604557816b1f2608c430f86e50d8d17ce045808f011a3ed40b59181155d0d0e18980910116023c4b089ad0be61c8ca308aaf068629b4ad68ae104b211847f58097130e27ce1c994d88687518455789ad01220064047802b0b8227cc570948315a2454c1c9838f130e279410d816b04020d0a4f9c9ad04b21704a308aaf0e4626b4048808b0032023c015808d0eb612e41c9838f081a261c4f2821b15a205ac10091628be70c4c4b08a8713e629dc56189ad12b6043c07c8091011627dc25b85b70b8a2abc4c3816b0be656b457045f385a6023c046825922e645b486f85f3060e4c3a4fbca87135a294c53289f695530e6c550c73d265d29ee1cd876693ef024404786f314f6220445988cb13ee2b84a4186c50da62b443038adb07fe)))) (q (q (ReplayFast.packedGroup 6 0x269e037907d262a18a4206863f20d600f40f089a704fa08143f2880f213240e615182c2934f031400b80af1f16269c1429098934f1dbc4d448d3888e21943ce90bb00de41f40369033262a009c00b80250b061064881854520ba18a483581b5007a4f740f087890f161ed43f1813911b6081484c830d01e609f413f90b1209a55848464865804e005c3918721083238123cec0d7018a140c37788d32182424c3ce8865217212847ed486580de41dc32a82b1099e01b481680d7018a140c24680d501a60184011802501120f5c43286a90d56422413a827d07164ccc3ad931b037617140c090468f3b01bc83b90c10caa0ac4267848d01aa00943ce90b907ae219435486ab04f642223cec06f20ee424c86082b1091a035401284a109461d6c7c2839104e64224140937f0f3a2352469c48d093e12b4255875b070e269c1c888d2a04b3ddc0da8f72934f01bc8388f7b072201bc841907b01aa009413986c320de0a0435589a691a701b403088d32072427c83190d31f220a8c0da8089098e380601c936091a701b403084cf1c02416c81890971f1206d4041803911a5380632a82b1099e03540368061004a02241eb88650d521aac13a90251efa42148298039036a234e03a93a32449154e3d880d701aa0314038806f004a154c85390a31c0241cc2818447089a123485090a9093e12ac37790a50eb642ac26383d70562195443286a90d56421c13d838b04e9154e98a88d30aa657d2469d31500e2160c2a088d3236f46dc229844724ad46de923844d2499234e03580710f623984377896100de01b4030900d248e47f488f91b7099e195415881b50d9e234c42093a72a061ea2806c07100de111c01f91ff245e0ac4a204e61a4a6111c92445538f6201bc03680270046005c01285450ae629a4223844d1cc2399492f9201224646ec92492610ab6154c0da8419220618a431c91e70e3a00f49ee81e10f121e2c3da87e311b604e410380f306060c34173918305ca0de49224e61889a111c06b80c50a0639848065103804e005ca24500d889a111c2a2806f00d6009c00b900d29121062806c06f00da01848fe924d223e46dc37781b5249e48b403a84cf056219549d193871fef572c7e9c00d086539860628017007200f47e98e611fee478c257943728e53ff60d080aa9fa7009c00b8419095a3ff431f8fd294d3151406b80c500e201b492991212372140c534917f01e6236c333878f00ea00e401f8ff9095a491a534c0d7018a140c0388e63121a58840388e63263524360698023002e06748b1838902591ec698a807100de01b403580270046005c012890d0f62398c79f91ff2242495422a95fd24ae29a485185410b0610642a2855b0aa646e431486390c7e06d438e91e5007a4f740f087890f161ed43f188db0272081c0798303061a0b9c8bf82e506f2490a534c7b100e22434036912100de47fc275931501d629a43c4878b0f221ed43cb87ad26d2142c921900d1ff201b4038912101d601ac79f803b021601bc8ff80c5002e48bc15182c504fa02ac0c481130a5605942c6500d80d601c479f803b004a026c46a818f04fa45fcab0921b050248ba534c06b00e2526c79f47b1921a01c4036962f0f6240bc534913e8f63440c98a890d1ea258bc2c1845509ce035c06980710f6257ec86390c920b214e429e85ef201a01c482c921127ba4f361209068a42306d49e6518f807255e404d500d8e46034c0388023031240347c3818d2092169c0bf84b7070e5852806c0d3018a008c00b80ad0156129ca7f952702fd1ec6881931509d624347a885830a56114406980c500e2008c00b803b01d629a48e7926f0a7214f4a40900d0f6206240c580ad231e129c2d481808f6301bc03892110076044c3d8878f273152060c8948094d3440c98a84eb121a58bc2c1872309ce035c06985ef0b6a29a43ad5615804e005cb07841694d358543b78a68ac2b14642da8543018a005cb199615094e02ac1c5961eac2b01c425b85a72c2a456eb1a915b031e3f2ab1ac19103163efab19c38d2c3e169c25381a4ac5f0584b1756318e0a1bfc2a6562fa20658a698a858aac1f1c843ad51038a8a3d44228890d09d201c40368027002e583cb13857322061064b145103a2061514228807100da58a6afd912f007603acb1491c2a207151422a807100da440c8a090c9007603acb1491d0a2071514038806f00da440c885919f20f258b601d80eb2c534ff446d55638b6e5882881c63f0c721c84314807100da008c01296292ac643dc89f91030076156c2a981e127ba1c743c4878b0f221f043f19369040e0b9cb16912b062e0b941af8379285e439ab16c07100da3f3488d56298e4218a42a280712c5258b413e962f00e21e243c587b50fc604d4001800f01d60814834562d80e258b43c4962fa7ba526c834562d80e2018401287b5026a04e400480eb01e60c344559049215a0aa4ab0908aac5301c40118025017607040dd81b5237e46648ad91cf0ab6154ca60871d06060de41a982e4ac4f4c54afa553b8a2e1704a9d56258d2a1d0cae9561988f61afab07d31502c257d63b78952a2db0c3415793709ea301c4486806b0bf23c02777c1e12b912436221844b089213a427584e7262a01bc0358027002e3bbcafa8f471bb258247928f5b121a1514b07841522da1bc4b1087631dea) (q (ReplayFast.packedGroup 6 0x1534319850f0a2200f40f0957127b92b36038806b1d7e115486495fb004e005c562c6a3082d269e03880f5218e18044d343d980e2412482c81a507b23e1a4d3c55301ea269c34384e701ae031428186a30d3a2ac455b9315157e1ca43a688f311d62164443845707e60ffc53c85c10a86141428b93251519269e03890c72192180498a8abf07b71a347ae8ab681eb154c06b80c500de01b407a844b088e11341ed90d7217e420481b90db0c02242c281849f095a43447c784c7120700e44d343db81ea111c2a983db120621943ce49038896429c3c0c35712810f6e07a8447089a112c2a9806d07b61e043009033214e42ec3a8905d036a240c2be910320d62a5e9ee8a938f1e1f6c0ed490380de41f40369033126e24044a984290a8e152c212874d11d603dc0f382b1055e43643b190b091c71a6420c478187b6219486a90bd0c06417c3d3848d093e1e04867904f098e0f5cb10858f0b52119c29c886122064e8c9ee906c8f4f009c00b8415082e1a542be95d48f0312342568f8d0a6706348c743db90ca01bc0368061004e005c2b783db21aa41fc81a90bd0aee557c881849f20da4f7448094e1219e00f40f0878b2c420f5c82780f30ee90f6e2b7854510ca01b401380170bae180481990bb22061054835962120ba413407993dd2682236a1ecc18d122503d698a80f500d601bc7598ec50aa614cc2bb8abf07b23b1c327868f156e589455843d98aa601ac76280f50a6615dc55f890b0a8a01bc759806d1d56018434387811d86130475781b522da0f641ed47818a8a01ac4278eae8a671514035806f1d6601b47558dbb1d72009c00b89410bae17f43008ec32bf61304aaf96210eb63ab447183c31d7507a631f8eb081eb01ac76285332c5201ac0378eb300da3aac75c80d71d5e06d43008ec32bf6582c260844908861d4407a84290a8e152c0f4865703ce020c04480851d223b0475685a72601195e035806f1d660a8c75b41e980d63ae43a8806f1d6607840f480f71d6222b4475863f0c661d3456641e7836a23f207bc1e903ce1dfa07ac06b00de3acc0368eab00c2242454b83d90f020abc186938727424e0c00880f501ee10cc32b86530ab51e0603583db8f023b221ecc65505624e1c9c1843300220f6c1ec93a1061e0c2c2adc74d0efe23aa299c06b1d5e01ac0378eb31d8a01b47558dbb1d7201c40308027002e06d42ad85fd0c0216042be8ec32bf6582c26084490886106488186391d621d6c0f087a71d92195415885330d0a1d141e18ebb061a240c99b47a780d601b43008ec32bf615f4b058027002e106422184490982160475587a708521a6429947a780d601bc759806d1d560184484916d0f031d8c75d453395ae2a0454985470a9614cc3c2874c8ab701b40358eab036a01bc7598ec51b76154c06b80d300e2018498a890b151a17bc55f85830852151c2a584250a3216d455b85430e7a156c761960b08921d3447688af0f021c7434282cd0ec6237c75d81e9055e0c3499b478187e6181c31c862f1561156e036806b1d5606d40378eb301ae031403085030db6127c7648ec10562095a2a9c0d701a60314038806f00da01ac03085f10f62154c98a87a71d863afc7558ec50a0612343c08eaf036a156c2c185ef0b82163c28c8543093e10347608089098e0f5c56284670dde219c75b957d0f51156e035806f1d663b140388ebf1d864c5401380170a8a15cc2ad884f1d8e11143278ebd0832574cb0d484f80da01ac75581b500de3acc0388ebf00c21bbc75b8ec92afa133c32a884f0866003400887a2909f213c9c18667270e002409a478181ae0314281806b00de3acc0368eab00e23afc030858d0b161704a9d85450a2e150c757849f036a3b0404484c7158a1bbc75b8ec92afa1e04ac94ac580d601bc75980711d7e3b1c7ae864f158a2b5a3d3c5f1262a154c038806b0f4e3cfc03580711ba217c40b0858d214b14fc850c023002e1d6ca9a95e893c31b24488c6870de51e9e3d38911262a278284fc4451ead423606b80c50046005c28190830e4617044d449118f4e4c543d88553211a01bc036806b1e863c5c76b909f036a16342c58f470a8215143778f3d1e923ccc1e884cf0caa572c21947a7a62a1ec42a9908d02c201ac7a1909f1e8e01bc78b86ef1e921954267960d00da3b5c0da80610ede24443d3509f80d6154c0378f17262a009c00b84450c9e3cf42a0858308325894b0d508d80d657d40b08efca113185c3214ac58d1a1a3c562508783fa01bc0358246a107008c00b812b024e41ee392929ea0df0a8c03087a12b921dd432b865301ea03dc3bf88eb0e9a254a341d31520c5154e34193150aa6418e0b089e18b1a14fc3918023002e26a6af5875a91a70abc9a146838f62035c06288d30d06111c22690d7217e140c24f84ad21a23e3c04484c7007201b481b806f2102269e84e82a320c201840da93608d07234c2a987b1262a035c0628071218a43242818453216e1a0c7ae961a8d071a2c3468acd081a0d5c2c6467f8d061c4433f48d38aa61ec498a80d7018a01c446990c50a0601c48629095134e07f43b789e10eb212bc7c3829d050a26a24f0c0710ede381c3ad86a3072254d44f0505389463e1a4d3c0712799234e2a987b1088e21943ce90bb11a614f44d3905320b709048355053a62a4b3c3b7835113c1) (ReplayFast.packedGroup 6 0x1b4814806b1d7201840b289012172423a103c07100d6081c2a08eb92146112c853420780d603d4037806d00c2081c2668eed1e86448c900844d03861524930910323ce46ec01e80750f1221243da813911b6002400895f308653bb607a820705fa01ac2258eb91dfa17d4035806d1dae15240e184cd02461d6c4868eed01e604d4544c7bf114e174a103c0f500e2428c92991b90bea01ac0388f3f040e46e217ec12301ea01c401380170a7a10542de84ab0b6e1294b108a8905fa494c928917f0b222a742fa91b8951301ac01380170a7a105409185b72c42129425585bd1e863d047768591153a17d477e42fd804e005c29e8415024616dcb1084a50b8a12ac3ac80f50b8e01c4036802308961134853912324b6460c930812d0a92164488182fd15121c6c38a856c8f0b1e1429750bd899a01840e18549121242e615188ab0f461e240018074a16339fc2288e70a157008c00b839507320492836c6552a8d41ae0f288fca0c73ec431b505f85524dfa82ec07100de476c7ee8ffd807a0a14abc88d494f3009c00b8a789ff716f420a4f6d9de23d5e1c5817e9d3309047884ab1818a005cacb875a91ff0a8c0f0828511fd2a3606280171ff923fe47f809d084e1e6453ed3a7044928461c8829c921701bc03582a305423c4a2a9c0d500d6009413e82730aa63a6413f8e9c8aa70a041428f0a8a670a0c7944123804e005c3918721083103d609180f500d614cc2a986010c063d1403581611bae42822fec5412105154e29980f500d6009c00b85530bfa3db47a2844302c22a347ac45fd81ea048c2998553121601bc036806b0bfa28442218a7d02c215f478b8ed71b963bf43ad890d1dda03ccb06844300d63cf40138017082a1234b08806f1e2e3d1c8818f0f03c201b476b81b509821e8c21488fc94fb01ac01380171ff62a3479e4a558046005c39287230255284609185fd01ea14cc0358023002e37547a189a982c226a248fca2714aa0ff453e490b80d6009c00b8449088a3d5c4858f428aa714cc07a807100d6009c00b8f611e7e05842a9844f151a3d4a2a9c91f0aa614cc03580711e7e3d943a880f502c2254c395874d11d6221c2a6850d1275269e2b789a6923f14cc03580711e7e048c7b180f502c2177c49b45538a6601ac03881230bb63d8a299c12301ea154c038853308a2114c2238a110e4615bc2be857b0b76247c93d8953126e1cac3a688eb110e153428685db1275247e038860124aa254c49b872b0e9a23b44758819110e58c43ad82f705de247a508c44708a20fcc0388ab10c02180c92a8e8114212ac6038806d0046005c730913d02c204ac09391cd05f206240da83db23d514ce09180f50aa601c4037806d00c2009c00b85330c0217f4558905d02c215f482f84190e421d6c486820724a6448c8c19201089a021407992612206479c01e81e127ba1e243da87710842236a103c027002e1064314807100de01b4011844b08aa448492b91ff036a440c8f2803d03c24f743c5878f0fc61f6c10381d705ce519282ec1230aa603d4299860100e2009c00b905d151a417eafe9248a0bb03d409185530a6617f47fdc023002e3d767ae872313513d7601180172bde04ac392875a95af01b489991e9156f06d41ed4ab180e2009c00b8a69121646ec22591b894d3470c22591c48a67009c00b8533238e29a4546c54114f3420c20a4a6982c246f2485c541082a0584841453380e201b401180170a6649bc92a913f0a8205840da812b024e0be40c483db23d914ce037806d0896113448586030a6615bc2be857b0a8224dc4808953226a482c21484250e56151c3a688eb01ee079c15192388a6714cc73b924b142305844d3d5ef0eb514ce013801708321054390848d095a420c3ad8161121a46142998ffa921701b4011801724ea497c8a392830a8205840da9103024e47c40c483dba74a4f72091c553262a2afc09183db156e10a43468729151a1d34476887d134e111c4a085731215269e2a983db156e4c5455f868d01ea01ac4d390631e8d269e2a99315157e0f6c55b868d0e521d34476881901ea008c00b89a702c21634391853f0eb60bdc4e58125277a0e3450849a78aa64c5455f83db156e1a34394874d11da21f409180f500de01ac78b86551e921bbc7a184431e7a1504485c53714f118ce7a384451e790f6e34e8f5c824703d44858123262a01c403585830b1a058479f95fd14d1048e2a99315157e048c34383da8247269c07a8553262a2afc038806f00da25040b08573024647fc89091b9151a272c395922f0e9a18cc46c4a978732267a4d3c0f50a7e1c8c038806b1e7e0584850490b81ea242c2a09315004e005c20c807100d6578479f84550d46495a485d31501ea01c4035890b2bc2160c5348f3e9217150407a463391da206422f40f580e201ac013801701ea3afc4d390c52bf611548648ac5152e154c4a0855301ea01c40358ebf134e431422a90c921461d4454b8abf12161144afd806f20f2018456b8573081a2a343198ab095af01c40358ebf08aa4324afd8027002e587254bc0f500e201ac75f89a7218a115486484512bf601b4817855320b206d45668ad70afa440c54b906895af01ac0388ebf218e4324851875100de41e44a98ad70bbe162256bc90100c215bc2068937128a18ce395874d11da23ac45788872b3a))) (q (ReplayFast.packedGroup 6 0x425455590ac958b008c00b81611eb926a60388023002e41648dc8e31135129ce1038a73158a01c43419058958b081c03891b894e72ac417e803f08a6081c06080f500e229cc8db86ef201a4962539c1b901ae0314281807100c22b148648a730dde432c26880750f12563445590c30106414a562c16121192ac617e845308a2081c060807124a64314858927d02c21d4452a90a095570c3446c4a9da74a01d252ac023002e14fc09385bf0b19269e3c480748a77163429d858a92070a1404e42fd840e030407a8071248e42dc17e926d08aa240c038924724e21d4485b81610b8e269c2a285890a7e18124d3c5c70046005c49b856f14ee049a481c07124da058453485f512810bf603880c1040e491c85b816105fa4232432c6870d1a1a3c4a589450f3b185c32042fd8182081c0388603248e42dc0b08e7121410936151938e840f1134225844701ea1334060807100de01ac030824d038615241038e61236e47f43778961245a19547fb90b8840f03d4060844708961134126806f040e058483b879d0aee42f4849420781ea0304223844b089a081c12685490386133449b886509f60bf485d4865920201bc030879d211a482485c92368f3b219485d879d217d1fc62e788a70f7d0936036911f226640b489b816100da01bc88486ef2272195434e894a840f03d406084470896081c3f889a7049a240c3a885890a7e295485049c3860623ea4d3c0f50182111c22582070fe2058448147f180da40b42a487f09207093422380c101ea01bc036911f23fa42f4916424d840e112c22380c101ea035c06280710a8a1fc412681610aee140c73047f1899a01bc036806110ca42ec81690770f3a070c3018ab121263e1404190b8849b03d42e382070896111c060807100da0934924875105fa163429dc53b0e7e15b217ec44b088e03049248023002e17c42b781270256062417c8ad72389093652a80d7018a140c30189a6840f113422380f5099a0304038806f00da01848db90bf226e48340b081c30a92240485c923a818303d406b80c500da009c00b82070182093420a854105fa1fc4225844d206e435c2a485032abe23fe2be89368fe3009c00b84150a8214f409187f10eb50bf60138017158a0936103824d05f9212e036806b0372070c76642fd8182270c17e884b11fe113427d90d691ff01ac47f484b93860bf4035884b11ff13ec761484b840e03d406089c3109615240e184cd00de23fc48184ad094e2aac83e490380de01847c58f7b1efe127c7c48089217123fe266848d1096070c2a4806f00c2020c481849f04822a74838906711fe4f74af995cc953b00e4041806f00c242e403a90650f160a143cb809c91ff018484b906711c250749ee484b891a01b481984ad1ee6407c0dc902700da01ac7558039089a40dc037902300c223fc120902085fb270c03580c102460fcc07a806d05fa15247559033089a1e7481b42fd938603d406084cd040e048c1f9806f00da0bf4226884b0f3a40cc83e81c3153a3e2c2538aaba19a4264044806121712a7609183f30f3a1234481d099007201bc83e806111fe416a425c2fd099a01bc03690d7210240dc24f84ad21a23e3c044890285fb01ac24684cd01a601bc036806100463b0c7558eb305fa12ac24f84ad03863b041eb8a9d1d8e193c470884b10be119c2c785911d5a17f40d78180953b01ac0378eb300c21bbc7648eb72b264e0c91249c381ea0304266806b0896270c2fa8eae938701ac17e865700da3aac0e1848d121b0184a2742fd8106022474884a71d81030607a807105fa243486280c10bea4162060c07100d63afc22a90c914e601b481781c30986018401380170182270c3d48879153a105c24684f0953b18fc83488e920b10306038806b1d7e11548649059159a01c4036902f00d63afc53981c30b8e018424685b701823e1c25390c30b52563428c878922064f7483440c180e201b48178a730386018404180c094f307841114a7380de01c483c82a32129270e06b8071010602247c3930121852436486820687b301c403687170e2215b217ec20705fa0f64486c54102c229e21ecc60300e2048c3ad80d3018a009c011801709f6565c20a8f870afa0f644968393122605fc04b838b123117f60698023030e0e340c042fd80e2081c09180f50b8e035c062806d0a0612ac24f824d205e430c0e184c905fa14e42d485fd121a2a722fec0f50b8e081c038806d01ae0314281824d205e070c24f90c309920bf409184ab0a7216a425685fd13861dbc55549c380e224362c89621209117f62bf85fc85fb01c406b80c50a0609342568f8700da12ac0918027002e106417e87510e9e574c1ae8585143617f6b1083d885fb01ac0388ebf010601b4817806f20f201842c1854521724252126c1610bf9081e09183f301ea01c4013801705fa081c77684150832127c78790a3049a24343ad424d80d601c492885c700de45fc2d6859114e61a8c12681fd042a14dc4e1888510420bca787c2071dda03d4814806b004e005c20a849f1e8241cc7a39103210e3c3a839c06b00da3b5c0e1806f1e2e1334030864f11c2572c799502981ea13341038027002e3bb420a849f00de01b4030844d2052497489392050112070c2a490b9246140a601380172c3a3bb607a807100da15048519029099a070c2a4806f20e6) (q (ReplayFast.packedGroup 6 0x3ffca578fe88aa7034c0c4802300e2030405c82fb22b606042d9819100e237b43ad42fb8316062406980c50046005c05685bd095a128c17b82fb0302031400b80ad094616f42a9870d0c0216a22a9c0c5002e4a5c05642fb80e238a43ad42f7818a062400b80ab031600ec069807100de01b4030802305220a4c1c5817f2316459c8b7918722d6439c1e993dd01d60f643c540b980e201ac0608f3f01723c0417b85f100d601c40368edb036a03ac09a87b90fb2374406980c503ae0bec0c4819103163a9477894e90eb50bde035807100da3b6c06080b91e0206d407581350f721f643de93690f6e0bdc7b0865703ae06240c885531d49195e2fa87b08aa701ac038806d1db606d407581350f7a4da42a942f780d601c478080d7018a140c17b86570082012475284ad1ea5195e246879700d601c429f8ea50aa7031400b80ab04fa01bc038806b1e3a40e479b453f8322026a17bc48d0f2e01ac038806d1db603ac0378f1d1ba2042c06a8061004a0624aad85c505ee3a9425684a31ea63d7c02483d307b23cb4a02827287b3021c0f2877485ef010404d42078082063c08940f5804e005c2dd8ffa817302e4035807101ea17c479f80c11e020bec10385bb018201ac0388f3f01ea17c478082fb1ba21d6a103c06b00e2374494b82f6817303d42be80c100d601c479f80f5040e02e217dc06b00e201b476d81b501d601bc78e82fb03ae1f643dc850b07863d3217dc07100d60bea05cc06b00e23c0405c86f885f7064429f8ea4817301ac0388dd105f616f43ad848d00da3b6c0da8f610be203ac0378f1d00c20f647a984bb0a7e02e40f08e988a7f034c062807100d6008c00b818903163db405540b98092075c3ec87df0f5e21e408984f107ea02e43bb43d9891a01ac038806d1db606d48818f11008e0f64752853b832252521ecc48d00d601c40368edb036a01bc78e8061094e3d7c79b8089097e154a17dc06b00e2009c00b84151ea60bec351891e85ef24c4038806b004e005c496841507f63d4a103c0c100d601c40368edb01ea3c042f8806f1e3a3cfc6e884fb040e0c347a686032c55081e035807100da3b6c0628061002e06d446e87b90fb2075c0c48191015a3a920d0c641033b1c5c2a140f580d601c479f80f500e201ac1ab8f3e81eb15141ac858a8183035c062807100d603d40608207034214ec28183d90cae067475f8161214a420a0cec06f00da01ac2668683033a3c6c76c8f5b0386152479a864f0546541c219800d002657220cec683099a195c06b80c50a061234037806b00c2008c00b84451d8e05847838f251e76420c151853f0eb60bdc53981251d5206740418045271e3bd2341c06d00d61a0c7558eaf0a92213a4cbc5c10a2e150a1ecc0d70342031429d8503040e030407a807100de01b40358061002e372c75c8f3f1e2e3b5c79e84cd0c66070c2a483d10dde58344b08f330caa10cc42983d91d42068c251875b1e822a348b482911e5514ee10380c100e201ac29d8f3f1e7a110c7a1453b8182081c17d8997034203d42e3807100da05843a8853a85fb3bfc78284431e010bee038806b05ea3d4c7b0844f1ec90bd64cd8f5b08863dba0d0c207018203d4038806b05f6068417a82fd1e01154e151944e85fb01ac77f806b1df601ac0368ecd0a923abc0b084451e0e212c2668a550cae171c151875b048229cc17e855287b3020c15187a885eb0684103806b1df9068617d8207018203d4038806b03720bd46e58eb91e7e3cf4266863308860f447a1860307b22ac4750875b151a06841ca8e60956301ac03080832c1a1ea21ecc06b00e23cfc0368ed70a92133442984330caa1bbc7a442f5840e0304038806b0cae295417a83d91d7d29ce8558a8c87b30f643ad42f58182081c52a82f48a670a8c2994a558046005c30185bb0b7e265c0b0812685eb03d4060820705f60bd432b875a935301b40358ed91347110c76f499b8892427a4cbc06b2bf63b0a32bc06b0046005c39287231b760584095453385523ca217ac06d00d614cc17a83d91d5514ce03584451d7a0f6617b83931cc10bd62a480d500d600941ec82f50a6609047638ea902c23984af790ab071a15bc79d827313360a04798453380d60a4c54682411d8d0f662a485c70eb2181426681b9018a005c1ec9597094614cc32b82f70342398232bc1b900d6018432b8eb71d82022499945338eae0354062806b002e009413e8a8d243a3ac475b827304fe3ad21ecc99701aa01ac0128eb71e6a3c3474f816105ee3984855838d07b209cc29949978eb201ac15182fd0aa62b1475e455381a601ac01183d907320e2c1ca8e6102fe3a4475680832b210f664cd83d90ade19144cb83ff13450bf6035855307120e347308eb1050a3a4217dc207018203d4038806f00da01ac01180171e3a3c5c7688eb31e3615240b08443088a3c84792860305f60bdcaf790ab048204942b78a8d071a266c2a98f1485f701ac0378dc50eb5081e038806f040e0bf422982fb23fe41e4726921302c21d4452a875b02c201bc03890ab04822a3448c91db1fba0a148fd42fb85fa00fc10380f501a601c45588a730be2180c4d481b9159a428c731875b15ae398417d92c9072a458c5468a9d22fe06347fc4e618046005c096857d02492b5e0c48a9c959b180c038806d158a381c817875b0786) (ReplayFast.packedGroup 6 0x31400b84ad0a06565c07a875a861703140138017082e02bc185862904fa1ecc3f3820487b3009c00b84b1111d0c3e060803b00ea01c418783d9236d0c3e18783d987be01ac060810b00da059448087890f6a1e2c05c844b007601bc03091bb2246480446e81b501d604d4210842507b21dd21efc06b0182042c036816502460f7cb13894087bf1e3c3ed80c100da17c430186010eb60f7c87891250372075c0c8818b1f3e067c87043df80d60304085806d02ca24043c487b5017203ac1ef91bd08c7070c1fac54902690f7e06080eb0f121ed43c5803b017201bc03088db11ba06d42108549084a1dd490183d9843e22aa187c0b9088e01bc8fe844b24921e449b4878910ba4d5406a807100d600943778961245a133c32a82a7058a4dfc366827d2b124862185c0c5004e005c056841503120c2a17bc2850131097e0e18132822b114c73840b980e204548d880c100e201b408a90f701d601bc8cf91b90172034c011939905461e243fa87b50a1646fc12f818905ee3f2c8ad958b02fe46a41af956e85ef030405c811500e246e412f818900de467c9cc879126d20a8c062801726b1097e038806d21ee03ac085806f233e4e643c487b50a1646fc3c587e30f5a1e5c01d81130a56097c8e682f72386114c1fd83f523a2026c7e582412332565404489070946472a17bc071004e005c20a848d095a026c7e5425f80de01c48cf80d5018a009c00b802509ce114422a8a6923a2440c20a84192332123431481e1013608147e5827d04fe12c405591a904e655841c681a8822b030405c807100de01b417b811504be06d4885913d05264e643c787db03b9097e05c80c1007601c4037806d061e494c907913d01d6097c9cc430f8172030401d829315390c2e2958112852717c432b425f953a1e243c585f10f6a1eb446d81130a8a14ac2c2835d0b05045617b80b901820314038806d002e06240c8818b022a44f4805918d036a02ac13e802301a605fc1af806d00e244f4037920f0f364e649a1878924ce1fd4ac5825f245104560608191031202e403880c500de01b400b84510a9a04548858fa3015609f488d879b28064e6208ac0230312034c06080b908a215340c0829300e201bc08a920700e201bc4748e4d0eb504560da80c101d6062401180b908a215340c58191007601c403087b11fe21e6c9cc88d926861e243c5830f06163ffc3da958b11b63fa4043811507b222ac28784630c2a0f7a474c027002e16dc447c53d0829213e2db84b68f630a4c17b80b90f62031400b80ad01a6008c0c085b700e2129c858875a8f63031400b80ad01a6008c0c085b70966048c3ad479b80e2008c15182af055248ccac592148a9b062c0c48071018a01bc0368061002e456c8b590e7230e02b40da84a72316022425f917705f74e64151933085270bdc05c80c100e20314037806d002e1d6417d86050a9a1ec40c4818b109e11443cd915b22d6461c05680ab094e0a44149918b22de459c04484bf21ce0aa4474484f80e2402c0cf918c8f6302e406082fb05ee1d6430285f1007601c4036879b00ea1e3c3ed81d7036a06cc873479b8bb617f22a6c2f70eb20bec30285c7018206441c980b9122615f42bb858112d625b44c185070e561534444888f10fa23d43a6845325bd1e0632b897285f70bdc3cd82fb0172030403887812876463217dc071033e0bec80587818cae1e023cdc2f70182042c038806d00d6494c0b2865712810bee0608191033e0bec0da80b90076034c038806f00460f7432b920f072605fc1ba836f2452499c154934287bb06d454e42fb818201c4036913d1f46195c17d419f81a603140118017033e3d5c05542fb81aa01c40368025032225cc1c6839904e6267c889828122350bde038806d05ee06d40db912122560f0c17b81b500da01c40dc913f0366439c300806d00e2386c06b80c50a06558c3ad42f78172030401d80d701a60314038802305f6140c24682f707ba1ec4427875b0b8217142db84ab0302456c4b5879b08a60ffc4bb8a550f3214fc351900e94ab00eca1f479b80e2400c8c3879b0a7d266e29f93cb2731213e085807100da1c843aa81231c3639c46f681af01d60644a4083ff12ed1ec606b80c50a0601c40368061095a128c257875b0e461c7c70d8e711cfa114c0448e830b061bbc2a28e571d0a132c85c43dd81ae031428180b900e203040378e4d07ba3f74341c4af0eb50f76036807100de442c07580d7018a140c246803b0a7e52043cc852b0f72236c2a293150b050bde06b80c505f6140c24680b9018201c403782f707ba1a0c8ff91fb04824172341c03b00e201d43c587910f2e4da429f93e11fe10f7617b80d7018a0bec281848d0172030401d807107ba114c2a9900e87bb0bdc06b80c505f6140c24680b9018200ec038806f07ba3f742a9d5790a7d0f7617b80d7018a0bec281848d0172030401d807100ea1e243c587c10f2e14fc2a99003093e0f722a9c0710aa60d7c1ba942f1f7d154e06a806f00d60a3412543dd807601c4036806100ea1e243c587b526aa1e5c29f8fa320123fa407588db11ba0aa41ec937f0616563428783dd28890bde06b80c505f6140c05c80c1007612b425182f728610bee05c80c1007656d42f880b90182034c038806f00da008c0eb818903220bec7ee915b1f4605fc2a9836f06ea))))) (q (q (q (ReplayFast.packedGroup 6 0x111c2259132813b02e4038809d05ea111c07b8a6901720bd4223844b013a03dc037920901820184319923681ef195c06082f501721134223809d043e042c06b80c500de018407b96290a06265c2c6875123924834319923a861f17042a140f78cae030417a89010172111c01d809d01d601bc03085f10c0214ec0da80f7241618cc3c2877681ef17c406082f501721134223865701d613342a48463126e0c3c3df85751262229c4a985cf0a9a03da29dc06f00c2471c8ce81c3099a152485c91ae88431c34384856c85eb027432b80c105ea58a421093150b19108608580d3018a01ac01180170a2e150c2e185c10b6a244c0c080ad1dcd0bd604e8657043e02e4035842112a61d442ba82f5126e18042a48f59088a3dc2210c657013a02e4060810b00e201bc3a484212baa16242dd85430e261c5c36d86848843195c04e8865018203ac05c856f126203dc476887d0842110c26085470a8a17c4035893b0bae3d640e187f108c5108632b809d10ca03dc47988590ade24c422c83fb125a079e2de84fb0bbe181207bc74d0e5a52e41da8922813b195c10f83f301ee079c343875112a6027422c885911e657d43a689410e521cac4a589370617177c7dc409d843e079c3a886570a76030401d821f03ce1d4432b895312021a1c1f980eb017201842f8809d0ade0c3caea84210a961d3447688af00ea1a643c489450ee2183c317409d813a030410f81e70ea2195c0da80eb0b1215149e18134813b079c01380170eea238c10f81e70ea2195c07b89530d0e0fcc04e845910b223ccafa874d12821cac187409d818202e410f81e700de0c2c1ef879b0ade0c3c30087a70a9212348d291b3013a3f423cdc21f0cae079c3a8853a8eeb087c0f387510d0e03dc1f9865701720304013801712a657544a585450e521d3447688f310fa216422c853b061e557c1858931093e538449d85478a1214ba29dd5f51281079e0f386572c4d079e32b894103ce109627d86f883cf195c05c8027002e105caaf95d50e7a574a07bc6570172009c00b84e70eea0a4c4a080f7082e557caea86950df103de06087750cae0a4c48081b501721124225806f00d612340f380f71e4a3cec15188e883cf010429d40f7843e1d44246865701821dd414981b50172130407580f7081a16242a288dc81ef03043ba8657043e1d444a98293128224040da80b90892130422583f301d6009c00b8419128a0c3c21484210a96151c3a688ed11d622bc3d880f7008e079c21295950faa076a212c06f00d63c520f3c0f5036a048c06a806f00d600947778e9b084a1d6c485879b052209ca07bc06f00d63c2407b8f0d0546079a3d8c1fd0c6d1dd605c844b0182087c03587e10eea581c74b8efb0fca12342538f0301120f5c3d880b9089601ac0378ef9043e581c3a884490982195c06080eb008e0784aca906f10e6070c7a884f08fcb01ac0378ef9054603140138017082e02bc314863f04fa3bdc02381e1040a1f9440782c28eeb1f8405c821f018203d42258123018a01ac00b8e970eea02bc95180ac8eeb112c03596070eea011c3d8477580d6112c74b84a71e060f5c24681232c0e03d426080eb011217c4278875b10ea09043ba47e1818202e410f8041089601bc03587e1091a3be4b0382411df63bdc486c2a326ed1f8601380c1017201040758017082e18a4041844b00de01ac77c96070c7e3bdc77d81e105460a1410287e126aa5654483c423044923fe3ca83d72b2910960da80eb00c210940ed48e9836a130448648dd826a1efc43c84f0911f0624ac547e78b4e06023d9c56d0b05180e301875a8f63090477b47ad86da0a323bac06f00d6018442f877508d21aa43d687b103ca078c78447b180de01ac78981e11e151eb606a8025052209d23cdc757018a005c1c5921c8f3306d43d14615810a020c04380d501a601ac01180250c2a3a5474e837504e60e640bf4615810a0224062806b002e067cacb84a31de510963ec87d50f7222ac2128134813b4e643c587970076027413e80eb27321e243da850b0f161e5c226803b00c2008c012861501360a040c4818f0f3209048b091c12ac246b23ccd197232a562c8a64777836a03ac3bb87b90fb2075c0c88fee8f0b0f7c9fe877788c648e21efc12307bd195e1ab821e8c6706d4075939905461e249d187b526aa236c21484252a09185604186148617111c225844d007603ac038806f00c229a48d191d706163f3c0418241233618560f0861527ba1084ab8430b861609048cd430b80de468c01d806103c20c2c25391d301120f5cab893988c2b078404193dd0f121ed49aa9595026a108c05d82248a9b14243c2450f94de10a454044b1937e10a44ea430f8ade23fa10fc30f00d6087c7a180b9098203040368ed7021601840b28efd120206d4149934500d601bcb068f16843f01ac036830f0182042c10f84b10cce059477e890100d601b476b81b5017218cc0378f1700e20184377960d12c2133c3d244b180d60c3c060806d1dae03ac08581651dfa06d409a8545096258a210fc0c100d601b41878ed700de3c5c6e580b900c20f7c750850f091a127c7a084c707ae3bf4020808301d606d429f87990f2a1ee43bb88ab043e04ca287c0d7018a009c00b8503082a15bc258c06b00da0c3c76b80b90182042c0b289370a9218047a243df81ae) (q (ReplayFast.packedGroup 6 0x23823c0c1cb0fcd1df62de897e8eef0af4abd477581c6565a34cc3512a711a0e1c392d88553072c1544657856e1eb210cc3950431068e02a81a28c1f0ad494d454b8a96183c05746538d3a10ea319c487090a14641f185428c2b153450a460f803a007c13a80dd090917f60b082468aa719541ef454d810a021c4be454b8192032c13a8033090914fe1bd83c88a7b139415c80de8a771c541be450f84020a2a258d51b0402548446744ab86b25812252c3b5244d11e603c8001001a53aa211c227267e01d2202c0e301610f7ea76877c87b31794aa7435580b604b217dc40114b90bde62e8d2902222eca17acd87080235ca091c03902450aa60839222852707841578222809b038402642918b66095e28c85aa849b0f84954421f8cc64cba102c1f325c9067e157830511f5048eabb8074821b012c227862d080903de31184790d7d03c62df92a281df07ac11840c184d60a5205cc05901550276029807e80c31954aa2404780da01ac04e80b901de011c0308ecd01ae03140138017088e048c060850301ee105429e875a8183111c225819f00da43e403684ab21e9018602380ef013a02e406080f10076111c225844d02460434102875b091a048c036806f00c216dcb10821f095612848848fa121ca44c404184c7049a446210fc5c1091a01bc03680f7221a45247d390e9094a440c041853f01da450c47f9104840b04340cf83d9095e03da0cfc44702461d6a086c44d089600ec03680d7018a01bc01380170a0603dc8869149082e18a431f9105223a07849ee878b0f2e1f8c17a820528ba3e9a078c04701de027405c80c10216035c062806d00d6009c00b80f11d260644086850301ee3b7c20a87810a7a06ba086c0c1013a01b403580f11d260644020808300de3b446de804701de02e408580d500c20094246853f0f2a1f0442180f50f023b7c08684ab0b6e128476c96211dba0f4476584c708d203b40d9938f02de1aa4299835f04f50436035806d1b7a1d6a07ac5c5035d03c6035809d00da36f402380ef017203c407b83d90eb503c6035806d1b7a035c06286830a05011e077809d043e02e406080d7018a01bc036806b00c2011c1f98447009211144d48ed11d9a043477185030dde3b5477282a3099e1954078819f09463b2c76e81b304ad03c6035806d00de3b4476a82a31d9a1234086875900c23a4c25c8191271e03c4765884b0bfa169c7704047843e03bc036806b013a02e406080d701aa03140378061004a03d47688ecd021a3b640238edf0a060f7c246849f1d263b740208191098e0f5c29f87950f82210c23384690b1e1aa42fe8ecb01da06cc9c7816f05520d7c13d8ed2808f01ac04e806d00de3b4410f80b901821304b04829304823b3c02381e11daa0a8c17b8e93033e0a447658399031625ca17bc293018206441428a970f0103d6036803b0896113407a91490482441487c93dd0f121e2c3cb911d26aa01b4037910d03c20a8c112842305ea3e9c0cf90e9010a03b4aca42f583220bda07ac44d007601b406b80c500de140c24680f507be0bd487690fd1f2a0904877890d21d50bd603683df01ae0314281848d089a00ec17a85531f550bd61ef80d7018a140c24682410dde0bd401d806f00da01d43c4878b26aa1e5c29f8f9920da3eb217ac03b00de01b47cb899b21fd03d603680d500de442489b86ef223244e415193990caa1e243c8935526d24dfcaa38fcd222244043d6912881df027410f80b9018203bc07a844705ea180c091c06d0246386217ac60100da0bd417d81b703720f0c89642fb80da43ec0e283c321e50bd6223803b0c0201b4037806105ea43d487690fb07be13347ca90ef01060a8c9b042f5889a111c300806f00da01841aa82f505f644d48848fa1099a067c88c90e505464e64042933085f701b4037806107be127c7cc8fa91f4a133404482fb1f390bd6062806d004e005cacb8fab05ea3e821aac03b0be2064454e42f5aabe1e9a07ac0ef0c0201b4035809d017203046de8ecd1dc2212c30182f50c2a03d474942f5899a01b403580c5002e0f7cacb819f1db212342518ecb07a23b74076818b0b22119c431817081eb01b4035809d01de1804770884b1d9a17c4060819100d60274036806f1da202e426680611daa0a8c9a340f180d601b40378ed100c23b5415187a10f2e0bdc1208ece81df027405c80f7024603d4967809d01de02e407b812301ea01b40358edf043e582406080f11daa01bc76882411d9e07843ad8047054613041488e93050a2462148c10d018a01b40358061002e067c0578ecb094e03b476e8ecd07ae06cc9a6410d81aa01b40358025010e020c0428ed31d263b2c148837504e503c6b0485f100da01ac01380170afa15dc20a9103091a3b3c76a806b00da01bc76881e1008e130415193b726aa241c0309355044a1924214850f12121dc41aa810d096103be05c809d01ee01b410f80c101aa01bc0138017004a00ec225844d229244343a890f901de15f420c8415220618a4246910503c24f743c4878b10861e5c3f1853f040a3e9c13e9549223a450c13f84c707ae11a4ac4911681df027405c806d0896254c88e8901013a01b405c844b00de44342269149018200ec10f806105464e643c4824126aa44140f094c1044a1cb421186530e9a1dc447680f101de237a07bc06d1352) (ReplayFast.packedGroup 6 0xb3c19e877f134218ac47582ed0c5a1d32896c2cf067a5142895c6c90d5d44a644388eaa24f209429a50c1a182205a892d0970939153e286854ea2473ec452e4ed788023b5a563cac7092d445e399850d222d1e1e3c388ac932b265429a511f8efe22b4ae1511d87fe268288dc2cf0e66234288cc85b1169445e97f928aa22b016ca33511387e618d2888c60b0d5d4436100828b27aa0bca885c2010d3d442626e85eea20b40fc35651038a6a282455e51018d16556287fc461092d43e61008f0c88b322d442d8458a1eb535c22050ef941218da876c401133943ae167850925f143a61ae9604a1cf015409550e5859e438639785071341436606d8502a1af037415c90d5a9c617bc3b5500da01a4a2a869c4dd090d432e22d83f3096543069838594a17b21fc2a34a49808e292285dc33b07360f1a82ec3af20b942de26e8484a1630fec96f495390f61ca44a950ab8d921d92853c5c70ec9429639f902ca1430d5cad5509f871a0ebc1e4509991da1d32297c50907f613ac230852f092e425e4378880a1270e341e3508f8a124a52846c6a3042e191a65fc72d0e5232fa3f6c7ed073d421e167872d0621420e32a95c89253011c49449b5808e26d2840c2e106f930fe396872b187d41f61cd83caa0ef0dfc1c0808f05c141ce046808f070141be28b8a72a0db032c2f742e185c20b8c01a505d87020dfc047871520b925fe4bf902ca0cf0ebc1e34b5596aa118459e506587361da2503ca07097141761d792fb0702416e15c8766998f1cac3968cc6a0a717bc2728766a073044c99e81d6a05b0ebc3b45029881a408e1f18484a0430cf458c49698d2e25a21f8c3f10c81407e1f18488a01b222c44a429b8dfe0a6a805c05501553ffe1c1837f056e09d27fdc5bb0c093fde19e8b1a9fe31c8c2e08fda9fdf1c641be4fa5903622c41788fa50c693f3e1fe8d569f7f4a643a64fad8c3a082c3214fa9aa3e1da27d3c6170d2a19027d2c3f30216150a7d0c5b50a32017c7a9c05b0a8525164a28274982b143460a492391d61d3229dc2dd0709035649183af0a761dac06a8f52933b267455e4f9f8a0e3e761ff8ac3133b267445a4f9988023cf27cbc5091edf141c6c64f5389be121a29dc387075e1dac29d84df0dc63d4c2454f6d8b8a4caa4b5c40112d53d8634e867a928b18744a24f5d8a123d661ff852e9eaf017c20c44a9880254fa06ac4a901aa25c27a9c03304e93d4601782749e9321942434f458a923e327a0ceef1ef53cf60888e6114b92bbe57788b49e770d5c1e64f33845e19fa795c7130ed13ca616787310efd3c5e648868b19293c563948c429e1f011c5164f0d859e0bb2785c7211fb53c2635186f89e0b1d2c3184efd8e761a9cafb4efb893627dc31a4923870e248a77bc9f715793bd602b80b29de31b24a034eed859e0cf41764ee787de45d2772c6a10de13b5e1ff8d189da73b4c1774ed58e3e3f6a769caef103d3b3e04b849a9d9b1c343ad4ebd8b7205e47ed870d0b553ae61c382dd07520dfa758c7130b553abe1f883e31d531a8c3204ea1882a191274fc6870ded3a6602b80ac959b0b3c5664e9789ce126274acfb105e1398645a88b71042220c73082f09d27084c14a4e618e0a14d2714c0e301592bbe441853695af1dbc6374acd83fa0bb2562c86509092ac630b86950c8521962698864953b13ac3f24923875e248c3b485a112ff1c54341469b8d3625fa54bc4d3090924b6088892c951b100496f48dd87d2136c24244a981aa12a41c580d50b6e549c38783af06f914ee29d876889530e2c14a829911ba12a4a1b848b0e1e00c4968837d03920602540c6ef0ec92246448950894e71cfc38e4a078916134c25d49a9872251b229fc8c911622af206ac0d50a7d260e98683688a7f14fc53989a9140e0e4437a88dd094613fc14e8983282d26a606c80db135114b6018801f02550bae29b852f05d614b2539ca070de529be29a8a09910622d2503c4df057226a24eac73d0d0926fe1f883e30c8126a613d80330915267e0e380ff0301266e476881910fa0bbc38285309307122c01395748f3b1a5c3ce497f8e6e543a4bbc5230e3925ae2849509261214ba448c8912a452586384875a8a7f09a41c5826501222374245802707c614fc4b0829d12d6128437a94390df20e2ca0b496ba59e12ec38784ff294657124b0c8dd0122029c25480df259e0eb438795c491bb13dc432c4df0de9035643280d50b6e258206ac09108ee25ac054839902ee4f8c46e80d492e725f44b6d31f276925ae2db817912c34a9c2d549538c221dfa4a5c8d111921aca4a2c1ed0c8924ee1ff92de90cb21942db893b0b55035613d80d5006924ee38685b7259d24de19e845e925b208422f4865925a024423988ff10ca2402498c68d1b4d24b62db838b06f6248e3ad87090ed124660329370921b0444577490b906e0da2484c3ff14b9241e3518646920707cc15a827a92030e441e448ff8192031c13d802f02fd23a639a876891cb03f409648e38d46190a470c76f16252376108829c90eb141ca9b88c890cb0adcac581c90046037a431c5bf22290fb62af83ec8f3f017c3cf484b839e537a3f8c1bd269d1f9e0de93aa8fcb0ff450347e3838252ba3f0c2af29a1081e07682068f63010c48147ad837e47d23d3c5b714111e6e0e094928f2b131c472478580d2))) (q (ReplayFast.packedGroup 6 0xed41e541e383c609fc3fb54af9efe3de49f28f7ca07303ac81c54958062105a04ec09d01ca525412286f8a94700cc01894a2a07306d40c880412071528e17293faa92b027407285bb07961814a49c7630de9523e4fe8182a78706d49e18132a917021c150942a813b15f404e54898c2e1a5c321521181fe4842027c04f025552060a6814b018e523aa39c4db07d21102a36d507085a51a60069467802623f2a32c3e3216d517626886d0a8a30e441e2544fa86a091aa24c391226950fe23d94fea85f16cc2ed85aa82a7054c07d814aa85b07340a654238222117a37dc5b507b10a6e37d829aa83b0af4077540587263cea277c4bf09dd4fc602f821a85b70b6c01a811705fd085610a8ab0878f0ed41e353db89ba120a9eac61f0cf9219619d90668daf219436b86bea75313fc9d443b387660f2a9e6c6a30de50b561c7821505a94c8e1a2932285ab0d1416a531b8c1622cc465931b0c614ede02f91fca75717948e2530da61a16529d2c2a307bd4e6603193f0a71f19ac958410d891e04329c0c30928214dfe94686790ec94dde072806b03a2508a9b8c08f056a037a9b5c4c707ae10aa076c0ed036605c29acc27704e607ec35f534f81fe1e029a4c1c328d14d0e072860123814cf630c86c0a66f1b54379401780de01ac00b80252916091a99ac6d50d81095e2da825690af21f442b514f8736453a998c21b04954cae3a890fc957f05e41c6837e947b1aec24249f582d64f1a4e5c73f00e201b44a0c51f12810d761ae89f506920cca4a0c5e50ad90d7651e835d157e0cf44e5894126530e3c79d531f85a21dfa353c5450b150d764a086a700de01ac1ae824ea63744440fe930184a60a52569c38b15a54bee2ce86be947b011c51e52f98572566cae352f186124f6a8dbc0a9236d45de1c79176a32f16e48cb40c1871603022ebc5b30bad05de2dc8176a5cb019caf9516d80ce45b296cc06526d54b260db94f2a577096c99a52a785464d22951c6552b264e04113529f836a47ea94dc451007e01da93dc7ef0f1e01d4002822480235744225866711b6004400194eaa4db0214b114ce189f61b4c2424b1f80a24c824fec5b324d927ee02e92dd024d221e58f8357110e13e44fe89fb07963336280926e8d2b1b6c34a86f2998304449de4c45872a1d6a443cb1f110e1bd247ac05d0829221e443858119c9221e47a94b9199a15f46608507195e1cac36d8ce10d1a0f2c19d83530e9a311447688eb10fa221c99285c714ee2e6c93d8530a533178c30248f58ec618143ac85bb0b7a32bc2c08577198232e46728ccd07f61cac96f888311ea0f3437c833b0d0e1d32941d32925e24ef293ec7670572416c1c08105030149ee0888b1f0afa3302531c6e114c549d623985a8a4e30f14937c3b9076e037a936c5db0c09419e1c39066a4bf028c14e46858d82183c342525d8116024425c525b811a02442d75259aa9a5334259508d8e261c54084440f881e423292ac61b08161902927c25928f14936208908c8f171f0c3c5524b872646a2924c6750e39491e1c994f0a48b142429a52438a3214740c3523d8c3a0834321523b8b8a583a913c27b0192037415c85030ded046e1cb81af0356046c913523984b20a1a2ebc5d72a9d48de1c691a891ef208447b874ca463139c942522d8816146c2a152298da61b02913c08d0069488e046808f070547f604891fca35b07441bf417782ee46b27c9c51f1f254876757848aa4333abc242521584b20d8a86cc0c721b148460e38148a417017c320520583da09e2901c1c701fe051a900c1c9030d47fe12c8972a3fb0f8c01a4ea1803a00cc75051fb81d604d28fac295079247c615b827aa3c7478c5f251ed87de120a79ccf39246e111c91e51eba99a4cbc37b51678b72149c0bb9167236742dc2d751678b7246cc2d5848502ee4b1a7b7d1671ede35e28f4c1750b55479e13c91d72a550cde19b91e582061c728f1cc5104b2325a8edc44908aa3cfa4bbc74712ed475e36286d904e50b6e16c82db0069474e02c942ca38f0c6c38e51c58a3e46ca894d1292649470626b8502a37f46fc37c4ee39dc615247b251bf8a06136437950b980ce42e223cc06908f146f62c8936ea37716fca3651b78b8a12e28d9c5b90b5146c616882cf19391f9e0f287e6a35f028c0d5486381be028c43151ad8a4e16aa8d4c5bf0eb546962dc8fdaa3470eaca51519d873244ce0518298a25f14942424471a57e4aec23892c2a0c7418c1764ed9a2663b64225912ea3370fcc55e519782f216ba8cacc37040232528c7c3e10879463627c85011481461e30586aca30b093c9bc8248949f011c52751838c1618aa8b5c40122d545fe3f49122a2ef0d441e65175875e52e28b7c4fb0de9447e3058201059e447a4cec507133945ae1ff8d20a2d310048b4499d87fe1a2c4ce516987fe345a553c5bf154e1d9260ac5091829459e284850d1aed416e1de905b06f913f627e84f501bd40fe81f92949fef3fdc5865117859e445a891d12305d9458e3b78c969d2b080474a8a5ca2c31ab48a6d03f0b2d0a6e14d86308c571cb43154407880e150a8a4c8790fbd42ae2e390aaa22722c440d82f305da042c38191130a85451e1d493b2a287171c22d859285f7100457782faa2731a2499d9558a26f0cec1e2513586ae0f12898c5eb0ec914fe29f91108c57) (q (ReplayFast.packedGroup 6 0x1a2c52950db8a3e16c2867cadb09571a1c25550b5806600c417250b38a1a118488d88c90d5942be2e183932c1d06762e0840d033a54c284ed32b21e141de01a817d20ed426e23985d90b51425604780912905083630e820d2a6142461ca820f052942162f2944ca0ff0cec83cc757079923569e588d4a0e341c463950758896390a724c70f0eae023c0459223053203e270bc76f1881384e7098e490612385a838c40118d9384e18383051c25414624e89f70c6d413e38182eca09b3ab45b05049a67618ba822c1e105460892820cd2702222ec2253c4a7083540e625694faa06b1824794503382222ee2818c5eb2989409e390872328514076589820116d53ef637186f28fdb0abc18687ed044d3b8623091609dbf0b44765c25906d13b1e391839929b13b0e167869e9d77156496243ef87de168c24543c787220f1a75cc39b06c529ee3648a7a9d6f1b9433d4eb5803a51ba756c69d021d2f861098a1095d71cfc2f687689227072c8d6489d837606cc0df90fa8faf018c3eb47df97c2313c12c8c928faf01940348eda8f5f0a949b64797a8064f723c3c7230b6a1d6a2e8c5b30b7e06022a9c0572a9514e6284860b080218bc23087868a571434a6544f18c3e48a2248c4a300aa552a1d8c4fb29a90cde36994f4865f1d5c3aa81a8863f193ca364291899e154a12ac2b904f5081e26a843e83d31a8c56c41dda4de1da20ecc3fd0c5d05c60b8818f03163f220b8cfbd032245620b7cf8720b206348244113a86e474a021c5410085027e3ed8810813b566c139409b83920deca6e4043813a0cbc04992470086010429585f12072027c2be856f0b7607743ec87d70f5e1e5c0898207013603a40b78605049a05c40a4814b039a0d241e5417183ba1f5444e891712263b847658edb037213340b8858f0ba105c60c08185018e036c1c394ec82df18049e78edf1d9612443c08edc813f17c40218041065e0266ada81dc808702742be856f065e16ec0b8829100861814a3e8039286206cc0da94f32422523c81940438b760274197856f0afa05c414886050126491c2f880431d560c7c57540439d8651f475f84491d8e13040348083242253ac9e794f31d7200bc00d803101d206cc0ec87d70faa1f0c3cb88ab02de095404f8099091a010c0f4841684ab0a7c13e82551d690c7e2dd809d065e15f40b882910c0a51f475f84291d86130404992470be206d40ec87df10f22bcc2788ec30c0a12342488ec107c642dc36986f48523024c9238ae682e315f42b7860102e206cc0dc90412422413a0b8c09d065e024c923857d02e20a4401c85f103b251543ec42918c0215bc762857b0a7209345d68ebf0a923aac9088ead0522561c75d8bae82e302742be856f065e17c40b892110c020c7c82081d920ea1f547558ec5113a13342a485d2863f48441268ebf205e00e41ee41718ade093404e857d065e17c43918337036607643ea889d02e2180414890c72556430c264901c82e30cbc2f88723013a15bc2be8337036607643ea889d02e218042f882911d8a4aac266901d1d8105c61d8832f0be21c8c04e856f0afa0cdc0d981d90faa22743eb87c30fb21ee404992470c020a44955902720620c7c0e68eb7029203a40b85031836640d481884cd2039409e07988db08523ee457943b1865e1c8c04e856f0afa0cdc30083b09d6f3adc2268ec51d7716447604eb7a1b6164486843b180d20cbc2f881b303b21f5c3cb87d5013a020c14892ab1d6e3b1485990cf0072131c04c88ab04fa0ec275bc069036607643ea8083099a22ac8138ebb054a3ada813d2ab036607643ea889d0fae1e5c01c809904fa0ec4857901d8b2217421d8c2a5055e0aac1e490710762421219bc24d0126491c04185f11d5a4124031844d20a2180482781b9099a07643ea88ab066e0c7ca9b904487630e1c3074337a03a1524575432fa04e41342a0856f0afa06340c885f10c0241e482781b920e90c7e03681cd285a052418f832b064e0cbc1d88029003600c419b84fd0c72105a83cc191242241d4820c1b9036a40d281dd0db0a924322813d04d0a8215bc126809d0afa409c0c4818d032217c475f8ead2422072475581b50c023b14266854903b61f643ea87b9113a04d42e780e90b1e0602815d59b25cd409e1e595210ade17c404e904d2a1e1504126903b0322409c81581b720823afc83ac0392b6d410604190411d8a3adc26682a520f1410603481b70106113486d909d099a0a949a2502b9d7642b422690b4a04f15f42b79211049a150404185f10476409c85990911d7642b48159075037213342a490b8a04f020c8209027212a13347629035155641fa84ac2a5010641e603481b72689409e813907121361524266916ca0833afc8179095155641e281dc18d0322024c8278ead1f7641240dc84cd00c61134828953720824d8c120903aaa6f0a9482055218c024132871c1b721c5543e82685bb0e4615f496784fb2a1d547e396872b1949543e595809715f5408e2699022aa03025c582548f889640ba826c09d032216ec2a0857d0c0a51f40c685f10e463f6c967948f2092413475694f3098200e457d80972a01523e0c481cb291d54160bf949580365252a79d049209a112c75654f185a60d92a76d1a307913ad61398eb4a9d7073c0a654e98d3a1bdaa6fc32b06420f2aa68c3490fef) (ReplayFast.packedGroup 6 0x199c42087891ef21b3435488dd093e3e149ec8e91255208fca5e92cd0a8a147c7c08f73163e0c2407481369df307140de8f8d0b4e3dd256acad51d433dd474dc1b31eed2b562d38acb9f1a2aee0dc8f7686270004005831295733aec7c44aa5836206d40d98f731eea03fc2d3934f030e0e3407a4a9ba6ba192c15384c1150f202c42e86ce947f3dfc153844b147e3e3c4098a6190a21e44a06956a947f0a9c22582911ef608dc7bc803d28b518e60e6946302ce18e40ac8e908c7307346ee8447089611347c28f8b1f1e157426b8601109617bc00d80310202040c3b0871d0c72105c24f94fe945313fc8214a1f943e3dda511c55d1f19287e0d98f7502b6480a500d3fb006927be0f289ef00c23e1a4f7c1e50562090c7bc827f044a1924aa68f890d564e6a4ecc65507a2133c21949d3aa5e4eea4e3c36d07324b9a051c399014606ba4ddc0df14c6503ca6249b38df20394128455f8abe155438e498b81de094249ac38b126925ee2b5871c892b16e48f442fb84020bea247c48f219a124c7c5448f892a123c7c449678cee5612277d4d309dd257e01981f71d42106a4a7c4d1115504b602a812c894f01643908723094d253602e812c894f0f8c25344ef891e13ba4a4c059204d24fe36993d4926b4b440e4837c925f072c2cf818292571134789491d98822fcc1008cd6895f038c25791c0922f43f4af191a6913f142455c8592901b04140bf47f18db21bca2f9c16b261d0f564f78412871300cc20c42d58c2256c210ccab10462092a010c02106ae1fdcae091ad075e03e210ac60b034b1cb48964127a5ee0bc2068c091011e02341c083850eb21c6c2d74021a2ee0f540d280d1011e049c010821512be3f14ae0898b043226cc12c89dd212a13c44e9868913b108661d79158842b049c010838f264617ca093d177024e08540d280d100520064047812513a60b5434484f113b1049e10a81a50052006484a8127024a0b52093c127212a08540688219127e0e243f895b2871324741c4880d124e09644a7480d871224bc048808b011e023404b8feb1f6a11840b58a1e8fe316eca9a4127842a00640148127122e20343f842d5938e257c4dd89dd08c21fc210ac2152b4606944e7876f01a1085606895a30ede034451f868d0d1e2aec10a8ab4834b0b9c068802900320b54a3081a5031204943f8880d02362524347892a901b0344047893f125e11844a7909512691fc6048808b011a20343f8915d03223f020d2c08b011a227c0d28916913f0b54173808b0052006404693d702490b5617380d1011600a400c808d0256069416a889f12f61a3c4b34935929213c4344894c913f024404794b105aa03443a4858d05ce0064014812b011602340d289350fe2227c06887492b46023452585891452175c2308a3a913f03443a4808d0d1e16342c48acb2b46175c530846115490b5606886870e920b523f8c09101160234406904a85ab1c8437c858d0c0618045328ed082371704206925c81e7022c04794a480435184010808b005a00a400c802b024e04ac2dc811a81a31fc44ab82d501e60344016857308710b5607982d5005a00a400c802b1f724f4216ac89f05a9279623091050b25227e079889f28fa3e9a44fc5c70fe256b45708a8701e6107c568860b0db6156454d89e50a0e227c51149e5883e2a6c28389e5094a28024f2c73305a6511a44fc389113e279450082cf0e66511a3f8c0f3005a00a400c802b0d364f42255c08b011a069456a42d581e600b400c802b00524f42079c4ab1d361fc416a80f321f62b6a74dc5f309550d1e38a87190cf503ce34380f300e612ac1a385f38712022c04785f301f10d1e1a3822f049d12ae07980730d0e3a6cae08ef901e612acae089ad13ca023c74d903d14460b441a48073003200ac3438adb04a207f410d9095279a2b84364861104b20ed4adf86af078a23244678393103620244c382f1031e0a2a789c0390d2601dc461c8c30f253be600c802b0e8a08bc34093309dd3025c24e4e9b9d360d5c1e68ed187220e1c07c4e9b8956255a5f0c50d1e512b567e28916946b180c37c40f3a9a203cc51a83af15a905be8ad816e95ab022c5f080f8946b03cc045808f22b23ebc07c40f381e628d4568868721e2043c56d4a91870e3cea51ac68721d20064061807e91433de43168f84913f023c04683bb0a751fc634395f881e703cc79987f11dfa2b6a3f8c0f30fe21a2c77e8a528fe33bf456840f39e663d9c067802b0462024404780f30fe23c7c9148f270c9652c456a47f18c9e433a079c68701e6193c3f840f38d0e03cc3f8cadb21d22532079c029019a033c015823101e63b440a78545114103ce067802b0462024478f84c701163a6c0468ee9011e3c4c03480f3113e3c8c3b18f191df206343f848a1805a0064450868b088a2b445488f1b0ae21062450ca53146a15e4495489f811a3ba40dd80911e3e0f5c263802d003215242c885d51142227c9c1885f0856119c222848d082e3c6a914cf130d563c9a911c15b079948462a08418a35b0d0c8acc08f011a4562799cf33154145661c383809e67456434386db1e65458641693ba8713023c04683892a8145661d783428f0b1e14a0d87ac9d6f1cf430f8eb69ecf1a1c8ac869b0e7a1b6c0478f2d01223d7c7b3867b0d56187c5705159a19e12ac87dcad121e3)))) (q (q (ReplayFast.packedGroup 6 0x3dca1cfc39f04660eca1cfcf791efe54fc748803d060606c403a878910721ed4307839f1f05183e0e681c929e63dca1cfc2a50f2e0e7c13e827f0c1d54fe11c83b28c1f3df41af860eaa771d242c55539846e3de2a9bc1cb0ed154862dd8542aa1f3e1c324843ea9f7202c9ff54f9899e13442658f8715732ae47c654f5a9ea06c47c182b3290a08e47bf8f81060e0b244058839074953d60e481d11eea3e34042881389a23dfc153881322f953ce9ab8f74a9db3a447c182a51e323de401e879704fa09fc7be81f325264a3413a8f870c921aeca7c8f88a90b3a447c18f7f1f9a203c78c93a3288f4f747bc53ff85923dfa78cc23307952b561538f7e908301c401080df2aea0a7c15d8f7d1ef63dfc04381e527fe0894ae487f315aa21042298455290a3e147c586ab1f123c6495543ef8d820fba7a2c1f31efa07ac7bc802b004a53b433b94471e8a3e1aa76c5450066532c7c394d58a92534e3b18f8ca997138c2204fb59f6a1924946882b90563df2a00c1cd029d3ed622683d7017e10b4429879300f520ae1508f7e8bf308f47bf8a9b1f1d0e8622484f2868352947c18f77036a0d047bd83a10fde1fcc3338841027215247c68fb51f224e6ca0043a1a73629e21a0cf77036a0aec11e8f8f00424ddc7c6854902721ef44158340867f01a47bb81b509820c1c2fc94d30f7a1ee441f882b0fb24cfc19f81d507420214a6543a1832e1f2c416897d0741534e7bb81b500d204cc00494cb8f4a0a947bf45f99eee06d43ed85f903b552f618381e1055e088c3f793a70cce4e1c0048132a94b0e6c19d83caa8ff08e47c04e9f89c63a7aa25d47f02714ffe010864f0c9a3e1ca258f9086733e442628649053e03742a283391ee601940e082291ef60ad47be93ff2b3108a60e08065061a4b4c9c393a1274e003c11452d38012002caf64435853e0aec15b8f7b1efa42547bc905f25a64faa19cc4350671523e04381e52b91520e7c884cf09a23e1ca37c5591f19516e0da81b728ab3dcc1958f82a88f021c33b8f8700d2511c74880e51f163ddc7bf84c1054209fc9919332a88f19dc7c386651f1e00f422680770f224da47bf943785424faa8f2c32b029e04048f250fb854209fc3cb4f93947e3a423a1c5450a9243ea09bc2bb1bba00bc08281370e3a25dc3a18230826f03a4017854505763774337823106063e4c7be81370f7a4da49f78f7e9f27072419282bb03e60dec13d86b91f2625dc0c3542d90921ed42188303065604e47b94431a5264a347c386490cca10c495cc44d1f1d45ce26192b8925f13147c542a986f60aa46ee81f31206183ca168777251a53d496791730b8a24baa16c4e11bba0c94196871d0ce2156487a541b8d5209eaa09c23f1f01503e0078224a8070c0c19593571ee54fee181835f07760e847c153e1889618047c553d7831205fa9eac69d03294f4e0db82a511554db67bf807301ce01d49ee80051ef20c9cae482371ef54cfe04382ab270d28a6a088f7c8283056474880bf097a051418181411f16130425f84c51f0e3e247c894fd28e63e14324867725364cfc7bd414182b23a4405f84bd028a05040368ddd08463e1c26684c7099e3e347c48f910c024db404885ef1ef61d042d18329057a1c7451480de88470c0c6ee94fd040e10e47c286490e8a535c01f832908463dea9b6c0bd017e0c0c9b68f83074a20ec9d193a728254cfe99f8226a7974b147c4539b85463dfa9b6c4cd099e3e349b1c7631f214d3e26793319ece0afc7c851e980de37749ee80751ef200dc0f5803f006a4fec7c2515d80d212fc04491e9234e3e347bf90cf22ba4cae0d881b503663dcc7ba81590aba03fc0a451e980d212fc0448f7f219e47a49c39323837206d40d98f8d1ee63dd407f92f782b24f3a968c32b1ef547a6867938326d615149d391e9036e06d40d98f831ee63dd4ab4830306563dec53c922984863de28f4d0cf00d2022425f915d915645727a0d5670c9219ac7a051a7811211247c78f7f219e3ddc2608069037222ac8d350cf8546433a8d3c4491f1e3dfc8aec80b047a45669f08f7aa25b0a8c260806909ca137c7c68f8901123ddc0dc93d2a20b09fc7be50fb829e3dca7a2d2c11e893d9e2668f671f1943c60078222a1d3276432a88512672551a867c23d1ef541ae1528f8294030ae426f86bb090a121c01985a104f6549c13a45a5810e41aa193c05f1bba06c40dc81b7036a06cc7c68f831ee63dd426b86010aba01b404680ff0bde55a43b085a5064e07c450050cd810e02247be8f8909a655d24d3c22711f64d5400089a680a30ac432a84cf0d92087420f80510486039433f819500fe08fc7c081591eee3dcc0da830911f5004e0098060a12b2a6c7c79027207b090c74850278562112c14850239f0a3f1624f90229f6b01ac07292c100423ebe3778f8e9ecf131c2608f891f1602449bb4ad58c9a417c3f988411ece1aa43558f8915aa4b5a7b3c0210546521426284d11f163e347b3800503ca3df415b937728b63a427b3c64d05463cce3b982249e4f19341518f23010e02140058f7d1eea4b54112837b056e09f43f9827710821b3635486cc9e470a8c03388fd277e3bbc99981df03ca22947bc827d1efa1b3432b956125ce1aa41bb8ffe9e330fa426d80710c9a00841518ddd2aea3df40f2905f25aa1fbc3f9935504fe) (q (ReplayFast.packedGroup 6 0x13a49e14011801e3e2c7bb85f509860e7c7bd8067036200447b981cd038e3e0c7ba82af010a4d12008c00f1f16130c7bb80111f0e0e7c7bd80db028607247c182af061a0f54324843f2a9a15147c480891231050e1cf8f7b27363dd40429573001e3e2c26181431d2200447c3839f1ef606c406d80c724da4b642a2830908723e0400f946a828702dc0078f8b00223e1c1cf8f7b01b6114422a8f851f1e4ac4a7e947d0c92198c2a285611f1a3e447b983f5056208a49368f8303923dd205bc00f1f1602dc25f8f8909863e340088ebb1f0d02de0078f8b1eee077c748860f1f0607347b981d11f1a17d40e49573073e3dec05b81631f020c249e140b783be3a440a180b7073e3dec0d880c726f23de47778f7e8c1f003c7c58143016e3ddc1cf8f7b00ce06c415787a50fb60f547b981cf1f1a17d40ed43d5873e3dec05b81b1055e509a05bc0111f0e0e7c7bd80db0112021405b8f891eea0fa40e381c91ee63e0c11482218a8a10e20efcf77001e3e2c3e08f8d00f61e4c43c88e6828719240ef8e911eee00447c3800f1f160e7c7bd80db018e10ec21f954d003e0f841f585451f1212d403f80892b02050c7b9916d1f0607240e88f750b623e342c88d1683bf19240088f870362036c110843b2a9a0f847c48f850112077a110c39f1ef60abc1108f831e8a183a0efc03f273100460078f8b00223dcc7bb81c71eea02140d8839f1ef6019c0e68f83055e073c7c681df1d22112c8b941df873e3dec033800f1f1600447b984c1038e3dd404281b1039a3e0c1579387274e4e0c063815903be01fc181805329023e142a28443294100460078f8b09820e7c7bd81b1002215247c681d103963e0c7ba9573055e0c3404292d883bf0e7c7bd80c726f2529a008c00f1f1613040088f8303923dd49a0926c8023003c7c58f7709820044748839f1ef60abc114864f1f1e52941ea400f9efe003c748839f1ef60a8c3dd8f8f00ce06c40638f331ef2234c0f093c9255a01fc4508647003e290c8ac880f10164e9c455822503be19249578f86a2b30e7c8ac53c9873e003c74887bb1e66058c1244f33873e3dec15181b1018e08fc9bc8f810592203c3dc93a702b23dcc18490f10265234e3dd800f1d220e7c12488d302c64ab2469c39f1ef63de40f087bb0492003c74882a31f1e031c7c284451f0e058c03f801f255e192479947bb873e3dec7bf82a3073e3dec9e48f8d07ea4f2c04280091eea071c0e48f731f06234c18687baa7934f240e78f72a793072c7ba81d11f060e7c7bd830d27921eee3dd94bc87eb13341fa8f86a97b3e0c1cf8f7b001e3a4412194a785263de29e5c00f1d22090c7bc839f1ef6019c0d887a5277e199c99c94a727963dcaa53c39f1ef607347c182451f020c1453c53cb801e3a441218f79073e3dec03381b111a655cc0e48f83297a0f52469c00f1d220e7c7bd81b102660c241eac2451f01003e1cf8f7b00ce06c40078f8f07aa3e0c0e681c903a23ddc7b98f752ae63e3404288d31f0e0fd49e5866711b615141268f7f1f0a0a8c01f9360a797003c7c783d51f0607447c681c911a63e1c1fa8f75010a0e7c7bd806703624d043d243f589a213247c883f51f114d061cf894fa7363dea469c3d51f0607247ba808503a23e340e68f73073e3dec0d884cd0a9242e47bf43d587aa3dfa1fac3e9043d0f561ea8f73038e3dd404281cf1f1a003c7c7839f1ef60abc03381b10dde3f347c8894f10150f561cf8f7b0362234a007c00f073e3dec0d883d51f0e193c226946d055e3e0c1fa8f45a68201ea1eac3d51f1202241cf8f7b0f823e3400781b11e8a4f6403a8f85000a4acc32495c91efd3d161cf8f7b00ce06c43c4939b2b190f561f4839f1ef61f0434380db01b23774aa692c5259a19241ea8f85007e114c03b878926aa417c7be8f4525ae563c28f817b21b3566c13d4f458c3e1aec33e43d5a58a553424f90d911ba15bc30f83d4801f036ca7c8f910f823e3426684c91f0e3e241f4800f08a655347c2849f19c24362007d4f91f221f047c684cd1f0e003c3c484c91f120fa403b8037007e3e14962849f2abe43623e0c39f1ef606c40e781d11ee6234c7c141df817e0e7c7bd864f099a089c7c681cf03a23dcc1868f82801f4d543e087b5017e0e7c7bd8f450c92417c11282271efa077c00794a71ee60c347c181d11eee3e3446d84c90a8a4f2aa53c1b101b603640e381cf1eea3e342648f8907d21aeca42c27b09160d7ca534f458f6a0e7c7bd81b1290a3e0c7a28f8d039e234c7b95485839a07240e88f771ee655cc7c688db09921514a398f889e8b132442ed54d1f110ece229844d1f0a3e1c33b92b2873f3dfc42e8f81047252141d987b5073e06c40e681c907ea3dccab98f8729ea04d47c88f450eed21761d987b529e621747c354f386760fd41e5485d876621741cf94f30c9219dc7c894f51ee6073c7c684d1054e1b3aa79c0db01b208c4a23c033087546f69ae8f9087eb06c40e681c903a23dccab983f51f190ece1cf878910160ecc74882351efe3de48de928d286e3df28dec23d1efe4d747c880d90c9208ac33b86751f0e3f3416593ef1f0609f47be81cd0392074413a95cf1ee63dd47c686a91f1215248de43b387663e3c11b944687670e7c06d80d927b201ec9ee8f85089a3de47c380ef0cee53f47c8856129ea) (ReplayFast.packedGroup 6 0x3dec0098f7d097a019c07f8f75010a04dc2168f9109ca137c7c68f89037e16443d288a3109910b60f284bd01fe3dd409b801b00c219543f985a510a606fc2168f8d07ae13747c4413d80263df425e80cb0ad63e0c3078f7b01fe3dd409b802909aa50cc26b8f871f223e3432a81bf0b49004e07f8f751d3612f43078f7b00ce03fc7ba8085026e006c3d293bf270e1ea49ad93392706219c35c8f91027a136c2698f871f161954009842d8196235ca4c8e90827b03fc7ba8085026e12f43078f7b00ce1e949ad87a910ce1ae47c893872706032c2b58f8301d2006c0178f8908d609ec1af87ad1f1a138426b8f871f1619541eb93f9085a3a4431c813d00fd11ae7c48f91097a021409b80670f52219c9df88a50d5254ac1e985911f1a1384a618f8687a712f4018801b08de11ac1e9848d082e3e1235cc4bd01d200bc27184e509be3e1c7c68f890b221eb41eb87b68ad7183c7bd806701fe3dd40428101026e03a4017839b037a1f04408935b0ad612f427184e509be1ea47c38f8d1f12219c2c887ad07ae0d84415846e8ad720449ad87c101fe3dd41cd860f1ef6040c080802f1bba15ac32494db1f0e1eec35c8f7c8f7706f409b80e9006207941b085a520be05cc26387eb0b1e3e249c8848b0d52098a35cc6e50f7515ae01887c10ad603fc7ba8137037a183c7bd8101020600a4011800f01be2284408883d073600bc35c87bb27ce3df235cc0671bba1aa43ae871d0d721f9a2b5c7c101fe3dd40428137037a183c7bd80670062040408180290046003c06f88a10f52219c408935b073603a40178ddd1f1a234c7c485910f5a0d847be87bb0d721aa438e846f07ae3e1c2b594ca91a73dd446988e7891612142db85aa91a7019c35486bb0fcf1f9c7be48a19bba22847c684cd09923e1c7c483f5a9960fd44bd48a1908e3e1c2608f8b1142131c7c448a189fe1b5485b48478ace532a408c13710224ffa415c6a90f763df23e0cf9101fe3dd40de860f1ef6019c04281371056211c9c393830f8215142b08f870caa519c21947c181fe3dd40428137037a183c7bd8067108e4efc452803111423e343e08655087a3e1a3e0c13728ba1aa43e048a18c1e3dec07f8f75010a06f44238031297e3e1c32a88a1033e3e02450c8a102b653aa450c60f1ef6195407f8f75010a04dc0de89c2908f040407f84d1099e132c7c68f871f121594a39482b8e7a20aa3e0c0ff1eea06f41cd860f1ef6040409b802f0f8120ae3248f9101fe3dd40de839b0c1e3dec0818101026e00bc6ee871d0c3e1f063dd8f7d0b4a040407f803109a213142678f8d1f163e1c2b292a88f7709ecae282748c1f537c30746798bf23e4a307c103020200bc6ee82310c1e3e1c338c6710cf21c72307c103020200bc11880ff1eea04dc30747b788de1e161af941a8c1f3774247855f9f22133c03480851eee3dfc0d9935e839b4da49ae4137853e073456a8f91005e253c09b86d304610d067c580e51d22113403d413785be0c0c56a8f91026e3e1c0e686a9129e02fc05d80e90062006c0118029005e37747bf82a1054a3df47c186b90d760cac196831d0e3a3e247b98f81251e041c1eb8f750abe3a4411e82351ef22b64a0187b710be0d0420c84692b023e2a2afc13327ee199c01e878f096b3de403d8237257104de4a7855f05be183c7c1832b026e12d2337c03d27fa04ca09bcf73006219dca658523026e0422307c2df039a253c0188ddd05660aac7c88f7d0cee1ae44bb94ca8b9f008c01480e52849157e4a7802f0eee12d20e6c1cd096b2b547c843858abe04ea0e6c94f053e03a4017838509b2138c27284df1f163e1c7c68f89096a08c418184e9039a3dcc2a493490abf4b2c9b541cd805e253c14f84b50462377407f810306620cac7c192f9039913a622591a71d2112d63768385853e00bc1c2827b10550e16014829f0046253c018801b005e37741708385091e08c41dd906b1efd123e3379248870b00c4014802300360b841af894f053e03a401781030a4e041c7b9848b1eea3e2424786490cee3e1c1c2878529a50e16ae282050709123e11883bb2b8e14ea227c7650e221afa1fac4df0d6e563a1eac3d51bba07d40fb855e87ab00cc21e43b380ca019c9688f72873f3ddc03980e7036a0c0c007937b107e4fec0ef81330cce1e3c03d93dd07663de411b8f8e83bf06d407480032ae64f5ca1841cd85563df20a1c35f1eea4f5c0ea410d854606d40f082250fd61fbc99c8847114604347c684c322fa17d42d280891efa3e2435d92c525ae15142c785ce821b138c2ac95671d7651f421c86631f123e141e7810d1f1d02de0088f8700d23ddc035800f09ae039499580b704861bbc7bc8f911efe133c15381430caa07320a1cf7f0dde3e4415384cf04863de4072806900d6003c0a181cd9ef64dc47be81c7810e50aa0a1cf7f0dde3e4426782431ef24f5477740b79f1e1bcc03580e5001e00845314011801e51ec1f083e9016e3e3c0088f7f07d23e240448f8b097e3ddc9958f41245102dea3d83e91f1202241f08f85005a3ddc05b8f8b096a123c25f844f16564cac512868700d63dfca0c8f830dee01f496040b7a8f60fa41f0800f002313842ac8601268617bc2db84b8801f06c41cf8f7b001e3e2c05b8f7700223e340e781d103963dcc7c18f752ae60abc186808525b2))) (q (ReplayFast.packedGroup 6 0x4dc0328167027604fc3d28667026a3e1c074802f001e08c418182df0cf24e849a481091f1615147c6852709ae18042f743a7810a004c7b981bb026e019409d813f0f4a199c074802f057a08c41818132827f04d47c380131ee6008c014802f001e12f426784c11f223e2c15e823101be03941cf8e90827704d47c381370abe04fc7c5813b0576004c7b981bb010a04d47c38065026e008c014800f0cca13647c780df06821e244558347899a534a09fcf7f00263dcc0dd8085026a3e1c032813709824e5209dcf7f00263dcc7c1813b1f1e19947c8813f00ca04d47c384cf037604dc04293bf107e0d1c01783d31efa0e9c1af827304fa04d47c384cf00263dcc0dd808500ca04dc99943a780263dcc04281bb026e01941d343d380263dcc04281bb026e01949df883f28790d1e15a943d1ef904fe0098f73060e08ec7c0413b9f06059c09a8f8700263dcc0118029001e1a1c09d82bd027e12f426080df1f160d0407287891efe1ed49ab830329d904fe00986491ee606ec0428065026e03a43d286670266004c7b981bb010a04d47c38137060e3e0411c93851d2104ee84683470cf61c5c084413580263dcc03281371bba04fc09a813b1ef619dc7c883d31eea02140dd93bf26d24d747bf43d3820a041c338413b80263dcc09d8221836a3dda09dcf7f00263dcc1e98e91027e192409b80e9006204ec271927b0cce088209dc137026a04fc32480131ee604ec1868f831f223c8c164800b14fa203a1e9c13b00263dcc1fa80131ee63ddc0da8135027e04ec1818065026e0f4c7bd8677046a3de47bf8011038e4dfc7be43d3827e04d40098f731eee06d4324813b1bba0c247c0823f048a3dfc7bc8f8f1dde3c9c0428f911eea19cc3368782826b04d4748813b00263dcc1e983f59f060c34183947f1ef50f4e09a8e91097a00c40118029001e0f4c06f82bf29063e44954892e87a703940088f8b09863e3209ac0bd097a04fc32480131ee604dc07480310872151409a866724f63dec33b8263a9f23e42110c221026904fe018813f0875067e09b928d1efa021c9cc413f80263dcc09b80e9097a138426d8f8d1f12070c04487a30062151421e413b80263dcc09b80e9006204ec25e84e109b63e347c481c301124e842a2843d027613847c680131ee612f40e1813709b63e240448065277e22942718f910c921b3a09dc0131ee604dc018800f087210ec2a28649027e3e2c09d8e910b9e3ddc0da822d28963dea09dc0310872148c2a2843b00263dcc07485591f1a070c09d86670c92004c7b981371bba49ec7bd86710cee04147c88f7509a249b209fc031087251bc018843b0c9210e4291854500263dcc09b80e91bba070c26193a1010a4b4c7ba8f7b020a19c209ec077000a088a081c7c5274e079407fc30d0445004e09b80e90062377407f810102063dd4042801307a604f47c882bf05720af47c18f7d1ef60d84033819f027e3e1c4238f8d07ea3e243d684c926a104fe009813d1f220af47bd813f05723df40f281371efe08943278f8f057e3e0ca0883051f0203fc7ba83610482078c7bc413f802604f47c882bd1ef6019c07f8f75057e3e0c15c8f7d06c207941e980dd010a04dc07480310fd64e9c9c887c3270e098c0b984c70d5204fa0cfc013027a3e4415e8f7b05723df40f282bf1f06037407f8f750206040409b8ddd0c92536c7c387bb0f92089209ec13d1efd04fe2c7848b1f1104f609f8f87027a3dec00980dd006208b42b08440827f04fc748806301fe3dd41e98085026e133c9af413f81fe3dd4009813d1ef60aec7c182b51efa0d840f182351ef104f61e9801301ba03fc7ba8085026e00c409e8f8d09a204fc748846b1f0e10b477785a51ef23df415b8f83033e504a235c6551dde3de484a80511f1504fe1e9806701fe3dd40428137277e4ce409f8f8700c206fe0029360827f004c06e800f292e00c409f8438827b53e403383d3002603fc7ba80850206040409b8031277e4ce40df8f8307a603fc7ba8085026e004c06e8031001e04f47c3865511f6067c1818f8102b6518a0dfc0dd01920adc7938f7d1f1e07944f780611d2206fc7c343d381fe3a820dfc00f1bba21042b38f8f0cbe110209ec5670871004e7bb83d31f0e04f47c88031002613442628f8d1f16159c954401381fe3dd40d9846b037e3e2409e8f910026183c7bd8067010a04dc0748031005e1e949df935b114a16943688f7d0d525212235c3d31f0e06fc7c486490ac251ca216c64908750f4e0df8f89027a3e44009856b1f06183c7bd806701fe3dd40428103026e00c432a84cf1eee06cc9df83d3114a1b3447341bf827a3e442b58f830c1e3dec03380ff1eea021409b80e9005e132c0df8f870caa3ddc0d987a5277e0f4c2d2935b114a3e347be87ad0f0a1b420dfc013006210e409e8f910996183c7bd806701fe3dd40428101026e15142b28f8d037e16443d288a30ba90f4e04288fb28da0c0c31c413d802615ac7c1860f1ef6019c07f8f750206040409b80311bba1d7c3b1871d1f1a06fc09e8f892b1a53ea09ec6b711cd004e3078f7b00263df40f284bd0ad6019c07f8f75010a040c098813701d204f47c384e109b6138c7c685b11f123e440df85910d564efc3d488fd08d61f1c99c88670c9a50441e98f8f0d321a9464093e91b4904f609e8f8b0c1e) (q (ReplayFast.packedGroup 6 0x87a081c7f5020e040c7be4107899607cc0448007020e08dc946832b07663dcc45581bb1eea562cab089c70539041e4248089001e3774324866b0cc219a47c3806907ae10cc455854523ca4092081c6ab1efe0984a9c4029801e01bc3c893690042037c15e91bd1efd004e7bb8e91002600a47bf40138026001c0158019005a02440108f891f1e131c7c3866327a100a603780291ef5004e7bb8e911efe004c25e800f01be00a47bd8763073e3a4400980bf29da3c647c78f790cca1e5c946910480532aac0844013857a0afc7bd8aab1f05001e6ee8031026a3e1c0818f75020a041c00384bd099e13342638f911f1a3e242d3848b0d6e1d7438e4007827e001c7c881730052004c7b9813701d21e647bb4007826a3e1c0038f7b0caa00a40098f73026e088409d413f8052001c7bd81351f0e004c7b98137027e067c7c8865504523e0c15b8f7f1efa10d482f8f8b0fe6214cac989d91f124aac7c2419f8052001c7bd80131ee604dc07482bf05723e0c7be81c1061a507a09fc029000e3dec09f8f8d02063dd40098f73026e03a42d38f890112067c7c882bf1f060704a04419f82063dd409f8f8d0b4e3e242c78029000e3dec09a8f8700263dcc09b865504524dbc7c186ab056e3df2014c0131ee608840038f7b026a3e1c0148f83033e0adc15f8f7f1efa3e4404381e52105067e1498173033e3e42149c0071ef600a47c181351f0e04fc7c68293000e3dec0818f7500263dcc0328137005e16947be956104fa4ccc7bf42938caa4d8a014c1351f0e004c7b980071ef6019409b830d00520d1c7c88173270e4e8c9d383a70c9e10a47c78293027a40f47bc43a7826e001c47d8f7a868f001c7bd81351f0e04dc32a88fb033f04d47c380071ef61954364813f1f1a040c7ba8031010e02240ca8f7d1f1213742d3848b0d7a2752014c0071ef604fc7c681031eea04d47c3803101ba00a404380891efa3e2415c85a709163e4435e865513aa0652014c0071ef6004c7b98065026e4e1c9d380291f220ae45144029826a3e1c09b8655044d001e09f8f8d000e0ad47be82bd1f22021c09b80131ee6019415d8f8303821ea4433802911561f5406e80e9001e3ddc3d181c10a8a17bc2f881da8053040c7ba81351f0e163c2d387951f11001e0818f75020e04140098f73026e03a40178ddd000e00a47c8848f02e608c41818221274100a6014819f1d2204d41a0ca3f1f0d001e01481031eea041c08280131ee604dc074802f1bba001c7488f77036a067c7c8848f02e608c418192d8833f04d42fc8f86800f04d47c380131ee61514014813701d200bc0cf8221000d0cd651f8f90833f04d47c3844b027e3e340818f750062003c04480011f1201dc26e85a709061e4c2f7848d10f217c4276400780ca4b643d494210606214c00382310c92235a014c13f1f1a040c7ba81351f0e004c7b98065026e00c40118029001e3e2c26b8f7701be06d40728e91033e151430085ef0b1e169c7c4808907ae1e84455942110be1e2401f803d08ce0d047c28f79091a1e7c7c7419f827e3e340818f75026a3e1c0098f73026e03a43d184790112111c7c48f850b4e4aaa09fc1031eea171c0cf8335060600bc09f8f7b057608c46ee8107020a123c7cd4335827e3dec0cf82bb00263dcc0e181351f0e15240818f75020e041409b80e9005e37749a487bf10a64e840438089001a3df47c4843306f6192448182310d7a0cb438e419f9f060d1c09a8f8701d2004c7b9819f26921efc42987b9027e3dec0e1854902063dd40828065026e00bc9d0933f001a3df421982b50c9208c43a08334868f067c09a8f8701d2004c7b993490f7e214c09f8f7b0386152409b8347085600349d0419f827e3dec0098f73038604d47c38549026e0c0c1838f81047208cc1a38e911ef200f403b8793033e4e6442986491fa50d1e11d82391f1e1134748417382063dd4018802f010e02247be81731f110b7e32a813a827f004c7b981c3026a3e1c2a481031eea04dc018802f027619547c8813f010e02247be8f89057205ce26f86bb04f605f4245413f80263dcc09b81c3026a3e1c2a480e90f4504eea839469086504263b18f82820704ec7c880131ee606ec04281351f0e019409b813f0f52214c08184df09ca13647c48f8d1f160f5c2a484e90855040e0098f73037604dc0428065027e1ea445381091ef6040c1848f81061a3e0c09d8f910ec63e3409a8f8700263dcc2a481bb006237742ea85d30b1e16447c4848307863ddc3ad85f509423e2a09fc0131ee604247bd8103061a3e0c09d8f91026a0d1c7c341039efe040c0848f7b026a3e1c0098f73027e3e0c0b98f671d2223647bb41739efe04fc7c1813b1f22004c7b981bb010a04d47c3813701d253549d0413f820604247bd80131ee606ec0428065026e04fc9df883f074904fe09a8f8700263dcc0118029001e12f426080df1f1603947488aab1eed040e09d8f9102123dec0098f73037604d47c3813701d200c406e82bf05723e0c7be830d06c2040c1e98173098e163c7c486eb091504ee09a8f87099e04247bd80131ee606ec0428065026e4efc99c8f7f08d601840df8e90821304ec09f80131ee606ec04281351f0e04dc1d38f9102120ad415d8f7d1f060f4c1838f81047608e47c78e910c964e12084c3a71f2202140098f730376) (ReplayFast.packedGroup 6 0x3e440e2c6ab046e52ba0b9c103056a3df414f8f7f00223a447c2803f088e04f60088e91046e01dc7bc879104fe0b1a081c06f001e04f47c593731f1205cc0818f8682e704f47c5806f001e135406f802d00423e3c33594cc820704f47c5806f1efe003c0818f8d09ae4dc406f8f7d00423ebc7c886ab00423e3c7be93e52a71040e09e8f8b1efe00447488103089a3ebc7c88abb054e0044748806302a1040e2638089027a3e2c0378f7f00223a440b98f8f1f5e3e441538103273200f4a9c410380223a440e28f830206067e3c4807a82e73dfc0088e91001e008406f84d91f220734530413d80de3dfc0088e9100c6003c09e8f8f0042115406f84bd02e60c847c38a9b1f22071c27284df04623e347c48303063a02240cf8f73065650647c1419f8a920e149b5800310a61e4c0ef417380223a447c78f7f000e003c0b98f870cee138426d84371f223e347c4822f0456053c11a829282e719240088e911efe2a6c7c884df0dce3e249fc885126d24fbc1658f7d04fa081209ec0111d2204f47c381730cca0cd20b9c13d1f0e3dfc11b8f7900223a4401e81df0f224da411d94371efa4a340088e91033e3dda09ecf7f00223a44031866b046e05cc7bc8f8d007a130c09e8f9107aa0a9c118831d2a9a3e240449360827b19ac00784e3027908d60e18f7283c7287c7c041df889601da0acc5611ee5055e22884ee827b01c406f802d0875043622683de80a347947c140119efe04f47c7802100d6003c0868f8b01ca014426a80df053e055c7c88159046a3dec033864d06f200449ae8f8d101e4da426893a72a064efa0acc13d1f1e055c7c8802100d604347c580e5001e014426a80df1ef205647bd823905760f2a0acc13d1f1e0a7c32681e1044a4b549d3827f101e3df47e682b71f05055e09e8f8f004201ac0868f8b01ca003c02884d501be001c15e82b9057e3dec7be8f8302b23de412494af03c64aec181830d1ee6055c0a341599eee04f47c7802100d604347c580e5001e014426a80df057e3e0c0db82bd1ef60ae47be81e5053e001c11f8f81060a52b411192a71eea1fbc0c4883d016f077c0bf4051821a3e2c7c3805101ca04f47c7802100d6003c327864b1ef63e4415e93b080a33e1c0288f73021a3e2c072813d1f1e0084035800f016e05640438089032a3df47c484d301be4dc415c867e816f133405b8f8c82b33ddc0ac8f8304870a9403493d327250566072813d1f1e0084a198f910c960a9c2678a87059101460868f8b01ca04f47c78f7700d6003c0da8051047e08e47bc8f7b03c24e6c32782250fde1f6c0ac8f83219a4d3cae44159836a001c00787e102861fb2028c3cb1f023ddc0da810d1f16039409e8f8f00d6003c86681591ef609249cd864f0612014499888fa82b3003c03580e5219a04f47c7802105764ddc06f8f8d09b2204c7c8410d9eee04347bd81591ee606d418f82431f0d0c7e7bb831f03b61f643ee87b926d24fbc7e682cb26ba3df47c1827d1f2207cc949956128063dd218fcf770bea00447c64243821a3dec11c8f7702b23dcc0da8f81046a04f47c7802100d62a6c19f8f911f06090c2fa8f8d13664b02121c4490982076c8a484f282b304347bd813d1f1e001c007832302b2051c1958f831f9a0e7c40a8f8710f213041d0410d827a3e3c003800f021a3dcc19182432b763e1a121c2a30982112432784f310ee4e0c9d3948c821b0a8c09e8f8f1eee06d40868f870982112418f410d9eee06d41518067021a4e5425f84c3157104360448f8909b60fa47bb813d1f1e008403580071bba3aec962954d259a15543248b1f1ef204347cd413d827a3dcc11e8243048a3dfc7bd8f791f02433c184877314f104f634383a70a8a04f47c582431f5e3de47c881590ac24ab47c3823d1f0a43a47bd4379a6463dda09ec3a71eee001c0078ddd027a06e40db81b31f1a3e0c7ba85670ad23e1c8ae8f8909ba2a942d38483030e0de429043a7800e003caae413d9efe04f47c38159073f001c00783478ac2052209ecf7722ba3e24003813d1f0a01ac02991fd098201a40078ddd02b2090c0a48f790ac6155ca45959b1ef90c8e7bb80070bea4bdc7c6413d8982433c003800f08860f440ac82430292051c7bc8545060610ac428933914f2537c7bd40619f0e3dec09e8f7903c244b47c88061274e203c9ae413d854601a425e8007001e42547c884df09ca3e247c6808907ae13a455d946d277e22ac9c3864f26721e249c18f8f08561d0c181813d2079071e7c884e51f1a01a425e81eb03e63de47be82a11576071a190c4e71d3d0a4e22a8292863b070c0e294548527018c04482a7097a4fd49cc9581006e0f849634173a8fa05cc2ac8f8528e600fc2778f8882e711540b98f8e83bf0d7ca7b41738cd6559a09fd45b06063dfc003800f027e3e0c149817305ba0c8419183191ee647a40ef959e85bb3dfc09f83ca85273e0c7be808d1eea14ec1b0892703ab0d3c1e5413f863a04fa0cfd45b0606001c007808f20fa3e0c195832d064a3dcc8f4878907521ed40ef813282e7516c181800706be0b74a7b883b107e4e8c9bd91e906623dca09fd45b060601cc003832b065a0c947b9816526f64da49f78f7d095647a43c4878f0f6a1f6c9ab81d5111e3dd209bd0fb1ef904d630c86448213056c0a481470aae158c8e3410787c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f143de8189107e02da028c303001a3dcc0e080111d22018c45593870faa1ee4014c00d1ee607040088e9100c6001c0078f771efe4d5c0a192c8801b00a40ac806f0f123dfc0288f7b054600440148545002615747c68061001901be7bf80511ef600a42a28a230546133455d80111d22018c09d81731f16112c03840518052004c06180111d22001c0078051028e1d1c194806f0f1247a2038c0790002077a037cf7f00a220e40078007028e0cac7c182a506064f3c7c6831d07490146014815900223a44028878927ba12d2028c15b109200a40a28f7f0a8a004474880511f1a133403782a705423e442188f7c80df00447488f7f002603240068649131608dc94681371ef10036266884900223a440318433001a2aec4554051800e212a014c013018600447488007001e053c7bf80291ef60cac19883291f060a943c691e8805300a47c3801300220144030c17301cd01467bf82a300223a440148f87000e003c0a7814902820c0c00994ef044e269c0868f8526aa02d47c7878926da3dda014c0130022039c003800f029e004c06580111d2237742118f7f2552081c9cd82a50c421d140288f7a802701847c3813d00261384565401380c23e1c0088e911efe00a47bd813d00de3dcc0e08f830026003c0dd8f75011a01c40e18f8d25823e444208f8f2aea3df415181bf0f121e449aa936927024fac7c082411ef101be0cf806f1f1601847c38f7f00523dec15180111d22001c007814f060606fc3c493550446089c002864928e6517c7c481571f0906fe0cf806f1f1601847c380111d224a6ca7e8f84833f04f40308f87033e3dcc0e1946e833f01840acc5611f0d04f60378f8b002601847c38f7f00523dec15180111d2204f47c2803f08a24e6418980890c92217209ec0611f0e0f8409e8f7d011e01bc7c580611f0e01c47bf800f02b210ecaba80df08723e0c15c833882b3004474880631efe00a47bd82a300c23e1c26d8f8909c23e34ac69392827b01bc7c5801300c23e1c7bf80291ef60a8c0088e9100c6021c2d293870c924e8c94d8f8507c24cbc9ce8f9080df004c0308f8700e23dfc0148f7b054600447488063001e13540378faf0042037c15c8f7d010e04f49c385a5274619249ec92b31f0904f603780611f0e01c426a800f1f5e008406f82bf027901be0308f8700de192410381591596159c812406f80de3e247c880611f0e1354007807102b204f4aba8f7d0d5600a47bd80131efe0a8c3bc41599efe00a47bd82a300de3e240088e9100c605447c8413d9f0606dc7bb406f80c23e1caa68649005201847c38f7f00de3e0c0098f7b05464b142a2822902b101be0308f8707d2135400980711efe00a47bd800f2aea3df4954954d0c92523c2b08ebb1ee6070c7c6401380c23e1c038800f29f23e440098f8d098613247c58f8926e61b7caa64013a9f23e440378f730022004a037c0611f0e001c007834700c23e1c003800f02825272030c007001e018405e813d00de15140a48141029d0186003800f033e018418181bf1ee6053c2ae8aca837f08840cf406180523dec0308f8b02e600447488f7f0546067c1ef84471f0a53047bc83271eed067e0148f7b00c23e2c0b98f7f054600447488007001e04f40378545029e0c0c4d341738caa05ca037c13d00da067c26384cd1f1201bc7c6419f80c23e2c7bf80291ef60a8c09d82df02e7193c7d78f9080df01847c584d700223a44007937302e6111c9f0806e82e701847c58f7f00523dec15180111d220a447c88faf0572193c7be905f0fe64d544298789281a10ba09ec0611f163dfc0148f7b054600447488f73027a19240b98f911f5e0434266810282e704f432480111d223dfc0148f7b1ee64bc40308f8b0546003c14884cf05be011c2d285491efa3e3426b9575154104f67bf80291ef60a8c0088e9100c604f47c88655099e06540df88fc827b3dcc0308f8b1efe00a47bd80111d223ebc327844d032a4e94478810380263e32037cf85093e140a030c41f1efe00a47bd82a300223a44007902700c2112c2608f9100de3df404782b901be01b47b98221120a040a037c0291ef600447488f7f204e3e4420f806100de3e0c15f813d04423dcca5d808d1d4104f60148f7b010e13040088e9108963dfc151810380c6040a037c0291ef6079404384c100223a442258f7f0546018c03781039156067a037c0111d22112c7bf80291ef60a8c037822326aa067a037c1c11ee600a47bd8303060a078a014c0111d22040c15e8f9100de3e2c1a0806f1f16040c15a8f7d053e03747bf80111d2200a49c78f85007e114409e402982063dfc0378f8b056a3df40088e911f1e11540b9822d1ef255340144173807a01dc3c89369286d01be08182b51efa0af47c88f7f00223a440b98f8f00de3de49f294370d521aac4078f8927463f149ec8f8480df3dfc08181731f1e00a40088e91057a3e44116954d1f0e4d74226936914c100a60f580111d22040c15a8f7d057a3e4406e80cf00de001c7c486ab00524f647c2805f006a0f841f38f870d8e1134325822d1aa905ce08182b51efa0af47c881731f0e19acaa681c51f1105ce08182b51efa021c15d8f83057a3e4414f8f7f00223a4403184cf02e6071c7c48fc507c6127c95586a9267a105c77c805f277e3de43fe8260838f040c15a8f7d057a) (ReplayFast.packedGroup 6 0xd241e34431807201da076c18b01d910be2de9154885b16d42cd44238e7e40c21fac0e320710f9e1de927c87bf07b491342b185624a8a1ebc6dd19c10f5600d916687a70edc86b43c3870e41721d9c33d210d0ea61f083eb0a8501e62d38078874f016c99043a38f724e9c878850a874301940e093be873f169c961439585721aeca8e4385a56e0fa421c85d728e90506388871902810c9e3048689064d0de688c9286866b13ac19a43478db612921a0d31506810d169a9919c86830c7c8b18c88867f0d6caff43398bce531219ac1d907fa1162198c7370d0208cc8444327864e4b7a196c1670b5d0c7e5888581063d0cae1c992f2863f325c18f89db13ba0cb4195839314ee1d6c27c85010e120772196c7591e762c42195c31f064231847dc8c930d1a2e2c635831f1f72324c63089db13ba181427c850124de52e43b5890118f2081c3778be3016210a404b900e86531c8caa943218b7a549218fc6010dea1be434385db0bbe1b6c6408c79192614341908c970b8e0c7c8948c60864315d41904327a0aa2202190c69b18f215ec638850718c218042e38c930e5e10a49928889111a21f445f83211dca24ec64743219926318430086c9064a0c8464743258c121a2c32c4323814e11c2190c6a10df10c7e2ef8c790e561d3419d86f5063b1d8c1e5431387223a4a180c05f0712086a175c4130832016495f42e58c623ec415442df8106018c70042dd8bd2113a165c0df0bce1ba422742c98592037c2f481dc8593179ca5a420fa56a1d6c257829c8203040417241a3853a0a5c1c582548053083c1ca8301053a068c01442c780ba484215dc05d0a824b7409542b58d42190a154c2d105e10a4e15d82308523118481f86ac84c70ed405f42618ede301a126c6c9210908d616988de845f08044578819209e18c2116c3ff05d508ae9ef86c484531574a75422785a2418a006c619001e04d43d381ed00ae0a3c0064225a4de2bac53142238e7a1784376876484431a24af841f382fe06140e585a883c7535c21c41cd98ba314c2008c54838f2bcc5a58111161d071602c9490837f1b5425241ad86a6295a0cfc4d3090505ce02d805703590566357915106c5055e1fe868b1dee12720a4c3910f0d051607e818082871a84afc4141a9ae10f209fc5c90a1a4034992413daa2e1d3209dc6d529c504e62ee8494826f11eca5841338ba21d6a086c6d50ecd040e36c949e818b100431740b78e5a02dc06284a519a103fe1298362818b02dc395872d0e4e4fb43b383b51989030e1cc81a8816f1b6c05b40bf871e02f61a283c4817712ec25b83e3091502de39587290e5a334c6ce8d8b016b177c532407b8062007c0924005800a3fd47eb827f1fd901e60e5910880e3020c1508281266501be2308ac70a55018616882011dbe0964287818f05e1014608895d70a6d00a63928c4480271a3c31b401184d61b12007c47b0d89003605580c901c64b8413a400b81c602aa004c72329b1001e1c983c8800b001490b828323c10016142828123bd000e25180b08003001c18180051ef600447488001017e004c7bf80e7054e0a840018f911efa3e1c7d7928d1f6a1a1c32486751f1253bcae79022800f00147bd800d1ee6004474880010026001c0078f7f01ce0a9c15082a500063e447be8f831f0e3ebc0f9844d00f600243c494431ee900261bd958b2ac2061c2dc80a2800b4e6c000400380020a947c182a11efa0a9c7c882a31ef602fc05d80130196030c0088e91000e377433b9293064a0cb487a854523d250b43c44001800200440028f891eee00247c3800d1ee63a440148f7b00061e243da9355258a55342a28649281e236a002c00d1ee6004426584c90009000e7bb80291ef600347b980111d22004c073800100123e1c03a800b00063e14959824d0c92151493d866711b500a6014800100123e1c0288f7903d61ddc131405180223a447bf93dd026e1e449b48f7f005200040048f87252646f2014c001060600a47bd800d1ee600447488f7711b23dfa014c30300123e1c05e800d1ee6004474880291ef23ddc9ee866f26f604fc3c4957326d21ed409c854500a2259c7c840519efe00247c384d11f9a3e341548f82805308cc7bb801105ba3a42004c00d1ee6004426784cd000b040c7c84001801a3dcc110800900023dec002800d1ee60044748806326c200dc001803f007a4b647c28f79060601ba002c013000e003c0438089010a3df47c48f7503e60decac59561030e168405140019efe1e340088e9100ea00a400080048053003481240059efe00347b9801301960044748806311564e1c9b090b90f124e9c002854500f60894214950e801300447488063001a3dcc7c181c100124e1c3dc88ab0faa01447bd830d00510146028800d1ee63e0c0e080111d22018c00488ab0f12002c7c28061006e00f47bc806f83d6004c06480c50186004474880070462192401a91fd07c23e2411b8f8711f23e3a030c00d1ee63e0c0e080111d22018c004936080170044748803f00dd00267c1800d1ee60004004800b00c23de403787890f6a4d5407f8f7b04661e6c7c0406f802201d474840619f063ddc0088e91010a3dd4000800d1ee60704003800f0c264f740c4878902fe20e41af83a280a33e0c7bf8051010a3dd40048303001a3dcc0e080111d22001c0078f770266)) (q (ReplayFast.packedGroup 6 0x561888497016a34b46978d2b0d121ca400a84a519460b4c3d2860b08c223443d588c911661acc487955904a630040fe81a6802b34b43058461145628bc36486e1083a461c24383f90806232446688b1117a21c4aac86590cb607843ca850d0a2a0054429842b0982133424c8ee102d62eac9be839307921d8c91f47958f2a279205ac509016a35646ab87a10d0e1e9c36486f28f4f182c23089e5230e171c4648a6519620b4c39888d08f43182c2848401157a14e445687270e821dfc1698cb0816b142420080b50d12355430587a10d92129465682d30e5a26823d0c4610802461c85e88c8816b142487684011aaa1824394832720921dbc69c82d31a9602d465744978daa125c69787a10f4b143469193ed0f191e860df8ca31a5e34ac3048cbf046a23b4337478d8ede349a33ec0172b5a1b5437a83570cce13e493783ca8cdf1a243a6833d22ee315224bc1bf0daa100428484971aae32c430482d30e6224448244497837e1b544888509080219bc65682d30e5a41243b786071a921afc9f6845b1a6e2a34440887b12d621bc983816b092e4a243c68bb48cdf10043048729064e41243b782d319524fb465243119a7e34a46a985090f423544230866f1a9e1cf436d8fb9154212942e3839b1956164c169872d112a23bc41388d10c0e1e94343867d043a1d2c18847a58e5a1d3419d82c31f8e2eca337c4610a12354c30887290f4a1b242528cab05a61eac468877f1196225443d86b3252a14c412c816702d6042c6048bb30ede19bc6a347a588c2279435685c71192299446882d319551e863d08d3e8f47187c19b92b71ec11e866a98783002e1b546948a450dea199c27c926f021a1fec38885c70d7e45dc003845b05ee227a014c35100511076230841c8f271a743c9479f8e2204322a3ccf119d233b467b84010a12151c67a84610f3e33cc7dc85c726151e7e20083270d1233ac39f85388a8f33a428486d50a8e21ec983876f19de4fb4675832719e63ee48a183368f371a1c087479591a2171c1698a65194514e623084010a7242ac20e47939d6e4adc19b478f8e2647b42d194b48f1b139c2e38a768f1734f43b78d448f0b354c3c1c76f1a8d1e063b78cee839b318c62a8c5f039a31741938c568457005ca1f817d2a5211ec1bd822b0d864b0427f80a1109d1de61358fef00211dce059896500ae04d204dc5b708f6003c04d85ac8e8f34bc8b58d528d6f16cc2ed87170e2216a435b835c8e8b2c1c1008b328e872dfc1008bb28ddb005c9ef46cfa7462182251d0331a5d0d762ed8764866711fc165407980f21afa189c62327b504ce8168709070e25fc0be817b0265035e2c4873f2a9e480c50d40d38e7e179484284a30dca286a036c37b030501ae2239208808f16ec2c44027a60e27d2012c4472399008e12c853e802f008c19d95ff22ee005a011c92906ae00944da9315149e011c0118a330ede0d74036806b066627ac167892902ca15f408591651e1d00961c78f3b1251008e98a8a4f0ede0d7402380d701a6009c01180250616272c8ba94b927da177c2b78a47146e061c501839b076a50e436486d51e1e1ca428489eb1492563c1698611134205641f982590762264c18986ce8dcf042c17246dd8b6a54f2260c4c108551b661cc82948da30e64054829c83af06e40eb46cf944e247c51646cd82ce50ba363c8ad116e20b4404882100c117ce28685f28d7b179c12b46b9812e13ac1fe849c88df0adc237469985a60b4462041a1881a17040d04225844a49bca7143bb87760432340cda904b23412262c4c5273919fe04180891f81168e2d184dd23d919ee8da8ff5031a45ea33cc38b06f919d6043808301123faa339d28f0a8519c601887808cdb1c74293866c8cdf16fc061466d8a4a00d2335c131036a22740e1915e8c8b0d544a686448cd3004426f95188ccf140437a466182c2197e2a0812881db03b43c5949a88633b8c7b841bb886206ec0da81c122ad10c621881b3037a43ca218d0e321b901de03b84310076000231cc38b04d60a62310c4df147914f6047853c8c1f34746ae83ff1ad917fe993874c8bf31c8ca2c45f5875e0e1c1be45dd81aa10b22eac1b9038643f22e8c06500ce443a2e7c6f50eca03948e045a5840208822d0c08701063fa205cc4b7017212ca2cdc1110a0e10044ca42918a1a05ac148456b8bb63ee22b4d2df10ae115a2b3c5650c124cea2b2c68b0c1207622b1c07d048d157e28685c92889155e34584290e5e22b445a88b910b60c9477892848347084c35181e903461bca2aac609223914ee412931c81771d6405d41a38732084c35184b51e1248f40d145238d3a2632290c8f72779142e39f83e108d610ea281c7b126ea4e22279c2130c8e1bcc91e8ad91e12068e1fa81a2858705ac2848211a61a53c2104c209042200d204fc2c3013e076a277d5d7263913b643d839b22c113a65a78af702222c4a271c80d25d605fa26dc3ff00a112f6a4a8542896b084c48344afa08616a21ecc51f0bca0f6439f876914e6072440644ab9436128e2ae94e52a9d11e628f85e5210a1bec39f842d29ca15b450d86e511b911c636a908488df1c54387871b21b111ae2f5957e88cf07cc2d744598232048401a43d5805e0f52227c39324bd0f4e06c83d282831c2c0a044418bfe12ba203c5c1080d10de2d9909a886b) (q (ReplayFast.packedGroup 6 0x1dac38987091a5a1b24a1792cf02ce56fc6004147802a051c19981cd0a3e1cfc2f28423210a1da47dc83b905fe1d5427185b111ce410c46e80310ada0424ad341cd89220ccc0a381170f0a0d4c18183b504c62a840e682d106461dbc76b8d33064e19ba248c017028e00542ed91810b663ee44fe82ff0a0213e4937840387960d5c2c44333802a56b4238833302ee160a1e0c4050de905de00b95ad0bb61fec66689fc828f00542dc83930782147c39f85e51f7229940bb84951436488c0a343c1802a0e5c16d8393022e0f041898353880634ec6ac83531962141c305888305a61ccc42244038ede3b5c6998d4b1952331c283860b05a626821e0c2db0f090e5e00b83930b721b54ad6875b0e121c2c19c810d0eca1afc93785a7065e46bc9c584910de90b6e1c985b905b61d6a199c01701ba032c06d833286a734845468d3a8647348469d8d5717721cbc304859a85ff1cfc25542f7802e1d043b483c1154d0b6e00b91810bb61c343848139154d0b661cb875a858740ec81b4223a9ba16b20d6c4a92131045e98a801519ee045c3c0811f8bb60c8208bc01519e233dc673878119d2100467b85db0b663ee45328cf3064e33ac2bb80d6802b4c5400a40f7802e568c27d85e30dea1b541918a62802b005420180f71a4a33a46948d2f18021e342de84a12a6a2eac62a816b0402045c19d833d0fee328a08bc2d104424e7c5548d2a81ef088c3c5865b04460054201853901ee0b0c00a84030a72196c11180f705ee1d143b78c070a8e316a07bc50904c6125c6a98c0f177232c40b582d3167203dc6ac860b04b256fc1b486c9106220d446888990e4e429c2ca40f7802e0d4c13180f9071e1b5407b82d9035a0bfc08f811705b61bb40f69334892f098c3c1874502d6142418e82d30e5a1dbc60384971a96182c12c81e110620da224bc16b0a120b6424b931d10f620b43bf83690947181c1299334892f042ca99835316610b6638a871905b204349739334863b1dbc6544223802a100c29c865b0b7a54d41118d3f180a2ebc62c820102220aa440f88832aae079c6984223802a16f4a9a865b080614e411182c39aa6303c63184a30402125a111c509002a16f4a9a84030a72196c17b82c3063a1304315833d0c0e182427781110d562ed436a80f70e7a0c2c11184390d0913065f4854717210b0e2de953505ee14245bf831d18761cb419085c705863f941cd86091542317a18ec5bd2a6a2994252831d0696130217bcc5d05ee13bc19d833d0fee32aa32dc01509421e2c00a84030a72196ca028b388cb712841c9907b0cb61dbc6038c5b04020b4437b866f195208841da91368def1424396862b067a18242ff879b1a9119be6a483471951196e25087828a7333c46768cf717ee14e45cf854718921c941c792970f01151e1008111263a220444288b310420bc417987031e0914e63c084a189f629dca498006880700542018d2f0f1a34a40e88d2d1a5e0e4427d86f50df21b2436d86871a564c6c394831311e619bc6514403802a14e42a384031a8a2ebc29d8d3f03a2350c6a2839109f616f437a86f92a6a1b243438c5926360444189881d126e329a201c403177205ac2508c6302224c74277887b067620b4a28839b277512863ca8b388807196c1c886f70f4a1d140b5876f18b60444277833b0805074600b95c10daa074437a92cf09fe13dc250926f0f3e1afa3d2c6f70f2a1e863b78b308f2b0d4caff47458ede2ec237bc509072216f4276953506263cec3558b07022213bc19e8b148d572edc5bf91831721196e6a987831aa6142427d85bd09da1bd4a9a8d510db6317417b8d4f05a2254c98e4547802a33b42848cf70f0233dc67883910b7a13b4a9a8cf51892182c189862b193114ee3b78d3c83a3005cad686d50e121c2c0868765266a1b5c37a81d1056e4fca29cd2a50e121b444b881ed0a7209ee13d8255056e1d9a29cc01707324a94ad789710e161c2436a810d0dae099c37a93a90ec913b627d95a489832bec5838ae70e8a044424bc53b055110ae12986c08807316c820931d09da0f121fcd2c50d090c4e1da93b2802b4c5400a4311802e545207fc2b726b21e3c81540b5a9620c4c99a4015802a345c6908ce71a26346c2848311016a1b6c7dc8aa10f2612942e3839b1a3e3284305872d2992244430588d11062100c07f40b58622142468d8d211a3a18243448729016a347c46888450efe03fc418888311d61b242528ca107f21d943b385c707365324201c6ab06c50fe638a873f1a2a555c3a6810b06760cf4a998c5286230b4c1688ca104c6314a07fc8d10efe232445691112b86094c12c81fd034e2ffa05acd211a3a1ca468d86090a121b540df8ca105a6234441880b50b8e3f94a648ba908b60e4c35f870b23521dbc68c40b5837e328416986d50ff61d941cd871101fe4cd200ac0170a8e0c4400a873d0db63ee455084a507720edc3d180b51a8628ec6928d4522d2329c30582d30e5a0fe434386f70ede543469e43f98ede412469e8507061634c205acfb90b8e1b6c25280b51a5a34bc65184610c160b4c39694c90a1a348c185878c816b1b6c05a8d5912221e8205ac6db122202d20f0c2d30e5a234205ac01715420edc1dc86db1f721cf429c8a4b0ede352ca8694e8802b0c4400a8d251a8a45a46a083270ede34c469e8577165d) (ReplayFast.packedGroup 6 0x1e4c05a8d571a76182439885c90a1a3f92131c02926522ce2107c60b106220cc4588805119618d428784930d65055601482611a9a354c00a872302920e4476384350bf232c44808cf71a8a2ee416981551aae05ac1cd83b929e2060c4188833106a22c44658899041d05563c98154841f35149e38d3b0e7e348413e8a4d14a218241078d591e9211848c386b322f2165c15686cb0b964cca107c3910daa4cdc37a87650d0e256c10742618052138400a41a59542355c30482d30e6614347f287070b8e1fec6ac4029805200547f883af15420694130826305b2427c3a2876f180e34646a48c5b012e182434482010c6222dc833880906760a2c1108253059a17d216cc3510051098e00a80290f0609861c38328828b4a440c081450979069601480bf875e2402014c7d5034a00a418181bf076a10d405f87030e8a1dbc6778c070cde316c6a586090d1208043638630805300a40d287d5002a098413187810ede0b6218fc45b06590b666038d3d0d3232a462d85a5040214642da833d02ce444c16c86fb0b5e23241fc845b0f2a352a131c1a5005211040c48015071e4ca42fc853b0b6a11e42c54261802a052429d4029834a1f5418f8029060606fc25286c9086a0984131816b0ede301c3378c5b1a96182416895be84c31c0c3a24029863e06943ea802904c211040b5831d0ede16961698c0718b60cf410082d915524e7a220c1a50f8e1d1216ccc071a92169462d4261834a08543d04155a59e0e4422040298686163c0d28015071e4ca40148261063a1a9c00a838f0bf21f5418f9329034a1b343a1816b05b2163c39187bf0e7e108c1128517090e032406390d903061dbc68c81551a951d0e0b582d30e5a14343f546a78bf202d435387be816b1b54391873f0a2e04ec3b2902b01691b36366801488831cf436d8fb915421f0c37a83b70a0a11043c64029871e00542fc80290686069418f831d0e864ca43ea87ad0f7e1c8c39f82250a2e032486c90908f7f1dbc69947ad82d60b4c396850d166e182c3b788d11a32225494a40298daa00a437a4743802a0694366c2d90e890c7e0d28780842b0d5caff41a58faa1f748bb81a529a2005410a867d05a61d0c18f82d304020cf41768221102e20b4366873d0db62a841ae839b249e350a366cd551a823b7c28c86cc863f0c7c3f68c588e871c8c2dd92cf0ade0fe43a182d304020cf411087ad1a810fe636a873d0c3e0fe419b47ad8a32176ca1787fb02ce4f023a1c57d160d19f62be8b14842b1c8c2dd92cf0afa2bea0d2d4d10faa1f1c3ee9177002a1c8c2dd92cf0ade547c3f787f3034a08540b5867d0a1a315c69c8201067a47fa33ec16b05a61f0c38383411aaa128e100833d044108565bf8bad0e862edc2868214834b1f743ea80150ade1f1c8bb85bb0e464b3c3f787f305a6547c3d6816b034a143462b8201067a08843df939e834b05ac16987c30cfa069419e8b06834b0b4c3f38201034a128c4b947e78fce317a3d6c6d516fe2eb43a1833d0a1a069411086070f5a2ed23f9d51f18762e4465282d1040214343e18cad0c1244e23f7d51f17ba2dd46018be905a2143419e87c3181618243448f2912451fb612c85190bb650bc216816708b60da48a895128fd72cdc383c60b04b21c1a3f3c6090d12156a3f0c25912951f7600a857d16451f6e16782208fab1f543c1434b86961fda3eac0150afa2cca3e4c35707951f1e00480148f8b1184286816b13061662270c57d1671078e27081e28f8705ac7dc8aa10b8e0e6c98747c18ede35223dfcaa91a6d1c1e48587068f771cfc2f2876885b31c8c2e182d881ff03fc05a47b784b20d023d8c16b21811eb619b873d07f11e9e30386ae8f4b143481a479584b2544a17fc5e505fd1e3686c82988f1717ac06f4785876a03e424b470387260c4a37bd201000d1aae0c3938a80130e4c0044685876e0c8a339c201044d196e32d8c628cdb42d40f1465b8402303a315c1c90351051e0a38ae6802b577400a45b19e761622112c4230449166e1d79053205916563b78c5a8267176c099435186a2419a00bc0170ce514f600b853c8a73005c93844fd802e19b21d3c017074d082600b820888b3005c22c42c9802e0b22081c0170205089600b822489df005c9db44c1802e26ea255c01720ed12a600b89a483bb005c0ee44a1802e420224bc01724dd125600b8a628923005c8d14353802e13f2199c01723190c8e00b886285c3005c17042dd802e55d2165c01714810b1e00b950c84cf005c96040df802e037a01ac0170069073600b928e828f044458341178bb654a200ad315002901862ed942f225e16b200ac015028e0184697811f0f19018600a81470b6e099c0e68015028e099c09b85b72a6a047c08b82c7059634ec6ac8bb918c6141c30582d102225764aab833b110221ec4428805105a1dfc41080610e66303c1e38cb085971dbc6998d4b18b6141c395860b05a241047758844858f00540a3811f0f09099e00b8147002a16dc1c992a10eb6496c384833904ce4eac112847709fe02947b682c7035d099e00a8147023e160a0e6c5e51f720bfa09bc0170daa56b423d813702ee0b741339319059505de36a847b026e58649ac8711056e04320a3c117002a051c6948d2f0f1a005c51885db0b663ee453289fd1a56328c28084f90c120b4c93781dd02ee)))) (q (q (ReplayFast.packedGroup 6 0x3ef42b793cd097a300c36486e10bc642cc90c842d1809204e3d380fb063a0b3c3e087830c221f1402887070d0e3ef42b793cd097a2eb436486e10bc642cc90c842d175d20463d380fb063a0b3c3e080510f0618443e2833d29a21f7e04b85bb0f5a15f441e47c580a21c1c3438ba917fe3ef430793cd097a339c36486e10bc656fc90c816b085a345a3e0c7070f821dbc6a547c181f61e9c3c1867d80a21a1c92a87070f3653443b78bb1180e34647de93cd012e49347d695dd04ee08c499780b319de09647f4864f1fb10c76383805129a219f4a68870706391e9e38380148f071c1c3cd8bb5181603ec68e809729a20054656876f107e352207dc707002a1a1c21280fa8e0f01443cd868f0d1a1c1c64690af0d1e1a34646868709e61a345c487830d1a31a41a0868f191a1a1ca688c430f4e183c9e6856f189e1f7c37086f918ee0b4c90c86010f8a10b463f47a78d1a1e9a3c1c68d0d0e10943d3470780a21c1c85780510f061e6c346868f0f811e0e0288707215e20aa383c0510e0e1e0c3d8c5bb0e464b3a3c1c79b10262042383c79b00a21c1c3c187b1067a1a1c21285bb0f5a1a34a68857d104e30d45ea8d71012e20f2413c02100a21a1c7d69255084a1e6c4138b7917763ef413a883f0c1e4f3425e8ba30df21b8406385e304b22a5c0ee842d0e222f1c3208461008646aa413c0510d0e15f4212879b104e20fc04b8b00907f01442dd87ad0afa0cf4a68883d8d0e3ef47d684bd0df2031c1dc85e309ce01fc3b482190e2207f43208f0d07e627a440e48278afa2d023d8c68d29a215f458e478380a21c1c3cd868d249a1a1c07d80b324aa1e0c3b78dac8f071e6c34687830ede2f323c1c6871f5a1ec4346879b0ede57746168d691a0e1be404b825923d646fc7f480e5089a3a7207dc79b00a21d24343840d0f060e9c323858b0e2203ea383c79b0d1e1a343b7870700a21f062be8b66895f1a1c2124051895e014441387c1107920e61cc868718be1a2441c8c5c8f830e643e0483d87321a1c41c8014904f12bc028868709e600520d2c5b3034912d60888ed2895f01443cd8827095e008434386f90a0213e424b8006895f1a3434784b5095e0fd46c144b58d1a1a3c1fa8c8c895f12bc1fac1a3096a084c78483f5053912be346868f29a2337419e82cf095d209e028882707321a1c41588398e424a94109925f237d20ae3cd8810904f1e6c408805110271a1c27947c18b7e583c00a460f80421a1c1c386f90a0213e424883c8895f1a34347868717a20444769842508070fec3074051abba01420d2c711095d0146028874900421a1c37c850109f208943c2840280a301442ca80510f821dbc0d247c180a200543cd8813067a0b3c3e0876f1a9641046038cef0c220bbc12c881d1196209689593cc9027534418e405180a21e6c346876f280a2d82028c68d0f3601443d3c76f190d01463cd88110d1a53443438813067a4f34364876f1afa36b46838c2d179a09640288111126e0fcc40e864111961e9a40acfbd0461204e3b78cd890231dbc38347ffa37e1ff607182988feb476c7a1844d24a51fce0718e988fdf11843f6c259012e3faa3f5c76f19ad1f9e0948000885f52e42ef842f092d1f762d984668fab33040888fb6895f1c5c2ed84af06b9161e3a485868f8f178406f456d80ae016c0d7411d8bca16d450d40fb8d0e265c2e0811d24aa496407d856d0bca4b0ca058a06874f103432041a18bca539a08ec5c30d0e0684323811d074d085e10b820b00691eb600d84110f5a0e9e34392550e42008432087170e220e9a3e1c31b299d03ee07d812500b61eb23dfd0b701a91ec613a80c9237d1eb601086870c8e190c20884a888131024320478d8e8a1be23c1c0210d0e1e0692a840d0342190430e84588e8b13fc27b80de8e8718444f247078d1e24c2366c5b30eb51b2e1c39146897b008434386f90de6136425e40af803602ba2b6c5170ad91a9e12b84dd0b9519be01982728cb74d6436145d98dba541412b45cb8a3216d42d2c46701fa16ba272d1c529ca436a270c7230a321c7225ec50101bd071625981c5096d11fe28084f901bd0e9e1d3854288fb45dc10d43158a320c52220c0fd03090e3e53284e509490d463d893bc865b17642d4843714ee11f423f8a96862b1c8c7d0945685b30e6c0ac41278a0e044409342ad867657fa131c96d28f1098628491272779064e0c98043032d08460b3816b04ae34f20d2d405166105561cd8006802b4c5400a40ff875e0434816859b039624041e140d3821a0edc1dc86d526321302014c6d501fe043200ac029002a0e1c1d79135167101e636a813b021a1fec38a871100f20dfa00ac0291aa6005467b82611a9a055460787c71772098c3ac838f18c6196c16880d3034a356430582590d8e18c434386f30d9256fc888816b1192351428c8fa4834b2ee467b8a530daa06fc09b8cb11a8a05ac98c82251a76172428681a507360842069ccf705a22ee46078d21012e0c546ac86d5055a351428c80d307f2355c3048fa5100621b4287825329621bd422d8e96855b06fc6588cf70b1e0ab2131c0290f8e2ee40aa8c0f04c2353467b8d53002a17e4690826318c6196c18a8d59037e0b64658431585a2025c30582590516083c3ff8369118a059c0b586b31a8a116c18a42d98bf233dc3c38d45055b) (q (ReplayFast.packedGroup 6 0x2992355c5bf104e1aaa4f7c3932bb509de1e9827685fb0bf441849eb97be204c626499b85a60da237ec1110dfa266c3a64613817e184a4f4c4f9113d27762f290a493b71dbc5f949d98daa4cf24eac7290e5a336203cc387075e01e24e5c3f3246126ee4dd860109f21bbc28089c3892e1daa4ddc6f52532265a4dac07b083526ce84b8ece8493241c3518ab11f7a3eb411888f906ae092246ac8d529551ece0ad87b28a571a1c56c805089fb364c6d08db50a5635ba254c4a909f9269e05384c083c71b6c7dc81e313a9253e05980b10036253a493c6d5124e52c24d2c0c720d9268e5ae846116851b0eaa6932f0d85265e37780e7092926566b78da108c236d2188c7630621264e3b78b76846b306c60b8c1d182a08d24c8d59b04f52636ab680a727c609ea4c5c16b16b9260e3b78cbc92ff1dbc6b4497b8daa04343fd871125f520f641e8ccf0e5e338a41ec7310e66365a00bc83d002d25de1dc817e91571a1ca59805090c33ce4455886092e3147c539496d8daa56b4477496b9f2e14d247cc8f904951f762d28485216e036c09785aa8c6310a431843bd877a52543ee47478e721d1a4b3c4eb08c21f92319c6331b691b1636286bf0dd6560a4afc63514ba18246db484b84620a4c425495b82de1134b0b4953950218120e5d201030e072c3b5494f818e05fa311c6c10d86188c241494b83060724a9b49378e921632498c2d3260924be00c89288207040c3604929805a106492e49278b3a1d923cfc79f2669158e2b180de923f002c25946b78b6a0bfa014c6d50e7e11c401441178daa00a601487648137176c35b811701363caa11ac60904692466120933691df1d1437a42fd91de1d32012c2fd14d21144012437d81b209d41be490f9ab234842308d44818b100453780c4827304e406f437d86fa07241c1490baa9a514c35f490581ba08c246ed585040e1bc246dc68b2c052366aa688db00662362201c73911ba1a3420148fda6f223ee28086f891f34ab437c48e7957a580c5b64229a40608a412b46339a1a096461943bda03e51941de8632890305e42dc8525090216ba318c6090cb2555431848d98c46236246ec68d0d1e360a39cc7391b0a0fec1ff8d6e8e730ff41ff8d5e8b0b161439c858c91b710ec997954d01ba196a46cd1d70d7d1ba639f86e92261235e2308b5c91a735ec1fd8d66917f0ff41ff8d5a8ad332f466b856919b513c646e84f12a9922f63b78cb4914b1dbc61745418a8227ea44ec2a5288106360c6889d088e1144933418da4ca3d2c225926282e305bcb0b844702e20004452818d208d22ae228844b2469229682b844720b1228e01884189143121c86994c4882f17e420b489f892e0f2244ecf4d08863d3a42fced910be268c76d488f8b8212e2446c5bb259d21f615c82728ddb1b0436180910dd9017602e841890f3111c9094867876e1302035c06b10ce3c8243bc9912b85219e78d84431e3901ae03584510896481a035c06b241d218e01d80390001218679a84431e6d217e22884472279217642e845108aa401a42ed01708a640123fac7f51e8e4984225925680c316cc030485b8d1615a61ff8aef158508361ff90ef127506761fd8568802f005c0ce40f789f603dc3024017823610342e0922d140e015c00b820d0156032c071848b25c5215e018817e90a722bc4638abd2196461a428c51910720f8c2d7484d83fa0a2a425c2bd0ecd212608d819d2a62046409084a8864f0ffc1934847845e4262422c7010a691656284859486ef1c84aed40f381e6497c06f42558e2a09541bb876690831a8c212483f8c16412241ec40d0db920e628c91b304ad1bfe17686ff0e9920ae96180d48f171ca458e47858bda1e2a1d4c3a908791de614a829d251a513a235c505061d0fb623583ec8cff0ebc3c240f78bb603da285c391235d12ae285918e83d707ac25543ef89ba0fba036c1c900d9146e1c5877888d71cfc23543d580620f52204c61b081111be042867e86ef0ddc23744078a36101a10cc6a304310f9e06c83e68c270e448fa43318d2e0cc21c2c4d50709183601e8612895700744af40d181a212aa250d07309410fde1fb860d0c5d1a9e053829c8bb349dc93f84471ee1106e2e5848501b604bc35343bf80ba106a1dec0db0bb10b2e1df83bd059517aea7185eb092d209e2df924701fa4e2a409c2d31d950bee08882fa902303642f747e189ae13643b247df8e561cb466447c595da118457a47c18e5a1ca466e417b82f61e9c2d6871b12251e9e0bd85ae8f0703542d647078c2256fa33ec3b9000d183e575849529c51656230829089e71cb478a41a38e52068a127c251049e03bc15e86f2897b116c86d449b95f22c5a216c76f17310c761d78aa085230b4c3f041a38e561cb466540fba12e126a028d1770e0e01443cd868701f6317c3448c5d0522068c194883909e50a463cd80fb0e0e317c3448c5d00a242bc07d870716fe0d04028879b18be1a2462e868724aa184418e8c530b2a3ef42b7860f279a1be425e8c5718921b2454b85e3052210b462c459581f61c1c18e83410f36317c344867d18b90c7638380fb0d0e10942ca40fb81f6014485787a681f71a1c07d84f30f4d03ee07d87a700a21f0418e833d0e0e53443c18c0d176e1f7c68f47838d0e014438387a701f60c743e082cf0f0618443e288131022) (ReplayFast.packedGroup 6 0xe94216872d0ede2ddc05a8ba0835b06b41108341110e1cb43a688ed103208bca118c1e844313b400941ad802618a400a84ed06822f045bd8ba507fe19ca008c47b0022146c38b822a831b09ac56986692ada1242009c62922ee004a0a2c2d704d654b4241893500fb00c40c0401380fa004c0a2868900a2148c4bf414580fa0634009802303fa0514167833d044225fc291876f0d3e35aa0a2c07d002622f203ec47f031a004c01181fd035a01f419d8145067a57fc5488b9319722fac64d82278d8e570a03ec07d035a0634009802303fa095401181fd19721a7c168831d193506b6291807d831a004c01181fd035a051419e8a91196e326c30482e50afa01f20d6c18d0026008c0fe8255196e1ca4113418d802606343b78c66831b3ab4009802303fa31a434486092ab222b44168c3d0e5a2e045848a910f92312c1cd82d329e21dfc0b3816b0a0a50bc632414d8e5a1d32009c47f035a0534009833d00d606341c8876f1e762c620c6c06b067a0cec83380150ede06345f9401380d6004c1c8876f1e762c2a009c06b0676008c0fe9067002a0ff400988b5116e21c4404876f17be313404b8ee909ce0a2cad287b680d70cecaff806d00d505360a6802303fa00541fe8013116e22cc41088f30dfd0bb675a93f0829b008c1d1876f029a1dbc620872d05d90e8e00a802303fa0ff400988b311e61d34279830b187d0bb60fe82279f7e55620d6c47f094606b4113833d15ca15f42164227894606b401181fd044e10b416782ed0d3e1dbc5e742ed804607f425181ad044e10b416782210ede148c5e64227804607f41138255859e1cb447b82ec844f07f42b78b970e560e8c1e08b9a835b008c0fe81ad067a2e542168ae5080215dc31b8b97088222d20d6c02303fa089c216872d0ede06b45df4227844e3c3440e88b304aa18da113cb950802089c31b8b8f116a45d44418a8d172d128e23f8ae3094615f41d244a3804607f45c1876f08022e1c31b8577116a2e14220c88315190f067df95c2874b1dbc5c343a38f621b5448c806a861b1c5c3c742b78daa4fb2081c4010a6902d610085fe80fb2e4c0888cb2804b036415b810280473ab4186834b04920c3410a8023004a01f43b791770f820d5c8338bcb190a30ac66b8d0523620cf43a686fd11da35ec41780b50d020d8c1cd87c8816b359c5e58c2b012e369c00a86d511b202d41e08ff90852363a186c249004a008c0ed4289812e118480a41db8ede2d7a0c6c3fd03b5008e12480230d1e0052011c76f0045051619e8b1680473ab40118435004a275412481a714224a340268247002a0cec1ab874d11da22bc8268565167d008e23f876f1d5a05140118357004a419c0c68c111ad233e4100834b05a2088419e8cb4831b092400a802506960ff44ea91b1031a076c6168bf30aca0cf47df41db8402025cb099051116e139c41095a51dda336c3638c9c831b2e645e684a316ed0516012802322ee09246338b87028a05367568c86828b18248bb8bdf012e27344e483570696419c00a8c41189a0ff42b288ad116a22dc41688c510e2202477484e72b4a0d0412c89eb0d5e0a240b484c480473ab43b78145004a09240a686cb094a06fc364801500460ff459f402380462bf45b18b250d8e239a011cbcf1742008c5bb414d93aa40843a688ed045e2bf20a2c76f004a04268bb8b0a80fb0d5c343807d237d035e10080971fa90096a68802480fb01f4128406d879a05341e5406b8ad60f2a012c0250db6009434e86f2804b035c2f88249028a09f40d38391142208549468779286a092c19480150826054c36a86ef2606184c1e48605005e00cc0fd83b900da1d54084821f10be01ac43080250cd60a8c04f4153ab821bd433384f9092e24020a2c0d704921d243bd81451e761f240a6c759031905163708145029a16242dd8153031b1b843b18a830cfd054e2dd86e3235a0f241e583870df2140430084950ed21c4c0c6854302a611040e9418d9d6a08c447c414da97223ec33f4145802a1bbc0ed85bb0ade0ca4ac28ed1253218140a2814d0ec606ec1e5823b048a26ec4b2818d10be218403582a5061a0e941d1883a83b7104c37786d5002a17c42c485df297245d41dc80f90c0a1d643aa83cd047609144cb80b3003a006c00f86270212087c012885f10c201ac0da81da8ef7288c30086f483b7076c151877a94471dac2b5c6670dea13e433f447f8d0e04be99b805081af15ac12487492302035c3e489fd076e0ee423f40d78266176c8bb85b3025e1b541de80d6825f04cc2ed85b30ed64fb451283b902fe04bca4a86dd0b1109563148a2281ef16f407b41f983f20952428c5b510a120e62da883887470c341d14a298e4641ba1f7c71707dd02d623880b48f471b4c3d144798b6a11e208ec73f0239083e100820e81a756b406943a3855e0e8a45fc76f117d215e42b8a96944f1cb470b4a259d621d924f4c921072629dc28089e8936b096462647db99b61f6c6d6455b85a61824196c5070ab504e649085bf065a04e2241c0110cd2120a1dec5bb0a3226d41de89f494470ff400a48d381ca46fa45fc8bf11a5287e85a8ee69427023404885ac8bbb1adc2f285dc88b31b7422c858a9407141c98f476d8d7e168c3b6478f8f1e1afa057c0af0d5527ee2df8393142527d64da86dc8493534412448278bca))) (q (ReplayFast.packedGroup 6 0x271cab086670cc610dc0b985c3048250142c240f78cc603dc15c9583071a505a07bc6f50cc6090407b86670aa2424cac140f78b8a03dc21b83930ad903de2e286670c6e198c0f687210c7e583c31d91f90daa03dc32b86d704e604ec408876a8ccf198c351843700b6015c9234663a66e18de84f92048bcf07b413987f1240911f62f3844508a63c0221bc1ed08f903de07b847b236e10da145c4fb0b7a109437a8687051510e633684388c631c8494b462784020b44305816724863b7c7d288308c272c1412c8b288bdf198cac245e7a386113477f4569934a47022adc01b11450df61be81811ffd154606494a880ab01541844547a03a2c1229ad5210b11146e017801b043513ce5e98d0d1b422654319816b22e10a5e5748b3d1676049c584420984120a5a251c2130491120e2e489e488eb42c41fd89b283ab521c0ea43ebaaca51cc21e83eb0b5111069b38ef504a110de30c813508f61b12217c6970ea510b610d93f11ea5101e3a284ba817713ec05d43f99cc218da1e0cbd9022236221ddcd8702222f5a1d2cc2102222df21c7c0a701cd0de60b58c82865b01ec203424d871e0932193c2010d1618c2192c3fd06f21592113c201044d0c7602b800a862307f437343098b82247c44742d78e820eec08b424d8bde2992110c3930fd1083e12c820f1dbd06b62de925b086e037a07bc5c5071a3b3407b41878a3204de2f3927481ef11ec8cb40b5a33a1242057c9fb015e061a013c0270e4627cc009406d87720edc24b84c10e221b5a013c7490026009ca02858c804f004c00383b9076e248418889e8802702d43a59177016a219400980f70b821c8c05a8027067a1cb43148343259e01b409b83410c161dbc5ef8c4d170e09641698015035a3ab46438c4d0e4617049678bdf04b2182c28c82ff078231d444488bb08520c9432e86c906124c6437a855109ee171c4e14137802602d41a182d681ef03dc05a833b00260d0c09b839128a20edc1dc87450dea12543af898c826f02d4013833d002601b407b83410c521dbc00a8c6f17be31347ce83ff1f3e09642848c750a7e093463e40f7816a009c19e8221002618a41a181d10daa4c6411283f90ede00546378c75064e321a013c02710ca02d2013c0f7016a004c01387230b824b3c07c813705af0cec06986d50e224c6435f847504ab125c1e541378ede18a466d8c41193a2e6448e822717e5009e01380f7026e18a43b78cd119b632f42848f9d0029009e07b81370026009c3b78cd118822e642a38cbc804f0d0c0e886d517e62f9c5f68bdb16e62fc498c8111263a089443d802717dd04de07b80130c5204dc3b78c41173232f40888569002903de05a801300db0cec27d86f501ee01b2117cfe10caa403a115d5ad0daa04dcb0c87170e2208ac08640b5816a1a3c0f0c629002902d68bb8013045e1c8c2e092cf045e004c7f881e104aa02d41d282d70e5a276a16bc0b503c209541d280f9002608bc2e0832d0ede3ab4216831d05ae248a18ec225263213fc18e442d8a321d3429088ed021622bc8cd830e865b1dbc5fd41e1845e004c7f88255144e03e405a8255045e182c0098e17065a1dbc5ef8b87189a1a6421681ad98fa06b40b588312b7e0784364850d2632089463a442d865a1dbc2e0851921320f0641788c713d60e8e18f9512865b1dbc4da8bde84ab08bc391888d045e0e8c2b7832d0e561cb412a8bee865b08bc05a832d00250e8e00980b5045e15bc61f832d8b8213ec37a831d8d92214c84c422f845e02fc18e80b5065a0e8c4c182cf0ede442c60c43a38dfa0e8a196c31d15ae0c7470b872d0ede1d344768a1718b50c76117801305370e1c1d792970e1240b4981876685171b24429422f816a004c117839105360c74145872d059e0cb43b7869f03fa1bf467e829504a61d345a388ed289220bc75c432d865a1dbc5df432d859e1a7c0fe872d0722182c3b7832d12ea2f0c353822485170c7414d828b08590c7614d822f002602d430586a91c2e1cb41c8876f139e31bc6268699065a0c7463a429b802603dc117c0b5045e0a6c1d183a50ede1bf460c43a5a2161dbc8d843a3885a0b3c8858992853702d411780f90c16004c3148e170e5a1dbc5ef8c6f189a096434c832d18ea089498c86c90a7e0ffc00a422f802603e43a484fb0dea01b43708357085e162205ac013016a08bc11ac7230b824b3a117c0b5017e02d411a822f0722004c14d876f2b8235fc5e78d090faa364418ec2250e7e263214dc0f7002506362de877d259e1c3c385818c846b02d41a0822f83a2004a05ac0b5046a0a6c18e88a5045e095484c431d80263fc406986d50e261c4439386bf108e1bd424f830f02161dbc2908bfa85af30b45f98c230f4a309a14dc235002602d42be84ed110e1cb43a688ed045e2c0a12ac201053508d600980b51fe20d04110813701a61b5438887270d82094c3a688ed105e1dbc0d6cb87188231344988c7c816b02d40d6823500f22294100876f063a1f6a11ac079068106b60d68221110e0e8c5bd86fd183d06b600984ed068102d60d680b504aa08d43b786fd1afd08d607c80130c520a2c39682d707461b5498c822507f21bf43a68bf9046a23b21d1c72d108d0b5e09b801285171bf44c14255835a03e400983411c2e1cb436a9319044a0fe43b78c6f189a31d42ad8c86816b) (q (ReplayFast.packedGroup 6 0xec0ef86cf08d90246391838904e900462db838b002202440bd95af01a20a7414a80a704ca14f447740d1812216dc1c5875b2b5e05ec00880d104ca0a3c0a340d18e1e0e2cad782990cf2029c13386f509ee1242048c011071616dc2d3847301221d6c1c5870f122657141c182dd014e13fc1344091802211dc23985a7012216dc1c5802f00360b8c068891307060b7413280a7053a101c00d85b72c1e0cc2008c5b7142600442db838b1d9a16a2008c01101a909a61c58299053a12ec13484ee8bd7116c27387e4891f148c00644419d5a10be12783d787961be437983b9057e1d7c07284c0821301fc2f594d116ca408408441cda9a2009c7fb40d7a9a2009c590407f844201fc19d842f2c0a2bda03fc33b2c0a01fc2178425168501fe156842f067601fcb028b0480ff123421782210676025c8bb84410bd618dc03f8b6b22ee2c4c04b848d16720ff40e686f90a024ab49bc80d6839b45dc12882ed003e15bc8038ea3089a2174954900280ff08848bb8097085e0cec24684410c6e16ec391895729a21be49e6924d1f5a3f6c92a850110fa073401a8b2900fe4614127848f0a463e9c1eb810516e2214446b87ec885f08842128023021e10ba31bc4e90fcd10be47e842e8bd70cecb02411385be4d1c23e81131f9504e63b280af0e2604e209dd435027515b6338856c885f0cec20bd4d1049d086e5e284291771007e019801f04350cc620b8f5680bf1cdc3ce9489085e0cc402f94708baf17ac2eb8359183117ae2f58d810bae306401384a31af517ae2eb84351831175e2eb81bf0daa4c549e68d81004e35ea2ebd3151b02175caee8cfc8baf45dc6378d7f04b20d7c13e805101fa35eca6893cd0d4632f494e833d243e0d5c5a3454f81de0af49b244638bb60d7415f876887f717aca2643cd8722583a1e2c37b23e10eee7e693d310150e8e07585491512118a183cb5516a10bd60db93f485cf06449a5929e851b38343ad41478e8a213a093c2d10402570c12c869f115a0cec4168eb9078903f6a68802681a7051c596400f92021b5437a806d01c6284448c83cc801b003410a8b6e801b53446718c370c7e2f5c07e81271ae63fc468782d322ee32540068db305ce368c0b5800f1b6e182c11389e12b7d003e07e81271ae63fc4687863f17ae53446719177001a36cc0078daf192a0b9c6d1816b232a0b4c56d83f101a61b546cb883d0e221b042e4850d04a6153c987830712e5003617a809301fa049c6b98ff10b82003c31f840d097617e41d1800d296604d4377933d07a60a321d1c1271ae60bd404980fd0b82103425d84ff111e134c31f800f15b6005c24b82250b1605841e542f581fa049c6b98adb16de0bd46d986a30f010bd68bb8c9501fa049c6b98ff11a1e003c6d78c370c7e2f5ca688ce315b60b9c6d1816b05ea36dc1f880d30daa365c38886c1278e094c44b88050a1d0bd612c8813152a143a173c5c1074608ac6db41278c6e123400794d1024e36cc5b783570d463c248df80e5049d049e0078daf024e13ac6ab412785ce46547e78c370c7e2f5c04b849d20a221b434388b1266e257a07ec6371b0e18fc5eb94d119c60b9c16783bb01fa365c41e95570a0e049c43d81fd232a36cc336877e81fb03f46d982f515b6089427f8f0885eb30dc31f83bb1b0e2f5c0078daf1ae6025c6ab84eb07f6449429b40fd8c7e0eeca688ce3059e0b9c6c38adb232a03f41788d73103a22cc17a8db707e3089436a931885eb24246ab400f8c7e2f5c8bb8c95001e36cc8ca82f51b6e19ac6c38f3d07fe355a17ac63f22ee3254a688ce3059e003c6d9919509da35cc33580fd891a361c1dd82f505e2398440f863511062112007d177192a18fc5eb8c370e420fc46db8619001e0e1c7ed86310b7635cc3b983bb012e000432282e301fa1a0a007cd0f001e368c31f8bd702d6199c6cb94d119c645dc64a82cf186e2dbc2be8d870776049c98e887b110a20b43e983690506548a1f8c00f1b4653446719177192a18fc5eb8c3707e2343c0b58813106221fc5b7857d1b0e0eec98e43f1986e199c6cb863f17ae003c6d18721070e3f6c31885bb1ae6361c23084751aad003e33387210b66175c7ed86190cd20fc400746699ae619ac33945d7908219a42d99177192a18fc5eb8c371ae6025c33583bb0ce6175ca70851f129e3abc3ee80008ce7361ca688ce322ee3254167863f17ae365c41e85071aae0fec09389a103fa19b630388e28cd715f45b746698b663c2a333c57716dd198e390924a8caf42eca3c463fa80a2dba31dc5c50726454a1d1cc3704b2325416785190c1646547d2883111920e8c4094637a2ee32520aac15506c5179e8bb8c628b0b2d2401384e887f32e740888cc2835b04441fc409b8136176c2de870d0eae1c242d5835d0ed2072415f81ad014e23fc14c456d8b4e4f6a241c75122810e96286848284bf0e945f241e1872648ea09ec13d22ee315a09ec13d29a2329209ec56d03c234d412f8d370e625774675858518064c5469d93cd0d921b5469c80510c22096409e86ae8b0b07842518d348adb078469a833b29a2329419e8d3b0d4a58121f8c6a30bce07a21acc3592bfd097e36d81e1279a34d20f7c0eb04bd04060f78100871b2a5c7e283f082e7256c7dd96170cf6218c44e413b835e06ac07e804e81ef198c35181ed01ee) (ReplayFast.packedGroup 6 0xaea058c053008615d446e8071056a07f40e288410172011c80f802d00fe1c842bd90c31d7e428c1f2841522ee050c0ef8455218a1d3c301871d29461dd4166923706e605bc3e2829680e3210402380430aea00b42bd92dd00e2050c0a5407180e2011c021857b10821c8438c8711299e016496e861b11ea185c2ba81410c7a18743a4802d00fe014c0bd80b90be202c40ea8001030a07bc7628eab0a920994327864b1d66075c76442659b2a362c2308d6083df18a44954185800217c475f90c720b240bc83484c90372077c16f8ab708aa06244ad90c5030a06040e48603215a0dd4155908a83ab17c405c884102f6014c016807f008615d430e8617008e18f40a087110c3615ec47a87210e32533c01b805900e202c43a4862903a9075e15e95f90461075618381df03aa075c2148b6d16b611845a041d79d4a3c0476d8f11032206d43fc827d0506024479641d583aa11340f781d6848706441ee41ef836a2a4ca4d41d79f460644a4d93a3227e1f640eb41df965e2cdc2308b2a83ab07540f781df125643da0f7c92b239d077e04484c90a92070c8cc942100ea0a7c3c487910f6a23040f7869106064b94118919e83ab3f447e585491f2902c61838431058602c48ec9019229607548f940b18baa02c42a4900f23a247bc0eac191156d02c67d5909d220e06441ed4071808615d4388875322ee011c2bd88410e421c64a678059006e4b7430d88f50c2e050405c901f0e9200b4029817b0c5217c40ea807121a24a048ea9279202a45142ea80b083ab4eb4474407183aa01dc0c48071089a472c8618191201101de0ef844d00ee230c34941dfa3960f7489d41d59e063da47608f5f1d4e3b740dc80b18a920b9a056c44d08a649aa038c12901a600047898ec0808f010c32087112621010e37c8663008e00b442080b901a2210405c838d008e45dc01680530162010c2b7812909d23b02021c02d0b12014c42080b9071a02c478180710a02011c39085bb24aa1eb495480ad1ebe3a9c0ea844500863d520eacbb91a42025c4468c0e81ab15bc5ab40b1808e1a5400680710042210405c838d0a0213e40bd8a65092e089448088dd1f5a3ef4058823101aa472c32791a081ab01c40108501005a08940bd80b909f216240ee87110c82125c4808841071a0354021901281ab06e434a80710042210405c838d0a0213e4016817b14ca0774112889f0e2223741c38fad1f7a19048f382310cea16240218ff3201223c47ef4071908202e41c68501008e014c0bd81d5250247547b581b900c6198c7d683f5012202c406a924124564054112828100e230942e68c2883ab02e4420802d008e03420b9cbd9179211845de40d193462dc2023c2490426011c37084f90de1011e029884104921c8405c805124963bd40ea817b14ca1a540fe9177005a01fc33f876929721c4439388dd0c820fcc02384e7079619842c4874d11da206443580d1133e05cc59b8b2f21fe2caa023c0470c09075628080e681a321041248721017201449258ef502f6299434a80d1005a16ec19486051da213e4280849703ba1dac388941d0c8215040ea81df1fda3f847d587e32001077e0218917093507568308043000105ce0b98ae31e1a2b92016c3570aee15f442083e5005a1c44321864125ba014c390917724960d540ea402d908215f41f2857700a61c840ef86430c82071496e841522ee00b41aa835703ab05943e481d5280100b6016817b0e4248dc17b94a283bf014c1ab8617082d0716905864280a7210439081c50d46077c32186470e321c44029857d299d077e351823f03be534437c850109f20f2c768849683bf1a8c37c87210c050716351817b108223f432186470c36014c9568ffb082905ee35192fc828f3abc961412587f2311a06ac021135a261c5708a6d05122aba02dc05b024902e6351933681432ee467b8c63275e351201acf6309923d7a00ccb432a022bda008d09f045600d42db80b90022028400f80d500320e7c1c38fdb0e1e4b6a068c1ed0121006600880a1006a16dc05c801f00321be47f880d08033035400880a1003200d42db80b9003e08dc0a385f90a323e8418a87a729fe10dc1b7817b0dde0b043a2417b8eba1bd20a3c0d11eae12ca06ac5b701aa1e0c2d4870d0e263ea2068cf57063a12e2050c5b71e1500d62db80350e4208ac4718907081e1c5c38c87110c3a496c254817d29fe3f1478440198b6e0064a308928806b00d42db8fdb0e1e17d2047c7570e1e0e0a01ac387006a11ec2db80a101aa023c008875b0e1e3ffc1bf891304da1d14a4940b98e4a577a050c5a701a902469dc8274806b00442db80350eb60db41ba94ff0a321494048884f0972028420c40918b6e004401a91a50eb60dd41b68091015602e4050c01d01421bbc15c933704e90286a7f87130ecd024601a85b70eb60dd4a7f85190e260dc427f81c4806b023c2db870d0eae1c3c38487a7006a024442740358e1a16dc3d387090e1e1d5c04780350123416c3a240358e1a465c391872529fe05f4096801126ce0dec2db808f0b1e123405c84b30192028437a86f9020e02443548271006a0f3c068814702f6018ca4d8dff1c12380c7058e0708960a9404484bf05e905ee6ea8dc91b9a374c6e88089097e090a0a3c7890f22210c9b4846d1cb23f3473540d19bee37047198e351c62))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca03ec4a100fa0e02099d5ff072217e42b7873f0a2e1c8c4c88295048204ca159c37918a1011602283df053101163f986f88077011401d8000855f1794272894085571dbc0e3429f8dd21cfc0ee83fb0dd61e1214bc49106fd0a262eb8cd721d6366a138c41900b20a72136c43d087e00cc48242699de6464c225918a80b7445402d4265892a1bd212ed5c322ee0804038425b84b62c9c12e9315165109763b7802d0285096e98a80fd1651090e121824d802a1cd4a8842439672005401687a080b70be402d418588fa061203fc07f0f7d0636ad683f082ef1a2c19240cf8f620632012c0cf004901060088176807700ec020400381c6000a08dc11b0f01061e2db8186826f16dc09b41a3834620f2117c7b30b19022e04589a6844700f4a1041ef8e261db20f1c73d03c503ce1cc80f283bf0444284816b06a2453c4e941d5a9a20cec0ea89ed0d46075e9e686db085d075619d86a32c0a1a8c19e94d10676294c22041d38dfa175a0e3c1c5191603dc2518c85086a009a0e2c35901ed06de1a683c681ef004c98a8c8a802703dc00980b9038e01441a081b701ee2e1c0e28c870e522f7caee9099118e20bc30887290286534434c825906d2237c359816702d6141422d94ff18f9071e5ef834100a203dc5c38c6704923bd404b95dd0286481412c86a31fd906de0e294d101fa321419d89cf0d4610ba07bc1c701ee53440db40f793b203dc12441c781fa32120e2c695190a0d1c01341b797be427c0a18027190a31041a081b70d2a321a0dbc7210e5a18440f090af13de319c2eb859518f9069612c873f0bca42143b486c907360ee490a81591066181c46589710d62203425e4013990a5344009409588c205ac94189d3277a06dc40e8817103e232c983882d0fa24a542cb897d032e1c04289851504b6097404a86ad09a24d32024c2010c160b4412c93b512e6448c40e881700922014465882d0a1e1abc3599479031e124c15984cb037a4e32051c0a30a16042c0b389d282f756a453d921482970e448a34143828604e609c94d1193a0cf40a58d0a827304e40a58d0b034a175c677817b1a0e1a34394874d11da20648bb8c4d0dfa2e841c983131dda32720ddc43b0956186c754417b8d2a05ea0d2c1fd049205ea09cc1391a1605ec6779177189a534464e872d067a1a54683868d0e9a23b440c8acd049105ee0bd8d0b01fa34120bdcd051dfa052c0138d0a82974c4c5924143a2ee313209cc57f164904ce1c887ff0df1047e117901a81373a0c2238e78808301040248ea280a727f4280811f005a176c04d81390cfe45dc16d813300a615f43fd83bc80a7460409c809b0cfe176c0ee85b30e120b6c4fe81330ff6014a09cc09b0bb604cc2d980dd0196036c4fe84d309ea136409c82228137176c09985b302860b6c0a585a90136134c4fe409b8b66176c099814305b6052c2d4918101360e440bd875b0e12118c1ae82c90d761ff44fe4185a3a247242238f06813704cc2d9809b259d05ee2d985db0266050c0a585a907221214018817f018e227a0a5c7130a4e25dc3b441438b6650bc38692ce819b0334126834282831844089cb430d522d74068850d074a4a2c36488952236129459040d393ea01da058c2f129a20b3c590407f802220aa03bcb71003203443098fea80e301c458680fd262a2c4a038c02d16164c54470406f927628242b240618d96009a02fc4eb093a27dc2b2405389f2176c0d2806107b2017c0e4805311d21622029d18100a5017e42b94dc80a7140427c84970f9100b6351802c806b35642148d98805b00b42d98841008600d40bd85a8806b26fc01a40478c8e190430d8216808714641f24035805a16cc42080b9216e2a5c302402d8d46010c2bd804300e20ad402f802d2bf2153a016c043008e01c40e28053005a15d442080b9203e1c84069806f00be01dc01a813d089a0c1c5a9864f1e3d01be03b8035108202e4023901f07e6010c016805300be01fc226844908522db45ad8b4100de11842a48edc80ff010c023805f108201dc01a83f3005a02e40ef8b35165a2cdc308864b10ea1ab203bc035083e01c40e288410172011c80f83f3008615d4016807f00a605ec39085f100be05042bd807701a602c4218814303be044c94041438852112c5b68b5b168201bc23081138a924512058c0b10279034e96e85750296579c39d87c281630c1c5a9928123aa451421381b9074501de96e901f21a242a43a794cf00ee0c6c0a5407785860c1a01ac8410172011c80f8035008615d403881c500be237493c802d23a2050486483070af610540bd927f03721324044807f24ae45dc15a81fd07e61c843a794cf059a01dca519237038e2d3414b861108c243845a2407786060c6c18b8319090649a490980eb055e4b6202fc84100bd00d60218841006a017e2bd805e806b1c8451a8043028601c40e2884102f61d6430287750a0213e4390804300a615d446e81410af60f94058804725ba06143a7871d059a45dc20a8021056a02e480f8749005a18a42f8814b29461f5c91b836b06e6034c0dd81d308de456c06f829f00ee3c0401a934680ef1f5c0fe803b022601dc14b845d15d906160298071038a210405c8047203e010c2ba802d00fe1c842f8955124a246e479f814b007644840ef87f50c061dd41218ff88283011c016884122ee) (q (ReplayFast.packedGroup 6 0x21c04885531fda0e5480a4091a79a3c2426c86a31f5a128c0018089010e102499b848b012248aa047c02513f20cf48bb89d080075344047872113de022404180870d46128c7848fad01464cdc0488fed000648aa051d3cd1e12009425186a30e42014429588ab0c32148ca0e890b23a60654161847b023d023e0128027004a1dbc0298ab280c323b4067808f22ee20bc03087230b6a02047ed80bc810303f40124061905e1f340408061004a009c41788c72a3606fc051406180c20092040c081010a0224041808713a202f453f80112a4625e42dc81791fb6378475e82970e1e38ac71284dd09022afc2a58491051e113a047c8ed11260094042808922ee04d405a86cb004e023c551413591da20bc44988c722ee009409a81b702fa009a0dbc085010e2a8c05e8ac91fe2297c94a8701105105f6463882f2a361b2c051413591da45dc09a81fd103206fc012802713f23bb44e84135918e224c4178025026a02f4a8d80a3028b06fc01340bd8c2a274205ac893105e021404480b5028a153405e4145912620bc505854d016904d60128061070e009404280891546542453f85f90012008a067d5dd019d04b60fe81e8819f23b4067812d086a09244c788010106021c426412da2ee00b401288ed105e153415540cf905e2064042808722ee033c2a6899b135d033e8bb80251362279c77681fd049102f6a848a0e816b021404489bd2a122712051c3410a9a2872047d50914fd00960db80250af6160449985810aea45dc0478915072646ea047c08f0f9e21fc03881110a62141c49c408f810a020ca918070804b06dc16e802515be06dca8d88cd011e26ac1c880a30f622a12047c2cd05c500961718025130a023c4d580850106021c05a8387144215344198835100a21bc3e8850f2a462b3c54282c9109a04d205ac08f135602d40128985036e021404480830eb61b342dd8aad11222a1205ac083010e1c9439187570e42278c5428acf0146201c287408f804a26140db8083010e0e443d88a85014620d405a8a21019e09ac05e86cd0e4a023c6f389e302fa04b40888dfc817b29ac4c280850112020c556950911361f4ca9189e3028a0304303861903fa2b3c2008efa816b0e4404280870a9a0d9c1b489e307360b4c05e89fe814700944c281b7010a022404187d11132548ca8489e3155a1c943664025838a06dc17a8adf01e21c2c8bb89e3000e0e6c2df8393010257fc19d86d7016a288416d80a30216009431580de816b09ac05a42f5a2ee278c0e28007036e16fc1c982f5159e546c46788370a9a28841d683ab259e1c3c19982f7a92629da17ac02d036d0b760168ace859b020c04384b0838b26ac0db83930106021c3318acf22ee53444f189ff0a1e200c40d87e921f106de0428089010606dc0e282cd155a255416e8a852a12226c3e982f5144245dc1d789e32a4642844c242f5811202140db81c5059a2ab416e8a852a12226c41b854d05c745dc4f142dd838a06dc1668aad12aa022416e928b0ae62a6216ec1b7038a0b344aa932913c6226c41b854d15222882166d177010a0b3416e82e3126615c449c82430a1a17249e3889511164c9434d819485c701c404480852a12226c41b950b02221534492909f12290b76166893c85b754bc2a642cd810a020c2bc835b0afe0b344e28a8b147229d42839067141e1534418883510fe1f447ac90b12a462a8c52c81e112dd0b362bf835b0af20b6c1ad85790afe0b3444d88370a9a419c16e42db859a2254445887f138226dc4de850d0b923d64b0082db13a10b761668895111621fc5058a0d140a14242e48f592c02285416dc96903290b3604280892a124a2c53841c5836e2b0454f82cd151e1434042808922ee16640e2889b106e15340a1906706b6250a166c5791285047e0ca80850106021c08f82cd1f663f647ee8a010c963f8a08fc1950586021404180871f863fb4500811e859b020c326864f20221aec2d042c38112020ca3b8fde852f05e42dc8393010202140448083010e3f6c75e870f1c4a38ac6f084dd052e18844eb41b7810a020c8bb81b713c65774510854d106620d4402886f0fa20b0c4c29523032e2a1408586dd05921c8c2da92cf13550b261f980890106021c2878acf1d9e103453542c3a2ee278caee8a210a9a20cc46582c1159e546c1cb8ade85830e4c1bb41b7a2ee06dc1608989067e01c2160d1770e3e27bc4ae873501120b042bc835b0afe27043a989bd136e1a1c23a89b904561a841a08f9f13a10b068bb8070836f06dc16082c90e6a021404182cd05b615fc16e854d14160444a91931705850b760428083010e20cc41a88050fa2143ca91951114fd0b6e0418087124a153441988050a1e54444a342cd8e6a45dc0428089070e419c8168ed50f0e0d6c2cf859d025224cc088904a85931cd416492f512c50b2604180870a9a20cc402850f2a2225e20dbc71f13de06dc4ac83911e7624520dbc1b70b6a15fc4d4891a836f021404182c9032e06dc3e742c9822224cc10a8998836f21fc40d80850106065c3e5882d0a9a0b0c164845f05de1c1429889f1036e2662164c33b20ce2492161c57906b6419c505955714190b0638f89ee85770eac977429385260f2a15ac3b910cd0a7e09983910e464b3cade829f056a0a7407195a4856b2464aff42298ae608a408e4133abba) (ReplayFast.packedGroup 6 0x45dc03890af00be052434a8133001a05045ab405fa2ee0134027805f010200a401b807f279a5774754904301a502062028f0880ff25141e982bb13e9017e0148b71006e2d9457b8695001a18440278b05168601341f9840b0822090c2758ee910d22314412802916e2255c129861305c217d2027c04d0b821c8c9678b05006e00a45b8917700e2255c2fc8ff10726096c57b805f16d6151c363804f2b85017e2fc8393065a3fc434a858b0d6e0894211848b09fe4b8a027c687021e00343458242809b163401bc02d22ee00a402f8037009e013400c80d116862dc45b585470c1601ee0408efa809b1ec4043804f16ba2d3c284803722ee13a402f8b4315ee17c40148b7100e2182c2008103018a0134442868704b62084084814b28462c82027c03700be45dc2d9802d009e151c0a492cf09d204a420987471c09013e0168b6b0b6645dc038803715ee017c5a1802916e23e645a787231fb60ef201bc02d00be2d0c5b58081006e0e4c3c3803700522dc45b5860b0b7e0e4c02f8b4322ee034402781ab01263bec7638546809f00a401b807b16d601fc5b8917702ce066c0278895116229745088546809f00a402f8b5d16862dc494a850d01a900de03d810b16d616fc02f8b4300522dc45a78401006e024c9c5816700a62d749229309211d00de03d805f22ee14b41df8b6b16862d3c200810b031217c4014808307aa439c027812b1f923a8c01b809881072d0c0148b5d01a203ec922407b80522dc45b585bf0726017c5a192470352024c0b3807b1d8e2d3c0298b5d01a21004aa1908e80f70e4c2df81a902ce00a45b88b6b00be2d0c8bb8071160a083c03d405f800601fc2f8802916e245dc038895100be0e4c3688b05005a2dac041917700e200a403f805f0da22dc42a3909f0162096c309881705a220b40aa405f8b7a01fc2f8802916e245dc0388af700be021412d83870c622dac044827d2a4e17e40948a1102960a546ff80931642094c167808f055a0bba047c81d103e232c3e89111032e066415381b3013d02260148b71010a096c1c3863116d6017c8bb8071160a151c058881d116612bc12e408580a645dc2de805f010a2c14044832d00e22bdc0148b7116ba05ac76f88350fa2065c0c98093140d022657b802916e245dc0388b4f00a62d740b58a191dbd021e0168b6a810b0d7c02f85bd00fe00a48bb827d072208d409480850d9a37e450882951bfe240c6fd82a30f2e50d46dd408587220d7c57b8b5d02d64b3c6fa818303920f22026c50922060134130405f95ee17c40148b7122ee01c44a8810b09d2005c5b5808504b6017c11a8b04810b45dc7f884e880ff01fc043810b010a02240549246811345dc03f8391011e021a042c08700fe00b40fe802922ee01c404288ad116e20b4410808904b64ed419d94511f8e0e6c57b84e927760ef44c54089810e01fc1c891770112023e19484e88113021445693071686021c085807f00522dc42df80c32bca059c5ae8ec7211e2d3a043c1fd22ee01c40438085116e20840584087810e096c03f83910bf22d3c2de802d16d607f40148b7109f60044212916f16ba1a1c364850910ee432c881408780522dc40168b6b0c1607f48bb807105520b9440e868711661094042c02d16d600a45b881fd010e297203fc02916e200b45b5860b03fa45dc0388b0500fe096c30982d1010a02c474a82e5103a1a1c40288cb084a143ca8984931685021603f825b160a00b45b585f100522dc48bb807112a2021402f8af680ff45dc0388b05005a00a45b88b6b03fa25441c386cb16420b3c03f808509d23fc45a1808122fd01fe8bb8071005a1b2c59082cf003e00a403f8b0516d62dc474a83f30762021e0408b4280bf000c02f8226810b000c2f883930107427c12d812700bf0124026c687021100a6044804d01722dac0418b65010a2d0c385861f001a021c0148b5702ee090a026cb390112187c0068391010a2d0c05c8b6b009a020c5b2917700e20ff42b2805f115a22dc049882d104218e414c825b04a6195c9da4089810a2d0c05c8b6b01062d941218523001a2a7422d86d50d7d01360fe81e903fa02145a1917700e22dac2a38391018228440d3825b0126094c291800d0c1202245a780090f0e2bdc02695ff16ba0d240b5928d12fa092c41886871162076412140898a4600340428b4301062d94200805f167102168bb8089010a04b4044c089011e2dac30c86a3074d023e04487230b824b3c8bb80710a4600341218609220222b40c6804101ae2d5c5f08b5c8113020c2c64087810601e2042c1d10a8d020e0168b6b22ee01c499b86d5037e014c15b868702a62c845ae8b570a8e0b3c2868733272e123a040c3fd167101ee84f825a80ef31b45c6809717c900961ab82f900f612241098ef504660904012802d05f2082ca5b810b06760d2400194b304f201dc455876f0ba203dc0a185210e5a02dc66d8b99012a32d2030c34118da2e346418c510fde2f92012c2f90cbd000e0128061010602140288081000627e4047814c810b00940a280250106000c4fc872d011e018423f874c8007020c00180850112021c55184a514ca06fc1a386c90b8e2b240ca8611229a1ad2041c003004a1a8c78493cd09460924041805129a222ac29192ab2566474c0ca941d0585020e78484a304924f3435180890106))) (q (ReplayFast.packedGroup 6 0x28d202ac8fb0449009e02a8037007604bca68802722ee1f043b781c701fa335c19e874d11da206477681fd06ae0f5c1284055a9a2012601381da8077043c01bc69d0d0e00ec01b834b06ae419c024917700260d5c83380270f820d0c15580d90fd60d5c1e583b907360cf43a685ff11d607f4411802307661d1410e86f50dc2158a01dc68722ee01541a4824100e245dc0e680270f821d344768023010a2c9c011802722ee07340098ff1053602fc01d876f051102164178819004e45dc0e680130e920b449de85850e461704967962b16362bc45ac8aff02d6204c1b48b6904a61e7a02ac6870fee45dc038906704b60b440e68013004e1f045788b5902d61d34476882f20fa0d9201bcf3b042a1f243ac856b0ebe0212009c74900a6004c2f280370ec6011e3e4858a806f004c02389110bca00dc25280270fbe015402991770ede071c0a18cd71b1e0cf43a6852111e6042c756801510b21b7437a89cb1b4d011e02980470026179402a803722ee028425280270ede071c66b81430bae2f2c6c7833d0fa9028600985e500a61d8c3e48586813355b49a986a6811b1d9c033d319092d011ea0280130bca014ca9d401380260e5c5328027006e004c02a805322ee1dbc0e38cd704561b543fd833d00461d941cd81fd0e2210ac04c401394ca009c02a803700a645dc02880130ede071c55a8cd702920cf42eb80470dfa2f2a023c3910b72019c0ba89610ed20ce41db82b5068a03ca009ca6500aa03e4023806702ce0144013803700a645dc3b7801319ae30ac6d48143067a1cb417e8ede80cf16e42d58a250b5a1c4c29284df0ed212149748496808f299402a80f922ee00dc0338023003e146c023817f018e036c1dc83c903ba12143ac871308cd019e02380670d921dac3b293190e2604dc33f4047a2ee2994013803700a2014c12b876f00262f2c0238cd680cf3ee45328055004e00dc029917702ce1dbc6d38c2b1b52050c34c870680ab014c4ee87491522162a01bc03700a61d242c18721104e277484287bb0772019c02a85b703c20bfc30b83d880ab015412440678e7e4eacadc82af101a0fb44b840558e7e1c848bb8a1f09be121482186210dca25c436181011281011e19e81d280870d5c0eb403b8ede004c48685d6806f16d41e68016804b1cbc5014017802e10343518025005a234c37c40258d4600943a0873f0e6a1cf40168054804b1a8c00b840d001202e40169177004a534400d857108f203e406c8695044a1be4072824f06ae3eb410c833b03fa0064028807104b617fc396878a804b02e400b86a3006e1034004840b005a1c8401d85b510723f6c56281f3004a00bc37991bf0df218f437180e529a2086201dc04307720ed405c802d01b200ec34a86a3008e1be4072931100ab093c1ab858a808f037c24a87e10de1010e00b802d081a044a01dc08d28c20f0c06640378816103401687170e36145c021851d0c8600dc0668216804b103420588390b6a138419c8105205207ca00bc009017200b43908fa7002e51842ee85b50a321b747ed85a51d5e106c09b80250d42162c22c884902c207c401d84bb20164c643af83ca807713fc12a4025801202e439080170b6a3f6c36e85190b4a3abc20d8fa70bba00b408d83a70b161c44a8840179f4e002405c802d01b225149e686e10206042490e801729a203e411280c700aa00ec35186470df20394012403b802e145c2a187590ae215cc016800901b245dc05c93cd0dc248744a2810329a203e411280c700aa04244a58fa70792569c1cd87630676493435181bb120e011c11f8233016607f4074803b01421dbc0e38139176208449cf403b830a05c401d8051160a2e9c0b98bd904b202b4797403b8bb206e408f80c3007646247ad943b217d00ee01d8066818743247b2943b2321019e0338447099a0f44798853303ca030a08fd20d10f23c9200bc0b9279a1b8490e802d01b22514081800902123e9c0668017076a0ee433f80551e121bbc07286470c821c5c01285430eb24c4479d858a804b4c44012824e80ab1d1497140178212002405c8769028e047c00b8055111d047e084802d02271da42b48f0882131c447544103803617d438a80fe81b3036406e83b70dc6435207ec0fd156901263b7814280371cfc1c390a507860ebc4ee909f07ce17b40c08f510035000e001804881f7000c1dd40f78006088a06bc0030741035600193d281a7000c91240d180065082067c0030989031600194188187000c9a640c180061e6205ec003217102de0018770816b000c3d440b180064e1a051c0032665027e6ba8c1304b233ea04cc1c704c6050a04ac57d003102461ab8018811f318c0ea80148113172c36e40878e5e0c9a042c76312a5020e1dc89008103020498a8d44810314ec016801480ff0324065832280fb085400c407b80f60a0c1428e5080f738f41408e3e80bf1d5c1e4404f87d21884278404d82225764aab8c9f125a221201bd02d0b360e1c48940298d3a553200dc1830302006c03e4019806e162c02680290b6a068422d8018805300a45b8805f16d6182c01b8b65009e45dc03880d102262d5c00cc02916e2017c5b5860b009e2d0c026917712ae04cc112854700f6031c582805f16d600a45b8804f009a45dc03880930032427c2e1825b0c4e4e2a02fc03716ca013c0148b71009a) (q (ReplayFast.packedGroup 6 0xc600a8023009a41e4014802108a61c2438f87230e1a08bc2c1858d009615140b0803100c638b471c8e111bee1bbc0e191fb1c761ee40804031a0f21c7c391858d02c20054011804d00520084229803f0eaa1d5c0dc80311bfe0a343778e0f054e13440684031805206e438f87230b06151483c870d0e1208bc025801500460134010845300c6526c3c493a30f6a47ec70a8e210dde040471140218e121c7c391870d1c5e008427d822f0b061634025854502c23864b168e04804338bc0dc87090e3e1c8c3868021045e160c2c6804b28ea15140b08e1901c638146f585f705cd00862f88031004213442648e7b009e39ca010ce2f0be200c427c85011caa005403187550e421c7c38680511cf61bbc73c802101f6399c15f80df039216ac71383851ce616440768e0502c200643478b5880a306e472a86c9054e1bcc07b82411c8100c671781b91caa005403180731ce21bbc2668e7b01a60a9c3dc80b5114e00c470c80e90a9205848fd8e04806338bc0dc871f0e46056c2c485450ba500a600a90790046013439087090e3e1c8c38680291c3e012c11780311d0100a671b81b51cba014474686ef1d1e0a9c00a805f1cee00fc22380d11d02132c0148e8880bf397415387210e46104c24f84ad1d1203046f840519cba00543908723089a114c7408e7712920f842098df11eae12347fe8e468063111c27d84131ced008e02680230e461c7c2c184fb0e42104c0818dce8047023c6eb804d0e421c2438f87230842135400a806509f614042bb8413019a373c6e5874729a2392402f849100461bcc6ec80eb080624fc028402388421d5438487230e4a090434e86530046286c018852d0dee0cba032c5451b7a1c7c391858d20f2070c0328dc902c236ec8fd87bd0f724da499c80b10dde376c080c4d101a502c66e486f30162192436986df0cee3714151904520be0b146e18dc704fa5472058c6f31b9247acaa680331ba60d3c3bb84c91b8a0a8c058408f9bae013438f872320f204042c485450ac216346e884cd00d23724390872309f600542098dc101ca373c0dc8dd907a21bbc6ed80d3270610cc11d808e8203056c83c404d809a040483f8dca820301340808dbd02b6041a026c04d020f1d5438f87230c0a1632026c6f90dea040408481070ac2056c00a907f0099041e70e8421002a041c2288e1882131d5438f87230c0a160a082ce711cea112c6e7410182021d5c38f87230b61040639187550df21a7409884212a9a1bd408384b30e421c7c0808103800e1d1a080c6f50df204c4210821f0066041c2a2869d1cea373c72a8e770986070c05e8e4b01fb0af407ad4d1046103ce83a8e4481e31aec102407b80f637a46f2827f1bcd03ae33b94470eed03a638f87230b1a162430084208137395c73487af1bd9012e38f872302b615842c4403d807a373c0258dc280e701cc072809a807b00fc01e8e4081cb039408a8dd081cb11142268dce81b737cc6f6844d1b71033639287210e3e030e0e680188183132c16f408f9b8a374432a8dda809b39942258e62802b093400395dd002a03046074015a9a245dc631808f19ee09f40268d451962005434a80b9002e00346ac80491a5e184439881df0a120a445dc81e1121d01362f3801505825774a688cb1059e2ee400a81d50e4203046078cf70172005c6ac8d2f034a013409e40c189460052056c0ad262a18a400a83ff22ee0d0400383c10a6e22044598ead11b60032056c007262a3622037c39922661302024c00700b645dc39a8055009200b4648404980aa45dc39a804918da1cfc63d873d001a02b40378c6280930124276805a80ab001c060804900b613b439a805b00a61cfc39e80490e221b5435f94730e824cd494680551ede003405680150e8e104c214920725be49cc328887b1e5203340378cba80ab1cd439f805b00a61cf400687410e4e0152024c05b009213ec37a875d064101263a080070182005402487350e7a0034038805b00a61cfc7b780ad0e4e1d1c06680c30d16412416782e9041a333a066ccdf21ca364a024c735000e1cf400680c10e7e02b48bb8c7b00923242061c053000e0ffc345896b220621ec7948886818300b402d40af84820592056c05b005a02b439a873d000e003402d80531af21d04661873f1aee45dc6398d850c122f844568c210402440469740ad8e6a01f6003807c81431a2c1134085a80a006203fc1771ac901567b78d7700aa04f2038c6090c2236d202dc7350e7e160a02acccf1b260b3c2aa4049868226746314007800e128c003802d000e005c00395dd29a21a8c07c8043126d00ee07580c0804f1a8c0214007800e00ec01383931e760122022c1ab21be06ba009c39325d2029486f80f4800f009c1c980131242001c33e804514ee1784aee86850791011601380070cfa248400986012bba01fc02287e103b9011601380070e1203c2003c0270cfa009c0098045000e0ebc35580af01c60bda022c0270026001c49083b7075e0d4c3558a77014a1f1a01dc703004d00de7ab8270804f009c1c880370df256bc3798fbd09b24cdcaee89010772125c3c68501008a008a013d5dd004e534401b80f90076178c37986e3058e1be201dc071006e009ca6880f900aa00ec3a491770642181401184f90a020bb421781dd06ae016c389853480e300dc01387590eaa) (ReplayFast.packedGroup 6 0xb445688aa10e7a1b6c1cd808d0be6108c6c9403d9a1a36ac2c78db51ade00f40068aa11f721cf48698063002a14bc6c2829f04ee023a031c39b22ee32441688d930be6018c5e9403da2ee324468682d10b1e01c401e8d9309fa1434040c72f25fd00f6038858f132a45dc6488d0d05a203646da873f0846121c04086c9094a337c39894c90a0a142401e8d85053e023e031894b09e502066b787431dc214240b58d8517a60a7c03f405180f6014403f909f1a1901fe1af8393009a00dc2e185b90092015a026c393009a018e6d58db51ade00240318d85001614bc00a407b8b8a01d61c9803680230e1c0088ff10072012403c801b01fd01461c8805080e7080417940018002287a034c0010871019600082d680c700044f7405f8002078a02ec00112e10166000899080af000408b40518002576a026c0012351012e000962a807f0004967403d8002436201dc00109c500e60009296806f00043ad4031800240aa014c0010139008e000932c80431b543b2400b80420cac0054021800e0214005d4d10015007e88080148017007c00593150042001c5e48cd51b4235e41678023185202041ff82ad0969008e088820105e2207440f88b3110602041ff822d096900860038001003e002c98a8da100420e44aa993151b3e0e44040829f1d5a17e46c6807f0019008601093150129008698a8cd51792367c6148201010200846d2860b004635941fe84eb0c6a27dc774402381023fc47568d0301420032010c08101b2367c6148201059e1b5403c85230cb6569499b8d03001a116c95586870c121cc454e82e5272e3594085846a803f001c98a8aaf004e0062005d177262a001c6414001a0f2002c0b1800720f2002c3aa87570e3e1c8c392823f286a04ec274801f048a08e447c8757053a1d54390871f051a37e46ff8e05000218b41428c32803f002c391872502ba04a2005d07900160084391871f0046374400a801f1b9e110c6ea86010b0615746de80e51bb21bbc6ed84cf1b920a9c2c6854502c2370401d8dba803f002c01087210e46156c00f8dbd039e1574a68814e803f1c8439184130016008c6e880691b923ab40148031095a016425386f51baa106400f803705460a846e28dc729a24a3201bcdc31ba612fc6e48021006e00e46e394370ec64da406b8dcc807300cc15c86d504e900de010875704fa1a9c14a80a3036214f200fc7230e42016420c8413095a1bd43aa892f0ab60084392801f046e029c054828f1b8a099c4a68dc71b9a1f8c6dd40318052002c09887210e46104c24680231ba2372438587570e3e1c946dc80310dea376c8b7849f054e133c2c18dd30d7e140c2a28dc324da3d5c120801f046e36fc0198dcb053237141e28e13056100c66dc87210e46104c2468dc90eaa1d5c37784b707c63d5c01b8dc30a060a8c1508dc501e2371a014c00b0e461c843aa8413125e008c6e880691b92008437c86f3093e13fc6e98267098e37340e080c48017002c011c0210e3e1c8c01185590c02160a011c0210df21bd42ac85ee8017005401087210e3e1c8c005802308a2111c39c8e7f0c0222fa011c0150e421c8c20980730042041472a860123821bbc0718e7b1bd60a9c01c94408017005401180730016114401f84471cfe395c3778e85054e5102005c01500e61c8c010871f020a395473886010dde160c2c68e7b0a8a157415384cf1c3249b47138e550dde39ec153800b007a5102005ce191caa1bbc73d82a709fe008426b87230e4a00a46f58057001609f405482c511ca203c52a8e048017015c005819b015d00a672a8e7b054e12343aa87210e1e1d5c392809311aa0b7c25c827d0382169c28d8e670596072a011c48d0e421c8c39280231cae00a42568ded11aa09f414283011c8500a672b87230e421d5449780210e3e1be437a8e7f0052160c2a2855d1c3600c425b8e7d00b212fc20c80330096393405e81b51c61012e15e866501e900c639186f5002a008439083e3094e01747ab8ded1c0e03cc71880e7006100a637a87230e421d544978015004238c40148e7d07c6129c02e8f5701ce37b470380f30063099c0c8809a8053008471885f11cfe1bd472b848d00c612fc95e887301aa1d8c73440238e421c8c3aa892f00c60054225802309f645bc01482eb1d0e00cc1e784c7009600c4722404b806638d472d80210e421c949f8838f01f6099c73640319c6a396c246806300424f7407d87890f2239b4421936904ce0afc2349437071e1aa413a8e52805338d401087210e460f8c253805d1eae37bc0738e0b1c8a099c0c8860d1cd9008e3918721002a112c24680210e3e160c2ae80231cb638740148e8707c6129c7ab8def1ffa3912014c01508961bd439087230eaa116c26384b700b2106401986db1cb6151407e8e4f017a06d471a40238e3e1c8c3908755125e005422680210b06157427f849f095a008c3798e5f01b6388474582670072131c73782a503820342011c02109ae1c8c3908755125e1c24377808c80431c8c390802120f21c34384871f009a104c27d822f07c23d5c256849f25660cdca14801d0eae00dc2ad87550b521c3caf081af06fa09e403d802310c6160c2a2804b091a00a401881b900ea23543c48ddf00021ed48fd403191aa378a010c04d20f200a4011802100621c8c390871f002a13ec027c0070e71)))) (q (q (ReplayFast.packedGroup 6 0x40188013001e014c0059177010a021c001856f0106577404f94d100b20b4428682010102182c044873322360a44401883108ca0a1c90a8edf037a0312001d315001e022c01680010062004c8bb808500ca021c100800300fe026479e4003a62a003c032808722ee02140408031002600b40008053072616fc110867d213e011402c809f0126000c8864065a62a01f2018d31500fa00c4027d3150afa0092018c4ed00924cdc3438053056e4c5404d800f005a00048bb808501060194043808904021ccc16787a3272e0032007c053262a123405f8049298e003c36a830d021a188c03e83af0061003e05f8049262a00b400080530016004c3058461009e026c00787650b8e164c44a88b1002a15940ec879b0019003e98a80530016004c230802d00021b2436d9187001e0032027d315002600b4000830b27da0054027800d0d921a2c43b40bf80a6002c98a802d000202fc36486db0daa00340098461230e003e46488b1001d02fe029848d262a00b40008329017e004c1c8838700ae1e4c00a8711001a1bd42f586be817f014c00593151d5a0034230802d00020054a0387e4809f004c0fe80150c5245dc02993ed061615bc00586c9001a1a2c05f81e7009e10740428201010d02fe00a830b001a1a2c9f686c90ade004c31483910072013c980853e817b1eac46888cb106205ea004c48d08b6118400585cb001102d655e88b510e2220c87f8f5d0115001e1ff81ac8003001c0004061800e018204fc007013d01de00380768163001c09240af800e0aca056c007160902a6003825e814f001c10d40a3800e3c5a006c0070019028600391e2813b001c838409b800e3dba04cc00722d5025e00389de812b001c4c04091800e3402047c00718f5022e0038d5e8113001c65d4087800e304a042c00718d9020e0038d628103001c533407f800e2ef203cc00716f901c60038c5080df001c6234069800e31ca031c0071841017e0038c3080b3001c67d4055800e2ff2028c007193d01360038cfe807f001c5fa403d800e2e9a01bc007184900d60038be48037001c5c64019800e2e72009c00729a200640098ae1004d004e003917706820004009820100fa30e2009c007000245dc1a0801b17b2004c02994d1001633941678037006a344201bc007006d004e00380131a2200de54880188027001c00d800122ee0d045ec82d10026002c01ac16b004a001c1ab8ead0796003400a839b2202296c1b240139d5a001c00d8bd9000202b400981670df6366412b80371b622b840068015006a05dc24b8763263235d201ac00722ee0d0400d8bd9000202b416885b50a3200340388fa51152004c0b386fb0b5e51cc01e82570b8e36640b4807d187236c456e8015006a021c3459233019e0b940c585fa807b001c00991770682006c5ec8001015a14642da82d100fa30e41cd8361154200340388fa51006143c0c782e500771a2c00a401380760e6c00380128077001c8bb83410036000405685190b6a0b441b288311f4a01c4756800c806f059c0b586bd0015009600380188037001c042400f8aca0052004c8510db9000600780010daa148c37a800d002a00446c9801b0e221afc22d802500125774686402589f608ac6d5813f0015002600091771922006c02a800917a606fc388933504a61b5437a800f0d7e116c2738cdf059e30cc6b78097093221a4416809120fa0d8a00dc0010a46003436a86f3002a003c0088d9308521bd410384e70d0e2b440868021075e0ee41db806d1a1a25b432d80e300fe35bc2b685a317a606740b7803116d6361408c81210dd9004639f82b708e2063403c80568003004c8bb802500223ab40068db50002364ca688015085232440078c332bba34343198cdf00362154308873306760b44568839b242a0564217883110661b2434388d111961bd4283850d0d66139c6c2800b08b6115c1f98088804b0e4c02685c5006d00467568bd3001e57743198d0d1b6a00046c98c3322ee3244006809116d60d2c66f80150852006c40b93b51982117c6c2810b00220ea40fe922f24360a144818ff926ce091a00dcd930e5e36d4308882d118a00945f0931f10261acc6c2800b0a0a059c22d80110b5d004e04883ca801f57741c88ad1001e004c6da40119b2616d42dd800b1b5617240084013886a337c01f91771922343416880011b261aa400a801b0026069c129890304f601640fc81fb0a0a017c00686112236511441885c720ca0d8a00dd1771922015439e85b50b7600340058dab0c22157a009c39115a2004c06480dd1f7a090429c40138026014c0a4858280272b449a9801317a60e4414c8015086a34348bb800b129605ac04184c10116032c07180e1132a3d240348268802719f403740018d522b4411280c700025774686801b0026013200dcbd30d520004005816b0036171c2ef8010803745dc64882d10d520004005873f14ca1d947dc95a119be1b24006839b0e6218449dd95bf106230cc468829f0a123612000cad1044a031c211873f22ee014428f85e513ba209c7dc803b2b720004ac740119b56163c8bb8c91007a0ebc05f80111542006c3658995001a364c66f8071222d00f68bb8c910b1e03646da8ad11a1a0b4401e807b17a605ac031800d00e202046c9822526321b24adf8c3307220262040c50d01024bb2031d1771922) (q (ReplayFast.packedGroup 5 0xc635180430049007e00082010c2200c400580331162007a019c20104b20b444018831119248e4409921522221e540b6839d02a100c610082d10a3216d47d288311192204c18f8794805b162c011c54302be17f2002c07d0009007616882cf00a100160188013000a005411b823d0d0e3ab4006802d000218248bb928d043a007404b806f00e200d4050873105a6008c39f808f04da10a432e91dd1e5a22ec10181ff27ba22bc46f878907ee144405b40239096008c28280bc803b00b40188013000a005411d868700023ab4946821d001a03e401294050066007401780390046141401d82012ab222b481a8051044e006201dc5050c12015401f82d11f3a1cc42b39415107e018c04386c907e61d941f7830880730054756800d0c12000c38987270e7e016c01c805500be00dc16881770abe10a4043800b0cba17040c384671176116c46391870d924c6412a4039802a18241009559115a22e432e8429014e1b1c0484033800a08ec756829280633ab494693350e221894425402b818600ec88540059d5a4a347de80ef00561b640c48031005a08c40fb801d0df2552c273933500263ab400680010c12000c00a868b000a017c04383350246055a015c0311d5a3ef41188033005e00ac00e928d0072082471486f8807300c4756928d1f7a08c40fb9335002600b4000800d0072011400586f909ce0054081868b016901168bb8ead251a00b40008fbd046207dc99a8031003a02cc01c81eb009e012401185050de6004c0fa821d00ba068c022404f8142027403b8fe6808b011402c803d00aa0bec02640458d923ab4006860905a200eca0a403980623ab47de8231003a02cc94681f7266a004c0fa800d005a000430491771452068c01c84e11142008c379800b00c21414364804505a21eac465911105aa027a022c05900a242cc04840399d5a3ef411881f703ea28a4379875f0006011a018cead1f7a08c401580310c761e34063802d00023ab400680150d163ef4118801d01de4a3403e80ab07721f2400280ac80633ab47de82310092008c0158033005e3ef437c8745077201243b484ff0e8a183c2f48528805b3ab43518fad1029003e3b287690d920b62001cead002a45dc98a800f005a028c8bb93150006079c0078031011d003e00184af00ca000c0f3931500d6003c01b8031800600c498a802d0002004c305828b22de22ec36486db001a1cbc32c84290029003e98a802d0002000c0188013001e0804039881d116612bcae1400fa9a24c5401680010402000c01c84fb2b4616f4018801300a645dc0278049298e4a6405d8265014a109405886871d85000e0329315005a) (ReplayFast.packedGroup 4 0x184400b80010012108c39f800f002a1794005801912ce021200cd17700e23ab4006861100f6023400d86c9015e56fa004d17700fa005c000800700e201bc16986a90142000c0e380f91d5a00343088005011e00542af81770852002c04285190b6a061c1f5807b0012481494e82790dea00bc233849f005900261698ead001a184400191f70b160d5c90d830502b248843648066800f005403e80190006017c00e8007002e00040028ead001a002403d808702ee2a7423080370452002a004c00300be015400b80011d5a003430886a9003e021c0bb8a9d08c2002401b800b29ca047200fc00300be005c0008ead001a007c1f980250b821a2c2b980370abe002c28c86dd0622008a00fc01700023ab4006868b0c5e00942b98557006d006600e807d000e005c0008ead001a000c1008027280a00543459101116a22dc438882105e2042c00c814300a200f4398911f0a0a1ae402c830f0ae60fcc2ab8090803300041138095003e0062013c07d000e005c000801d22ee3ab4015800c800f001c001858c800f00c403e80f91d5a0034a028015000e009c0004007809208043459101115a20b44628033009a001c01e403385a205ea018c07d01f245dc756800d00aa018c01880010066030ca0280150152216a019c0ad00c6501400a84db00f1))) (q (ReplayFast.packedGroup 3 0x91c3f281fd085a020c106808a801701040019335001609cc2a895a480171b5499a804108e202e400181ed001604344bd81ef00b63ad4016400ba66a09bc01786d50d7e010400587610b4600a2005c0030042016c2da825700ea562a004c07d000e004c36a800900ae1c4499a86bf00061bd406c866f033d002603e8007002656b436a800300224c640368046800f45dc756800d0d52184403e800700de01c401a80a105a600240248069001e171c00b800b0bca023c28394450029005e756800d0e6218448bb850905223f94230801b00f60212004c07d22ee001c01a807100de0b4c35480a10006071c07c8ead001a) (q (ReplayFast.packedGroup 1 0x534498a8ead000645dc0068005000e004c05c86d5000201f400484710082002c38b87110c4a4cdc086868725ce0054a5889272b4a173c22d84e70096) (ReplayFast.packedGroup 0 0x2bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39803 : (runProg 6 (evenMask 217) (s39803,get4 s39803 0) p39803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h12 h64 h80 h84 h96 h100 h108 h118 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39803 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z7007,(R u1 Z4 1)⟩,⟨Z882,Z4364,Z7592,Z882⟩,⟨Z1729,(R Z5248 u100 100),Z1729,Z1729⟩,⟨(R u108 Z2485 108),Z6130,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z194,Z3712,Z7105,Z194⟩,⟨Z1079,Z4570,Z7840,Z1079⟩,⟨Z1914,Z5393,Z1914,Z1914⟩,⟨Z2663,Z6642,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z427 65),(R Z3895 u12 12),Z7207,(R u65 Z427 65)⟩,⟨Z1340,(R Z4779 u12 12),Z1340,Z1340⟩,⟨(R u120 Z2076 120),Z5557,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2945 57),(R Z6786 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,Z4113,Z7356,Z647⟩,⟨(R Z1497 u125 125),Z4941,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2287 108),Z5772,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3328,Z6891,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3570,Z7039,(R u65 Z24 65)⟩,⟨Z935,Z4415,Z7653,Z935⟩,⟨Z1767,Z5275,Z1767,Z1767⟩,⟨(R u121 Z2547 121),Z6226,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z286,Z3753,Z7129,Z286⟩,⟨(R u7 Z1132 7),Z4624,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1952,(R Z5443 u100 100),Z1952,Z1952⟩,⟨(R u120 Z2703 120),Z6721,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z481,(R Z3988 u12 12),Z7250,Z481⟩,⟨Z1375,(R Z4811 u12 12),Z1375,Z1375⟩,⟨(R u121 Z2123 121),(R Z5661 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6813,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z695,Z4228,(R Z7417 u80 80),Z695⟩,⟨(R (R Z1576 u32 32) u63 63),Z4972,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2330,Z5826,Z2330,Z2330⟩,⟨Z3384,Z6909,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R Z7057 u88 88),(R u1 Z40 1)⟩,⟨(R u84 Z1011 84),(R Z4490 u100 100),(R Z7721 u88 88),(R u84 Z1011 84)⟩,⟨Z1817,Z5320,Z1817,Z1817⟩,⟨(R Z2607 u118 118),Z6370,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3799,Z7151,(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1177 u88 88),Z4667,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u7 Z1984 7),Z5469,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6742,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z525,(R Z4022 u12 12),Z7276,Z525⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R Z4854 u12 12),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u108 Z2177 108),(R Z5682 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6842,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4279,(R Z7459 u80 80),(R u7 Z722 7)⟩,⟨(R u127 Z1598 127),Z5017,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2391 126),(R Z5970 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6926,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R Z7080 u80 80),Z88⟩,⟨Z1046,Z4532,Z7761,Z1046⟩,⟨Z1879,(R Z5359 u100 100),Z1879,Z1879⟩,⟨Z2643,Z6538,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z361 71),Z3837,Z7178,(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z4716,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2021 71),Z5499,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6761,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u108 Z588 108),Z4064,(R Z7305 u80 80),(R u108 Z588 108)⟩,⟨Z1461,(R Z4884 u12 12),Z1461,Z1461⟩,⟨(R u108 Z2224 108),Z5720,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3256 127),Z6864,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z814 1),Z4306,(R Z7520 u88 88),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5203,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2435 127),Z6038,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3488,Z6969,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7016,(R u1 Z12 1)⟩,⟨(R u84 Z891 84),Z4380,Z7607,(R u84 Z891 84)⟩,⟨Z1744,(R Z5252 u100 100),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z6146,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3718,Z7110,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4590,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1922,Z5399,Z1922,Z1922⟩,⟨Z2668,Z6662,Z2668,Z2668⟩⟩,⟨⟨Z436,Z3939,Z7219,Z436⟩,⟨Z1349,(R Z4788 u12 12),Z1349,Z1349⟩,⟨(R u57 Z2089 57),Z5568,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6793,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z652,Z4191,Z7375,Z652⟩,⟨(R u126 Z1533 126),Z4947,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5784,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,Z7043,(R u65 Z28 65)⟩,⟨Z943,(R Z4472 u100 100),Z7668,Z943⟩,⟨Z1773,Z5290,Z1773,Z1773⟩,⟨Z2560,Z6266,Z2560,Z2560⟩⟩,⟨⟨Z293,Z3760,Z7135,Z293⟩,⟨(R u7 Z1141 7),Z4636,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,(R Z5447 u100 100),Z1959,Z1959⟩,⟨Z2719,Z6729,Z2719,Z2719⟩⟩,⟨⟨Z489,(R (R Z4002 u12 12) u100 100),Z7257,Z489⟩,⟨Z1381,(R Z4824 u12 12),Z1381,Z1381⟩,⟨Z2131,(R Z5666 u100 100),Z2131,Z2131⟩,⟨(R u57 Z3020 57),(R Z6818 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z701 u80 80),Z4246,(R Z7427 u80 80),(R Z701 u80 80)⟩,⟨(R u96 Z1580 96),(R Z4991 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2342 u125 125),Z5839,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,Z6914,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7061,(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4498 u100 100),Z7743,(R (R u84 Z1018 84) u88 88)⟩,⟨Z1824,(R Z5328 u100 100),Z1824,Z1824⟩,⟨Z2613,Z6414,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3805,Z7156,(R u71 Z321 71)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56),Z4679,(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1992 7),Z5475,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6747,Z2825,Z2825⟩⟩,⟨⟨Z541,(R Z4028 u12 12),Z7285,Z541⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z4862 u12 12),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2207,(R Z5688 u100 100),Z2207,Z2207⟩,⟨Z3071,Z6847,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z745 71),Z4285,(R Z7466 u80 80),(R u71 Z745 71)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z5034,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨Z2402,(R Z5986 u88 88),Z2402,Z2402⟩,⟨Z3447,(R Z6938 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3671,Z7088,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z4546,Z7780,Z1054⟩,⟨Z1894,Z5368,Z1894,Z1894⟩,⟨Z2648,Z6574,Z2648,Z2648⟩⟩,⟨⟨Z387,Z3854,Z7183,Z387⟩,⟨Z1296,(R Z4740 u12 12),Z1296,Z1296⟩,⟨Z2035,(R Z5522 u100 100),Z2035,Z2035⟩,⟨(R u127 Z2865 127),Z6766,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z602,Z4080,Z7320,Z602⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4890 u12 12),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2234,Z5733,Z2234,Z2234⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6871,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z827 1),Z4316,Z7541,(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R Z5210 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2443 127),(R Z6058 u88 88),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3498,Z6975,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,Z7021,(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z4394,Z7615,(R u84 Z902 84)⟩,⟨Z1758,Z5261,Z1758,Z1758⟩,⟨(R u57 Z2518 57),(R Z6174 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3733,(R Z7119 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,Z4600,Z1110,Z1110⟩,⟨Z1928,Z5406,Z1928,Z1928⟩,⟨(R (R Z2688 u20 20) u56 56),Z6713,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z459,Z3967,Z7230,Z459⟩,⟨Z1363,(R Z4795 u12 12),Z1363,Z1363⟩,⟨(R u57 Z2099 57),Z5582,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),Z6799,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,Z4200,Z7381,Z663⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z4954 u100 100),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2310,Z5798,Z2310,Z2310⟩,⟨Z3357,Z6900,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,Z7047,(R u65 Z32 65)⟩,⟨Z969,(R Z4476 u100 100),(R Z7695 u88 88),Z969⟩,⟨Z1790,Z5296,Z1790,Z1790⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6322 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3778,Z7140,Z297⟩,⟨(R u7 Z1148 7),Z4650,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,(R Z5452 u100 100),Z1968,Z1968⟩,⟨(R (R Z2743 u54 54) u61 61),Z6734,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z493,(R Z4010 u12 12),Z7266,Z493⟩,⟨Z1387,(R (R Z4842 u12 12) u100 100),Z1387,Z1387⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5672 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6827,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z705,Z4259,(R (R Z7437 u80 80) u88 88),Z705⟩,⟨(R u96 Z1584 96),(R Z4995 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2347 u125 125),Z5848,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3417,Z6918,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7066,(R u65 Z64 65)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z4507 u100 100),Z7748,(R (R u84 Z1022 84) u88 88)⟩,⟨Z1831,Z5338,Z1831,Z1831⟩,⟨Z2626,(R Z6450 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z326 71),Z3818,Z7161,(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z4688,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),Z5481,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2851 u63 63),Z6751,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z574,(R Z4041 u12 12),(R Z7295 u80 80),Z574⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z4868 u12 12),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2214 u44 44),(R Z5694 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3117 108),Z6854,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z751 71),Z4291,(R Z7472 u80 80),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2425 u63 63),Z6002,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3456,(R Z6943 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3677,(R Z7096 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,Z4555,Z7801,Z1067⟩,⟨Z1898,Z5378,Z1898,Z1898⟩,⟨Z2655,Z6602,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z396 1),Z3861,(R Z7192 u80 80),(R u1 Z396 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4745 u12 12),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5526 u100 100),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z6772,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨Z621,Z4092,Z7337,Z621⟩,⟨Z1478,(R Z4899 u12 12),Z1478,Z1478⟩,⟨(R u108 Z2271 108),Z5743,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3317,Z6881,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z847 65),Z4331,Z7558,(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5214,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6090,Z2454,Z2454⟩,⟨Z3505,(R Z6985 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z7034,(R u65 Z20 65)⟩,⟨Z908,Z4403,Z7644,Z908⟩,⟨(R Z1762 u100 100),Z5270,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2538 121),Z6202,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z268 u8 8),Z3739,(R Z7123 u88 88),(R Z268 u8 8)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4615,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5419 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u84 Z2696 84),Z6717,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z470,(R Z3982 u12 12),(R Z7240 u88 88),Z470⟩,⟨Z1369,(R Z4806 u12 12),Z1369,Z1369⟩,⟨(R u121 Z2115 121),(R Z5656 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4215,(R Z7404 u80 80),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z4959,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5812,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z6904,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3606,Z7052,(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R Z4483 u100 100),(R Z7709 u88 88),(R u84 Z1004 84)⟩,⟨(R Z1813 u100 100),Z5308,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2589,(R Z6342 u80 80),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z310 7),Z3784,Z7146,(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),Z4655,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u118 118),Z5460,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2758,Z6738,Z2758,Z2758⟩⟩,⟨⟨(R Z518 u12 12),(R Z4015 u12 12),Z7271,(R Z518 u12 12)⟩,⟨Z1392,(R (R Z4847 u12 12) u100 100),Z1392,Z1392⟩,⟨(R u108 Z2164 108),(R Z5676 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3047 121),(R Z6834 u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4271,(R Z7446 u80 80),(R u7 Z714 7)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5000 u100 100),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u126 Z2384 126),Z5954,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z6922,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R Z7075 u80 80),(R u65 Z68 65)⟩,⟨Z1032,Z4523,Z7753,Z1032⟩,⟨(R Z1844 u44 44),(R Z5355 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2634,(R Z6510 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z330 71),Z3825,Z7166,(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),Z4703,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),Z5489,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2855 120),Z6756,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u108 Z581 108),Z4055,(R Z7299 u80 80),(R u108 Z581 108)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z4877 u12 12),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u108 Z2220 108),(R Z5703 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3209 126),Z6860,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),Z4296,(R Z7486 u80 80),(R (R Z782 u8 8) u32 32)⟩,⟨(R u1 Z1674 1),Z5052,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2429,Z6022,Z2429,Z2429⟩,⟨Z3471,Z6959,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3696,Z7100,(R (R Z164 u8 8) u20 20)⟩,⟨Z1074,Z4562,Z7821,Z1074⟩,⟨Z1903,Z5386,Z1903,Z1903⟩,⟨Z2659,Z6622,Z2659,Z2659⟩⟩,⟨⟨Z410,Z3866,(R Z7197 u80 80),Z410⟩,⟨Z1328,(R Z4769 u12 12),Z1328,Z1328⟩,⟨(R u120 Z2064 120),Z5535,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128),(R Z6780 u80 80),(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z635,Z4099,(R Z7347 u88 88),Z635⟩,⟨Z1485,Z4932,Z1485,Z1485⟩,⟨(R u108 Z2278 108),Z5766,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3322,Z6887,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z854 65),Z4347,Z7572,(R u65 Z854 65)⟩,⟨Z1718,Z5225,Z1718,Z1718⟩,⟨(R u64 Z2474 64),Z6114,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3521,Z6994,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z7009,(R u1 Z5 1)⟩,⟨Z883,(R Z4374 u100 100),Z7594,Z883⟩,⟨Z1731,(R Z5249 u100 100),Z1731,Z1731⟩,⟨(R u108 Z2491 108),Z6134,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,Z7106,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z4571,Z7846,Z1082⟩,⟨Z1919,Z5395,Z1919,Z1919⟩,⟨Z2664,Z6646,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z428 65),Z3915,Z7208,(R u65 Z428 65)⟩,⟨Z1341,(R Z4780 u12 12),Z1341,Z1341⟩,⟨(R Z2078 u100 100),Z5564,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2946 57),(R Z6787 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,Z4114,Z7357,Z649⟩,⟨(R Z1498 u125 125),Z4942,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5774,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3331,Z6892,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,Z7040,(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z4416,Z7660,(R Z938 u20 20)⟩,⟨Z1768,Z5278,Z1768,Z1768⟩,⟨(R u121 Z2550 121),Z6230,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z3754,Z7130,Z287⟩,⟨(R u7 Z1135 7),Z4627,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,(R Z5444 u100 100),Z1954,Z1954⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6723,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z482,(R Z3990 u12 12),Z7252,Z482⟩,⟨Z1376,(R (R Z4814 u12 12) u100 100),Z1376,Z1376⟩,⟨(R u121 Z2125 121),(R Z5663 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6815,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z696,Z4230,(R Z7418 u80 80),Z696⟩,⟨(R (R Z1577 u32 32) u63 63),Z4974,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2332,Z5830,Z2332,Z2332⟩,⟨Z3385,Z6910,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7058,(R u1 Z41 1)⟩,⟨(R u84 Z1012 84),(R Z4491 u100 100),Z7734,(R u84 Z1012 84)⟩,⟨Z1819,Z5322,Z1819,Z1819⟩,⟨(R Z2608 u118 118),Z6374,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z3800,Z7152,(R u71 Z318 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),Z4668,(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨(R u7 Z1986 7),Z5471,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6743,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z526,(R Z4023 u12 12),Z7278,Z526⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z4857 u12 12),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2187,(R Z5683 u100 100),Z2187,Z2187⟩,⟨(R u121 Z3058 121),Z6843,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4282,(R Z7461 u80 80),(R u7 Z723 7)⟩,⟨(R u96 Z1633 96),Z5022,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2393 126),Z5974,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6930,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3666,(R Z7081 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z4535,Z7769,Z1049⟩,⟨Z1883,(R Z5361 u100 100),Z1883,Z1883⟩,⟨Z2645,Z6542,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z364 71),Z3839,Z7179,(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z4735 u12 12),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2022 71),Z5501,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6762,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u108 Z592 108),Z4067,Z7308,(R u108 Z592 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4885 u12 12),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2225 108),Z5723,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3257 127),Z6866,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z817 1),Z4307,Z7523,(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5204,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2437 127),(R Z6042 u80 80),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3489,Z6970,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z7017,(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z4383,Z7609,(R u84 Z894 84)⟩,⟨Z1746,(R Z5253 u100 100),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6150,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3719,Z7111,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4591,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z5401,Z1923,Z1923⟩,⟨Z2669,Z6666,Z2669,Z2669⟩⟩,⟨⟨Z440,Z3947,Z7220,Z440⟩,⟨Z1355,(R Z4792 u12 12),Z1355,Z1355⟩,⟨(R u57 Z2091 57),Z5570,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2951 121),Z6794,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,Z4192,Z7377,Z653⟩,⟨(R u126 Z1535 126),Z4948,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5791,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3352,Z6896,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,Z7044,(R u65 Z29 65)⟩,⟨(R u84 Z947 84),(R Z4473 u100 100),Z7676,(R u84 Z947 84)⟩,⟨Z1787,Z5292,Z1787,Z1787⟩,⟨Z2563,Z6270,Z2563,Z2563⟩⟩,⟨⟨Z294,Z3763,Z7136,Z294⟩,⟨(R u7 Z1143 7),Z4642,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1961,(R Z5448 u100 100),Z1961,Z1961⟩,⟨Z2735,Z6731,Z2735,Z2735⟩⟩,⟨⟨Z490,(R (R Z4004 u12 12) u100 100),Z7258,Z490⟩,⟨Z1384,(R (R Z4838 u12 12) u100 100),Z1384,Z1384⟩,⟨Z2136,(R Z5667 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z6819,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z702 u80 80),Z4247,(R Z7428 u80 80),(R Z702 u80 80)⟩,⟨(R u96 Z1581 96),(R Z4992 u100 100),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2344 u125 125),Z5841,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3408,Z6915,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7062,(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4500 u100 100),Z7745,(R (R u84 Z1019 84) u88 88)⟩,⟨Z1825,Z5329,Z1825,Z1825⟩,⟨Z2619,Z6418,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),Z3806,Z7157,(R u71 Z322 71)⟩,⟨(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56),Z4680,(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1993 7),Z5476,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2837,Z6748,Z2837,Z2837⟩⟩,⟨⟨Z543,(R Z4030 u12 12),Z7290,Z543⟩,⟨(R u96 Z1426 96),(R Z4863 u12 12),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2209,(R Z5689 u100 100),Z2209,Z2209⟩,⟨(R u64 Z3089 64),Z6848,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4286,(R Z7468 u80 80),(R u71 Z746 71)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z5036,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨Z2405,Z5990,Z2405,Z2405⟩,⟨Z3451,(R Z6939 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3672,Z7090,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,Z4547,Z7797,Z1058⟩,⟨Z1895,Z5369,Z1895,Z1895⟩,⟨Z2649,Z6578,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z3858,(R Z7188 u80 80),(R u1 Z389 1)⟩,⟨Z1302,(R Z4742 u12 12),Z1302,Z1302⟩,⟨Z2041,(R Z5523 u100 100),Z2041,Z2041⟩,⟨(R u127 Z2866 127),Z6767,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z609,Z4082,Z7325,Z609⟩,⟨Z1474,(R Z4892 u12 12),Z1474,Z1474⟩,⟨Z2235,Z5734,Z2235,Z2235⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6872,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4322 u100 100),Z7547,(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5211,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2444 127),Z6070,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3500,Z6976,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7024,(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z4396,Z7616,(R u84 Z903 84)⟩,⟨(R Z1759 u100 100),Z5266,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2521 57),Z6182,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,Z3735,(R Z7120 u88 88),Z247⟩,⟨Z1119,Z4602,Z1119,Z1119⟩,⟨Z1931,Z5408,Z1931,Z1931⟩,⟨(R (R Z2692 u20 20) u56 56),Z6714,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R Z462 u12 12),(R Z3974 u12 12),Z7231,(R Z462 u12 12)⟩,⟨Z1364,(R Z4797 u12 12),Z1364,Z1364⟩,⟨(R u57 Z2100 57),(R Z5653 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2956 121),Z6806,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4206 u100 100),Z7383,(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z4955,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5805,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,Z6901,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,Z7048,(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R Z4478 u100 100),(R Z7698 u88 88),(R u84 Z998 84)⟩,⟨Z1791,Z5301,Z1791,Z1791⟩,⟨(R Z2584 u58 58),(R Z6326 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z298,Z3780,Z7142,Z298⟩,⟨(R u7 Z1149 7),Z4651,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u118 118),Z5454,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6735,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4011 u12 12),Z7267,(R Z514 u12 12)⟩,⟨Z1388,(R (R Z4843 u12 12) u100 100),Z1388,Z1388⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5673 u100 100),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3034 57),(R Z6829 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4260,(R (R Z7441 u80 80) u88 88),(R u7 Z707 7)⟩,⟨(R u96 Z1585 96),(R Z4996 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2377 126),Z5855,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3418,Z6919,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7070 u80 80),(R u65 Z65 65)⟩,⟨Z1023,(R Z4508 u100 100),Z7749,Z1023⟩,⟨Z1834,(R Z5352 u100 100),Z1834,Z1834⟩,⟨Z2629,Z6474,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z327 71),Z3821,Z7162,(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z4695,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),Z5483,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2852 120),Z6752,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z575,(R Z4042 u12 12),(R (R Z7296 u80 80) u88 88),Z575⟩,⟨(R u96 Z1432 96),(R Z4871 u12 12),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u108 Z2216 108),(R Z5696 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R Z3119 u128 128),Z6856,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z754 u80 80),Z4292,(R Z7474 u80 80),(R Z754 u80 80)⟩,⟨(R u1 Z1666 1),Z5045,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2426 u63 63),Z6006,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3458,Z6949,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7097,Z141⟩,⟨Z1070,Z4558,Z7802,Z1070⟩,⟨Z1899,Z5380,Z1899,Z1899⟩,⟨Z2656,Z6606,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R Z7193 u80 80),(R u1 Z398 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4746 u12 12),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5527 u100 100),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128),Z6773,(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z625,Z4094,Z7338,Z625⟩,⟨Z1479,Z4922,Z1479,Z1479⟩,⟨(R u108 Z2272 108),Z5745,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3318,Z6884,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z849 65),Z4340,Z7564,(R u65 Z849 65)⟩,⟨Z1712,Z5215,Z1712,Z1712⟩,⟨(R u64 Z2462 64),Z6094,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3506,(R Z6986 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7036,(R u65 Z21 65)⟩,⟨Z915,Z4404,Z7645,Z915⟩,⟨Z1763,Z5271,Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6206,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z269 u8 8),Z3741,(R Z7125 u88 88),(R Z269 u8 8)⟩,⟨(R Z1127 u118 118),Z4616,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5420,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 Z2697 120),Z6718,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z472,(R Z3983 u12 12),(R Z7241 u88 88),Z472⟩,⟨Z1370,(R Z4807 u12 12),Z1370,Z1370⟩,⟨(R u121 Z2117 121),(R Z5657 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,Z4218,(R Z7406 u80 80),Z683⟩,⟨Z1553,Z4962,Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z5817,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3376,Z6905,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,Z7054,(R u1 Z37 1)⟩,⟨(R u84 Z1005 84),(R Z4484 u100 100),(R Z7710 u88 88),(R u84 Z1005 84)⟩,⟨(R Z1814 u100 100),(R Z5315 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2590,(R Z6346 u80 80),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z314 7),Z3786,Z7147,(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z4656,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1976 u118 118),Z5462,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2761,Z6739,Z2761,Z2761⟩⟩,⟨⟨Z519,(R Z4018 u12 12),Z7272,Z519⟩,⟨Z1394,(R Z4849 u12 12),Z1394,Z1394⟩,⟨(R u108 Z2166 108),(R Z5678 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3048 121),(R Z6837 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4272,(R Z7448 u80 80),(R u7 Z716 7)⟩,⟨(R u127 Z1592 127),Z5007,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2386 126),Z5958,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R Z7076 u80 80),(R u65 Z69 65)⟩,⟨Z1038,Z4524,Z7754,Z1038⟩,⟨Z1871,(R Z5356 u100 100),Z1871,Z1871⟩,⟨Z2635,(R Z6514 u88 88),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z331 71),Z3830,Z7170,(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),Z4704,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),Z5490,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6757,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u108 Z582 108),Z4056,(R Z7300 u80 80),(R u108 Z582 108)⟩,⟨(R u96 Z1439 96),(R Z4878 u12 12),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u108 Z2221 108),Z5710,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6861,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),Z4298,Z7494,(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨(R u1 Z1675 1),Z5193,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2430 127),Z6026,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3472,Z6963,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3707,Z7101,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1075,Z4564,Z7824,Z1075⟩,⟨Z1905,Z5388,Z1905,Z1905⟩,⟨Z2660,Z6626,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R Z7199 u80 80),(R u65 Z415 65)⟩,⟨Z1331,(R (R Z4772 u12 12) u100 100),Z1331,Z1331⟩,⟨(R u120 Z2070 120),Z5540,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2939 57),(R (R Z6782 u80 80) u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z641,Z4100,(R Z7351 u88 88),Z641⟩,⟨Z1487,Z4933,Z1487,Z1487⟩,⟨(R u108 Z2280 108),Z5768,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3324,Z6888,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z856 65),Z4354,(R Z7581 u88 88),(R u65 Z856 65)⟩,⟨Z1723,Z5228,Z1723,Z1723⟩,⟨(R (R Z2476 u44 44) u46 46),Z6118,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3522,Z6998,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z7011,(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z4375 u100 100),Z7595,(R Z887 u20 20)⟩,⟨Z1735,(R Z5250 u100 100),Z1735,Z1735⟩,⟨(R (R Z2504 u80 80) u128 128),Z6138,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,(R Z7107 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z4583,Z1088,Z1088⟩,⟨Z1920,Z5397,Z1920,Z1920⟩,⟨Z2665,Z6650,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),(R Z3927 u100 100),Z7210,(R u65 Z430 65)⟩,⟨Z1346,(R Z4782 u12 12),Z1346,Z1346⟩,⟨Z2083,Z5566,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6788 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,Z4115,Z7359,Z650⟩,⟨(R Z1499 u125 125),Z4943,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5777,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3337,Z6893,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,Z7041,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z4469 u100 100),Z7662,(R Z940 u20 20)⟩,⟨Z1770,Z5283,Z1770,Z1770⟩,⟨(R u121 Z2551 121),Z6246,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,Z3756,Z7131,Z288⟩,⟨(R u7 Z1137 7),Z4628,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,(R Z5445 u100 100),Z1955,Z1955⟩,⟨(R u84 Z2707 84),Z6724,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z487,(R Z3995 u12 12),Z7254,Z487⟩,⟨Z1378,(R Z4819 u12 12),Z1378,Z1378⟩,⟨(R u121 Z2126 121),(R Z5664 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6816,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z699 u80 80),Z4235,(R Z7420 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1578 u32 32) u63 63),Z4975,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2334,Z5833,Z2334,Z2334⟩,⟨Z3386,Z6911,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3627,Z7059,(R u1 Z42 1)⟩,⟨(R u84 Z1016 84),(R Z4492 u100 100),Z7736,(R u84 Z1016 84)⟩,⟨Z1821,Z5323,Z1821,Z1821⟩,⟨(R Z2611 u118 118),Z6382,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z3801,Z7153,(R u71 Z319 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z4674,(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u7 Z1987 7),Z5473,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6745,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z529,(R Z4026 u12 12),Z7281,Z529⟩,⟨(R u96 Z1421 96),(R Z4860 u12 12),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2189,(R Z5685 u100 100),Z2189,Z2189⟩,⟨(R u121 Z3059 121),Z6845,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4283,(R Z7463 u80 80),(R u7 Z725 7)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5027,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u126 Z2394 126),Z5978,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R Z6934 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3668,Z7082,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z4540,Z7771,Z1051⟩,⟨Z1885,Z5365,Z1885,Z1885⟩,⟨Z2646,Z6550,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z367 71),Z3840,Z7180,(R u71 Z367 71)⟩,⟨Z1282,(R Z4736 u12 12),Z1282,Z1282⟩,⟨(R u71 Z2023 71),Z5504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2862 127),Z6763,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z593 u80 80),Z4068,(R Z7309 u88 88),(R Z593 u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4887 u12 12),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2226,Z5730,Z2226,Z2226⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6867,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4308,Z7524,(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2439 127),Z6046,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3491,Z6972,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,Z7019,(R u1 Z14 1)⟩,⟨Z897,Z4387,Z7610,Z897⟩,⟨Z1755,(R Z5254 u100 100),Z1755,Z1755⟩,⟨(R u57 Z2515 57),Z6162,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3721,Z7113,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z4594,Z1107,Z1107⟩,⟨Z1924,Z5403,Z1924,Z1924⟩,⟨Z2674,Z6702,Z2674,Z2674⟩⟩,⟨⟨Z450,Z3955,Z7222,Z450⟩,⟨Z1358,(R Z4793 u12 12),Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z5575,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),(R Z6795 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z654,Z4196,Z7378,Z654⟩,⟨(R u126 Z1536 126),Z4950,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5794,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3353,Z6898,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7045,(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R Z4474 u100 100),(R Z7689 u88 88),(R u84 Z950 84)⟩,⟨Z1788,Z5293,Z1788,Z1788⟩,⟨Z2576,(R (R Z6306 u80 80) u88 88),Z2576,Z2576⟩⟩,⟨⟨Z295,Z3775,Z7138,Z295⟩,⟨(R u7 Z1145 7),Z4643,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,(R Z5449 u100 100),Z1963,Z1963⟩,⟨(R (R Z2740 u54 54) u61 61),Z6732,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z491,(R Z4006 u12 12),Z7262,Z491⟩,⟨Z1385,(R (R Z4839 u12 12) u100 100),Z1385,Z1385⟩,⟨Z2145,(R Z5668 u100 100),Z2145,Z2145⟩,⟨(R u57 Z3022 57),Z6822,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z703,Z4248,(R Z7432 u80 80),Z703⟩,⟨(R u96 Z1582 96),(R Z4993 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2345 u125 125),Z5843,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,Z6916,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7063,(R u65 Z62 65)⟩,⟨(R u84 Z1020 84),(R Z4505 u100 100),Z7746,(R u84 Z1020 84)⟩,⟨Z1828,Z5333,Z1828,Z1828⟩,⟨Z2620,Z6422,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z324 71),Z3808,Z7158,(R u71 Z324 71)⟩,⟨Z1235,Z4686,Z1235,Z1235⟩,⟨(R u7 Z1995 7),Z5477,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2848 u56 56),(R Z6749 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z544,(R Z4032 u12 12),(R Z7293 u80 80),Z544⟩,⟨(R u96 Z1427 96),(R Z4864 u12 12),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2210 u44 44),(R Z5691 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6849,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z748 71),Z4287,(R Z7469 u80 80),(R u71 Z748 71)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z5037,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨Z2412,Z5994,Z2412,Z2412⟩,⟨Z3452,(R Z6940 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3674,Z7092,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,Z4548,Z7798,Z1060⟩,⟨Z1896,Z5371,Z1896,Z1896⟩,⟨Z2651,Z6582,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R Z7189 u80 80),(R u1 Z392 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4743 u12 12),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2052 u8 8),(R Z5524 u100 100),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u127 Z2868 127),Z6769,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z615,Z4086,Z7333,Z615⟩,⟨Z1475,(R Z4894 u12 12),Z1475,Z1475⟩,⟨Z2241,Z5738,Z2241,Z2241⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6875,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4324 u100 100),Z7549,(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5212,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2446 127),Z6074,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3501,Z6980,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,Z7025,(R u1 Z18 1)⟩,⟨(R u84 Z905 84),Z4399,(R Z7636 u88 88),(R u84 Z905 84)⟩,⟨(R Z1760 u100 100),Z5268,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2524 57),(R Z6190 u88 88),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z265,Z3737,(R Z7121 u88 88),Z265⟩,⟨(R (R Z1124 u88 88) u118 118),Z4603,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z1937,Z5410,Z1937,Z1937⟩,⟨(R u120 Z2693 120),Z6715,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z464 u12 12),(R Z3975 u12 12),Z7232,(R Z464 u12 12)⟩,⟨Z1367,(R (R Z4801 u12 12) u100 100),Z1367,Z1367⟩,⟨(R u57 Z2102 57),(R Z5654 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2957 121),(R Z6807 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4212,(R Z7399 u80 80),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z4956,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5807,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,(R Z6902 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7050,(R u65 Z34 65)⟩,⟨(R u84 Z999 84),(R Z4480 u100 100),(R Z7705 u88 88),(R u84 Z999 84)⟩,⟨Z1805,Z5303,Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6330 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3782,Z7143,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z4652,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1973 u118 118),Z5457,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2745 u61 61),Z6736,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4012 u12 12),Z7269,(R Z515 u12 12)⟩,⟨Z1390,(R (R Z4844 u12 12) u100 100),Z1390,Z1390⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5674 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6831 u88 88),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4266 u100 100),(R (R Z7442 u80 80) u88 88),(R u7 Z710 7)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z4997 u100 100),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u126 Z2380 126),Z5858,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R Z7073 u80 80),(R u65 Z66 65)⟩,⟨Z1025,Z4514,Z7751,Z1025⟩,⟨Z1837,(R Z5353 u100 100),Z1837,Z1837⟩,⟨Z2632,(R Z6502 u88 88),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z3823,Z7164,(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),Z4696,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),Z5486,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6753 u88 88),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4043 u12 12),(R Z7297 u80 80),(R u108 Z576 108)⟩,⟨(R u84 Z1434 84),(R Z4872 u12 12),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2217 108),(R Z5698 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3205 126),Z6857,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),Z4294,(R Z7477 u80 80),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨(R u1 Z1669 1),Z5047,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2427 u63 63),Z6010,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,Z6951,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3690,Z7098,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1072,Z4559,Z7809,Z1072⟩,⟨Z1900,Z5383,Z1900,Z1900⟩,⟨Z2657,Z6610,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z401 1),Z3863,(R Z7194 u80 80),(R u1 Z401 1)⟩,⟨Z1325,(R Z4747 u12 12),Z1325,Z1325⟩,⟨Z2058,(R Z5528 u100 100),Z2058,Z2058⟩,⟨(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),Z6777,(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z629,Z4096,Z7341,Z629⟩,⟨Z1481,(R Z4925 u100 100),Z1481,Z1481⟩,⟨(R u108 Z2274 108),Z5748,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),Z4342,Z7570,(R u65 Z851 65)⟩,⟨Z1714,Z5220,Z1714,Z1714⟩,⟨Z2463,Z6106,Z2463,Z2463⟩,⟨Z3517,(R Z6990 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z7037,(R u65 Z22 65)⟩,⟨Z917,Z4407,Z7646,Z917⟩,⟨(R Z1764 u100 100),Z5272,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2542 121),Z6214,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z270 u8 8),Z3750,(R Z7126 u88 88),(R Z270 u8 8)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4622,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5424,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6719,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z473,(R Z3984 u12 12),(R Z7243 u88 88),Z473⟩,⟨Z1372,(R Z4808 u12 12),Z1372,Z1372⟩,⟨(R u121 Z2119 121),(R Z5658 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6811,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z684,Z4224,(R Z7415 u80 80),Z684⟩,⟨Z1564,Z4964,Z1564,Z1564⟩,⟨Z2323,Z5818,Z2323,Z2323⟩,⟨Z3378,(R Z6906 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,Z7055,(R u1 Z38 1)⟩,⟨(R u84 Z1006 84),(R Z4486 u100 100),(R Z7713 u88 88),(R u84 Z1006 84)⟩,⟨(R Z1815 u100 100),Z5316,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2596,Z6354,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z315 7),Z3787,Z7149,(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z4660,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,Z5466,Z1977,Z1977⟩,⟨Z2764,Z6740,Z2764,Z2764⟩⟩,⟨⟨Z522,(R Z4019 u12 12),Z7273,Z522⟩,⟨Z1398,(R Z4850 u12 12),Z1398,Z1398⟩,⟨(R u108 Z2173 108),(R Z5680 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6840,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4275,(R Z7450 u80 80),(R u7 Z719 7)⟩,⟨(R u127 Z1594 127),Z5010,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2388 126),Z5962,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z6924,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R Z7077 u80 80),(R u65 Z70 65)⟩,⟨Z1041,Z4530,Z7757,Z1041⟩,⟨Z1873,(R Z5357 u100 100),Z1873,Z1873⟩,⟨Z2637,(R Z6522 u88 88),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z332 71),Z3833,(R Z7173 u80 80),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z4713,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2018 71),Z5494,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2857 120),Z6758,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z586,Z4059,(R Z7301 u80 80),Z586⟩,⟨(R u84 Z1440 84),(R Z4881 u12 12),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2222 108),Z5712,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 Z3254 127),Z6862,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z4300,Z7505,(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨(R u1 Z1678 1),(R Z5196 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2431,Z6030,Z2431,Z2431⟩,⟨Z3473,Z6964,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3708,Z7102,(R u84 Z184 84)⟩,⟨Z1076,Z4566,Z7825,Z1076⟩,⟨Z1908,Z5390,Z1908,Z1908⟩,⟨Z2661,Z6630,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R Z7200 u80 80),(R u65 Z418 65)⟩,⟨Z1336,(R Z4777 u12 12),Z1336,Z1336⟩,⟨Z2071,Z5544,Z2071,Z2071⟩,⟨(R u57 Z2940 57),(R Z6783 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z644,Z4103,Z7354,Z644⟩,⟨(R Z1495 u125 125),Z4935,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2281 108),Z5769,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨Z864,Z4356,Z7589,Z864⟩,⟨Z1724,Z5233,Z1724,Z1724⟩,⟨(R u108 Z2481 108),Z6122,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3524,Z6999,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,Z7014,(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R Z4376 u100 100),Z7605,(R Z888 u20 20)⟩,⟨Z1743,(R Z5251 u100 100),Z1743,Z1743⟩,⟨Z2507,Z6142,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,Z7108,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4584,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1921,Z5398,Z1921,Z1921⟩,⟨Z2666,Z6654,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3931,Z7213,(R u65 Z431 65)⟩,⟨Z1347,(R (R Z4787 u12 12) u100 100),Z1347,Z1347⟩,⟨(R u57 Z2086 57),Z5567,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6791 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z651,Z4116,Z7370,Z651⟩,⟨(R u126 (R u96 Z1530 96) 126),Z4945,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u108 Z2291 108),Z5781,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3341,Z6894,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7042 u88 88),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z4470 u100 100),Z7666,(R Z942 u20 20)⟩,⟨Z1771,Z5285,Z1771,Z1771⟩,⟨Z2556,Z6262,Z2556,Z2556⟩⟩,⟨⟨Z289,Z3757,Z7132,Z289⟩,⟨(R u7 Z1139 7),Z4631,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z5446 u100 100),Z1957,Z1957⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6725,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z488,(R Z3996 u12 12),Z7255,Z488⟩,⟨Z1379,(R Z4820 u12 12),Z1379,Z1379⟩,⟨(R u121 Z2128 121),(R Z5665 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨(R Z700 u80 80),Z4238,(R Z7421 u80 80),(R Z700 u80 80)⟩,⟨(R Z1579 u63 63),Z4977,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2336,Z5838,Z2336,Z2336⟩,⟨Z3388,Z6912,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7060,(R u1 Z43 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4494 u100 100),Z7741,(R (R u84 Z1017 84) u88 88)⟩,⟨Z1822,Z5325,Z1822,Z1822⟩,⟨(R Z2612 u118 118),Z6390,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),Z3803,Z7155,(R u71 Z320 71)⟩,⟨(R (R (R Z1206 u8 8) u32 32) u56 56),Z4675,(R (R (R Z1206 u8 8) u32 32) u56 56),(R (R (R Z1206 u8 8) u32 32) u56 56)⟩,⟨(R u7 Z1990 7),Z5474,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2771 u125 125),Z6746,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z540,(R Z4027 u12 12),Z7284,Z540⟩,⟨(R u84 Z1422 84),(R Z4861 u12 12),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2204,(R Z5687 u100 100),Z2204,Z2204⟩,⟨(R u121 Z3060 121),Z6846,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4284,(R Z7465 u80 80),(R u71 Z742 71)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5031,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2401,Z5982,Z2401,Z2401⟩,⟨Z3446,(R Z6937 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R Z7084 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,Z4545,Z7777,Z1053⟩,⟨Z1893,Z5366,Z1893,Z1893⟩,⟨Z2647,Z6570,Z2647,Z2647⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z3841,Z7181,(R (R Z386 u80 80) u88 88)⟩,⟨Z1288,(R (R Z4739 u12 12) u100 100),Z1288,Z1288⟩,⟨Z2030,(R Z5521 u100 100),Z2030,Z2030⟩,⟨Z2863,(R Z6764 u80 80),Z2863,Z2863⟩⟩,⟨⟨Z599,(R Z4076 u100 100),Z7313,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4889 u12 12),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2233,Z5732,Z2233,Z2233⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6868,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z825 1),Z4315,Z7526,(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z5208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2441 127),Z6054,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3495,Z6974,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7020,(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z4391,Z7613,(R u84 Z901 84)⟩,⟨Z1757,(R Z5256 u100 100),Z1757,Z1757⟩,⟨(R u57 Z2516 57),Z6166,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3722,(R Z7118 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z4595,Z1108,Z1108⟩,⟨Z1925,Z5404,Z1925,Z1925⟩,⟨Z2680,Z6706,Z2680,Z2680⟩⟩,⟨⟨Z457,Z3966,Z7225,Z457⟩,⟨Z1361,(R Z4794 u12 12),Z1361,Z1361⟩,⟨(R u57 Z2097 57),Z5579,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2953 121),Z6796,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z657,Z4199,Z7380,Z657⟩,⟨(R u126 (R u96 Z1539 96) 126),Z4952,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2295,Z5796,Z2295,Z2295⟩,⟨Z3355,Z6899,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7046,(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R Z4475 u100 100),(R Z7690 u88 88),(R u84 Z952 84)⟩,⟨Z1789,Z5294,Z1789,Z1789⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6318 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3776,Z7139,Z296⟩,⟨(R u7 Z1146 7),Z4644,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1965,(R Z5450 u100 100),Z1965,Z1965⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6733 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z492,(R Z4008 u12 12),Z7265,Z492⟩,⟨Z1386,(R (R Z4841 u12 12) u100 100),Z1386,Z1386⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5670 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z6823,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z704 u80 80),Z4255,(R (R Z7436 u80 80) u88 88),(R Z704 u80 80)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z4994 u100 100),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R Z2346 u125 125),Z5845,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,(R Z6917 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z7065,(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4506 u100 100),Z7747,(R (R u84 Z1021 84) u88 88)⟩,⟨Z1830,Z5335,Z1830,Z1830⟩,⟨Z2623,Z6430,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z325 71),Z3809,Z7160,(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),Z4687,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),Z5479,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6750,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z545,(R Z4036 u12 12),(R Z7294 u80 80),Z545⟩,⟨(R u84 Z1428 84),(R Z4866 u12 12),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2212 u44 44),(R Z5693 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3107 108),Z6851,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z749 71),Z4288,(R Z7471 u80 80),(R u71 Z749 71)⟩,⟨Z1659,Z5038,Z1659,Z1659⟩,⟨Z2423,Z5998,Z2423,Z2423⟩,⟨Z3454,(R Z6941 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,Z7095,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1062,Z4554,Z7800,Z1062⟩,⟨Z1897,Z5375,Z1897,Z1897⟩,⟨Z2652,Z6594,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z395 1),Z3860,(R (R Z7191 u80 80) u88 88),(R u1 Z395 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4744 u12 12),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5525 u100 100),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2910 120),Z6771,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z620,Z4091,Z7336,Z620⟩,⟨Z1476,(R Z4896 u12 12),Z1476,Z1476⟩,⟨(R u108 Z2269 108),Z5741,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6876,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4328,Z7550,(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5213,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,Z6082,Z2449,Z2449⟩,⟨Z3503,(R Z6984 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,Z7029,(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z4400,(R Z7641 u88 88),(R u84 Z906 84)⟩,⟨(R Z1761 u100 100),Z5269,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2535 121),Z6198,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z3738,(R Z7122 u88 88),Z267⟩,⟨(R (R Z1125 u88 88) u118 118),Z4614,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5413,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2694,(R Z6716 u80 80),Z2694,Z2694⟩⟩,⟨⟨Z469,(R Z3976 u12 12),Z7233,Z469⟩,⟨Z1368,(R Z4802 u12 12),Z1368,Z1368⟩,⟨(R u121 Z2112 121),(R Z5655 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),Z6808,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4214,(R Z7402 u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z4957,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5809,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,Z6903,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7051,Z35⟩,⟨(R u84 Z1000 84),(R Z4482 u100 100),(R Z7707 u88 88),(R u84 Z1000 84)⟩,⟨Z1808,Z5305,Z1808,Z1808⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6338 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3783,Z7145,(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z4654,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1974 u118 118),Z5459,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2757,(R Z6737 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z517 u12 12),(R Z4014 u12 12),Z7270,(R Z517 u12 12)⟩,⟨Z1391,(R (R Z4845 u12 12) u100 100),Z1391,Z1391⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5675 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z6832 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4267 u100 100),(R Z7445 u80 80),(R u7 Z713 7)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z4998 u100 100),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u126 Z2382 126),Z5864,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R Z6921 u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R Z7074 u80 80),(R u65 Z67 65)⟩,⟨Z1028,Z4516,Z7752,Z1028⟩,⟨(R Z1839 u44 44),(R Z5354 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2633,(R Z6506 u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z329 71),Z3824,Z7165,(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),Z4702,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2012 71),Z5488,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2854 120),Z6754,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z580,(R Z4044 u12 12),(R Z7298 u80 80),Z580⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z4874 u12 12),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u108 Z2219 108),(R Z5700 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3206 126),Z6858,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4295,(R Z7481 u80 80),(R (R Z780 u8 8) u12 12)⟩,⟨(R u1 Z1672 1),Z5049,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,Z6018,Z2428,Z2428⟩,⟨Z3470,Z6957,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3691,Z7099,(R (R Z163 u8 8) u12 12)⟩,⟨Z1073,Z4560,Z7815,Z1073⟩,⟨Z1902,Z5385,Z1902,Z1902⟩,⟨Z2658,Z6618,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z402 1),Z3864,(R Z7195 u80 80),(R u1 Z402 1)⟩,⟨Z1326,(R Z4749 u12 12),Z1326,Z1326⟩,⟨(R u120 Z2059 120),(R Z5530 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u120 (R Z2929 u88 88) 120) u128 128),(R Z6779 u80 80),(R (R u120 (R Z2929 u88 88) 120) u128 128),(R (R u120 (R Z2929 u88 88) 120) u128 128)⟩⟩,⟨⟨Z632,Z4098,(R Z7346 u88 88),Z632⟩,⟨Z1484,Z4930,Z1484,Z1484⟩,⟨(R u108 Z2275 108),Z5759,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3321,(R Z6886 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),Z4344,Z7571,(R u65 Z853 65)⟩,⟨Z1715,(R Z5223 u100 100),Z1715,Z1715⟩,⟨(R u64 Z2464 64),(R Z6110 u80 80),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3519,Z6993,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R Z7038 u80 80),(R u65 Z23 65)⟩,⟨Z928,Z4408,Z7650,Z928⟩,⟨Z1765,Z5273,Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z6222,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z271 u8 8),Z3752,(R Z7127 u88 88),(R Z271 u8 8)⟩,⟨Z1129,Z4623,Z1129,Z1129⟩,⟨Z1951,Z5429,Z1951,Z1951⟩,⟨(R u84 Z2701 84),(R Z6720 u88 88),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z480,(R Z3986 u12 12),Z7249,Z480⟩,⟨Z1373,(R Z4809 u12 12),Z1373,Z1373⟩,⟨(R u121 Z2121 121),(R Z5659 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6812,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z686,Z4226,(R Z7416 u80 80),Z686⟩,⟨(R Z1574 u32 32),(R Z4967 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2325,Z5821,Z2325,Z2325⟩,⟨Z3382,Z6907,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3611,Z7056,(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R Z4488 u100 100),(R Z7720 u88 88),(R u84 Z1010 84)⟩,⟨(R Z1816 u100 100),Z5318,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2602,(R Z6358 u88 88),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z316 7),Z3789,Z7150,(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z4666,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z5468,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6741,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z523,(R Z4020 u12 12),Z7275,Z523⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z4852 u12 12),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R u108 Z2175 108),(R Z5681 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6841,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4278,(R Z7454 u80 80),(R u7 Z720 7)⟩,⟨(R u127 Z1595 127),Z5014,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2390 126),Z5966,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z6925,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R Z7079 u80 80),(R u65 Z71 65)⟩,⟨Z1044,Z4531,Z7760,Z1044⟩,⟨Z1876,(R Z5358 u100 100),Z1876,Z1876⟩,⟨Z2642,(R Z6526 u88 88),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z333 71),Z3835,Z7176,(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z4715,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),Z5497,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2858 120),Z6759,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u108 Z587 108),Z4060,(R Z7304 u80 80),(R u108 Z587 108)⟩,⟨Z1447,(R Z4883 u12 12),Z1447,Z1447⟩,⟨(R u108 Z2223 108),Z5715,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3255 127),Z6863,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z811,Z4305,Z7510,Z811⟩,⟨Z1680,Z5201,Z1680,Z1680⟩,⟨(R u127 Z2433 127),Z6034,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3475,Z6965,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3710,Z7104,(R Z189 u100 100)⟩,⟨Z1077,Z4567,Z7830,Z1077⟩,⟨Z1911,Z5392,Z1911,Z1911⟩,⟨Z2662,Z6634,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z424 65),Z3881,Z7202,(R u65 Z424 65)⟩,⟨Z1337,(R Z4778 u12 12),Z1337,Z1337⟩,⟨(R u120 Z2072 120),Z5549,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2941 57),(R Z6785 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z646,Z4108,Z7355,Z646⟩,⟨(R Z1496 u125 125),(R Z4940 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2284 108),Z5770,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3327,(R Z6890 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z871,Z4363,Z7590,Z871⟩,⟨Z1726,(R Z5247 u100 100),Z1726,Z1726⟩,⟨Z2482,(R Z6126 u88 88),Z2482,Z2482⟩,⟨Z3527,Z7002,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39803 ok39803)
