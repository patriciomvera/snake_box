import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s22826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (node (lf 30239992635415) (lf 936831191234068502) (lf 30239992635415) (lf 30239992635415)) (lf 6241820701) (lf 3211543)) (node (node (lf 46731190509573) (lf 7852343308) (lf 46731190509573) (lf 46731190509573)) (node (lf 1441187618913386528) (lf 130854232637466) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7986798631) (lf 3195211)) (node (node (lf 85837127663781805736280076) (lf 828759097586614280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829040083011) (lf 101166881308714) (lf 58829040083011) (lf 58829040083011)) (lf 62129856929895) (lf 327687)) (node (node (lf 32438747504683) (lf 5905924108) (lf 32438747504683) (lf 32438747504683)) (lf 102762974726248130400632900) (lf 2039929) (lf 136350985551916))) (node (node (node (lf 73735) (lf 128658162139236) (lf 73735) (lf 73735)) (node (lf 106115288719513) (lf 855766397539041302) (lf 106115288719513) (lf 106115288719513)) (lf 52232909938767) (lf 3162407)) (node (node (lf 84023517546408279781031942) (lf 855780694075883568) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1613893) (lf 855785095008075808) (lf 1613893) (lf 1613893)) (lf 8121016393) (lf 3391835)) (node (node (lf 35736342732825) (lf 999873890375893000) (lf 35736342732825) (lf 35736342732825)) (node (lf 100344827939109294114897932) (lf 130849266286634) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7583965233) (lf 126454038577176)) (node (node (lf 59926403964941) (lf 675621309711040532) (lf 59926403964941) (lf 59926403964941)) (lf 103367511432038939215151174) (lf 16040845503) (lf 112162668904506))) (node (node (node (lf 24740957921293) (lf 7822194189957278826520) (lf 24740957921293) (lf 24740957921293)) (node (lf 12752216242) (lf 90162772344858) (lf 12752216242) (lf 12752216242)) (lf 123710025212113) (lf 3178801)) (node (node (lf 48930482233353) (lf 675614713715015688) (lf 48930482233353) (lf 48930482233353)) (node (lf 56629748359235) (lf 792723697592254500) (lf 56629748359235) (lf 56629748359235)) (lf 61030076604459) (lf 3441003)) (node (node (lf 2617548835) (lf 91262015455244) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 12348751946) (lf 7449862223) (lf 7449862223)) (lf 974947) (lf 126454307012636)) (node (node (lf 7449468971) (lf 6493974571253223391252) (lf 7449468971) (lf 7449468971)) (lf 53332287348761) (lf 3195139) (lf 126456722931776))) (node (node (node (lf 1140957193) (lf 8265096218100487585864) (lf 1140957193) (lf 1140957193)) (node (lf 96111964126363120197550110) (lf 12348375066) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15772475619) (lf 3277119)) (node (node (lf 50031738724379) (lf 7010501413119470108680) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964745) (lf 828759099599880230) (lf 48933166964745) (lf 48933166964745)) (lf 7584194637) (lf 3408249)) (node (node (lf 88859811084653856798556166) (lf 87966836064268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353741) (lf 1071971067906097226) (lf 132506252353741) (lf 132506252353741)) (lf 2023543) (lf 15704342568)) (node (node (lf 131954281685164) (lf 101165002473492) (lf 131954281685164) (lf 131954281685164)) (lf 104576584825608357357961242) (lf 3178765) (lf 123158993305676)))) (node (node (node (node (lf 548871) (lf 123159932829786) (lf 548871) (lf 548871)) (node (lf 105015777091735) (lf 738672807227195414) (lf 105015777091735) (lf 105015777091735)) (lf 14832853197) (lf 3162395)) (node (node (lf 10537345173) (lf 12348989466) (lf 10537345173) (lf 10537345173)) (node (lf 106115288670369) (lf 108857557303322) (lf 106115288670369) (lf 106115288670369)) (lf 131407143297191) (lf 3457359)) (node (node (lf 14765260957) (lf 999900281473581064) (lf 14765260957) (lf 14765260957)) (node (lf 12175256455500821782594) (lf 96761989693482) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 110620845065368920025317422) (lf 85772107743256)) (node (node (lf 58827831861283) (lf 107764488110092) (lf 58827831861283) (lf 58827831861283)) (lf 121510330785989) (lf 140754200477880) (lf 112162400469046))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (node (lf 16711688377) (lf 1071939182068842518) (lf 16711688377) (lf 16711688377)) (lf 15101321431) (lf 3309863)) (node (node (lf 117659959230615) (lf 104461859635262) (lf 117659959230615) (lf 117659959230615)) (node (lf 55531042054213) (lf 999900283084193824) (lf 55531042054213) (lf 55531042054213)) (lf 7584129065) (lf 3211615)) (node (node (lf 53330676293657) (lf 81366679191564) (lf 53330676293657) (lf 53330676293657)) (node (lf 129756332400836) (lf 855780691190202416) (lf 129756332400836) (lf 129756332400836)) (lf 141303419363505) (lf 10469310492)) (node (node (lf 90673421238059478307651596) (lf 675621312932266004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 122609976631495) (lf 140753462083774) (lf 123157785346106))) (node (node (node (lf 42334217805837) (lf 8265060162915189489688) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124077) (lf 90164919828506) (lf 4094124077) (lf 4094124077)) (lf 141302345375905) (lf 3408183)) (node (node (lf 88520954929289) (lf 738665108095582216) (lf 88520954929289) (lf 88520954929289)) (node (lf 56630687948871) (lf 7010555471708161441828) (lf 56630687948871) (lf 56630687948871)) (lf 109412288176133265261412394) (lf 3285391)) (node (node (lf 6644097059) (lf 104457765601292) (lf 6644097059) (lf 6644097059)) (node (lf 53331750412365) (lf 936853181467017278) (lf 53331750412365) (lf 53331750412365)) (lf 811059) (lf 11543085096)) (node (node (lf 35737416605737) (lf 720657309206052884) (lf 35737416605737) (lf 35737416605737)) (lf 66526963769429) (lf 3318163) (lf 112163608428616))) (node (node (node (lf 2214731785) (lf 9150593976835685220424) (lf 2214731785) (lf 2214731785)) (node (lf 106115691405495) (lf 5905924122) (lf 106115691405495) (lf 106115691405495)) (lf 107598678076771388835266596) (lf 3408193)) (node (node (lf 10404368998033204142098) (lf 7010510420318724866056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 48933703852041) (lf 891813892429758502) (lf 48933703852041) (lf 48933703852041)) (lf 7315497005) (lf 3539321)) (node (node (lf 1884327) (lf 90164919828492) (lf 1884327) (lf 1884327)) (lf 131956429430988) (lf 7986798647) (lf 102266124582956)) (node (node (lf 3959873587) (lf 882786895791685652) (lf 3959873587) (lf 3959873587)) (lf 14899970267) (lf 3293453) (lf 131955086458956)))) (node (node (node (node (lf 872488965) (lf 131956025983066) (lf 872488965) (lf 872488965)) (node (lf 135802505322647) (lf 747680006481952790) (lf 135802505322647) (lf 135802505322647)) (lf 15101304989) (lf 3293467)) (node (node (lf 116558702772373) (lf 87969185218592) (lf 116558702772373) (lf 116558702772373)) (node (lf 869299194036617376) (lf 114355115524122) (lf 869299194036617376) (lf 869299194036617376)) (lf 1108012517094375590) (lf 3391829)) (node (node (lf 4228128799) (lf 7305793433487435923464) (lf 4228128799) (lf 4228128799)) (node (lf 44535388921925) (lf 12348751914) (lf 44535388921925) (lf 44535388921925)) (lf 16175194347) (lf 102264782405656)) (node (node (lf 1417261) (lf 104459510726668) (lf 1417261) (lf 1417261)) (lf 120960574963860) (lf 1007675) (lf 123157516910646))) (node (node (node (lf 79791760533807327459983364) (lf 136355548954736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638710399003) (lf 792721498568917018) (lf 34638710399003) (lf 34638710399003)) (lf 53332690018385) (lf 3260715)) (node (node (lf 13745439023113) (lf 720650709317550088) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377215173) (lf 936836688792600608) (lf 125908377215173) (lf 125908377215173)) (lf 8121098313) (lf 3440993)) (node (node (lf 123705863938201) (lf 81369766199308) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436465227) (lf 999895880608333872) (lf 5436465227) (lf 5436465227)) (lf 1153054011731837136) (lf 105563585773596)) (node (node (lf 15839133869) (lf 81366679240724) (lf 15839133869) (lf 15839133869)) (lf 1108007568553951382) (lf 2105537) (lf 131953878499386))) (node (node (node (lf 9887797121271134814221) (lf 1053928081825529884) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 4094009373) (lf 855775192826560538) (lf 4094009373) (lf 4094009373)) (lf 1153045214564843680) (lf 3391803)) (node (node (lf 101715631349909) (lf 855758700152045576) (lf 101715631349909) (lf 101715631349909)) (node (lf 14362935495) (lf 855774094120435748) (lf 14362935495) (lf 14362935495)) (lf 15839617250) (lf 3482023)) (node (node (lf 55528357404677) (lf 114354578210828) (lf 55528357404677) (lf 55528357404677)) (node (lf 53331750395977) (lf 936856480001900612) (lf 53331750395977) (lf 53331750395977)) (lf 2023603) (lf 13422362664)) (node (node (lf 62126769446953) (lf 747678906970325012) (lf 62126769446953) (lf 62126769446953)) (lf 66526963769417) (lf 3514795) (lf 125357748158536))) (node (node (node (lf 5436219409) (lf 8855491109851092566092) (lf 5436219409) (lf 5436219409)) (node (lf 105565935583414) (lf 96761989693466) (lf 105565935583414) (lf 105565935583414)) (lf 129757741858980) (lf 3547567)) (node (node (lf 18143888236565) (lf 747672310840082440) (lf 18143888236565) (lf 18143888236565)) (node (lf 110514274869385) (lf 891803990651093030) (lf 110514274869385) (lf 110514274869385)) (lf 15906726061) (lf 3391869)) (node (node (lf 2751782949) (lf 855775192826560524) (lf 2751782949) (lf 2751782949)) (lf 6107603027) (lf 16712130775) (lf 116559775957036)) (node (node (lf 1532083) (lf 720658405899059222) (lf 1532083) (lf 1532083)) (lf 6510321755) (lf 3260687) (lf 123159530176596)))) (node (node (node (node (lf 1409392645) (lf 128657893703776) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 82469278007318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8265136760400524181660) (lf 3211553)) (node (node (lf 30238650343447) (lf 96764875374634) (lf 30238650343447) (lf 30238650343447)) (node (lf 1153027619828400288) (lf 792721498568998944) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 6913040425) (lf 3359063)) (node (node (lf 4228112407) (lf 936823494653067272) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 1071965570347876394) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 116558433779736)) (node (node (lf 59926672416811) (lf 5906186252) (lf 59926672416811) (lf 59926672416811)) (lf 1761367) (lf 1941725) (lf 131953610063926))) (node (node (node (lf 1245321) (lf 8633778871607937433624) (lf 1245321) (lf 1245321)) (node (lf 94905178124558541550665770) (lf 87965896540186) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12986944728738600517712) (lf 3391789)) (node (node (lf 48929945346057) (lf 5903624711100845686792) (lf 48929945346057) (lf 48929945346057)) (node (lf 125358554284229) (lf 747687700915863588) (lf 125358554284229) (lf 125358554284229)) (lf 1925227) (lf 3424613)) (node (node (lf 123156108116120) (lf 82468338319372) (lf 123156108116120) (lf 123156108116120)) (node (lf 5302214727) (lf 107764488159300) (lf 5302214727) (lf 5302214727)) (lf 1153054011731607728) (lf 117658213859356)) (node (node (lf 4228259887) (lf 81368826724372) (lf 4228259887) (lf 4228259887)) (lf 66526426882133) (lf 17248952545) (lf 116561118134336))) (node (node (node (lf 647185) (lf 8265096202707324796972) (lf 647185) (lf 647185)) (node (lf 35738356244511) (lf 936839987327189018) (lf 35738356244511) (lf 35738356244511)) (lf 7181492323) (lf 3522875)) (node (node (lf 828750302635278472) (lf 720650709988802568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4899528773) (lf 855775192826593318) (lf 4899528773) (lf 4899528773)) (lf 7315742821) (lf 3473779)) (node (node (lf 15302230181) (lf 101165807435788) (lf 15302230181) (lf 15302230181)) (node (lf 101553901283135817486237712) (lf 108857557336134) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 135255098540210) (lf 14630469672)) (node (node (lf 132504104607917) (lf 81368826855444) (lf 132504104607917) (lf 132504104607917)) (lf 51133398212635) (lf 3227913) (lf 136352864600136))) (node (node (node (lf 5570256915) (lf 9150593984532266614870) (lf 5570256915) (lf 5570256915)) (node (lf 35738221944865) (lf 108863999754266) (lf 35738221944865) (lf 35738221944865)) (lf 1892455) (lf 3227975)) (node (node (lf 33537051025421) (lf 101164196904968) (lf 33537051025421) (lf 33537051025421)) (node (lf 114362699792520) (lf 91265371291686) (lf 114362699792520) (lf 114362699792520)) (lf 15906676941) (lf 3506557)) (node (node (lf 26940786647049) (lf 12348375052) (lf 26940786647049) (lf 26940786647049)) (lf 14430150867) (lf 2023607) (lf 125355869110316)) (node (node (lf 12349489300) (lf 792716001010728982) (lf 12349489300) (lf 12349489300)) (lf 6510321749) (lf 3195157) (lf 131955623329876))))) (node (node (node (node (node (lf 155653) (lf 128657222615126) (lf 155653) (lf 155653)) (node (lf 34638307581975) (lf 720658406570197014) (lf 34638307581975) (lf 34638307581975)) (lf 6241755165) (lf 3227927)) (node (node (lf 10182728842672787832836) (lf 8254996492) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115691389105) (lf 104458571202586) (lf 106115691389105) (lf 106115691389105)) (lf 6912794663) (lf 3293515)) (node (node (lf 85837127663780156267462668) (lf 792708306174345224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 58829979623499) (lf 855780690384781354) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929839) (lf 12214255623)) (node (node (lf 32438613270563) (lf 855780690384781324) (lf 32438613270563) (lf 32438613270563)) (lf 102762974726248130400632852) (lf 1693419988264583256) (lf 102266795671606))) (node (node (node (lf 188423) (lf 131956697071716) (lf 188423) (lf 188423)) (node (lf 136902151184567) (lf 936831191234461718) (lf 136902151184567) (lf 136902151184567)) (lf 12913148743045081579550) (lf 3211559)) (node (node (lf 118209782161559) (lf 12348989514) (lf 118209782161559) (lf 118209782161559)) (node (lf 42336097181763) (lf 891813892027105312) (lf 42336097181763) (lf 42336097181763)) (lf 8121016361) (lf 3440987)) (node (node (lf 53328528777241) (lf 675621309442588684) (lf 53328528777241) (lf 53328528777241)) (node (lf 121510062301381) (lf 114355115524138) (lf 121510062301381) (lf 121510062301381)) (lf 13577312605488510795824) (lf 128653061865496)) (node (node (lf 26941055082509) (lf 5903633724897170210836) (lf 26941055082509) (lf 26941055082509)) (lf 103366625961301253300994070) (lf 140753999085790) (lf 116560715481146))) (node (node (node (lf 42334217707533) (lf 8264916047727113371672) (lf 42334217707533) (lf 42334217707533)) (node (lf 1556667) (lf 792723697592205338) (lf 1556667) (lf 1556667)) (lf 141302345490641) (lf 3211569)) (node (node (lf 88520954929301) (lf 7305586267904576503816) (lf 88520954929301) (lf 88520954929301)) (node (lf 56630151028807) (lf 101166075953188) (lf 56630151028807) (lf 56630151028807)) (lf 58830516477995) (lf 3457387)) (node (node (lf 2885984291) (lf 2818785292) (lf 2885984291) (lf 2885984291)) (node (lf 100949364644900102929465414) (lf 122058139484234) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974931) (lf 128653330300956)) (node (node (lf 4228243495) (lf 828750302298767380) (lf 4228243495) (lf 4228243495)) (lf 66526426882121) (lf 3227907) (lf 128655746220096))) (node (node (node (lf 2214731789) (lf 9150539933640156676168) (lf 2214731789) (lf 2214731789)) (node (lf 11732417495893935505438) (lf 104457765732378) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 128658297356515) (lf 3309887)) (node (node (lf 32437673615379) (lf 738665110645800968) (lf 32437673615379) (lf 32437673615379)) (node (lf 4899528713) (lf 7010555472807673069606) (lf 4899528713) (lf 4899528713)) (lf 7584194605) (lf 3424633)) (node (node (lf 88859811120685952419553286) (lf 90162772344844) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132506252353737) (lf 122052099637322) (lf 132506252353737) (lf 132506252353737)) (lf 8121147495) (lf 16107044904)) (node (node (lf 16107700401) (lf 101165002588180) (lf 16107700401) (lf 16107700401)) (lf 104576584825608357357895706) (lf 3195149) (lf 125358016593996)))) (node (node (node (node (lf 286739) (lf 125358956118106) (lf 286739) (lf 286739)) (node (lf 135802102669463) (lf 738672808166719510) (lf 135802102669463) (lf 135802102669463)) (lf 14832853149) (lf 3195163)) (node (node (lf 117108525703317) (lf 7852343322) (lf 117108525703317) (lf 117108525703317)) (node (lf 141300197695665) (lf 114354578604058) (lf 141300197695665) (lf 141300197695665)) (lf 1108016365720846534) (lf 3178833)) (node (node (lf 14765236372) (lf 1071957875511640072) (lf 14765236372) (lf 14765236372)) (node (lf 12175328513094859710530) (lf 936845484885409834) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 13503521126143666798638) (lf 10200875032)) (node (node (lf 10994736874783114616866) (lf 12348637196) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 121510330785941) (lf 16712122552) (lf 116560447045686))) (node (node (node (lf 22541666230281) (lf 136354877866086) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622809) (lf 936831191771381782) (lf 16711622809) (lf 16711622809)) (lf 14967070935) (lf 3162411)) (node (node (lf 14362787991) (lf 114357061681226) (lf 14362787991) (lf 14362787991)) (node (lf 55531042086981) (lf 855771895097180192) (lf 55531042086981) (lf 55531042086981)) (lf 8121000009) (lf 3244383)) (node (node (lf 87045020344130017658339344) (lf 855765297221763084) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129757137731789) (lf 891809488209231920) (lf 129757137731789) (lf 129757137731789)) (lf 132507191877809) (lf 94568469331996)) (node (node (lf 90673421238057828838834188) (lf 675621313871790100) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 135804653068487) (lf 2105593) (lf 125356808634426))) (node (node (node (lf 9887652997286160605188) (lf 8265096191712208519192) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094124061) (lf 91262283989018) (lf 4094124061) (lf 4094124061)) (lf 1153045214564942032) (lf 3424567)) (node (node (lf 101715631349911) (lf 747672307484540936) (lf 101715631349911) (lf 101715631349911)) (node (lf 98530627489893313900199942) (lf 792723699337134116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 109412288167125515646877738) (lf 3309935)) (node (node (lf 1351717) (lf 107756703137804) (lf 1351717) (lf 1351717)) (node (lf 62127843434573) (lf 104459510825022) (lf 62127843434573) (lf 62127843434573)) (lf 111830139851395718072385586) (lf 12214255656)) (node (node (lf 62125695672361) (lf 720657310145576980) (lf 62125695672361) (lf 62125695672361)) (lf 53332287332377) (lf 3350935) (lf 116561655005256))) (node (node (node (lf 3288473609) (lf 9150539935839179931724) (lf 3288473609) (lf 3288473609)) (node (lf 12953575611) (lf 130849266024474) (lf 12953575611) (lf 12953575611)) (lf 125909316706469) (lf 3440961)) (node (node (lf 10404369013426501156891) (lf 7231871349203642138632) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 5436416009) (lf 101166210433062) (lf 5436416009) (lf 5436416009)) (lf 16175177963) (lf 3187075)) (node (node (lf 15436529831) (lf 91262283989004) (lf 15436529831) (lf 15436529831)) (lf 131956429430984) (lf 7986667575) (lf 105564659515436)) (node (node (lf 3959840803) (lf 891794095046443028) (lf 3959840803) (lf 3959840803)) (lf 14765744338) (lf 3162383) (lf 136353133035596)))) (node (node (node (node (lf 1409359877) (lf 136354072559706) (lf 1409359877) (lf 1409359877)) (node (lf 7010591510958326464662) (lf 792716001010860054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832804045) (lf 3490077)) (node (node (lf 1237015) (lf 90167805820964) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119024) (lf 738678302637850656) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1108016365720617126) (lf 3424597)) (node (node (lf 2080595991) (lf 891787497976676360) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 104458571202602) (lf 44535388921869) (lf 44535388921869)) (lf 16175194343) (lf 105563317338136)) (node (node (lf 26941055131685) (lf 107757106135052) (lf 26941055131685) (lf 26941055131685)) (lf 117112082825364) (lf 14020074998952721350716) (lf 125356540198966))) (node (node (node (lf 79791760605864921497911300) (lf 702645107438092312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33539064422427) (lf 101165807435802) (lf 33539064422427) (lf 33539064422427)) (lf 53332690018337) (lf 3309867)) (node (node (lf 48929945346069) (lf 747672307484426248) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377247941) (lf 87966836408352) (lf 125908377247941) (lf 125908377247941)) (lf 8121098281) (lf 3473761)) (node (node (lf 123708011454621) (lf 82465117093900) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465223) (lf 1071953475720003632) (lf 5436465223) (lf 5436465223)) (lf 1153054011731837104) (lf 109961632350236)) (node (node (lf 15839109284) (lf 101165002080276) (lf 15839109284) (lf 15839109284)) (lf 1108003719927611542) (lf 17249018097) (lf 136351925076026))) (node (node (node (lf 9887797121271134789636) (lf 1035951066443415592) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1564735) (lf 882796790993436698) (lf 1564735) (lf 1564735)) (lf 1153045214430625952) (lf 3440955)) (node (node (lf 101715094446217) (lf 891787497707880456) (lf 101715094446217) (lf 101715094446217)) (node (lf 15436677319) (lf 90165859663908) (lf 15436677319) (lf 15436677319)) (lf 15973834978) (lf 3359091)) (node (node (lf 10773096719422698307588) (lf 5905793036) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 62128917192781) (lf 107758045708356) (lf 62128917192781) (lf 62128917192781)) (lf 1859795) (lf 13690830888)) (node (node (lf 91880723694654925561987088) (lf 792714901499232276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 66526963769369) (lf 3547567) (lf 126457259802696))) (node (node (node (lf 1543675923) (lf 8265105231896812109908) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 96762929217562) (lf 1581121) (lf 1581121)) (lf 125909249589412) (lf 3457347)) (node (node (lf 18143888236557) (lf 8191102041038283653128) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912455614601) (lf 7674737338654227218470) (lf 114912455614601) (lf 114912455614601)) (lf 16175177957) (lf 3416479)) (node (node (lf 26940786663433) (lf 891803990382395404) (lf 26940786663433) (lf 26940786663433)) (lf 5704933443) (lf 16712130743) (lf 117659287601196)) (node (node (lf 12550856883) (lf 738672804676976662) (lf 12550856883) (lf 12550856883)) (lf 6241869909) (lf 3293455) (lf 125358553464916)))) (node (node (node (node (lf 2483134469) (lf 131956428636256) (lf 2483134469) (lf 2483134469)) (node (lf 12953526455) (lf 7010555464011580047382) (lf 12953526455) (lf 12953526455)) (lf 1826911) (lf 3244321)) (node (node (lf 47832447000599) (lf 12348989482) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 101165807517728) (lf 4765294659) (lf 4765294659)) (lf 8121098343) (lf 3424599)) (node (node (lf 6375596055) (lf 74772696875016) (lf 6375596055) (lf 6375596055)) (node (lf 100344827939109294114947140) (lf 114354578604074) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856946225) (lf 119856968712216)) (node (node (lf 33538124898341) (lf 122052099522572) (lf 33538124898341) (lf 33538124898341)) (lf 52232775720983) (lf 17181802716) (lf 136351656640566))) (node (node (node (lf 13423018121) (lf 774702701744554008) (lf 13423018121) (lf 13423018121)) (node (lf 94905178124558541550665754) (lf 87966836064282) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12986944728738600517664) (lf 3440941)) (node (node (lf 18143619751945) (lf 666607516607741960) (lf 18143619751945) (lf 18143619751945)) (node (lf 125358554316997) (lf 7010510435711887654948) (lf 125358554316997) (lf 125358554316997)) (lf 59930565173323) (lf 3506533)) (node (node (lf 123158188531868) (lf 82469277843468) (lf 123158188531868) (lf 123158188531868)) (node (lf 6375989323) (lf 936856486981271620) (lf 6375989323) (lf 6375989323)) (lf 1153054011597390000) (lf 119857237147676)) (node (node (lf 7449485359) (lf 81369766248468) (lf 7449485359) (lf 7449485359)) (lf 48934106603545) (lf 17248952513) (lf 119859653066816))) (node (node (node (lf 385055) (lf 8855491092258906521644) (lf 385055) (lf 385055)) (node (lf 35738356211759) (lf 91265370996762) (lf 35738356211759) (lf 35738356211759)) (lf 6913024067) (lf 3162431)) (node (node (lf 32437673631771) (lf 828750301493461000) (lf 32437673631771) (lf 32437673631771)) (node (lf 48933703852103) (lf 891803990382428198) (lf 48933703852103) (lf 48933703852103)) (lf 7315742797) (lf 3506547)) (node (node (lf 30239321546787) (lf 855771894291628044) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553901350691461298454544) (lf 1071965570347909190) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 991349) (lf 15033172008)) (node (node (lf 12886352044) (lf 81369766379540) (lf 12886352044) (lf 12886352044)) (lf 52232909840411) (lf 3260681) (lf 116561923440716))) (node (node (node (lf 1220629) (lf 74774643032072) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702576) (lf 12348637210) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7986864231) (lf 3260743)) (node (node (lf 51129237069837) (lf 855758700152176648) (lf 51129237069837) (lf 51129237069837)) (node (lf 114362699776136) (lf 999890383050194982) (lf 114362699776136) (lf 114362699776136)) (lf 15906676909) (lf 3539325)) (node (node (lf 3288670245) (lf 104457765732364) (lf 3288670245) (lf 3288670245)) (lf 14698586323) (lf 16577781975) (lf 126455380754476)) (node (node (lf 11946721428) (lf 101165136298006) (lf 11946721428) (lf 11946721428)) (lf 6510321741) (lf 3227925) (lf 136353669906516))))) (node (node (node (node (node (lf 286725) (lf 131955757547606) (lf 286725) (lf 286725)) (node (lf 11437512784544503578646) (lf 720658408717680662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305051) (lf 3277079)) (node (node (lf 83418980732527781374738436) (lf 81371712798740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691389089) (lf 936853181466918938) (lf 106115691389089) (lf 106115691389089)) (lf 61029808136231) (lf 3457357)) (node (node (lf 121506840682645) (lf 7674638242969750470664) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 882802288551657514) (lf 58829979639883) (lf 58829979639883)) (lf 61030076833871) (lf 12482723847)) (node (node (lf 58827831877675) (lf 96761989693452) (lf 58827831877675) (lf 58827831877675)) (lf 102762974726246480931749908) (lf 17181909238) (lf 105565330604086))) (node (node (node (lf 319495) (lf 136354743648356) (lf 319495) (lf 319495)) (node (lf 136901614297241) (lf 82469278269462) (lf 136901614297241) (lf 136901614297241)) (lf 123710025195735) (lf 3227943)) (node (node (lf 12215058583) (lf 12349038666) (lf 12215058583) (lf 12215058583)) (node (lf 46734412128323) (lf 101165807779872) (lf 46734412128323) (lf 46734412128323)) (lf 8121098341) (lf 3473755)) (node (node (lf 53330676293661) (lf 81365605449740) (lf 53330676293661) (lf 53330676293661)) (node (lf 1062970472298815684) (lf 122052099637290) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 132507192107217) (lf 131951596797976)) (node (node (lf 59926672416781) (lf 675621310784782356) (lf 59926672416781) (lf 59926672416781)) (lf 103367511432038939215151126) (lf 140753999085758) (lf 117660227125306))) (node (node (node (lf 24740957888517) (lf 8633913979596758794264) (lf 24740957888517) (lf 24740957888517)) (node (lf 1532082) (lf 101166075904026) (lf 1532082) (lf 1532082)) (lf 123710025113761) (lf 3309873)) (node (node (lf 84122774184073) (lf 675614715862499336) (lf 84122774184073) (lf 84122774184073)) (node (lf 47834057990211) (lf 855774093314965540) (lf 47834057990211) (lf 47834057990211)) (lf 109412288176133265261609034) (lf 3506539)) (node (node (lf 2886000675) (lf 96760244682764) (lf 2886000675) (lf 2886000675)) (node (lf 1712209) (lf 882809985535868990) (lf 1712209) (lf 1712209)) (lf 974899) (lf 131951865233436)) (node (node (lf 7449468967) (lf 7010483405318030360596) (lf 7449468967) (lf 7449468967)) (lf 66526426882073) (lf 3260675) (lf 131954281152576))) (node (node (node (lf 3288473613) (lf 8265105225299742343240) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893667069982) (lf 4966400026) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1876069) (lf 3350935)) (node (node (lf 50031738740763) (lf 747672307753074696) (lf 50031738740763) (lf 50031738740763)) (node (lf 5973286981) (lf 7305703377987562766374) (lf 5973286981) (lf 5973286981)) (lf 7315693645) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 792723697592205324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329734856) (lf 1071971067906162768) (lf 123159329734856) (lf 123159329734856)) (lf 8121147479) (lf 16643981352)) (node (node (lf 131954281685164) (lf 855765298027413524) (lf 131954281685164) (lf 131954281685164)) (lf 104576584816600607743361050) (lf 3244301) (lf 126457528238156)))) (node (node (node (node (lf 548899) (lf 126458467762266) (lf 548899) (lf 548899)) (node (lf 105015642841239) (lf 828753600967917590) (lf 105015642841239) (lf 105015642841239)) (lf 15101305045) (lf 3244315)) (node (node (lf 14295441557) (lf 8254996506) (lf 14295441557) (lf 14295441557)) (node (lf 141300197695649) (lf 5906186266) (lf 141300197695649) (lf 141300197695649)) (lf 1108016365720846502) (lf 3342673)) (node (node (lf 2214846491) (lf 7305766411889671651336) (lf 2214846491) (lf 2214846491)) (node (lf 12175328519692063703115) (lf 12348637226) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 13503516619794991923246) (lf 94568200896536)) (node (node (lf 10994736881380318609451) (lf 12348751884) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 121510330671253) (lf 1007723) (lf 117659958689846))) (node (node (node (lf 40134926082057) (lf 131957099724906) (lf 40134926082057) (lf 40134926082057)) (node (lf 136902151184537) (lf 747685501624123418) (lf 136902151184537) (lf 136902151184537)) (lf 123160269373654) (lf 3195179)) (node (node (lf 1253401) (lf 122053643190346) (lf 1253401) (lf 1253401)) (node (lf 117111747322053) (lf 882793492861452320) (lf 117111747322053) (lf 117111747322053)) (lf 8120999977) (lf 3318163)) (node (node (lf 87046200935750735069642768) (lf 891794094777597964) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129757137707204) (lf 936845484885622832) (lf 129757137707204) (lf 129757137707204)) (lf 132507057660081) (lf 100066027552796)) (node (node (lf 130304007577765) (lf 720657306387431444) (lf 130304007577765) (lf 130304007577765)) (lf 122609976533143) (lf 2105585) (lf 126456320278586))) (node (node (node (lf 9887797112474236461060) (lf 8486511163792654336024) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4362575917) (lf 792724797103849498) (lf 4362575917) (lf 4362575917)) (lf 1013431976714698912) (lf 3522871)) (node (node (lf 101715094462601) (lf 74769609474056) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217785703672605851654) (lf 882806693040783396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857723322594) (lf 3342703)) (node (node (lf 55528357404707) (lf 108856348983308) (lf 55528357404707) (lf 55528357404707)) (node (lf 62127843434569) (lf 1071961172301398078) (lf 62127843434569) (lf 62127843434569)) (lf 2023651) (lf 12482723880)) (node (node (lf 62126769446957) (lf 747678904822841364) (lf 62126769446957) (lf 62126769446957)) (lf 66526426865737) (lf 3449251) (lf 119860189937736))) (node (node (node (lf 3288604689) (lf 9150593979034708475980) (lf 3288604689) (lf 3288604689)) (node (lf 12953575607) (lf 101166881308698) (lf 12953575607) (lf 12953575607)) (lf 130307497435301) (lf 3473729)) (node (node (lf 10404369013426501148690) (lf 7305658325498614562824) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 5973286921) (lf 7305766428382346068006) (lf 5973286921) (lf 5973286921)) (lf 15906726117) (lf 3219847)) (node (node (lf 26940786663461) (lf 792724797103849484) (lf 26940786663461) (lf 26940786663461)) (lf 1728595) (lf 2040055) (lf 109962706092076)) (node (node (lf 3959840787) (lf 936830091722833940) (lf 3959840787) (lf 3959840787)) (lf 14899962066) (lf 3211535) (lf 117661971955796)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925142) (lf 101165136429078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832803997) (lf 3522845)) (node (node (lf 17044108140563) (lf 91267317448742) (lf 17044108140563) (lf 17044108140563)) (node (lf 1153027620231119008) (lf 738678304785334304) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7584145509) (lf 3473749)) (node (node (lf 4228112411) (lf 8191246156226359771144) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 107757106135082) (lf 42336231399437) (lf 42336231399437)) (lf 16040943847) (lf 109961363914776)) (node (node (lf 33538393350187) (lf 108856617779212) (lf 33538393350187) (lf 33538393350187)) (lf 990909030104334484) (lf 2105581) (lf 126456051843126))) (node (node (node (lf 79791760605869319544422404) (lf 6715317487938654404632) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638576050203) (lf 855771894291628058) (lf 34638576050203) (lf 34638576050203)) (lf 53332689952801) (lf 3326251)) (node (node (lf 18143619768329) (lf 74769609359368) (lf 18143619768329) (lf 18143619768329)) (node (lf 116561924391109) (lf 999887084515311648) (lf 116561924391109) (lf 116561924391109)) (lf 7583899689) (lf 3490145)) (node (node (lf 123708011454617) (lf 82466190835724) (lf 123708011454617) (lf 123708011454617)) (node (lf 6376005711) (lf 104465953275966) (lf 6376005711) (lf 6376005711)) (lf 1085498367919390896) (lf 112160655638556)) (node (node (lf 3288719403) (lf 855765297221812244) (lf 3288719403) (lf 3288719403)) (lf 53332287348821) (lf 17249018081) (lf 109964048269376))) (node (node (node (lf 253969) (lf 8633995055385167888428) (lf 253969) (lf 253969)) (node (lf 35738356244535) (lf 891803990382395418) (lf 35738356244535) (lf 35738356244535)) (lf 1859683) (lf 3473723)) (node (node (lf 101715631349897) (lf 74771756957704) (lf 101715631349897) (lf 101715631349897)) (node (lf 15436792007) (lf 792724797103882278) (lf 15436792007) (lf 15436792007)) (lf 1941613) (lf 3391859)) (node (node (lf 88255274378863047984037892) (lf 747685501624123404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843418129) (lf 999906875724611652) (lf 62127843418129) (lf 62127843418129)) (lf 1859763) (lf 14227767336)) (node (node (lf 91882494582086001678942224) (lf 101165002211348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 66526426767385) (lf 3178761) (lf 128656283091016))) (node (node (node (lf 1812111379) (lf 9150548947436481200212) (lf 1812111379) (lf 1812111379)) (node (lf 35738356260913) (lf 104465953177626) (lf 35738356260913) (lf 35738356260913)) (lf 1062975421309026468) (lf 3162439)) (node (node (lf 15944730714125) (lf 8781397851398063046664) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912455598217) (lf 8781541983078813581350) (lf 114912455598217) (lf 114912455598217)) (lf 16175177933) (lf 3441021)) (node (node (lf 3288670247) (lf 91264431472652) (lf 3288670247) (lf 3288670247)) (lf 6107619411) (lf 2023655) (lf 119858310889516)) (node (node (lf 12416491669) (lf 747680004065935382) (lf 12416491669) (lf 12416491669)) (lf 6241869901) (lf 3326223) (lf 126458065109076)))) (node (node (node (node (lf 4630618117) (lf 136354475212896) (lf 4630618117) (lf 4630618117)) (node (lf 12416639129) (lf 792716002755739670) (lf 12416639129) (lf 12416639129)) (lf 53332690034775) (lf 3277089)) (node (node (lf 84022336846697872777953286) (lf 7852343338) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 87965896622112) (lf 5033746499) (lf 5033746499)) (lf 7584145481) (lf 3490135)) (node (node (lf 6375858207) (lf 999873890375778312) (lf 6375858207) (lf 6375858207)) (node (lf 100344827939109294114947084) (lf 5906186282) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584210993) (lf 123155503644696)) (node (node (lf 24741897609229) (lf 130849266286604) (lf 24741897609229) (lf 24741897609229)) (lf 48934106488855) (lf 17248936159) (lf 105565599039546))) (node (node (node (lf 1638537) (lf 864774695634141208) (lf 1638537) (lf 1638537)) (node (lf 94905178124558541550600218) (lf 1071944679626637338) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12986944728738600452128) (lf 3457325)) (node (node (lf 48930482233365) (lf 675614712641273864) (lf 48930482233365) (lf 48930482233365)) (node (lf 1630279) (lf 7305658340891777351716) (lf 1630279) (lf 1630279)) (lf 59930565173291) (lf 3359083)) (node (node (lf 123158188531864) (lf 87963077918732) (lf 123158188531864) (lf 123158188531864)) (node (lf 7449731147) (lf 108863999787078) (lf 7449731147) (lf 7449731147)) (lf 974965) (lf 123155772080156)) (node (node (lf 3154468903) (lf 6125039689778361270292) (lf 3154468903) (lf 3154468903)) (lf 53332287348809) (lf 17248821441) (lf 123158187999296))) (node (node (node (lf 647215) (lf 7084387493895012302902) (lf 647215) (lf 647215)) (node (lf 34638576148527) (lf 1071947978161569818) (lf 34638576148527) (lf 34638576148527)) (lf 15504023779) (lf 3211583)) (node (node (lf 50029859676187) (lf 720650712136286216) (lf 50029859676187) (lf 50029859676187)) (node (lf 5436416071) (lf 91264431505446) (lf 5436416071) (lf 5436416071)) (lf 7315742765) (lf 3252619)) (node (node (lf 56628540153895) (lf 891800691847462924) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085556937) (lf 114355115524170) (lf 123709085556937) (lf 123709085556937)) (lf 958565) (lf 15301640232)) (node (node (lf 131954281685164) (lf 792714903244111892) (lf 131954281685164) (lf 131954281685164)) (lf 50033349713947) (lf 3293449) (lf 117661435084876))) (node (node (node (lf 46731190509587) (lf 74775045685256) (lf 46731190509587) (lf 46731190509587)) (node (lf 1441187619047702560) (lf 114361557975066) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7449927751) (lf 3342663)) (node (node (lf 18143888187405) (lf 891787497708011528) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829174317131) (lf 1071947978161864742) (lf 58829174317131) (lf 58829174317131)) (lf 15906480301) (lf 3383707)) (node (node (lf 2751766537) (lf 107756703268876) (lf 2751766537) (lf 2751766537)) (lf 14698602707) (lf 16577781943) (lf 128654404042796)) (node (node (lf 12349374612) (lf 855766396733440022) (lf 12349374612) (lf 12349374612)) (lf 6510321693) (lf 3277077) (lf 119861129461846))))) (node (node (node (node (node (lf 548869) (lf 136353804124246) (lf 548869) (lf 548869)) (node (lf 105015777091751) (lf 738672805079711766) (lf 105015777091751) (lf 105015777091751)) (lf 14832853205) (lf 3293463)) (node (node (lf 10182981046450943836164) (lf 7852081178) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691323553) (lf 104459510726682) (lf 106115691323553) (lf 106115691323553)) (lf 131407143526599) (lf 3490125)) (node (node (lf 10738704532) (lf 101164197167112) (lf 10738704532) (lf 10738704532)) (node (lf 58829979607107) (lf 891809487940616234) (lf 58829979607107) (lf 58829979607107)) (lf 61030076833839) (lf 14227767303)) (node (node (lf 58827831894059) (lf 104465953177612) (lf 58827831894059) (lf 58827831894059)) (lf 102762974726248130400518164) (lf 140754200477880) (lf 109963377180726))) (node (node (node (lf 581639) (lf 128658296356966) (lf 581639) (lf 581639)) (node (lf 12953526425) (lf 999881586957172758) (lf 12953526425) (lf 12953526425)) (lf 15101321435) (lf 3260711)) (node (node (lf 14362542231) (lf 104461456982078) (lf 14362542231) (lf 14362542231)) (node (lf 46734412161093) (lf 101165807894560) (lf 46734412161093) (lf 46734412161093)) (lf 7584129097) (lf 3490139)) (node (node (lf 35736342700049) (lf 747678904554258444) (lf 35736342700049) (lf 35736342700049)) (node (lf 120960239378628) (lf 101166881521712) (lf 120960239378628) (lf 120960239378628)) (lf 132507192107185) (lf 136349643374616)) (node (node (lf 90673421238059478307651620) (lf 7010438369321756573716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 103367511432038389123694614) (lf 140753998954686) (lf 119859250413626))) (node (node (node (lf 42334217674757) (lf 8265042148516679974936) (lf 42334217674757) (lf 42334217674757)) (node (lf 4362575931) (lf 855774093314916378) (lf 4362575931) (lf 4362575931)) (lf 123709890896033) (lf 3359031)) (node (node (lf 101715094462613) (lf 720650709317664776) (lf 101715094462613) (lf 101715094462613)) (node (lf 56630151012419) (lf 90164919877668) (lf 56630151012419) (lf 56630151012419)) (lf 109412288176133265261609002) (lf 3244399)) (node (node (lf 3422871587) (lf 12348243980) (lf 3422871587) (lf 3422871587)) (node (lf 44535523156041) (lf 891817184790626366) (lf 44535523156041) (lf 44535523156041)) (lf 811091) (lf 136349911810076)) (node (node (lf 1450033) (lf 7305631310497920057364) (lf 1450033) (lf 1450033)) (lf 53332287332425) (lf 3293443) (lf 136352327729216))) (node (node (node (lf 5435957261) (lf 9150548940839411433544) (lf 5435957261) (lf 5435957261)) (node (lf 11732412989545260630046) (lf 114354578341914) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7315693637) (lf 3375425)) (node (node (lf 10404224882845128286226) (lf 828753600028393480) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4899512329) (lf 792724798848761894) (lf 4899512329) (lf 4899512329)) (lf 7315693613) (lf 3506553)) (node (node (lf 1491111) (lf 855774093314916364) (lf 1491111) (lf 1491111)) (lf 131955422757064) (lf 8121147447) (lf 100067101294636)) (node (node (lf 1466419) (lf 855765298966937620) (lf 1466419) (lf 1466419)) (lf 122060556427474) (lf 3260685) (lf 128656551526476)))) (node (node (node (node (lf 9518817198302440767492) (lf 128657491050586) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105015642742935) (lf 7010510428015306260502) (lf 105015642742935) (lf 105015642742935)) (lf 15101305037) (lf 3277083)) (node (node (lf 14295474325) (lf 87968782565408) (lf 14295474325) (lf 14295474325)) (node (lf 141300197630113) (lf 122052099522586) (lf 141300197630113) (lf 141300197630113)) (lf 1071983720075411622) (lf 3375445)) (node (node (lf 2214846487) (lf 855758700957646856) (lf 2214846487) (lf 2214846487)) (node (lf 1679437) (lf 114361557975082) (lf 1679437) (lf 1679437)) (lf 132507192090855) (lf 100065759117336)) (node (node (lf 10994736881380318601250) (lf 104458571202572) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 120960574963908) (lf 1007707) (lf 119858981978166))) (node (node (node (lf 79790579942186610048679940) (lf 136355146301546) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1531963) (lf 87963749056538) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3244331)) (node (node (lf 18143619768341) (lf 74768535617544) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840344261) (lf 891800692116209696) (lf 125907840344261) (lf 125907840344261)) (lf 6778593321) (lf 3408225)) (node (node (lf 106113677893785) (lf 81368826675212) (lf 106113677893785) (lf 106113677893785)) (node (lf 1062970472298815684) (lf 96762929430576) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 141303419117745) (lf 102265050841116)) (node (node (lf 11812577444) (lf 747678904554307604) (lf 11812577444) (lf 11812577444)) (lf 1108007568553951430) (lf 2105569) (lf 128655343566906))) (node (node (node (lf 9887797121270329483268) (lf 774704900767809564) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362575901) (lf 101166210138138) (lf 4362575901) (lf 4362575901)) (lf 1153045214564941984) (lf 3359035)) (node (node (lf 88520954912905) (lf 101164196773896) (lf 88520954912905) (lf 88520954912905)) (node (lf 127008023060679) (lf 101166076215332) (lf 127008023060679) (lf 127008023060679)) (lf 15973843179) (lf 3457393)) (node (node (lf 55528357437477) (lf 4966268940) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192783) (lf 936853182003937342) (lf 62128917192783) (lf 62128917192783)) (lf 2023635) (lf 12885426216)) (node (node (lf 35737416572945) (lf 7305658332095684329492) (lf 35737416572945) (lf 35737416572945)) (lf 66526426865689) (lf 3482023) (lf 123158724870216))) (node (node (node (lf 5436088337) (lf 9150611993433217990732) (lf 5436088337) (lf 5436088337)) (node (lf 12819325111) (lf 855780690384781338) (lf 12819325111) (lf 12819325111)) (lf 129757741859012) (lf 3522881)) (node (node (lf 1286173) (lf 747672309900558344) (lf 1286173) (lf 1286173)) (node (lf 114912455614661) (lf 855775193632063526) (lf 114912455614661) (lf 114912455614661)) (lf 15906726093) (lf 3375485)) (node (node (lf 22542605918217) (lf 101166210138124) (lf 22542605918217) (lf 22542605918217)) (lf 5839167571) (lf 16712130791) (lf 112161729380396)) (node (node (lf 1499315) (lf 81369766641684) (lf 1499315) (lf 1499315)) (lf 1810525) (lf 3244303) (lf 119860995244116)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (node (lf 9076626847213796245654) (lf 82468338483222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832738461) (lf 3178785)) (node (node (lf 30238247673875) (lf 91267720101926) (lf 30238247673875) (lf 30238247673875)) (node (lf 1153027620231053472) (lf 747685504040091680) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8121016421) (lf 3490133)) (node (node (lf 6375596059) (lf 8781541966586139164680) (lf 6375596059) (lf 6375596059)) (node (lf 59928551710733) (lf 107758045659178) (lf 59928551710733) (lf 59928551710733)) (lf 131957436268774) (lf 112160387203096)) (node (node (lf 26941055131661) (lf 114354578604044) (lf 26941055131661) (lf 26941055131661)) (lf 120960574849172) (lf 2105565) (lf 128655075131446))) (node (node (node (lf 79791760605869320014209030) (lf 8486204919017992585240) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32439015923739) (lf 891800691847462938) (lf 32439015923739) (lf 32439015923739)) (lf 53332287299617) (lf 3375405)) (node (node (lf 48930482233367) (lf 74771756843016) (lf 48930482233367) (lf 48930482233367)) (node (lf 125358017413317) (lf 1071944679626981408) (lf 125358017413317) (lf 125358017413317)) (lf 8120770601) (lf 3514795)) (node (node (lf 105563922071704) (lf 882787994900283404) (lf 105563922071704) (lf 105563922071704)) (node (lf 7449747535) (lf 104465953390654) (lf 7449747535) (lf 7449747535)) (lf 9445818464107209818288) (lf 116558702215196)) (node (node (lf 3288719399) (lf 891794094777647124) (lf 3288719399) (lf 3288719399)) (lf 48934106603593) (lf 17249018049) (lf 112163071557696))) (node (node (node (lf 385041) (lf 8855355984270085161004) (lf 385041) (lf 385041)) (node (lf 35738356244527) (lf 91264431472666) (lf 35738356244527) (lf 35738356244527)) (lf 7181475939) (lf 3506491)) (node (node (lf 828750302635278484) (lf 6125039683181291503624) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1646665) (lf 101166210170918) (lf 1646665) (lf 1646665)) (lf 7584194667) (lf 3424627)) (node (node (lf 15369347237) (lf 87963749056524) (lf 15369347237) (lf 15369347237)) (node (lf 62128917192777) (lf 1071964470836396100) (lf 62128917192777) (lf 62128917192777)) (lf 1728691) (lf 14362001448)) (node (node (lf 91882494649641645491159056) (lf 855765297221943316) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1794139) (lf 3211529) (lf 131954818023496))) (node (node (node (lf 1812127763) (lf 9150593983432754987092) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 107764488110106) (lf 35738356162593) (lf 35738356162593)) (lf 129757741613220) (lf 3211591)) (node (node (lf 51129237069845) (lf 792708304429465608) (lf 51129237069845) (lf 51129237069845)) (node (lf 936859236700815496) (lf 936839987327483942) (lf 936859236700815496) (lf 936859236700815496)) (lf 16175177901) (lf 3473789)) (node (node (lf 2751782921) (lf 96760244813836) (lf 2751782921) (lf 2751782921)) (lf 6107586627) (lf 2023639) (lf 123156845821996)) (node (node (lf 12349489316) (lf 82466190868502) (lf 12349489316) (lf 12349489316)) (lf 6241869853) (lf 3178773) (lf 128657088397396)))) (node (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (node (lf 16711622839) (lf 101165136691222) (lf 16711622839) (lf 16711622839)) (lf 53332690034767) (lf 3227941)) (node (node (lf 84023517438318590189256710) (lf 8254996522) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97322144410151951708749891) (lf 792721500313878560) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 7584145449) (lf 3359067)) (node (node (lf 1318945) (lf 1071931485487448072) (lf 1318945) (lf 1318945)) (node (lf 100344827939107644646129676) (lf 122052099522602) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129722499121) (lf 125354526933016)) (node (node (lf 33538124898317) (lf 122052099637260) (lf 33538124898317) (lf 33538124898317)) (lf 52232641372183) (lf 16577847487) (lf 109963645616186))) (node (node (node (lf 13423018121) (lf 1053925882802274328) (lf 13423018121) (lf 13423018121)) (node (lf 94905178115550791936065562) (lf 747687700647411738) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12986944727638820388896) (lf 3522861)) (node (node (lf 48929945329673) (lf 6124994647185017716744) (lf 48929945329673) (lf 48929945329673)) (node (lf 43435608825923) (lf 747687703063347236) (lf 43435608825923) (lf 43435608825923)) (lf 59930564976683) (lf 3391851)) (node (node (lf 1008911880453062808) (lf 90162369609740) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7449731143) (lf 114361557975114) (lf 7449731143) (lf 7449731143)) (lf 1007735) (lf 125354795368476)) (node (node (lf 4228243499) (lf 720657307058569236) (lf 4228243499) (lf 4228243499)) (lf 66526963769431) (lf 3162371) (lf 125357211287616))) (node (node (node (lf 9961593105864873607174) (lf 7896161336625625464904) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 34638576148511) (lf 96760244813850) (lf 34638576148511) (lf 34638576148511)) (lf 15772459235) (lf 3244351)) (node (node (lf 32437539397651) (lf 738665108498317320) (lf 32437539397651) (lf 32437539397651)) (node (lf 5973286983) (lf 1071947978161602598) (lf 5973286983) (lf 5973286983)) (lf 7584194661) (lf 3375481)) (node (node (lf 88858040197222780681601030) (lf 87965896540172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132505178579145) (lf 999913472794427466) (lf 132505178579145) (lf 132505178579145)) (lf 958549) (lf 15435874344)) (node (node (lf 16107577516) (lf 855785094202769428) (lf 16107577516) (lf 16107577516)) (lf 104576584825608357357961290) (lf 3326217) (lf 119860458373196))) (node (node (node (lf 46731190542357) (lf 91267317153804) (lf 46731190542357) (lf 46731190542357)) (node (lf 11806208975238779502624) (lf 12348751898) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7449927719) (lf 3162443)) (node (node (lf 85837127663781805736280084) (lf 74771757088776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50032947060803) (lf 936839987864404006) (lf 50032947060803) (lf 50032947060803)) (lf 1957999) (lf 10469212167)) (node (node (lf 3288670217) (lf 4966400012) (lf 3288670217) (lf 3288670217)) (lf 48933972254741) (lf 16577650871) (lf 131952938975276)) (node (node (lf 1499191) (lf 82468338352150) (lf 1499191) (lf 1499191)) (lf 6241820749) (lf 3162391) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p22826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8c31482a3022a0afc5738add12ea06e411a834d832e0d340c642bf822a00940e182bf12062c2450e8985046a051403b80610022063c317862d0dba1bb42e186030c4a17b400780a102ca017c32fc2c7073211e416a8b2a857f070c08a82bf046a196e0a28641831e0d3631686ed0cba099a15fc1c3022a285c47f817318d10a8e5778b2915062c4c4878a21131e00940db814502e601ac08980770022065c0c58bf70c5e18b431984790dba1bb435685c30bb217b432185e9001e00cc02f81d5009e0a8c15f834d168a2d1c5c78b4883af317c0eb862994ae2354538894f14ca00940e18173032e2fd20ebcc5f022a317408a81c303ae2c2450e8235028a01dc076c0ed093b183c0c741d78386009408a862904e621740b9806b185225fc00882650cbe196c36e86eb0bb21894320803302c612740eb485d822a23fc4628235186e01dc61580ec8c53070c08a862910ba05cc0358c2918ce2fca60ec6ed0cba099242ec8ff046a090c42e46298386045460e8bf300ee18a447f8c6980d6319e5ea8c6581722c72314c1c3004a045411a862897e7070c0128a17127208d45e3819717e6063260ec1c3022a05cc0e488ff118a08d403b8c1c98c713c40d84c618a2216b42d44c5f98be295c10189fe98bf045462b8c5d95ce2b745088975037208d403b8197183b03b40c6860f983a183a62bc115004a070c1018a1d118a285c49c817300d608d40a28011032e063c317862d0c661b7437686ad0bb217b432185e90066017c0ea804f05ae14641a6830f06ce288a331c6ad0cc530a60e18025022a30dc62b8bc68c532f1c0768c290c51316e2cb829298b3070c08a8235178e099c62bc6250dba197a62acb2702e6241a629caeb0406287a192c35f064931463758608989f01cc057809c989b0b3c1d94c05980a063a625c3dd07b22df22f8c5f100bd30be0128c2e8beb17d40274c49818a00e22fec6c90bf9311e077813697c72f8c02f4c45837a2f1a340c6ed0d012f9602f8be5013d310e10187829883080c5ea4c3f831e002c0734c3d8022013a61dcbfd0c5d2f2e5e5805e8bd717ac02f4c339866017a36ac6f30daa152a61cc02102de00540174c37846a098261ac0b500d205cc0db8bd485cf008400b82e700612fb621a835a97ab00845f686ad0c52057c005800517a92fb601085dd0c0e2fb25f1cbe302c530ce2f886618d921982618c19103b530be03b8113046a080c0738c2317ce18325ebc00f00be2f5c2e04c2d8d5a18ca615c66318531ab430845f58bea017a613c5ed00bd3036606808297ff2ffc0954c2597fa1792611c077013930861f88375083a0f82328c6f30ca1307e5f3861a983b1b243184c1b83ea06ca60cc18b182f012c31986ad0bd13056371866a9827164c37086f30de1160e2ad8371079e0fcc2c146a18de61a82608cbe70c5d1b8e37286e28be717cc02f46918de61a42607c08903f12e7e3158b9f03a52fd60a28bf5178d30362fc86ed0bad302e0648038981308240524c0781aa0a1409b4c0580be2f5c3164c038dd618aa600c6dd0c492ffe30d8bfd8dba17625fcc02502e62fe2327c6fd0c9d2fee3168be903a92fe6009802e8bc71bb42f14b7d8a96164c5be86d297ef00940a2816117eb062c5f9c62317e31bb43164be397c6189233ec02502c117d62f586eb0bc1172e33e805f0b9617d22f7c5ef00bd2fbe02f82cd0bde19e636e867882c305140b04bed805e000c04e4beb8096074c2f18be98dda190a322c64500bd2f9e36e860297cb180c5f1c6dd0bdd19162f88605013917262e486448bff1bac2ff46cf80be1b3c2ea4be1840e059a5efc6c90c1d2f465e8862097bb044c04e4bdb8dd618825ecc6ed0c152f5e37685ec97972f2c2f94bd5813a00bc5e9c5ff17a31bac2ea4bcf810618645e6c6ed0bf12f2e0af8bc98b9218a235fc6f30d7d2f1e0a2815e8d9f1bac2f545cf8b9e1b3a326c5ad0a2616922e9c2ad08260e3a2e8c5d30c99160e1c186970b0617443734bc58146085a5d4cba90c9d2f0e0f781f89773164c21e8bb90de12f062b98bbf843e16225dec5730b6e088c2c4466784fa081433386478dfa191a5ddc4390d222ee637986ae976f049413e4bb586f22ece20a808b07212ec6113808d03f12ebe2ad8582975b026c10246d78dae152a349c6e50d252eae35386b70cad1a7e37e869e97531bf436f45cd8b9a192c1024ba787422e9634786998dfa1a621e0c56b0782026c1d24ba3882613e41598324974316d42c245878b56161a5cfc6eb0c812e762b6858a97370eb42164b998dd6196a16dc5b10b350006003800300020ccc16d839d0596027c33d86058d9218125cbc0c9026d111e207832a86b315342a983b085bb001c00082dd0596111c1ac4b9581aa00e25c9c0c301212e4627e859a8ceb15b42c444478cea1bac34544438892111c2cd4441888611042cd4b8f85de0b4a5c6c2f500792e2e17982d280770bd401d4b8985e60b425c3c59304f61bc43798668970b159c1e98582970713f45c0c4170b352dfe1fa858f0606136c1ef85930d3e2df637e86ee96f7163c26d830309912de62c783f509d22dde0d38b758b2618f436886f696e7163c1fa830307c92dc61f883e096df156c2b283c50b052db62ad85670b052dae2c881e904aa091c11c4b6987e2163c20e837507bd2d9e27083fb0635) (ReplayFast.packedGroup 6 0x131e2c684c6898b163426243e38b1e0f8a1efc58f07bd11a62ae846882bf00940af42cd804e0b32165c02705950596012816482c700940b1409f8046027a04ec02301391b261a98b66870f157c1c343858abe0e121c1c55f070508e62c8823887cb163c1f243e18b1e0f8235cc58f16e108fe2c8823e847b164411e423b8b2208ea1c0c55f07011ade37286d68d371b9434d464b8dca192a344c6e50d7119fe37986888c731bcc31c45c38dba170a30fc6dd0c3d17ee36e85fa8bd71bac2f545bf8dd616fa338c6eb0cfd19be338866e8cb319c432c463f8ce218fa30ac6710c291ad635b86b48d4f1adc353469d8d6e1a7234bc6b70d2d1a1e35b86868c271adc30943438da20d0a14fc6d1053d1b0e36886c28d0b1b4434245c78dfa171a35ec6fd0d79199633286cc8d1b199434646ad8d5a1b2a30ec6c90c39170637685c08b271bec2c946d38df2164a344c6f10b2519ce37785928c871bdc2c9463d8dea164a2a5c6db0a9518ce36c854a8b8f1b4c2a543438d120d0a14fc673053d003e2e3800e8b8b171400745c38b86003a2e0c5c1001d16fe2df800e8c5b01a40108bfe84c308d408a81bf04c118ae010810d00d602ec0b9801301e22ffa310c0251889183e03b802317b918260868c868bf3163c61045ed8ae216220dcc0c7181104fe2d7859a80bf04fc0dc8aef16522a0c5898025036e05143078aab021a01b44c7819701e6062c31686330dda1ab42f685e900be012c008801d0032317c48745d9973e062a0b0c17300da04340a281b7004a01d405d80f11902004c5fc82790baa175c2ec86eb0dda1b742df86090c4218ac2fc861b001e321c0748161178e062c042812d08b60ddc11b856903320fe45be4611819a2cd2307cb13028a2a0c59481b7191227944c78065032e006407a8c18837304fc32181b914e2240c5738b09130a04540e18235028a01840c786330d5a184459381d3153e03cc6438c6913ba0674151c1f51595074e06580a4837306e430782a314ae23544a78a65147205cc0cb814503162fa40e942a38372045431e82a311fe25fc54e806b02e6004413b80f319022fac4ec81a3158e31e60fa8b0c97ff2ffc01742a38546029260bc1f512d118f60dc8add11de2a5c4ba823500d603cc0088197182d183e3078a6512fe23fc64489d918fa03d456e88ff00d6004c03a863c8c1f32240dc860f1372295c46a894f028a065c0c5862f0dba176463b80ad0149183e64481b9022a08d43078145031e18bc36e80a5015a032c63c4c8b917603d445b460f92ea27440cb807501ea063430780e69913030c0524c8780ea03c40734c8581822c72641c1f5158d320603580bb01e22ffc5fc4c7d817e2c7231ecc0d17f10b06368863c854705140dc8115046a0b040c7862d0dda197463e80c705462a9263ec235022a06e463e4c7f83ea2922312c0c115190b060dc8145046a063c31786dd0c4a17642e1802500ea30fc07888dd00d605cc0098161001e00cc23c82c105ae0b4c5574c7d8546272263dc60b025531e62ec890713c231de0358bf898eb0a342cd84f902b130de05f8af88c8704fc3218a7115ce2c240e18145130a307454f80f3187e01d44ee80c50149190e09f8c370c8631b45864c7382ea25fc4ec8a9d14ca03cc58e80bd18e3041c41946438372051460e8c71129e28e40cb818b0c5a1bb4321817503a531c60a281b918da262c5528065032e03cc6344c6f832e262a636c0cd014931ae63580f301e224ba635c95f01ea2722634c235031e18cc35685e9187e000c02541d3837201b413b81d2988f062c31686330dda1ab432185e903a6012c1398c4698cf065c0c98968987f045411a849d893a039a61bc1b915ba295c08a8235183a2a5c0368975032e03cc0c686330d5a17a43088c368c17187430c86c90dda18c43058c3e97d32fa43164c1d8192029260bcc17031904fe09f8c1d15de2ca45418b13144200940db8113028a30a4555806d131e065c079818b0c5a18cc37686ad0bda17a402f804b003a006462fcb4513ca2cd4069803f00760bc45a48333168d30a65ca8b34983b30745388ae71612287408a823503860514320c2030c8130766148c1d14ca285c4bf806517ea2a7413b80f318bb307c62bc0b71639307e08a8663183e04aa60ec1b9028a30744ff8939022a08d40328197031e18cc35685e90c22287c5ca8a0501e630de025800301cd30760a281b90232080c6198c37129e28e40cb8277031630743164c37840604640a28025037208d403b818f0c5e18b431986dd0dda1ab4312865d0c222f1c61b80e702da09dc54a895f154a03d40fa89c898672fcc1018119028a06e4615c2350c8130a60dc8add14ae28444ba8115046a01dc0cb818d0c661ab430880e701e603d454b89d11847033c01c4bf5972a2c325f9cb9514f5198e08a80250406308a314c62d0dda1974131460383ea2afa15fc1f513a1028615f80a10c0e198c13342bf884230cc13342a384ee098a0ebc1f513b904fe15181d7057e314c3148ae715ba23bc52b8a1112ea06e411a802100d6045403b8011032e0634317862d0c661b7437686ad0bb2180c2f6865d0bd2012c07780f301ea2a5c4e880d117e62bec5fa8273027e111457c8af701720ba40184bf58372098a5f9c06b004206e402f8421013e217605c8af88c53080c62b89fe857f)) (q (ReplayFast.packedGroup 6 0x6d60688136803707c41224017810e05140da805f04a6006c0358017111e22444af81970022062c2ec8343185a17a461e804b09c2100c07c82a28cdb0cd419b866d13352fe649780bf13312fde017801113152fb60a28bdb18062fa60af818f03fe17261178270802f006c0358087028a06d402f801717d202b4068898b032e00442e44be9828a27ac5f4898b037224e45f5c0b913312fa60a289eb01ee2f8e4b481f5131519b62d0899c85c30bb44cc40178036021c17080ad002e19b25eec3ad05a9005e05681b50196005c0cb892f1272266403a8c77022617542ff8bdb013e19f41cc839d08f20b544ca4017828a06d4365818b08f218bc5fe801685c3021c0a2801b00be27ac170898a93d701ac0da81970022311a336c145036a262c4f0819718ee30ec0c542e1850a1bb2164ca0501722aca0a1c0bf156503ee5588337066a2adc2d08ab4802f01ac63b8037002e27bc17482e113da2e3c4f5401780d631dc017801713d103de03581b50326050a00dc087028a06d402f825301ee006c447889112be065c03282c88037006c032866c803705140da825316e222dc43d887d032e062c2ec8343185a17a407d801b178f241c5cfc1f511c52dc605680388de71bcc3174b5989062d6254ac42f02792296059891a81ef03dc032895f0cdb22dc30fcb951315146e285891e81ef021c0a281b500be094c07b888f1122257c0cb82c9831617641a18c2d0bd2006c54a815503ea2a920aac95f18d6146c4e440f7828a00940da80f7116e065c365818b08f218bc6168be7180217a40af81ff01f63224462811300ee027c2f9839905920b5448940fb916e322c28d88ba8037062c317861f0de2006c07c80fb02aa137c151451f8cde164a07bcc2304a62e5407b851f18de19b237cc3630a7519b60a285d904e6196a07bc1450192262c0cb8343028a00940da818b01ee1762290c01901ea012a28fcb95028a04dc1398c6f0bb103de3178bf1185a2f9c2f489e1131603dc28dc01900950d0e0da8bfb031509d6277859a83ab148424189ed05e627aa07bc24f036a09f445188a513c2287c5a086690cda01d407b8113013e19fc613839b073a146c28f8342810f017c0438a9703aa1be413a469d87421a742a545f78bee020a37cc6f915d520fe025800503151be641f8b7113a206e437c8a1096e302f457c483f907e2d9e0698038909f01dc08685e50bc2179c5f38c510c3a0274073812b03fe08bc1398270907f01b44ba819701e6274403a80190096179437ec5fb01051bbe34f841f07bd07560438a9700be1bbc4778aeb03aa27440dc8a110dfa064c30146fd836a01b405a86030287050c00a85c9831630ec01741d5804201b40868897112a06d407880bb00ea004c017862d0baa175c2ed85dd04f231442f58bcd0c3a17240748085025a0dc41f9841f07be2bec34f85a10ce62bf428d819903a91bbe0438a9712ea03cc57586ef0df7034c08387288ddf2a5c4ba819700be1bbc0dc8a110dee1be605b8af88def20fc631883a8de3006c0a18c188ddf25d40cb810710a2318c4274087836a017c4ba819700ca021c24088ef02f22afc57581f5050a25d400889d101ea012c2f285e117ce300c0c6822f0c5609c2376c1370cb704f4208810a8c5707fc1048a110162183a043c97500ca065c04389d101ea006402585e517fa12044778c37005d12065ca8aea810f2bac4ba8603032e06d400d80868547164c337827c84eb05fc4774265805e2f4c30741538b5e15dc21485a2823b303401740878286062c317861f02a5017e02f81ff023a021c37641cf837e08d408a865a82c705bc151414981ea0862043c11d010e05245898b0d12fe2a7413b8a6501e6073c563816311fe18ac378416392fe2a7413b8a6501e6073c5638163142e03340fa8c72839f06dc0b680650036068c5f5416381e6019413b8c5c8293047402f81ff028a06dc0a4862f180205d40af414983161bbc0cb894e810f04740e7808702e62c345ca88fe810f017c08e81cf14ca25fc5898bf511fe2c340088065010e2f242ee803305da2c720a3c6870da5021e08a81b703fe057c0b1800b0292051c0a08ac70dee099413a86f10022019444e889f0df217542eb8c510bc62f34074804b009a06941fa8673010e0dc424085c684cb07fc378801100ca06dc08a86f90baa2e6413246f998fa00ba37bc0f50de307d44ec41cf823a06dc02f81ff028a1bc40e7894f032e062c3178c0102be05cc53d86f5972a23520e7c145036e1bbc3178631180219840af8173039e302c48741cf82e605b40a282610392073c60588b711c6315437281f519151bc608e8145036e017c0ff86f11506253c4ff81971866062c46a862f02e61bce60086208de305140db86ef0c5e18c4600866102be05cc3788c29121d1bc60db8235022a099a377c18f031608d40cb898e8ddb2ca4538811516121bae11a81bf0cb5189e313866104c919760c78bf10cb90d3605f8a8c843301d436d42138426154410c411d80be07fc52b8aef15ba2b9c11a81bf022a0d344ba40a1823a02822ecc1b50bb11b960df8c688dbb00945f142dd86660b7236dc1bf187d1b660128c588daf0cd45f646d1821e313a366c10f18691b2e0de8bf680670084019402f804200ba01ac021006900c60108030806f008401b44c98b1a1322265c58d0995) (q (ReplayFast.packedGroup 6 0x8bc138862b15d517662ea85d718a2178c07381810095117e143813b0842018400880bf157e117c240c5d70bc630c4025445f8062076c0d6844305d32bdc1748af8884303bc07980f5152e2744143813701a22baa00bc27911de25d4030801115ba295c0008aef037e08d4210834f0bc2012c0c8845f152e005c13981da88bf09e44778add15de25d403084210022295c1a785d50062178402682eb15ee0b5c187800106cf0d941b3852d0885108652b8aef022a2b7411a81bf04f223bc4ba80610022008400080f3152e1084017803105ae05f455f845f03b606440d6818d17e230b461385e9187a0c3c1a38af708860d9222fca5712ea00040798a9705122baa210c0f3152e03d44e88aef046a06fc2ea8c03173206340c881db083f09cc144826103fe3224629434f846a06fc6288c03069e002c0c7439b8b5a166a1a7c235022a039a13cca570002120454b827915d50d2e0f9824484f325d403180f315ba09e4577828303b6064401c80d3019a274450880190537213c025427984f22d9c4e8427981ea006403a8235022a039c37e860c83af13dc0d941a5835a13440b1c55503f105860448728823b14bc2cd40bd88c2134200bc10d18f500060008017164d02a60ff8620810f04b402685e30c31005e00080171619019600880f30c5900fe14f86328077117c2684017800229ec05e80ad010e05140db80a9032e062c6168065004a000400b810d01e62fec2f980f7003a241c59c803b167e0ccc59e82f1007d02f60008a7b010e05140db80a9032e062c61685e90c62187403280250002005c08680f317f604b42f980f700a20074217830f06922ce44838b3f05ea0d92054c0011315017e0608b40803f312450f400180be00045738a71161226140de801f153e03cc03180bf159602a448181d716420472054c98515ce06f45388a9f01e6018c05f8acb03ea26145388a9f01e6018c4ee8107003202a405e8b2e81532b9c0de810d028a01d401285f70bfe31445ed85bf0bd603a40b08163034a027c50e80cd015220e401f883502ba20dc2bb82cf0a2a124a0d2c399058a10845958b3117122cb42d083371665058e0ff8209013a28720b0c1bd106619f40668479058e2874595809f07320b5205fc19d0de1007e5848a71130a007c4818061002202fc4ee81b9143a044c0b1865f01722cba05fc11d017e2cba08ec17700d903de0088061183101b607a80750022018408e401f850a301c06a813d0822308c085400180be021c0db839b00da0004532894f028a065c0c5862f17fa007c4dc81b913fe03dc46a8173002202d401740f7836e29944a78145003e26e40cb806d02ea176407b81210de231fa07bc0d314ca253c0cb81f517fd007e03680fd003227aa000c001003e25fc07b80bb016a27640dc8a1681ef0044079889d113e05cc086806d0c5a00bc13c85d50bae176c62885e3179a1874025804d025a06941fd85930cb2020c4ec81b9142e01dc3668b6b01cd020e03a8082803f06dc0a2801f00222fea00fc1731102220c0b0892f037224e405a80f7182d0006000801f18ae285c0dc81d593b202f458e40b7841231b200fc175000225fc07988ff023e1bec4bf8833020e1bdc0d18c828003043403681b7004a0514000801f000602dc0ea819701e6006414d4343837224ba05bc01f016e02bc0018145021a01b40db80251332065c079829b803a062c24e863117e230b42c8823317be309c2f480e900a20fd40ba806d032e05140db818b185a17a402886f106860d2c270831b0d0a190c44281f51125007e0a281b717f6007c0eac939037224bc05e8998803f06dc0a28bfb016e2662000c175028a01b40db8025000207541a7801f05350d3e45b88c5003206e445d429b853606e40698939032e1bda14dc11f18d6041c1a780191272033441941d58002051408f81b717f622dc49c80cd037231ac6384001828a01b40db80250536107c000801f96ce051400f819700321b2c1a181d50079007e497801f171a264a20fc07700da22dc0cb80f30546062a000c00101a607d40d78c67107500060a2810d036e00941a78019003e265c4c9899900022654178803c869f047c635810d00da24bc4f6819703160d0c3188bf10c3a0d3c613429b80ee051408f81b7004a2fec45b8c0918d6107c497803d171a0bcc4c98999132a0dfc14d4c0981a6305c0a5819317ff06bc41d4bfb80da03cc4f5441f80ee0514086806d023e06dc63589eb132e24bc4cc8437083d27ae0cb8c188737021c0db839b14ca253c51c8145032e01940c5862f17fa2e5446a8173002200bc05689ea8737021c02f801712fe2a745ca88ff0736319450b81b9163f31f44ec49ef857213e4223439b972a23fc0b98065036e0e6c48f8a168737004401785d7179a17542ff8285004a044c03b809f0bd627bc58d8bcf13b2034409e8445163a0e6c58f4bcf81ea020a043ca57010e2b7232fc077037a0514012802f0baa17fc5ed85eb0b7e027c32f867c964302ec05a89dd03722872504c6050b8927be19b83351642168458f491f8196302248ec64f0ce522460fa8a08911f03044f7434f869e04b22fec0b71235107e5e7812c85470434317863117e22f9c5ef861d184e03a409683d7083e10bc48e85a1085a247c1cc833f013e244c1d688c485370a6c04285fd0b89005e0438175002d) (ReplayFast.packedGroup 6 0x5242ea817701d105264a7801102ee00ba071c003002a00040058a8302ee253c00881bd028a00dc620802f031e062c4ff85d5033a2f6c524862104aa29ec0a48a390c5a03f407141498512032c41e40e9837a05145ed8c030c42097c0c740e383ea26e203cc5770b5e10a42d340158006002c0bb8014803b00744c5406d927205244d4403f8512032c09b40158006002c0de8145004a005401f811500b6229c454898f002200bc2ea85d717b6300c2f18bcd0c4219f40c781ff0ad208dc06d80e3191201342df89e508b602141b982a50c66120c14f403f8002002c0018015037a05140128037031e164411a8237114e263c008802f0baa175c2ed8bdb0bd6178c5e6861d0c4219f40ff8569007e27946448aab01e60134096830f085e0d245a483690a5611fc5a6403f98a200fa01bc1bd004a18bc5f88bfd1802309c01780370cfa004416b82c308f20b4c4ca405d89de134201fc07501ea16fc074804d010a116c1638377054a00fa00ec14913c100560de8145002a288411a818f0c5e2ff40178011127100560de805d17aa080c59a8077002a2b444c7806d03ea279200ac1bd17aa080c0a28025002a30e42ea85ff17b617ac2df809f0cfa0e64162847905aa2d1a001c00b0002000c00e88d500f227fc05b8a7a80f306f40a2802502c2076c0f1819109ee062c3178be717e601e451c89b9090207fc3684481937228e41388245129e041c2aa80fd054713443a1427997e628e20b0c28314f5014646289070372082445d822f00ea127200ec1bd028a00740288155918a241c095c1b9041222ec117818f0c622f7c304891f11b901464838077037a05140128283116e021c46e80f300a1021e14180d301de06d4645405185460142039c087184d014603981da803b09e4240801d016e0144624810702560434552412b837a02fc0a28acf154a055430b812b04e6076c0d2874282ab300c0c5819103be1d0c0ac84eb0075014605b8050803b12040128145037a067c00e8051017e05540b08a1f00722b3c55280890e861714139812b0a422d022e2c1db03c606b417445218e8601dc01e81bd028a186c30c8be717e2183c04f818b02ba0e740c88741167a077c0ac846105e213ac2374161820e035c384415580721ca40b0810680a303cc552401d85062d9c0ed8c6b0322062c3188bf1185a187461385e902aa012c028812d003200741a489e9171a27b2240cb95050e06f40a28c2303b606440c58c2d0bd214844f0442181de03d409b80cf13c109e60de81450c3e09e44af810d189231ac4978075093a08bc4c5820985060824138434f89d60ba628884ce84f306f40a2819f1272262c03b828303b606440c5862f17ce183c0ff8b6718d6172424e419f821a044c50240eb837a051401285ef0be630046168be881a70a1c0de8145022601dc24e822f04e207fc3078601010f076c5f880738322062a001c00b00062a0c46a807313fe00e40668a7a80e7253c5f98a390222223444581bd028a009410180791372006407e86d100e6180430386050b8a178c5e68bf1179217c441f804d010a05940cf81a107fe0a941b9845b058e0a7c32140798072034c53d4017851229ea001c00b037a05140128001002e0ba402d835b010e21ec43e890f11ba08d436d86e5069e182c0c7800300f2067c0d085e1025a18c45f8804d07f62f7c61386730dde03aa043c421007a00e43088279144201dc555805b13ca00642fb8b4b0bfe027c1ce8b4705e60bc45a48b45086e0c640434421828a052461784211892278422fc0cd007110864d4803901a6287a1adc1bd028a03cc63588dd155608d40c7862f17ce198c6248a0485d306f40a280c305d2243c11a8115029230bc0c788bb118a18c4644866103fe099a174cc29028a05246178c0b05d1030e0de814501de03d4175890f191608d40c7862f0c622f9c3308663083e2314061813685d730a40de8145046a063c317863117ce198433182e9172e0a2420f89e085d3308c4d44017916e005c0058145131e1b6c617807512723124497411d966a051436d807513c1005e005811d116e06f40a28017131d09e60698b34823b22dc00581bd028a263c11a818f0c5e2f9c33189390192090c388405d822a044c510405b822a0434555401798d608d4624818f127218bc5f386628017000452b8add04f223bc4ba80170842016c54b805d0016070457e810d00c2004444b889505d217542eb85db18a2178c30e804b009a04b40c8819f034206041fd81e101ce03ac339852b00f21a7c57b843507bd002e56e800114ae09e44778975002e1084030805b152e0174008848100ba04342108061002200841748afd03b6064407b804b001617842f38c510bd618740748341067e04b41eb8afb15e210bc5cd884f142101761418aea80b7000452b8add04f223bc4ba80170842018400882870bb2047402d805d03822bf417485d50bae177c62885e30d1a012c0c8818103c2039c28c852b00ee2bdc50882eb01862a541ad411d80022b7413c8975002e17641438a5711de10840308011017e117c55f810509020472297c52f0a5a166a08ec03105d6076c0f18af7035a04722ecc28714ae23bc21080610022274403a860d00b6070457e85d905d300c40f1852b05d1183652b88ef13a2108403082870022076c0c8804b0bca17845f38c03031a)))) (q (q (ReplayFast.packedGroup 6 0x2a405fc0c1016a2892054c145037a08d40c786310cc2043450240a1955602d4510407380e602ec0a1407595620cd455a4073911e2722032c2350c52063a02bc273046a063c318866104c207fc052401780a200d40de8003015a000402b834d1372005c53d813701de07d44a780bf1491015e0008051006a06f400180ad0186015c0328075027a111422480a100e6287c644821101a2168a050c0ad026e03bc0dc80ed017207d405440758002000c01a80510186019402b80a1028a02b409b80ef00ea287c64481ff039e2cd2068c52b03c502860de8145015a04dc09e80ef088a112403a80ed1912082c2d3407580ee02e40684065837a0514143807480af0004001803500a2030c0568057050e04dc09e81050b5e01940398a1f1912029c1068211085202842d140d388c61562050c1f70b3606b429381e080e702e45a0406581860a1c056813701de06f40a28025037203b40898073050e02b409b80ef037a05140ed8065032203da02bc0ad01a6015c056813701de2cd40a28025022a003c36d8077167e028450f8335014e0eb45a1410d8406099a02bc1bd026e03bc08681f500ad04360de8145046a1b6c0c780770c5e30040768c8903fe05dc31040ed927202fc44840d594460cdc51440d3837a051403ac28900ea2cd2068c6db1695030e05680c3050e1bb2064c17701d5030e08b80ad05121bb2042ca23066a289a028c035037a05140018001010a002c46a88dd002a014446a40b7882a166a028c907037a22dc07980bf173d005646e810d11760054057805102c102a64cc80bf15a5028659a8b3f167a0ccc007408780ee080c05080ec810b000401a81bd028a000c056806d18462354042813701de22dc05f8bc6810b0a1c4878075846a197420f406f8852112a036c001000600d40368a7b0002000c056803500da01bc08b82870cb501be0568117050e04da036c0ad00da00e446a406d851206f40a280ad172a22ec09b80ef02c204ac45288c480af263c05f8ad080a724645ca8b3e806b000c00588ef006a2a5c0608af8806b002c477803500c225d201acaeb0002000c00588ef186e27444ba805301de015c57781b90069015e0df80bf0c05014e01f803590ba2842007c1bf046a3012005cb710007000c005800f11fe0076030897e801f002c001800f153a018c4bf400f97ea002e001800f00c2253c001800f00c201a402b800b0002257c00e8035131e262c14381b901a224e409b80ef01a500d60a28235031e18bc5f38c010cc624e464481ff0c4205bc5f1401d82ee24bc03a801d131e0a1c0098bed0baa0b8401a401d828a08d436d818f01de18bc5f3866300da00fc00e401f851e166a007c003001e23544a7806304f1003e001800b0002007c0078053116e018c46e89070372021c462405396ce308c0294019980202a2007c14500ae003c64588b700c623740698154801f003c00c805280b30164031806f132d01664af80671561014e4c580631549006600782870032032432d8b9680330a1c4c5842101a6287a007c14500b2015c0128283016e2e540f181db18d604740838519032213dc03a818b0c5e18d461685fb17ce1994061800f00c601bc49c89970c1e14ac0ae85091339003e2f4895f00ce00640298ab1010a003c1528b8d1559030e1748850806f016402b862f0d8e062c0c881e10a3214ac28d401f8006002c06a80c3006e06d400f88b700c6237200fcb67185e007a01bc0d50002000c01b80e99846241a01bcb670512034448788b7046a019c48c813d0486110c01b88448187035403d800b0006015c00080c306b622dc5b3898a818703bc06182eb01d2241a06ac00b028a000c02b80010292035408e80750db606d64c78063155504764e48063125d035600580010006015c0a480d50239045e59a81450039035600581450002000c02b814902c20a2406a865b022d058648782191175045e06a8116829331ac07780c3131603a60a2803f131e24e411a86631822063a041c6f3031d005645d80f111b9000e0058001000600540418b0d02ee0a0c53280e913b206e450b811300ee25fc008802f04ca17540ff8c51029217240734149850603bc07981b5153903a65328075002600bc2eb8bcd179e25fa041c003161a000c0058015000205dc5328b13022a070c6208a1712fe0044096808313b2031c05281ff01d1020e01785d7179a020a096c0ef01ea03cc4ec8a9d018e045e144813681d3320c0a08c3917a2057a00ac00314ca000447f8015161a0a0c05b8b6703b6285c4ec897f172a064400c80f505362a72071c1ef03ed00560018b13000223fc0058b0d14ca2d9c4ec897f003203d400a81db0322012c2f28be70cc6117c50b403789e213ac0f2401594ca2d9c4ec897f01ea09cc1448a9d0072307c0668a168007002c0008003002a00dc4a78177002200bc2ea8a7b037a0a0c5f6403782ee00dc08b810d037a038c0cf895f156a004401785d517b619f423c85a1156e12145ee8aae81c703a401b8113037a0a0c5f685d5005e00440098343127100de0bb803680cb19b44cb4037829205140de80370316038c0c782530b2208cc5fb85db0c3a175c2f181c713162a940088065034203cc096804d07f6228c5c3414981c603a60de828717da17545fb40e3828a06f401b818b03220a0c0ed40158006002c00a8a8301c6) (q (ReplayFast.packedGroup 6 0xf243de429f882204c4084429b851e0f243dc82550f150a3e3de82550f2109e653f8b11046a2cda134c56703d2095433342678196031c08341dd814a02ac5da80a30b22077408f812f1912074c138810b0b2e0fbc20b85ed0fd61e6c3fd87c70abe091c12a8987166a09f418b851e83bb02940d6c089020d028e051872f014a022405280a30e5e02ac5da87a3020e074c09887a9021616642cb841708161e843d381f90aa215542c484d10f661ebc1e483031681063e0f381f88147063c0d685b1015602940c781ad04161ecc05181dd0ed20a640ec82418e9a12cc3d841dd84161ecc2ad825104821ec427181dd0f52002c0a984290f4e13fc007858f07ee0d1432182990b9e071c291426186e20196032863c84b702cc1c04241843207743d4421982a610a4007852b0531077610587b303ba084653f898d01e62a9a0eec3c90f4602340ee874c8147084405580a5031e06b410587b30ab604d464482870f520ff40b283d107921e7c3d180a306f2021c1c887a70ba60a8415885990b1e1e843d581b109ca1da412880490c861a14190831f068a0d4c18187b10f5e144429b4211815602940c781ad04161ecc3a68295026a32243d481dd02c9082e2b881cf8b6e16220c7c0a5018e033406580ab0456089c3d9816704e21e740e78125031d07ce4da80fd129107c607880f31255073e0c7874d039e07744e581e581ea25820eec3d107921e7c3d180870562075625687aa839f1d3446381bd82ee28b20d6c0ab035a1ecc0dcc5710b0d06b63ce8783014a02ac13881ad018a06d61be842b07d906b607780ab04e201e409d419f94ea261c07a89de818b067c06e8255018a1e9a06ec98701e62a82062c19f01ba1c141cc825b00f21ea40928959154a03d41ed89c3155203141d688db154e2a8c03083d1053a0ce42e582ca833f28cc53a812504aa063e03c87a882cb278c0b0ca7f01ea263204ec2e717a602720afc16902ce15f40ac81db03be13cc22e846f050e07bc00f855903f208541c48105172505562a085470741052626e81850ce6193c11c41458512076a0a1c0770239050652b831514a503961888319131d01360268b63086a2aca026c431086e2ad2016c45708d100365b6824d1825002619e84c10382019c189804d0bc2300c338830b061a0024006802d01ca063a096c55f170d012e612804a82571ad436941278816042a08ec02317c9045e2be8558821b06fc0a282030c4e059207dc26901ef07cc12040ed86de0ed41c140eb881a166a074c40d00690356206838e81a30abc23740c984a60a52061c5930cb208f2060c4eb0b3502a62b880a8817f13cc29d40b38d2e1b4a054c22b0b11028e203837b0721028626e86730d7a1322043c3790725021615883968107190c36184ca80eb0de41c840738d5e10e2036c57f01460ec2034c6970dce2eba032c6930705017e35786b10d22016e37183830a862eba02cc6bd0ce500ce1f9803280af305413e40558dc62db2029c3b9175d014626a859a807f07c4120403b8dc62eba01bc457099500d62de859a80670dc41f2402d867a17aa015c4170211007620483ea803314ac28b401789fa0cb200ac42d0aee1692007c4510b2e1132005c37d080a10941f3400389da00ea000c0010006002c56e801511fe003c6428a9c801f2c3400a88ff002e0074007816f1905003e00b801511fe29944bf80110032285c0dc8c89025a2c4c0ff81c303ea2b1c0a0815f001e188c5e485e30bba0134019830f05ae0d1c1b38b1a8033005463288fe802f005458f88fe802b2fd454e8b0d16ce0752007c025038604545e5400b800600d4007800b005601a4030895f1316253c0de814517f22fac49c81b91912263c0ff82350105002e0078017001628e4031894e8017005c00780350006000400a80190016241a00cc055037a05145b388dd024e006446281b900ca243a00ccb670bf900560de814516e2005200bc06d01d2003c02a8035037a051437a8017003232240dc8b6703fe30ac487401980020a2400180ad002e196c01f4017802e003c02a8035037a051400180ad00020a240288c23118a01dc016813701de12740fa822f11c600dc1388171003101460288b95118901465ca891b016622ea016c1bd028a243c11a8640802f003c001801700b203a45b3891900ce22da00bc05900a6019c497893901662662007c00300a2005c00786251471003e00b8051000601cc007805f017e0b22007c001000600d40288017005a021402d80ad010e02940ff800f01821bac5a5400f80b606f40a2802515562ad40078057068201d2043c05b014202fc11a81bd028a009450280871569021600b8001000600d4028802d037a051405680a9014a029c0ff83ad010a03045a58235031e18bc6008b5902c9021602d81bd028a00945558aaf001e015c19f807581a22ada016c0c300e6035402f81bd028a00940cf8075016a288c50f8085144e0a0c2f985eb01d630b4345802d03161b5c0c8851903b901d603a8aa50506032206ac0c300e6035402fc1b900be2a9206ac0c3037a0514012819f01aa17cc61686ad0316064407b80b5143e0a0c2d081dd01da28a207bc145037a00942f98c2d031606443568aa5050616840ee8ab701db146428540d581f602d42d080d48187016c05680a9014a07fc3758aab01822d2a054c0a100b6) (ReplayFast.packedGroup 6 0xcce12485910c9a0ba43a087430193116426e818500b2131a007c01303ba028c064800f0e5a07a42ad818f04231d14259872884131d1439681e90b22092427180930b261d0c32c84d108c208ec22a816b16fa00040da83dd0e75063e1f7859901861cac04982e90e85030e2cc81d90361024e2c882490291003e064801307de165c2cc855b0146164405280ab0126092c0da818f018e322414c800f05d2076410480e1069a1e5c3b382c5018508262c8878f101e1dd40f48148801f01ec2cb8299038e06d42ad800f066a02341a682c30421003e0da824b07de16440a98429081a103c27f800f068a0a1c3cc881103d203841044287850e190c2e785228413092c2c8823b0cae196430986a70b26040c143820910210a1e26b84e109be08663f380030fc508263fc87e9062e00ca0ccc18514c1063e0518013019206640c7420581c2203a0c7c0a5031e02ac0da83ef0126092c2ad85910cfe164c324865904760384199878e831f089c0c740c3830a030a0cfc77500161dda0ccc0a3002603240cf85970b3202940498343033208240d882e90ace07a4125822703f2155c10c82050c92194411d80e1094614cc2d0851307da203210cc76109ba1d22104c013014603240cf8199068602ac0498209050e166417481e90496165c1998367054619240708c6b0ca2086411c84bf05c2101c4074199802616640cc81b106920d6e00184d102b215540fd4349869220b4271877c8693135c26e877e8333004c064819f0b3208240ef81b3034a06621a1c599058a1d9c0d881b303b208243cc81a509ae1e5a0cfc0a5033e0d062cb80c719120a520cfc1f103a6067a199c567040909ee25684a50ec507ce2c881488333055c0ec80dd81ba137c26c882c81bb208426b88228193004c0ee80a304e20324396878504960fbc2ad8591014a066433f866904fa047c06e41998b320b143b381b302ae1e4c256874a8193004c1f785990ab607740518591012607a42b380c90e62091c10286490c96194433f866b16d609ec0e3819903621caa064c27103ba028c05280ab019209a4005813b01bb07c406380dd14e907c60f881f284d30ccc13440c98496159c0f480c581260d0a009c0ab0592077405180a50126031403a80c90f1e1cec0f482690026094c1a082e70547159c1ad401381560b243c78075014a0a8c03c880905ce0a940098336854b08d44c080f513b50a8e15181f1026a0b9c4f380f5132107c60f889c501ea256a151ca87136a252417380fd026a28d2134c0a303ba1cec125878f0ace07a404982710f760954134820503e208ec3288648819302ac062807503ba028c0648271054601e409d8348854702ac1b982a300f20a6a151c093054603844da894901fa09a403c82a48547159c0f4855b0b221cdc398837107e6091c12a82050c92194436a867f16d6115426a84bd05450dce2b381e901260dcc398825506b50dce070833703a60592064c0ab014a03241a0c5bd026a0baa0f9c1f31469032605580c500ea077405180930192074c1b98341058605921a0cc1d012602ac03a81d306e603841a088cf02ce1d6c0bb8a4e8683159c0f480e10496024c1a08013983a074c0558075014a02b4129825d04be05941e483d10e0e15dc2d885a7075a233c53d8947136629e4009806100620ce436743738e5a1cf439b83c906e60dde129827886e7159c0f4835a819302ac062807503ba028c1a485b101910d2639682c301c20cda064c0ab00ea0294049822701910cde19b89ba819303241a443679466251c07e89b28693159c0f4836706921cf21b3c1e9069a159c39b83c906b708145d785d10dd10d362b381e90693092c1a1c0e1068308ec2e68652866f28ec07e8952818b02ac16481dd014602940638c89018a094c13885b105d60cdc046807b0ab616442cd84d506860b0c0f4833f06821cf219fc55b0b220fc41e4873704960cfa1a3c65904750d0e26a855b0b220d0c396878b04960fdc130434383d20d0c39e873707e20dc41c186970dce2db21a1c4d50ab616441a0c24b07ee0cfe070891d04750cde39d8335811a0b9c10842eb8852113a162c4dd09ce0bac3cb40ff86d60caa062c2c519120294063859b052a135404680ab05920ccc64480a5018e01ec2ad81dd01461644062872d0f161e1412583f701c20dc436986130d4e03fc1f081250836113c3c840c58ab6164404981e90ace031439b873107e6091c12a85cd0c790316164855b0b22092c06283f70f720dc403c82a500c90cce64480a5018e0774055878f066a1cea162c0ab05920b141994335818a1eea199cc89014a031c0ee80ab06660cd403c873c866b03142d880790f790cce03c8790858b029464480c701560b240ee80a3011a0b14396878b0f1e03841e48a3b024a16c43c242c5885e0b24162426784aa099a164c37d07d50b1616285b1054a09e2163c5b10e610b160628737079209e2133c5b10f75077605180a50156024c13381dd05920ccc1628597058d0cce0528271035b04bc0d642eb80061e4a173c7ef07922022170c7f707922062162c2c5025e0a52164c599058f0424644810a858b2ed404481f90b360a7c0838555082e102c08f84d1058e09a415287b70f760b143e14269848e09a2163c78b0f221e243c7879707920b161818b1d169608d454642c38f160f243c842a58f72))) (q (ReplayFast.packedGroup 6 0x268219ac24b03d2191c327823b01c21ff42b58bac83bb0dbc1dd83828027003c3d9801303ba1d1c0708813066a1014203881d0ff60a6c1138727007204e40b3876500fe048c4de817711710cd63d9800f002607743a380e110261e6c16483e907d6201c20d836d06f61fec19a8337880215ac04d83bb00fe0e945d283828537089c04841dd8f3607740b3820b0b320a6c3c081b105120b760fa81068537102c40984170fd606440fa8159020e000c142882f04c30614181829b162507760ee878104c216641f78415082e102c20887fb0fd6204c40e855f06e20b7419b807b020e04bc39383cb03f60e042aa82a1055611d4412433786e20e0c1e58335844e1c9a16ec4e904921644059429b942e080c56e42618f3607743c082490b220424085812f051a04cc03d8727103a023c2cd87fb09aa157c1fc83cb05360b24130881285371c9c40e87fb0796201c04d893b1416067450c428f88ae061418184ca850f068c52f40c3927e29040cb8a42816b0dec1f5401380261d1c3cd8167016a1e040ee820b0b32105c20880c303621fac40e883106d20a0c1a98a8514b2080c500420b83ea042a0eec1af03660a240b2c599021102d63b280b502ca070e1138038816b070c0cc80b4838706440fa81590216000c20b840b105e1fac40981b9830a0c0c53240b58322089c05a81f502b2041c0018285105e031e0c28a628027004c0c880c7037207d40ac8003105e06145318285022106e6063801302ce089c05ac7650e4e00e40b2893f148e27cc52088c9032e0a0c14280b5146105960a78825000620bc0c280cd919a05bc52540c780261e6c2d880c702ce1d940cc814f104a089c0018039105e03340c28a4a818f089c06340138f02004c2d8822702c9066651f820313e505963c0879b0e4e031c0d782890072059c3b280cd145a232c05a89f4819b080c45e816f13e5031e0b3825301de1e6c0fa80c70512032e0648203134227c407e8932818f1d9401c8727052e04e403c8807013627d445e817313f1004e1138727002603160d884fb09ee08b2051c831004b12a43b2401385060a244fe8039146a02d4468400f814a009411380250146077400780130b6202ac0da85770b22082c3a3879b1026092c0f483f701c208ec32b86590d4e031429e85430ad20f84415841b0b461454289882f1062135c2c940c58146004c0ee800f01560094105874704961e6c0f481b5018a204a054c5b10b4d0096009800f03ba028c05280ab04e202a4012822b0e8d02a60dc8747036a204c0708a74804b032c06381f08027003c05180a50156004c01285ab0151032651689af01fa2502012c79b04aa1f1a009c5b1014602ac052800f0192004c0ee816501c2092c1fb8253004a1e6c0f4857700f2169406681991062070c3c084e304ee061441785151056000c24a882484ef164411f88871239070e418881d038620bc16d84fd0fd60da418183531515070e27882da833313fc3cd81e90c9a14440b5882b105e11640cc81c30f0209a627b81b0838713740c2823f098e1b0c32a41998a4e07640e140cd8156003c052802501461e6c2bb82530192004c0ee816501c216640cc8269019a19340b5882b03871d940e1815d1495033605580a5004a094c0668269801e030c19a822d8eca20c4254882483871e040ef818505d220ba0b2c72d0e8e095439882c7004903260da80aa804b08b42f6401390261e3c13382550bda08b43dd400f83ba028c2c880a50156156c00983ef001e094c199824b004a03240b2823501c2070c0da807904d220441a0819909c60a940e3864305ce0b0420981a903a701243ef41c3836a1dd20b2c0ab0666094c1f785970ab615dc03c85a509fe05940f0813b0386104c14d8a7314d2254c51d819704ee1daa0e1c28f049616441b48373038609543e2876b06a601244a841c38f321d9c3c281cd06a60a1a0b2c253014a03360ef81988193009405180ab03ba004c007833304a6165c2cc80a501920d04055857704a619340da80cd01c21d64251880c819b02ac2bb82530c9a0ba40668165104d06662cb8c5b01960a5a0b2c4a30ec10336055857704a6169c1d685a500f202940668c1d03a60a4c0b2852b05f206640e140cd852e0a5419b852b019a0be4088818503871ddc1e8876c8223250c51780fd1361032601280a301560774009800f0666092c12983ef0b2e16642ad85910aee06d403c85a50c9a0ba4134813b051e13fc070811104aa1f0c3e080c90ed5069636184c682231d9c3c28797024a06145174025802616640d881a502ce030c28c81910156028c0ee800f0666094c2cb83990aee06d403c85a70b4a0ba4134813b075a14ac07080250f2e09543e14025851e0d34182830306e6104c14d8a5b14762a244a98a91004a070c088806305ba17d21b9c7b706cf09543c4434d951a28e421b8a8a834b02ac009800f04a6165c2bb85a70b4a0eb40d28517069a02941a08167044e07e42aa8490869b004c2cc81e303610696009800f04a616640d281b0866b16640abc157036506960f18599036606c40528341044e0692199c25307de165c2cc872d04aa1cc42bb81b50b4a1cec199872b01860842199c4ff04a6156c2c8824906661d1425884e30e66190c361833500060d0e252873e866b1d1427184ff0e8606145bd84c70e6a115422b80d10e7d) (q (ReplayFast.packedGroup 6 0x7c2035c185008e165c2cc800f0452004c1d28167032201ac0588437018605640fa80030f2e1d843a180c902ba209c259882d0a2614ca058c597074a01ac14b81850b32064405881790006133c26882e90b42154c1f684450892104c0c8829b06b505e61f782490b22156c3cb82050ace101c202840905c21f9c0adc4e9021f00ec31e40b182b207d411380030f2e1d0c1028723036a101c20288030fee0b8404d807f135501ae0c2859903220a140358235032610d40fa835b044e0814202813880d716640c88437018607d41ad82270e861c8c09c840d081e1fdc3f3807f00922492023c00f0452004c0c8804705120a145ca806b013a061421b815b018502760b389f71496297c53188cd04060272035cb95050a0a241d28167021e04d40db806b0162084408a88e502f22b52108c7290e961c2c070875900160fac1f480b50eae0db420d83370ea904560b7816d11ed02c60b38ab915820e8446f809d82e61d2a035c1b7051a166c5ca82850512059c0c881f502b231d423684f30372045410880df03f608dc49488b512d624d44be806b040602c404e423781ea01241a089cd04061e220fdc97701ea274a0dcc9d716062b644bd88fb01ea05cc39441b7850a0a240c88185046a064c0ad8434832706740c9898282b70a342cd8159000613cc3b084b31059043e1138138808f003c1148013074a09240c8855b04e606e42158237008e052c0ac81f5044e000c08887090e5a1cf43a18b8503d2137437086390ca2069c11c81c704a60b1c14b4047885608dc02382110222038414d80b501831d642598810808f114421580c1046e059c2dd859b09ea13cc0fd828708862b041f38ac712c62ae45498a07036e1cb437f87290e6a0bf41808043008e043c03b815b17ad1146215823702ce0644145828303be166c27984f5050e110c226c3a107ce1cb2221c227029e1ca43ad870b0ea6048c0248956850f059c3c9873f050e0442060c191018108de0c88185046a08dc2218451018303040ef844c88a306440c28235046e110c0fd444d889a1144060c5bb0181114600184450892113e27782da88931cd407087de888b1114224880a889b0fac1f4855309a616c42d0829683f708141f580b50aae0a6c0fd444382b2089c001872310321e5c10283d305920a8c04d8802885706442218185085610dc061815903ea089c00180390e461d0c40c812313e226b405888c68857064414581df0b3613d427584f30fce1d0c3b0815908562082221c1670322250c4fb8a4b14ca110c52081a314be0a2c14181df0a5e166c53184f514ce080c1898788888728bc0fa8227022226c40578708886f06740c98944886b259c0cb8ac8884b061413b436186c20caa0dcc5bd001e08a400983a50322166c0dc842507ae10dc088818508861d84259882d09e613d40ac8821086a1f9a221c0e10322000c27584ef02b2077c22180c30ea6053c3f144378e5212cc3a284f3095a1cfa212c00f0452004c1d285bd0b3606e421284210e76203c213c18502211096007822900260e942de859b0322000c27584ef02b2077c210880b08921f7a210c42707d10446088842101e603d44df4421822224a4078895687cf258c0798a9283730a6c05a8b6703ea059c0dc872d0e961e3c07083e70f120124212893e87cf1d2c0b3819109f213bc27a879303be0f9a0dcc29b016a2d9c0fa85bd03d210841438437037213ac22487350ea61f7c070814f01851126222873b10221d6402481cb029e2592222c2110887038402480c3128a064c4a141b987ce1ca43ac87530ec203840dc44378b7a0a1c0c881f516ce0a6c05a81e908420a0c0ef852709d616942ba84370ea6128c3f24437886a061413083a1029e1d6221ac7430ec20814215c049029e24fa143c19103ea2d9c14d80b503d2108403d82870506077c27984eb0fc6202c1308820850f07a4210829704a60a1c00184eb0fc61cfc3ae880b1046012407081cb12890a1e14381850e861d843f382050092030c212c94102de22ba143c1e9049208e432b8613050e13cc21284b308550a1e39f8287101510ae3a28811050f09241fb80e102060a1c06144218322156c27c84ef09ea077c14b8253084a0f9c39f880b08422082212c55b0e521d643b0842187ee024a1f3c14f018608140c28ac111be05cc55c4205840a1d0a1d2c3a5026710440998108874b089c01c8167049216441f383bb082e00ac085820b05120a14146807b011e166c26a84f90842016c3c8875b074a2052210c1670eaa1e2c3f983a5829e0e9202dc3f900b50f9e1138167049216440c8855b09d20f9c21085990b2e1054205841f084a041c08f828506b610ac1e486d30c7a1ad4371843b175e106c2b085a688571e444048261103110962c8807b00b61c743c888090ace160a210c3e709d2089c12485910ab6042c03d808f083e016c38e8791079e015602a863c80b7156c1e486d30c7a1a5c02d441f8ab61c643c587f118262e121f3c3ef07fe0fec085808f0fe10eee12485910ab61c5c3c487e1170a1b8c10c863d07de0fe4085808f0fb5086626e84e704310e9606183a1046a2aec470817315910e865628a0704062ae21c8c30307bd0e261e5837b86e20e0a1b9c38306e21e3a05ac40701690d061a08373050a269a1b9c9a1124603cc4d1434d84a601e21a0c9a5046a) (ReplayFast.packedGroup 6 0xd242dd859b02f229840d089468163000c124855b0b220b143cb8593030a18fc25984b709461e643c3879509e61174238846f02960abc0d580490f11026e1fe83c90492156c2c8809b0cfe1b845b6874a8137000c26e876080a309242ad85910dce1b4c5b682c4808f004c3b380470ee2026c3958401049607a42b3859101621ddc2de80510b22159c0f4877104961004058855b0ede070c33f86e1017103364a38a7b062a0c4c53b8a7d06c60ad205cc7770802092c2b38227175e03841dc819f0ee501463bb84010496159c2ad8591081e0144113867f01c21b840cf8baf07721dca058c55b07922ebc370867f09aa070c3b780b10daa1154268877d097612f458640b186da0dc400e87748137159c099877701360dc40ee840b0ee9026e1e483f9175e1b8437386910d6a05141c18381023e01ec21f810b082e1dbc034c3190622262a023c7670026003c05a87750162059c3a480690136011c3b380e114c229ec527815d0ef612cc3bf8513150213043be84eb099d026e05a877503d2156c2c8841508261cac3b7824b01c2070c4fd8a4f0b26080c1a34069816a1dd404d8415081a1cac070806881630fdc1f8872b02661dda04dc0b50eea1c34076872b01c2251c53d89fb01361dcc1bc806901aa29fc1ea80b90eda233c2e982f50ede0c4c53e40698e561c343bb805f8272048c51940478e56022c0854013801e08a40098047019a05bc3b3816701620394395806904961d242c8805f0eee16f402882110ee202d42cd877501c212cc3bf81d509d613cc3b7877d02b20c0c52b8a4902da29c2108c7770496100410880e1044f07a42b385910ab618f42c986e30cb22ebc11d83b904a601e43b942118eee10843ba41dd86da0dc41f5877483ab13d41b041c5865a0cac1ae82b880bf159c21783fd03aa13540e1876f065a0cac0b987710792017a0b9c2ad0b3616ec1b540698e9216642cb84b30efe128c29985130ef5017e03481c500fe0e0c0ee836d06e21dcc3ba819f07da048c20d805f087503963b385670b22156c09981150eee1dc41fc83c9175e1b8437386910d421ad40a2811f025e0a1421d843f0e1a106c108828d01ca05cc33f421187f2042c1f4807b07121dd2072c1450b32041420b840b06b61dbc3ba877d06e22dcc1c0823101c905ce26a859b020a105c1ad876f09b61df20a2c109020e102c03d837b0ee902c60b3816f0ece0a2c141814502e602c4395802b03b31dbc0e1c4e509b61de4001877c8163135407780b10536166c05a84130eea1dbc07084db01960c5c000417382de05cc0ef814505060a2c3a481670ece16440e1872b01620a6c05a877503b20fdc2cd81d5081a1dda0ecc4f3095a1de20eac55b0cfe1b845c281c5844e1c320e1c133022a041c3bb877100f6016a0b9c1450ece159c125872b02120454083840b044e1dc403d87750b061c320b7c16f02e605360ab814c8373100c1fb87de82af13ec0ab417382ce0a24141809d0f3206e40b984fb183505ce04e8173104506e60838745016304440f88235016105ce04e84ad0ec505be04e81b109f605460a6827b1045053625984a50eb903360238769013a1ec4114801309661d3204ec1d904d102662cc81b0808f08a4009800f008e1e0c0b3874d013204cc3d480cd022a1b8404e87a2822b1054076c08f02150276348874d0ace03341fc83c90dce1ad41138711013a1e9c1b88583070201ec083810b023e0a1420b843f0f420c4418c80e51272080c4ba409d87f2102c08582c900f603b43d24099813a1d342ad872f04a202643d483fd019a1b8433f858d0f5e000c0ea40cd96da12dc1df83c90f3e128c3d287a30f5a0de42bd8c4c813b137427387af00061eaa04cc72f013a0a6c3d180990f4e030e2028420813316f40c880990b36103c3d08049044e0d6c38887af00fe0c0c497409d8b7a02d420687a70b3602663a6819109661ec427584f309ea1ebc3d581590f42053c024830312d1025e206807480d701243f340478452004c00783a5008e01ac04b80990e520274088829b016a104c3ac875301c201244a1409d8e52059c1448285172a02740708759080e101414d87550eb606e41e482a48133000c0b3809903ea089c0e180c305120a1409c809d080a103c0bc8449019a01240fd88b502e625aa066c72d04c21cea061c1110e5a1d0c38480c306661ce404d89a5118202ec50140c383d20fbc2ad8092813302640b381911572030c0ba8ac0818729040b38283028a113204cc167032202640e180c302fa2392061c16f022a230445a8283028a23ec46c820301e61cb204cc1711495025e0358047001e08a400983a502ce06440ac80c3012e1d7439f8793046e089c01c82111016038406640978b32133c0c8815902ce12b4394874b0e021d8411b8151029a089c38582110eb203844a189f7149629940208099012e0c1c2e18a6b038a0cf42f7423794820f9c14283a0818708a406180128423101c202829b02720442061c0c3033212cc25685131045030e3ae84a5092e1d8c289875e80d7011c2cc800f0452004c1d28167032206140358283028a077c0618003099e143c0dbc1990eba125c3af4199894612b440f4193819606740cc8a46819724cc4a082031291030e1f782490b22156c3cb874302f202c403d829b08261f9c27480490b26185408140b18196))))) (q (q (q (ReplayFast.packedGroup 6 0x9242c88401000203343f38049128e108410240cd8ace156c0ea83490cfe1b845d785bd079e0f3439187d5026a0d742294001808e0054009802b00d2026c200800301ae000426a84eb019a03963f484a50fc5033600180d70576004c024894701c2108402484010492156c2c8867f0dc21b4c3438003001e204440582ab16da25f449b83211326252c1e783b9030201dc198835501b60472000c4cf09a2154c1f585110001026e39e85b10e6e026c39a80cd0e86035e00184ef0389033606683f308421cea066c05103d2159c124855b0b2219fc04986e104a601e40298738813701440f482490ab616441ff86730d7a026c3a181850126094c210873b06e22dfc5bd841b09fe16a204dc0030e7e166c27584a50e8901a60098047002a00ac04d8405081e03340c280d70e7601a439a40d783d2156c0c284dd07de09242c880930b2609dc129863f028a1122066c047002a004c015809b081e10141f7859903d2159c124855b0b22035c00080e50fce081406640e58026000c268855502b207da06bc0510e6e1cec3a1837109a211545be400183d209242c880010fce08140b040018ace156c00184d108aa11840b5800101ae13a40248b7d128e0f7406cc811094a202a06bc2190fb62df41b887de81370fbc2cc81e90ace09242ad85910e7a1fc404d840910120dc407080cb1032000c268881508aa139c5be40cb83d2092426e84248137004c39e87e100921fc44bc8947030a05e4001881500ab0aec1558988805704540d681330fe21e440f485670ab6164438e83cf005616641f7841708161f84404837100aa2064035c18500d30c0c58640558006134440a84550556152c34b8380805704cc3f8871d079e1e442b38055102a139c015881905b609242ad859109de0eec1ff810e80ab1fc438e83cf00062064015c1851621007e279859a802b011c0098015003e00ac02a8069082a04bc0844069808e0054009801f005601542d88069011a05640fe4069816a1cec1f882490ab6164402886730d3e01540f480030e86024c034841306661cd439c830316d101a65d8808d0b36155c0fe846d0729015605a82490ab6164408a873b0e120fc45c286e10cfe014626e84e70e86000c39f402b8026007c2ad8055035a00ac1f783f907e21c643f78b8505920fa41f586df0fda106c1b68699078100ae21781ad04921644015806907920142034c41f09ba139c3fb80030fe5014608f82490ab6164402886b5087e0d145b686e10cfe13542748219082e0caa015c42f035a09242c88107005601ec1dd84e900b6107a02ac013003e1cdc1fc83c900a21a5c35a806b00d2047c2d881e90492156c2c8829504a6024c3a180030e7e139c02a406987920fe421f843b068a106c1f4873b06e20e04150832700d21cd2035c73707f20f2402886b50d2e07a42b382490ab61644035840902b61cd2035c5970b321cdc1fc842f0e7610641b8838105420ca41a2843f0872047c20e82950e72094c0c7820880bf13a410c401f885e09242ad8591058a1cb408a82c30f160fe436986970d6a007c387812f0212041c205807b06e5007e1fc805f023e0424083840b003d017e1fc843f0876106c02f841708161e243c7837100d20e0202fc3f902160fa400fc07b07121e3a00ac0470492156c2c88013001e0ff404d8015058a1e2c2c98673016a185434f878f01c217e43c6837900d6017c00f8a69030a1e5a02fc0ef085e017c387401f86f2254c5348049032e1e2453984130ba613bc00f803d01b101ae1fe83d307a21c3c3c385d30f120124081810100f6047c06b401581360ff4077842f008e09242ad85910026003c0f480e509ce19fc370801501962db41df87ed036a0b9c070806b067d032e0078013008e026c2ad83fd0492164407284e70cfe1b842c9865903d202d4065823b01c22db41e883bf0f9a1ff41bc857707660b3c0b6c4971019032e05a800f0026011c04d801501ca094c06580e102d9032e12980b5001e004c023809b002a0394065816d84ce05bc2bb85a50a2205b20b7c42f085a31840b6c4a51021032e12980b5001e004c023809b002a0ff4124855b0b22039427386730d3e10bc2fc806b085a16c42d3854d0aea13440b584ef019601243ee406b84a6011c12481e909ce09dc232800f0b6215dc2d2851502d605640c940158ab60ff4124859101ca139c339869f0b2619640f4856701de10bc0b680b5002a203c10285f904760ddc1e8806a802b09242c884e70ce61af40f4818508ae024c13b84c704a6038427f8267002a16a20b6c2490b22139c2c9863f0ce61fdc0c28457012609dc2e3825301c20db43f7801d07d61f6c0a2cc5b0092071c0d440e58ace0ff421782490ab6164407286d30cfe1ad43708b85175e0f441df814500d6000c3f987d1100202d41bc880b0ba603843f181618092251a0a2c1e907fa06140498a61142a25e4586825f04ba0104079814306620cec21e406b81de0b8440187d5016a0de410285d300d6251a072c4d509d2138c26e821901ca000c3fb80d588260acc196409b87fa011c124855b0b22004c1e4809b01aa159c5d786e10cfe135427184dd09ce039641182e9104103561e482c502c2016a05cc0b909d61344230875e817320a4058c4610a2a134a04dc00307920ff407782490ab6164404d80b116da1b8433f84d509ba) (ReplayFast.packedGroup 6 0x102419541a989e6035a0d1c4f70b3506862b88ba0833f117423841938aa615341d9418f892615342474183882601d20c0c181146e03d44ae418181fa03c44a6417989fa0cba0a1c113028505ce0b988b101ea231a0b9c0fd01e222ba0b8c36f070105be2b685ab0b09058e5dd838082c31174248415b8af216920a4c5350b2a14e204bc0970f6205842b3807904de1e6204bc0970496091c3e281330e89025e2b1882902c2054c04b85151059025e0b1809702c2054c27f855b02922044207815b0fd105260b080790a8a156c29f8253012e05240b1815309fe16bc3bf881102b62e443f441638016058204bc1610ac20fbc035842102c501ae214815300f216bc04b82eb00d6112c644820d06f20ebc1c78b8f090e15620b1c81107e61fe20b0c5651009056e29f85410606136c0a7c6430d8613120a6c6c30d49051e28981018aea168a076c21d178502a62bc826d0151035e22e846e819b0fec0a386c88197000404e8013019603340e780d701a203a6415849f0ec9035e3b18829094620c2066c0cb0002027406687631052128c2b68830819b032c06680d18966126c3af40cd819603342b68764819b127c2b6882a819715d4000809d0026073c06588310ec612b40ab8822819700040a68013039e00043b280b98952026e0ab8824802b04bc0834001800200543d98241000200543d981670e9a128c25687ad0f56144c2ba845d0919024e2c6834f0f5d000600980930b7a19d4000402b93de0c9a000c093026600ac00080130f021d1c04d840f0172108440940b98f0201a441884e3049204cc3a381e901c20fdc05c8425105d02e620785bd04e9026e3f58049018602e4409409380020054009802b03d2024c04d80b510261e0406581150e8d032e3f58049017303844a3409b903a104c04d882f09de0cb40b9832a813702d440983f10f0213740c28413016a204c124827701c203b43a34093800200543c08249103a00ac0f4859100261fec2af83f90172035c065883109c6190c36180cd105e061404982530b6203a441585750b4a13fc263845508ae209427c8831103a026c068836a81370ca404d82af06ae1f62074c56908b22df2066c4ef09a211542308b7d0ad220aa065c001002a1fec05c881d07f21e04015801309ea03341958409082e204c3a380e101960472066c4f50b761fec06b83f90f0209240f4835f0fb20f1c0668003105e0614080868f01d2193c22c82391056051612981358aea1932080c38107060a8403d816308dd03a60c2855f049207a42c886950d1e1b0c32785c701d208e42b082530b4903363b287d90ff61e0441282b902b20aa406640e989fe061426e80e9098d035e1b68371003a204a05cc001002a1e0401580b906d20d3c417818500be1fac40e87fb07f2157c12481e90b22004c06b8101026a071c5bb41358b7614cc2798293104a094c1558457047211a43448652820306142dd82490b22004c27f852b020206ac02487470526094c2d0823900aa195440986c316f5035e00080d7023b0d3c41740d780021fac3fd87810026061406b84f30a5a209415d82ab160a068c4be40d78296035c238855503ed046e0d189788173004c00080150f02017c3fd8249103a16440b380b9106216ec3b280d7000613cc417853b030a071c08081a702e22b5a080c3f90abe2dd2074c4590a2620aa06bc7650fd61fec3c088250576056415580cd829e2b3205cc7eb0ff60d4c04d882f0006209415d82ab1675026e0c28b0e810313545c0805e80fb136c147405588160fa2023c29d17ad0116095843a808302cc1c4402b80021e6c00ac5b7002619d2000c013001e011c00a802b00021cb43c880550082030c3c740418f16100416287030492156c2c880e106e2164c33986150d3e1af401983e100821e2402482ff128624cc08181010306020403e8a090da1010619d80e10f1610041628703049201a4207879901ae1e5c0c28307128627dc13b8041008a046c2a481ed03d6131c2e08503184d01a620781d480ab16f405a840d0f1e03845308947030a01243cb82750f1100060078013008e00540158001016a0154034809b01d2202204dc55b07ee03840f482490b2229844a389fb0342164c32c823b0406059c5274069808e005400780130056000402a81e90492156c2c884d50b2a01a41fb80e10b2609dc4a389fb0cb2065c0ce823b14da29141298203052a057c52740698026011c00a80010056015405a880900d204d438d80b5013609e41ea83c50f9a1ff41bc834d0ba6074c4c3409b816a003c129806b0ffa0cd436f8b6e80d70de42148577076101a62cc859500260a64229852d03bd015605a873d0b621cec20680eb0026015439a80690e7e000c035874280d30144124855b0b220fd433986bd094a0a3c256849701721d0a02ac1d509f2014e1a187448003011c00a8013005601a404d800100a61fc402a83f7019901560c284dd03d2092408e827680a7061426e81e90492100413b805312f203cc07a8a9b13aa04d40484053849207a426e8185080209dc070855b0b2219fc3708567101206d402987fe8003011c00a8013005601a404d80011032015422787e080ab1fc440c8003102a0c3c02480548003011c00a8013005601a404d80010fee035c3ed8049128e047607080cd88421fba000c047002a004c01580690136)) (q (ReplayFast.packedGroup 6 0x51c0c7848b0836083c2a98267068a0d7c1b181930fd6207421683fb17720fac092840b0e8d009e0138223013e018c1ca409f9056018e10f8b9c804f088c052816b004e018c47288ef04d623d419c829d08fa0704286881f104e1b1c1a786791052129c1664027804e018e2418360804f05ac01388bf007f006c007402782d60a4447985a1004e0e74478402791ca232c4748235037e044c03b88ef067222cc013803f05ae0cc433b867b0cf22f6430286610bde039c04f826300c603bc0568273026e235a01fc8e5119623a411a803f05be23c201fc03f0f3d0a46465811311de0a7419c839f07b6108c35586a90cf21a04165830905ae0b6418782b711d509ae47284c111e908ee071809d02b1088e111813502de08b2111c2c704462e7441788f9120e08ec260890a8477088c48388cf173a20942d085131062129c3ec823b0522204a111c34306e6088c135801286e715d45f084910aaa087c1b943338ec20ccc0c2874c86f71dfc41681850f610dce1228270868720941a180a38a26028a11dc23b07d10d0e5f0818e858f15d423083428477101405a840906d20b1a052c91311fa234c1cd80a5104a0dcc2cc80bd075e20bc26089170b4208ec40980b508120dec3fd437386e615d41d285a1075d0dce1b988d2875f234c47e890d048608d43d943a591fa244c48b848b09821184417437b8fd60e441bd43a18186204c18187eb04570d7422340a5973a087c2b78167092215540528245002502960b388ed11a623f41158245014a09c4461890d046a310a1cdc36102de0e56412839389321d921c8c7eb05760c0c1c4c0b510250dee155891086ef0df41f6437387d208ec409436182de20aa1adc4f908dd0d561e483cf109908660a6830316f6151c10c414d89b60c0c1fa814c82f30a84047884b05560aa44248179108d0d362c88247170d069e12481a6868f0c0c5a843438a2a122a002caf315ea2b94002897286830de4036433f82e20dbc5d3433d86ea0e4217bc46105ed0cee27c8476866f0de41c74335866a2bc423e8afc866b120c23f8b5a86170c2c49642e185c2249a186c931137603cc4e5430b938e03cc4db42e1935e03cc4de4199833203443b1429187b6242211dc91507b6244a018c011006108860f4823a8377144c24541a5843a15e40d2417583de05d20d2c1ef181e062c2d8826d176208545c98294832f02341c9418d831a210c1e48840831b0f4c1e78858825f088409782908317086c5e140e38436038a0bac21d05c101c62ae81a480131644091824b0255001e0148174800b13040dd833d062600240cb8007000a0c2c0c58c2d0d0500261898197098206ec038833d0012013c2f08c030ce20634070830c866706bc3a4433186720a74165432f8aea1242194c4f30562035a193c48902d10bde27582f6852f136414b42a788260a9a035c40d00d50c962c78c4a8047008c32240a18b1a0282190c3290b320c9a18bc4d5058509fe12681cd04fd0c4609283fd08750c1e1f983ff0fbd09861f9826086030c041e883d30e290c0638e83d50f9d0bfe2be8490834f06140d342f78a1e133217ac2f510ee0fec43542f587f20ffc436411b9602046c56142eb830a2dda170c16905c10ba60c281aa8407080c36c428789b60a1a170c57f178905d60ba8ae102ee240216dc417002d05d60ba817f11cd0b1e15d82f6851f0dc41f9828e858b0d8c17c406f8b5e01ba147c28f0ce50b0e2dc84110b350ace2b78ba0829b13140a683e284f316341fa8278854f13d41568324844f0aac11381e4806f053401b42a5892e12b442942318aba163411841198b1a0c0c08c429b8b662f0214cc45716f90a5e22b84c6834b190c22b81a4806700cc106c14d0989074e0e9820c846308c431e425f8b1a137412f4293879e0e0a147c69f07c1074e351869303a50a361a98522844b08942c5428b88ba11ca144c4f3033d0a1e1b88303078e0a9c1a8838106361a1434a425d89e60972106c3710d71045e22e8116840b0a24102820d050d0a26146828b05110a36439887707862182145c3b9079a2192144c869076e21e2143c875077a218a039c5f9083a01ca087c55b021d0a1609e810884f319cc34f8b7284ef13cc1cd426f84de136c26e84d710ad084627c821084c3163c13042758cfe19a4140426f84de21c4274885a84df1384271885484cf14c40ea814884c30dc412d425f849a1b4a0bcc35f02f102ce27282ab0165089e11386ba84b7157c12d419d86be14c208cc2ab09b6157c369863d02321a1c344831f033a079212ec14b033d08de02481aa84631a240f2422989b6136443742278d2e0e1a0a7c58d08ae13640a740738d4201ca01bc4d9006d08660a683e484230abc06b40b381660e12106c3bf07a2217a02bc05716d9020e2c680828413157408c4205878e0f241da88668233163426c84570105043608c810c83cb13640f241fd87e60e22015c40f005507de2dc86f882f3105c0bc402d89b200b2035c57700d507b62ad8b8482b716c40ad41c389d2070a076c08901d9024e2c88092828f16b40a3415b84da056a0f5c5af0b4d0796155802c839f073c0f28a3a809715f422e848a805f0044030804b005d07560ed84f703c5068e09b813d03b6078c20885b90345074e1f98371070104ae095843e839f03f40788952838b07341268280835b) (q (ReplayFast.packedGroup 6 0x1f1c00c804b0f0207840e6824d14362c0c5378b2915c6228410084c30649012e12187b300960fdc1fa83f30e8e1fac3fd82ad05b5012e12381e90b1a055c412855d0531011e00d8270807b13f43f54035906200a400282cf00671f64018c4b50ec900a60748031000a0b5441582d30eca12640148225104900c600282d50016204c41582d30eca03a401384990b7201a41b1882f104a1fac22c84db060613cc298834b00de01ac27f87b308221fec01980e10e8d00a61b181f70b3201ba010ca9d046a28e200cc4df09ae2094001882e800b05bc002400780361d32002c20f000e1d94002809d017220c2002c02902d200143b28177004e20bc0038021003204cc40e817d02fe1e0426e81850492038c10d818b02b2226c047804b0ff60fe401e4029800a1d940bb8027105e001c0108029013a1e040c2821b15ad00a63b280e9106215f4254816110490086117802102ce003c0098aeb12de293c5748ad700522832003c765004e20bc002817700421f1c00381670f36006c3d9800f04e2095456c8a5112e22bbc5078aed005306240c380610022044c03b8339008d001e3e380190eca009c417800502fe05dc010800701ee1ecc01481db0f02061456a8b09160e25dc581816905c60ce414e806104b2095c23c8bee80531f1c3d982470eca009c417817d018a078c0ea81b30586055c076802903460b72014c82509b207bc6078bc3050a023c1f784170ff608c43f5400780321d94013882f000a05fc0bb825306961ecc0148031006a02640d7820b000d00d63e381e303aa16b405b82c317021fec17a87eb0abe136c1a64031803200143b2817702fe009c417834b0f6600a43e3824704a616340b480c503c6075428985ad016e0b0c0258b810ff60bd4114812c8053076c3c0818515aa081c5804019841e1d1c3b28027105e00140be817f02ee00a4125801902d2059c018845d009613fc02780630b7a00d43c084dd030a069c31b864f0d7a131c2a480e3043608e4580825302bd00d627d803508de103c20680a9056a110417c406382ae076c3c0818515822c0452f81f503f5013e3a38765004e20bc40e804f0f8e04ec092815703b61e040c28a98809f0ff41258027105e013c01e84d709ba20c404e8780809f157c3fd80b50436204c0708888807b13fc2c88027105e00f441884b50fb2190c10885cf051a1faa01ec591013a0bac3c0403182ce1d94013882f000a05fc01488250aba12bc25484d90fb220c4162881d006208ec3e3403187fa092c2c8812504e9009e0018825093212a441582f7106100661178747000a00840138031009e0ce414e8063030e062400c879b002609c43e3825512e2294403080110079018e525896b157203d40fa89cc809f2afc4ba8a5701ea0afa018c97314aa2af407a81f5139d006625f8005004e0b8c00c896d128221fc11a80e112e2204c14180b50f8e1fec200834c80330a7419c84c1031206140c3802100c2004401e8a5d149a28fc00c85f5009e179433c8bfd0b860cc40188095073202b405389f4803312e41878313028229641c8846b05fe006201ec0db01be2f5a013c02115d625bc5278ae915ae018400880db01be0ce414e818703122f5a002c0270006057401e8169000a0d2c14d882f10561ecc03180390192055c0f78c0f0f021d1c0c2809f0302084c2cf8216813f3124605811080c7009c0ae803d000a0a6c415800306961ecc41781690382099a002c03d00c6057401380e90ae600142da8bbe800b027c2b98bbd0006145c00280f10b2e2efa078c4f901fd00160b48369000a1d7c41487c1102e1f940e883531209001600280f111e903fe07f82af0659072e3d38185101d06fe0c287a706061e82002c181066a11fc23e800514a906060c0847f08fa2b6a0c0cb1909062b7a078c483122d018e01e815d00c60a6c013815d007a018c0df822281932e545b381070e8e060424180c905c203c407a8954837f00f44158027000620bc0b4815d01f602743d98781030a099c0d2803880c7078c5de80e8807b0574013804b007a09ac013815d009600f40e3800309e606a414485290542052c13181db177a03ec10d81ef105e1e043d981f909ba069c03d863b0b36045c34983ef07160db41c287fa807b00f4031815700060a6c00d882f0eca1ecc3c0818511ee07243e3821b11f1018e01e80030696055c031882f0eca20c43d987810396061447b403d800600f404f8211105e1d943f582910a2620c41a587b3037e072c0c2897716120c541898b05171a2c2a148c51304d5057e0af829484d7055c0ef422382ae076a0aec15d04c6088a133c8fd09062392131c157004d08960ab822281d303a4418422383b6087e00d80ca83030604185415d82ba006c065827082bb0574013420f80361eca0c9c01b0f5905760b7815c831f07340c7415d832605743e341938486000427d81b082bb1e6c00d87b304aa1e6c3b28167000620bc0c9882b02ba2b640e0c185037f055c3c0419382ce1174197418f830a2c0a013c02702de20941c9882b02ce1d940c784a90a2620c20b5c7410e7e1264394409f8ae6089401c4027813e009a073c3890ff502960ac80e2813f05bc412809f0eca1264254882b026a20c204fc16f104a0e54415816f058e20bc26c834b0f6609b43e382470b2215742bc803d0eca12a441885130b5a) (ReplayFast.packedGroup 6 0x204c2c7881d00aa20c400c804f06060186013882e80ab0474030881d016a204c1f885ad00a901862ae8825011a021202ac0b510260c0c26d803f0b1e19cc3698b7f0d7a1a1c1b6854717660e3c2628747054213fc18f8531009213dc3c0404f816a0d4c5af88ab085a03341508336807f006c04687b30216092c3a3403180620d92012c011004a001401f82d1011a060a01fc41300630bbc0468396804b104c0b7832117460cac156882509ea1f642538830802302b40b78017000a1fec0138025007e0044409840907d100460b787fb000a013c00880550fb20b4c0a38031106101560b78005008e0b3c412839310550046027832105420dc400b816f103a0fe400282bd05a2201c16a804705e20ed420e8171067e051c412892103a6267c347856b106212a400880610d3209941d1404f82de009c417858d002e20741fc855f000a0d1402a835f009e20c44038019076a10740398439164a1abc00d867f04661eca02ac2d3028e0daa027c577004e05bc00b8005059e0d7c41588310a2e12542d188250b2e03c201fc82f103a0fe43f584db00c613fc02a82d305aa20ac28b81b508b2204c1b88303009e131436086c50d261a1c035831b00ce0a841558525104a11bc2a9835900da00fa035c3f90862266418c838080cf0fe418d8b5d054210cc1bf82fb1562308c4f640558fd6136c2c6881d07f2051c418836906a6019c40981b507da01541f4880706da155c3a38599076a09143d9824b04b60a8415580d71049019e1fc806680c71fac40e83f900c6051c080883106d2165c1a983e91026019e14383030fb22d7c167841d100d018e3f5881d05aa20ac2bb81b50b46204c2d6830310620da4280835316c100960b78027105e163400b881d0ff60fe42af80ad000a106c01282d510560eac1d481b5075a1164409837100c6019c3f5830309b6013c1ef847b08fe140428285070d461a9441886b70d0a16b40f3806b09e6034a035c2d5073214c41a28b8b063a05a452b88ef142201840a14067802e05bc40e87fb07f2009400282d5036a204c1b8806305a603a4025c5ad0095018e0b7800505aa06d44098027105e20ac22c82d3083613fc28b804f0fd60d7c0238394809f0c0c26d820d07bd011e1578320804b106c0b78027105e1fec00b881d000a009402384ff0912144c2d08831009e1f64168836b078e12d41ab83ad14562c8c5488b4f04062bfa027c0190b1a0fe42af82bd059e084440387eb076a0d4c21c86af0d621acc34886bf0cfe1a6c2e7817102aa148c15084c7032a035c27d8780808f106c2c6881d07f2157c01e88310032011c1678211100e1fac1da835308721abc348867f02e20a8400d80d70f6613ec1248780808f20c440e87d906d60f1c1ab8b2316ca13045ae403d8b5a06a427985310a660bbc1b283230a5d009620d816f004e20bc2c687fb002e2074002882509b2115c01e80251062013c023820e809f20943fd82cf0fb20ae41e382a916ae2c5c2608b52808f16b41fc855f057a0b4440383b506de011c3cd815b0f8e091c12d82ab0fd6012e27a819c804b05bc01240478ad607a434e403d82de028a013c16f004d00de070820e806b0fe4195832d068a0a840b1402984e204d200bc005002e068415982d4802f00140148017006a1e04023801b00d21fac01e82f7105e1ecc0c280c310260c0c0a3803302a6106c2798807067a00dc4124047802e144c014403d87fe0fd40734035802e00a400284f7006716e428981530a620d8c1684017805211e400282bd106200d4023827301f604cc3d9874700961e04027882f02b6030c054826d00f2005c01984ff0912204c0dc841b100e1fac01e80e1067a0dd45328a8314ae0534351810d0a821a6c1d3404f89e202f2025c035008e00a4002804b04a604cc3a380fb0f66056c06180a900f213fc28a881308360b44403882f01c20fdc1ba818514ca0f8410c83a10d4a1fac27c86c3052e2092025c04702661d1c01a80fb0f6600a40ad80c304da1454409882f01c2031a023c029006a02c441787c710620d2c3d98047009e091c06188130b5e00a400280170fd60fd401982cf100e0dd4025810108362dfc2ae809a8097091c27f8157104a15740a74017800a103c27e8017088e0bbc01940478186204c01a834b0f66011c1298029016220bc41883030fd6103c025803d0065012e3e382470b1a20c400c878103c207340c2889914be03841ec87470b2619bc13f811f0211011e0028029006a02c441787c70afa07fc418847901ee1ecc2d780c300f207ac2d2881305a2201c20d848906ea011c12c8257009600f418183050f0207843f581cd030a0d741088b0b12ee2b54412806709521b72025c7c7048e20c400c804b009f1e040f081cd030a2c22025c58d0096222c14782790ff61fac20682ad002d012e11a80e1113a1d1c5bf841117221faa023c079100e030c40983750b5e1f1c1238047007a2a0c45380e116fe1d1c5c187ea808f1f1c418878103c2063a01ac035004f009c3b2403580520014417803505a2201c055804702661d1c0618813009e094c1218001007a012a027c1330e8e0fdc1ba879b00361ecc00080e10496088401e8bab07c900f61d083030079012e3d9801301c229ea023c82f0f8e1e6c2b585750b5e030c4098375008e1694244804b04aa090c3d9404b9062)))) (q (q (ReplayFast.packedGroup 6 0x255c0918809010b16e4075405180060044048801b02ae014439d877503960442028c0110012024400d80510e121cbc39a87430e560c0c0c289d9153a02ec01c88fe80a3006c0088111010a021c02887f70fce1ebc3be807f009203844924051803606fc181876e808f0d7c023400989ea01a4002800906560c842cb84130a62014415780a700ea125c2898094814f0024190806909ea0cac209805106420abc27a832b082602442cb8531002202cc05340b98036093c128824b0f3a00943b440a78a2605aa028c0910542006c008800506020ae405981570e761cbc395873704920144130400980d20044002835f060200243e684b7095602e44054009800a01a41af80a70602006c00880090e2a1ccc3cf812301c228ea004c00500d20d7c0538301068a006c008809f0ab612dc25084ab01721cfc40f87ab0e3e0bdc00480e10246208451c84bf145d02e627a80d501221ca4059c1cf0619029e00287cf096e1d6a04fc3ef0166027c084873b07ea0fc405340b7813e1cec05583f5054e1cd2059c0b50032041c055c0ab0802100c1fe87db016301a43f840ab8e6e0ffc1fc80a78e6a01a439e40a387ea0fc43e480690f9d027e1fe83f7037201a4404409b8ec2000c3ae4099800a206400182f7054a2052043c0050e361c5c18187230006021a042cc6b010a28e407e894e812f1cfc2568728812b1c841e787f4810f1c7c17b84970e41021663589b880f3135405e80dc80eb1c7c1e787f280e71f5c25b876280df0364002406d81ca0012035c0c10009019e3f484b30ea5018e03187e107e21f7a031c3f507f62022030c0050e9212b4251877905121dea02fc0050fc612b43a94055800a1f442568750809f06dc002403f8cd219fc00fc05f03b1004600f813d026e104401f8277003e001400880378f7e12b43a740118022007c09b813d0822042c047807b006e16440028247009e12b43aa8011003e04f409b8411021601ec0478037048e00fc034802d0b2200142ad80550e361c5c1b880b280ab156c1e7805507060e1c2a18467021d015634b83170da500fe008801f027a04dc208810b00f6023c01b8591000a00fc0268247009e129439288110ff2025c2c1404f8ab61c7c40587f3079e0dc41f98383027e1a5c26a86d2809b00143df84a50f8900fe008801f026e04f4208810b011e0134016800302ae0d2403d80370b2200142ad803f0e261eec3dc876b079e0dc41248064809b13e409f403f8022007c09e81370822042c03d808f006e091c0018157069207842c8811f000a156c31e85930d2619bc02a803f009e013427c8725088e12c41ae871480ab1fe40e28770809f164412383490ab618f4349803f009a1c94391871b0e2e07340c28303161101362c882470ab6164c33783cf038a025c087403f8e1a07741494037803600142ad879d0f461c443d383f3079e163c1b88583070604fc2b285630d2e13543d287ad0da6054c12685130ed2055c018c0050f5612943d8402d860e1fbc1fa87da803f087c071802502b2087c0c5802d004a038c0a5821b0036004401385bb003d00b60828139081a0242013c003007200142ad81df004e1d643b087630e9a1d240c280d1096209243a882110ea60c0c5bc83f50a3a0282013c00509660dec47c817f16010096002809d02ae054200bc75d0966208a009c27b0009004605a8011027204dc048840507d6155c122818b002607e2008c0c308160fac2ab854f0592029c09e82450062032a002c01702de20740088005102600b4013813908160b241f580a70a9e155c00d8025000200c610d826d0429009e39380b50ff60f2c00c8107004e048c3a34019816a0062016c727103a02d43fd83cb0f8e04f40948027003300640484027820e272c03f87468033102c084400582de00143a380110e4e005c40e801b0f6600640128781000209240c580e3043601ec047814b0ff6157c0fe86950d2e0b040138003105e1d9401c84dd030a069c0bf88f8804f1e041f8858f104a139c369402582de055c04e822c803320741f8858f0e4e1f1c09e8285048e041c20a841700f61fec3f5855f03fa1a5c36981c309ca026a002c16f00c205bc0088727002e207409180ef027200640028037145e130451e8039118e1d9419381bc803300dc51c4011802e05bc40e8011016a204c2c783f1004a1fac00c84150e8e009c41784db060600b4403842d083a2da4456899b151e1a9c07c86d2805b0014018816f004e20bc01682ef00220de40cb402d802200c40b78019082a1d1c2cb8599004a1fac00b881d016a204c1f8858f09b60c0c01f804d05420ac4412855d08ae00b426284ff0a6220c41a980cd151603e44cb402d89b61b0436286890d0e00b418f814b009206cc3c0404d816a204c40e8087100e10b420e8b5516be0c644cd403f811a0042018c16f0022006420a87470b3200943f580b51026005c40e80050fb20b4c1b28351017a20bc1818a8b16ba265c17280f5068e0e344f6401982de00943f58011016a204c00b881d000a00c400c87d905a20d441bc8bb500ea0e3c3a382b7000620bc1818a8b16ba265c17680f31232033c5584019800a005c0b78011004a00c43f580b51026207400c841b083a201c2bb837900ea0d0401383b1191220bc181804d156210cc5ae401982de004401f8005002e009401887eb016a) (q (ReplayFast.packedGroup 6 0x13e4258832d055e1f32029c01d0aa60174015805301ba055c1a4402b803a154c1f4801b00b20d6c07882af09f211040154059809a091c0184053803600742a9805d006a0db400280090ab6016427c803900ca10041fc8019053e014a00cc0190009016600e85530a9e0fa40d6832d0b3611042ce80f106d60084177848a807f139426d8820806b16442c687ae804f009c1dc83c90ffd009e3f683bf0fe1006640d84a51029004e20483e9083600741be836d016a00142c0806909ea06b41af82d1040a006400984a10f9600d43e740198aa6153c0dd40138fea00d440b40118022202c02387cd096e1d62008c005095a1d62005c0b50e6e0ee41e4873900161cf2004c075045e016400980090022001401f8019004e2044258849b0f9a20340cf828b02ca0ac4048403f8026055c03a822f000611940048011007e001202cc05900eb002402dc0050036090202cc01100b208bc009800308ca00240028157007f00fc25981070e521d24213809a80b3163c009800300120044002807b00b201d43a281570212023c1a4877f08221fe4124805b103501d602c822f07ae004c001800900220014259849b00ea02440b2810902ae10441a48027033e11dc3fa877b06aa0a841248260804f004c0ab8009029607d40134075811e1ca202cc07b045e163c0098003001200142ad80ef07ee092c070809102ae0d2400b804109661b4c3098103002e015c024875280af055c3a440418efe0dec04a87e8802f13e406a40138012004c0048017000900fe083874506f6044201cc0050ff212943f9402183320012004c011000a00240838019004200e4407800305ee05b44054039800a002400881090822008404c84170036024c083808f00f6027c2ad80390006055c3d787f70e46007c3be8249008100e60108005009e0bdc41084ad0ec1008600480110212105c20885970036024c083808f003201ec04f80050072015c010819101020924042803f0f761edc3dc81190f7d00fe124855b04be190c34b86c300b200fc0c2830300fa2a7438f8129102901663ef87170fb607f43f04021807200240088109082e027c002805900be041c03d80190036023c0848411082e015c123809309b600fc26d810700f6006400d808f0212105c02b8303048e0424208801b0126041c047855b0cfe1b4c334869700ea1c643f88129004209f203ac08f00f60dc41c1838500ea0f3c0c683c902f1016601b80a680af0aec04987a30e221e9c3d087ab079e0dc415584e5044e0c0c58a825b0296066c0eb8768807300240088109082e1044083808f0036006403d809f000a156c0ab80390f461c443d387a90f421da41b881fd06061a3c34b869f0dce097c1ef81ed0f3a106c0548782807300240088109082e055c00f84110036024c083808f003201ec04f80050ab600e43ba876f0e1a1ddc3b8830303fa0dc434786970d3e1b9c36983df03da091c20d876701521daa01cc0090022042420b8157003e104400d8093020e023c00c807b013e00142ad8249007e00e438b87db00821f8201fc7ef00b6202201cc185049200240088109082e055c00f801b0126027c002855b00b2004418180090212105c0ab801f020e0594265845518f211c2004c0110012006404f80050036024c05080c500ae01fc01c870b095a1c7c00181570e460614386403980fe0014008801b0032025c05980b9016a156c09080af018e00e43aa8173095a12dc251817f0fe61f2c3fa828102ae084401f40c78022006405a89c3135a08d401c875503e222e40bb820705c102be00c80ae80ff0014008801b0032025c05a87a30e2201fc09080390e9a22e4256817f0f56088c4e040b3803202d405987a3015e1c42059c01904e207c405a82550f161c3c057c3cf0165015e0028011001200640508097003602d404f87090e5e1cdc12383cf017a1cb413881e904aa0a8c02b80af13cd0316002801100120064050801b016a027c08887090e5e1cdc12383cf017a1cb45b68ba916d502f605a873701771ca40f7801b0126001425684b709461cfc399874109e6055c08b80d704220db4150801f04b5028604b8731010e044204bc18b043d021e00d879d010e000c0ab87c3030a1daa043c01b0f3a00dc04380a705ee06143e1405180a21cc2042c0a5043d01463e187bb0f6e02843ce40098022027c0048051010a006c04b8037014e02ec39d872f0e7e1cd43a1818504920c0c1044037800a027401b40bb8172006c04980050ab6007c32186c3014e017c05d880b0f56028441040bb800a12b43ac876100fa1d32053c0050ef212b43a4409780120144042801b012d020e0c28082812f001402f80970022001405d84ad0eb21d843a680a70e1502ee40587ab0e3e2084053c0e102420c0c51c40a1830a0252043c0050f7e125c3e0408585ee013a028c05109e6000c0048011013e00142ad801b02ae021c05387090e5e1cd43a1872b030a0c0c1248a9d010a1cf409480a10e6213fc0ad821e810b13cc04240a780360044053876f0efa1c343b4830301c228e409180850eed029e00d8011014e02ec02480bd0e221ebc181895f024602143d440bd802203840c2893d0e46048c042809881771e840c287e6814f006c04a87a10e2e03845178123010a1f8204ac04912fe250c18180e10f5d021e00d871b0e761f7c3ba80490396) (ReplayFast.packedGroup 6 0x4e00284a30e9e0034232809b001600042508751008e1d4c18184db08b2002400b847902d213cc2c780ad0ab619fc33986690d7a131427f847f066a25d42d682d50a6214cc2bb815305e6076c2d2875b11de06441298bb7005d0046279845d0a2615d4019848a801f11742898575007a122a006c00d000a003c25680190e9d0036004800b0002001400784ab002e125c0088015095a163c2ad8273009e01543a4815903b60bdc12687610ce6193c35e801b0e9a0ccc0068013047a03b40708728802f0f5c1f983f1014602dc00b82a70116018c0988106802f02c4016401589b2139c3be82f70ef5004e03e8185052e2dac27f804b0f110046002800f095a12ac3a88011000213dc00583d7001206c40e38013004e045405b4013801e00142568001009e0bdc3b084d900361d34123800d0016163c2ad8b86802300dc000400f8002002c004801b009e006401482f71042006c3d5821d01da1cfc0708a7b14c2144c2608a80800300140a8800b00120014001800f02ae00041878011003601043a2855b011203b400a80348023006c005858f000a000c0ab834900020fd42ad80110ce61af400984b30e9a077c00284b3002e06143a4401780160c0c5bd851d1611004600284b302ae00240128089002a1d3c123805a8003000c0028001105a1f9c00e84b104221f52000c0010fd2005c1088010802f01cc00240018006055c1a4800f00160014258849b003e008c01080170002006c3cf82110f59000600284b1093600c40a5800b0b1e00242ad822f0492061400086730c86193c35e82c1034e071c28e84c708aa15241ad81f3047e0abc12980e1025e1cca010c00b001e0014258802302ae007c24d84b300060d242c7855b03c200840e6824d0ce6190c003864f058206140d38b6b029600c40158788806313e419d819f055e1f4a011c3d707de00b41f980f109f208ac3e5401f800a126c258801f0ef500863db87c104221ed200fc76f04221db200ec005105a126c413401780ce0012008c00501a21d8c2518828801f005c001800b07ae0024056801b02ae023404b803103c209c4007801300b6007400f80110ede1d9c395830304aa0384541401f80a21daa00ec4150215004e0018005105a12cc0104011830a008c3f4879906060954589400b801602d4035800b016a1d6400580b5000a12b425b84a310161f34194880c8017006c00480110026002c0ab84f7006e09a40d9805f009e071c0a582f7004e00fc00e80b9048e1e9c397840b003d009e1f780ab003f0224085401d809e0bdc00280930ab618f4344801d001a0d3200ec7a30f5e07943d5400d828a013a005c069000a0024008801b0026024c00f800d004a076c005400d8ab60224076829f024e1e3c031877505ce00343dd400b80d2002c0138039003a030c39d403981861dd2013c0c30f7500760058011003e030c00887df0092006c3d38013012602ac002855b0c860b04339864f00120d3c0e58b6b03561e3c0a580388017004c2d68011003e006c0098093015600142ad863d0dc6007439d800b0e6e2db405d872c803b00740a580130156004400f801b012600142ad80690ce6193c0048061004e1ef404c87a9030a2dac3c88039843a046a013c011002601a4055801b003e001400e814b00c20d3c01381250f6e021c024897702f61d3a013c09300860d1405f853b0292166427f8027101e072c038880a803b004400980ab00d20d3c00d8093003e00142ad867f0d5e00743be87710ede1dac3958777079208c4092843f0ef20d1405f401d8022004c0558069069e006c049801f000a156c32182c1007200ec00e8043068a02fc29d8599004e1fbc3ef880b0462203a013c55b07d20b2420d80270089010e2ad867f0d5e10f4095841b004e0ddc173403b80360044009801f012602ac002855b0c7a1b8c39d800b16da1cb4002800b017900e63f080990f521cf402482e8803b04943db8087046d004e00880050182006c00480ad000a156c009800302ae00740f0803104e2003c01a84b30042001c3a78749004706140e6802306ce2c0a011c1851612297c509897716060bf408980770086095c12a8022806b1fe43f487c50f621e64416877f07fe091c0f4825503e500c60ab81e10006006c004821d01da00ac3f4874506f61dfc02489788057002410e800509661d3c0108057039a001c0c28b008043000c3b0401d8026055c001826f003600d40048005043e025c076807b00420074012802b0ff212cc3aa402b8ab60dbc1dc806508020ffc39a4025803602e439782490e5500860f7837d022e05d200ec005100a12cc3ab4013807201b40098019843e0094052401387fe006c0188591004201e4002855b009a016431e867f0d5e030c00c83c90026102c00e841b07da0db41be825b00760aac2b28800803b0c4421c83530e89004e1ff83e907d6106c1b6843904b60d4c15588228023006c002801300d2014c03d801100d6007420482c90056154c1f4805d083600d40378039009a037403a80c3003101d62ad83f9008a18f4092803b0216159439c406f8812030c078401180220012034c009034a087a009c0050026102416480c3004d004e00980050fde01bc40883cd09361f34108880c80270014009806905cd014e00280530023004c0084053800a014c20480c080a70014029806f1022))) (q (ReplayFast.packedGroup 2 0x6142c98b090c7e0c0c0d3825d00250056007875e80271f4c02387e4802300340008013001f00440074013800e00340ab877a800f006c004800d000a128c0008013013a001c3a484650136002c2508751008e1d4c18184db08b2005c2ad80830e99001e3a48249000d004e00284a3001a1d3c009824d00ad) (q (ReplayFast.packedGroup 1 0xe0348001001a001c001800f0f81000e03480110322076c00280090002003400380030016156c00a84b70392005c009800f104d004e124858f09ba) (ReplayFast.packedGroup 0 0x70006064c000800f0019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22826 : (runProg 6 (evenMask 217) (s22826,get4 s22826 0) p22826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h52 h64 h69 h84 h90 h94 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u69 Z4600 69),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1355,(R Z7183 u77 77),Z1355,Z1355⟩,(R u62 Z2367 62),Z3424⟩,⟨⟨Z458,(R (R Z6077 u70 70) u101 101),Z458,Z458⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z7361 u28 28) u77 77),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u52 Z2622 52),Z3663⟩,⟨⟨Z676,(R Z6829 u28 28),Z676,Z676⟩,⟨Z1877,(R (R Z7633 u28 28) u85 85),Z1877,Z1877⟩,Z2826,(R (R u69 Z3902 69) u84 84)⟩,⟨⟨Z1025,(R (R (R Z6978 u70 70) u85 85) u108 108),Z1025,Z1025⟩,Z2157,Z3071,(R u69 Z4248 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u69 Z4680 69),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1426,(R Z7259 u101 101),Z1426,Z1426⟩,Z2412,Z3498⟩,⟨⟨Z519,Z6497,Z519,Z519⟩,⟨Z1712,(R Z7444 u28 28),Z1712,Z1712⟩,(R u52 Z2674 52),Z3735⟩,⟨⟨Z770,(R Z6878 u108 108),Z770,Z770⟩,⟨Z1950,(R (R Z7677 u85 85) u101 101),Z1950,Z1950⟩,(R u52 Z2897 52),(R u69 Z4032 69)⟩,⟨⟨Z1086,(R Z7037 u77 77),Z1086,Z1086⟩,Z2210,(R u127 Z3257 127),(R u69 Z4380 69)⟩⟩,⟨⟨⟨Z261,Z4774,Z261,Z261⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z7308 u77 77) u85 85),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,Z2482,Z3545⟩,⟨⟨Z564,(R Z6752 u85 85),Z564,Z564⟩,⟨Z1768,(R Z7501 u85 85),Z1768,Z1768⟩,Z2735,Z3805⟩,⟨⟨(R u1 Z814 1),(R (R Z6919 u70 70) u77 77),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),(R (R (R Z7755 u28 28) u101 101) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57),(R u69 Z4104 69)⟩,⟨⟨(R u7 Z1145 7),Z7071,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2249,Z3319,(R u69 Z4452 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5665,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1574,(R (R (R Z7333 u28 28) u77 77) u85 85),Z1574,Z1574⟩,(R u121 Z2544 121),Z3610⟩,⟨⟨Z609,Z6797,Z609,Z609⟩,⟨Z1827,(R Z7578 u28 28),Z1827,Z1827⟩,(R u62 Z2786 62),Z3859⟩,⟨⟨Z940,(R (R Z6942 u70 70) u108 108),Z940,Z940⟩,⟨Z2070,(R Z7836 u101 101),Z2070,Z2070⟩,Z3018,(R (R u69 Z4176 69) u84 84)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R (R Z7131 u28 28) u101 101),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,Z2318,Z3372,(R u69 Z4528 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u69 Z4624 69),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1373,(R Z7209 u101 101),Z1373,Z1373⟩,(R u126 Z2382 126),Z3441⟩,⟨⟨(R u90 Z478 90),(R (R Z6253 u28 28) u77 77),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1649,(R (R Z7379 u77 77) u108 108),Z1649,Z1649⟩,Z2658,Z3684⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R Z6845 u28 28),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R Z1893 u5 5),(R (R Z7637 u85 85) u101 101),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2848,(R u69 Z3976 69)⟩,⟨⟨Z1041,(R (R Z6993 u28 28) u70 70),Z1041,Z1041⟩,Z2167,(R (R Z3120 u108 108) u122 122),(R u69 Z4328 69)⟩⟩,⟨⟨⟨Z141,(R u69 Z4700 69),Z141,Z141⟩,⟨(R u90 Z1433 90),(R Z7282 u101 101),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u127 Z2433 127),Z3505⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z6579 u101 101),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1726,(R Z7450 u28 28),Z1726,Z1726⟩,(R u52 Z2679 52),Z3752⟩,⟨⟨Z777,(R (R Z6889 u70 70) u85 85),Z777,Z777⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z7699 u101 101),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,Z2913,(R (R u69 Z4052 69) u84 84)⟩,⟨⟨Z1100,(R Z7047 u101 101),Z1100,Z1100⟩,Z2226,(R u127 (R Z3261 u125 125) 127),(R u69 Z4396 69)⟩⟩,⟨⟨⟨Z267,Z4852,Z267,Z267⟩,⟨(R u62 Z1509 62),(R (R Z7314 u77 77) u101 101),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2500,Z3574⟩,⟨⟨Z577,(R Z6765 u77 77),Z577,Z577⟩,⟨Z1782,Z7513,Z1782,Z1782⟩,Z2743,Z3823⟩,⟨⟨(R u1 Z827 1),(R (R Z6923 u70 70) u77 77),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2032,(R Z7782 u101 101),Z2032,Z2032⟩,(R u57 Z2946 57),(R (R u69 Z4124 69) u84 84)⟩,⟨⟨Z1193,(R Z7076 u101 101),Z1193,Z1193⟩,Z2254,Z3326,(R u69 Z4472 69)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5691,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1580,(R (R (R Z7339 u77 77) u85 85) u108 108),Z1580,Z1580⟩,Z2585,Z3615⟩,⟨⟨(R Z621 u5 5),Z6809,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1836,(R Z7590 u28 28),Z1836,Z1836⟩,(R u62 Z2792 62),Z3864⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R Z6953 u70 70) u101 101),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R (R Z2080 u72 72) u103 103),(R u57 Z3033 57),(R u69 Z4200 69)⟩,⟨⟨(R u57 Z1248 57),(R Z7146 u101 101),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2345 u77 77) u101 101) u125 125),Z3378,(R u69 Z4544 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u69 Z4640 69),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1386,(R Z7221 u101 101),Z1386,Z1386⟩,(R u126 Z2390 126),Z3447⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z6327 u101 101),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R Z1653 u94 94),(R (R Z7388 u77 77) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2663 u116 116),Z3708⟩,⟨⟨(R u7 Z713 7),Z6856,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1925,(R (R (R Z7648 u28 28) u85 85) u108 108),Z1925,Z1925⟩,(R u127 Z2853 127),(R u69 Z3996 69)⟩,⟨⟨Z1076,(R (R Z7005 u70 70) u108 108),Z1076,Z1076⟩,(R (R Z2185 u108 108) u122 122),(R u62 (R u57 Z3131 57) 62),(R u69 Z4344 69)⟩⟩,⟨⟨⟨Z163,(R u69 Z4724 69),Z163,Z163⟩,⟨Z1450,(R Z7296 u77 77),Z1450,Z1450⟩,Z2459,Z3522⟩,⟨⟨Z548,(R Z6716 u70 70),Z548,Z548⟩,⟨Z1752,(R Z7474 u101 101),Z1752,Z1752⟩,(R u52 Z2683 52),Z3760⟩,⟨⟨Z797,(R (R Z6897 u70 70) u108 108),Z797,Z797⟩,⟨(R u7 Z1981 7),(R Z7720 u101 101),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2925 u116 116),(R u69 Z4072 69)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R Z7056 u77 77) u85 85),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,(R Z2238 u108 108),(R u127 (R u126 Z3294 126) 127),(R u69 Z4412 69)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4917 u84 84),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u62 Z1520 62),(R Z7323 u77 77),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2505 u108 108),Z3591⟩,⟨⟨Z584,(R Z6770 u77 77),Z584,Z584⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z7533 u101 101),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,(R (R (R Z2770 u85 85) u101 101) u125 125),Z3830⟩,⟨⟨Z883,(R (R Z6927 u70 70) u77 77),Z883,Z883⟩,⟨Z2041,(R Z7803 u101 101),Z2041,Z2041⟩,(R u121 Z2957 121),(R (R u69 Z4144 69) u84 84)⟩,⟨⟨Z1200,(R Z7101 u101 101),Z1200,Z1200⟩,Z2259,Z3337,(R u69 Z4492 69)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5747,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z7347 u77 77) u101 101),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R (R Z2608 u116 116) u122 122),Z3620⟩,⟨⟨Z653,(R Z6814 u108 108),Z653,Z653⟩,⟨Z1848,(R Z7612 u101 101),Z1848,Z1848⟩,(R u126 Z2807 126),Z3874⟩,⟨⟨(R u52 Z974 52),(R Z6962 u70 70),(R u52 Z974 52),(R u52 Z974 52)⟩,(R u57 Z2089 57),(R u121 Z3047 121),(R u69 Z4216 69)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z7173 u77 77),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u62 Z2351 62),Z3386,(R u69 Z4564 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4660 69),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,(R (R Z7234 u85 85) u108 108),Z1392,Z1392⟩,Z2396,Z3470⟩,⟨⟨Z499,(R Z6449 u85 85),Z499,Z499⟩,⟨(R Z1658 u94 94),(R Z7423 u85 85),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u52 Z2670 52),Z3716⟩,⟨⟨(R u7 Z722 7),(R Z6869 u101 101),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,(R Z7672 u85 85),Z1937,Z1937⟩,Z2878,(R u69 Z4012 69)⟩,⟨⟨Z1080,(R (R (R Z7023 u70 70) u101 101) u108 108),Z1080,Z1080⟩,Z2189,(R u126 Z3207 126),(R u69 Z4360 69)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4747,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨Z1469,(R (R Z7301 u77 77) u101 101),Z1469,Z1469⟩,(R Z2475 u64 64),Z3528⟩,⟨⟨Z555,Z6733,Z555,Z555⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7489 u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2719,Z3778⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R (R Z6911 u70 70) u101 101),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u7 Z1990 7),(R (R Z7742 u28 28) u101 101),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2929 u116 116),(R u69 Z4088 69)⟩,⟨⟨(R u7 Z1137 7),(R (R Z7062 u77 77) u101 101),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2245,(R u126 Z3304 126),(R u69 Z4432 69)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5270,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1556,(R Z7327 u77 77),Z1556,Z1556⟩,(R u57 Z2518 57),Z3596⟩,⟨⟨(R Z597 u108 108),(R Z6781 u85 85),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u52 Z1821 52),(R Z7569 u85 85),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u62 Z2777 62),Z3839⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R (R Z6936 u28 28) u70 70),(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨Z2053,(R (R Z7819 u101 101) u108 108),Z2053,Z2053⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R u69 Z4160 69) u84 84)⟩,⟨⟨Z1223,(R (R Z7112 u85 85) u101 101),Z1223,Z1223⟩,Z2304,Z3353,(R u69 Z4508 69)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5800,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1620,(R (R Z7355 u28 28) u77 77),Z1620,Z1620⟩,Z2613,Z3645⟩,⟨⟨Z660,(R (R Z6819 u28 28) u85 85),Z660,Z660⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7619 u101 101) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u126 Z2815 126),Z3878⟩,⟨⟨Z982,(R (R (R Z6972 u28 28) u70 70) u85 85),Z982,Z982⟩,(R u121 Z2112 121),(R u127 (R u121 Z3057 121) 127),(R u69 Z4232 69)⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7177 u77 77),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u62 Z2360 62),Z3413,(R u69 Z4580 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4608 69),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1358,(R Z7190 u85 85),Z1358,Z1358⟩,(R u62 Z2368 62),Z3425⟩,⟨⟨(R Z461 u26 26),(R (R Z6079 u70 70) u101 101),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1637,(R (R Z7364 u77 77) u101 101),Z1637,Z1637⟩,(R u52 Z2623 52),Z3668⟩,⟨⟨Z677,(R Z6833 u101 101),Z677,Z677⟩,⟨Z1879,(R Z7634 u85 85),Z1879,Z1879⟩,Z2829,(R u69 Z3914 69)⟩,⟨⟨Z1028,(R Z6983 u70 70),Z1028,Z1028⟩,Z2159,(R (R Z3094 u28 28) u64 64),(R u69 Z4316 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u69 Z4684 69),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1427,(R Z7278 u101 101),Z1427,Z1427⟩,(R Z2427 u63 63),Z3500⟩,⟨⟨Z529,(R (R Z6545 u28 28) u101 101),Z529,Z529⟩,⟨Z1713,(R Z7446 u28 28),Z1713,Z1713⟩,(R u52 Z2675 52),Z3737⟩,⟨⟨Z771,(R Z6884 u70 70),Z771,Z771⟩,⟨Z1961,(R (R Z7678 u85 85) u108 108),Z1961,Z1961⟩,(R Z2902 u64 64),(R u69 Z4036 69)⟩,⟨⟨Z1088,Z7038,Z1088,Z1088⟩,Z2211,(R u127 (R Z3258 u125 125) 127),(R u69 Z4384 69)⟩⟩,⟨⟨⟨Z263,Z4777,Z263,Z263⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R Z7309 u77 77),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,Z2488,Z3546⟩,⟨⟨Z573,Z6757,Z573,Z573⟩,⟨Z1771,(R (R Z7502 u28 28) u85 85),Z1771,Z1771⟩,Z2738,Z3806⟩,⟨⟨(R u1 Z817 1),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1998,(R (R Z7756 u28 28) u101 101),Z1998,Z1998⟩,(R u57 Z2940 57),(R u69 Z4108 69)⟩,⟨⟨(R u7 Z1146 7),(R Z7072 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2250,Z3321,(R u69 Z4456 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5670,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1577 u63 63),(R (R Z7334 u77 77) u85 85),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2556 u81 81) u97 97),Z3611⟩,⟨⟨Z611,(R Z6800 u101 101),Z611,Z611⟩,⟨(R u52 Z1828 52),Z7579,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 Z2787 62),Z3860⟩,⟨⟨Z942,(R (R Z6947 u70 70) u85 85),Z942,Z942⟩,⟨Z2073,(R (R Z7837 u101 101) u108 108),Z2073,Z2073⟩,(R u57 Z3020 57),(R (R u69 Z4180 69) u84 84)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R Z7133 u28 28) u108 108),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,Z2319,Z3373,(R u69 Z4532 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4628 69),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1377,(R Z7211 u108 108),Z1377,Z1377⟩,(R u126 Z2384 126),Z3443⟩,⟨⟨Z479,(R (R Z6269 u77 77) u101 101),Z479,Z479⟩,⟨Z1650,(R (R Z7383 u77 77) u101 101),Z1650,Z1650⟩,(R Z2660 u116 116),Z3689⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R Z6847 u28 28),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨(R Z1894 u5 5),(R Z7638 u85 85),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R Z2849 u63 63),(R (R u69 Z3980 69) u84 84)⟩,⟨⟨(R Z1046 u5 5),(R (R (R Z6995 u28 28) u70 70) u101 101),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2169,(R (R (R Z3121 u108 108) u116 116) u122 122),(R u69 Z4332 69)⟩⟩,⟨⟨⟨Z158,(R u69 Z4704 69),Z158,Z158⟩,⟨(R u90 Z1436 90),(R Z7283 u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u127 Z2439 127),Z3517⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z6653 u101 101),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1729,(R Z7455 u101 101),Z1729,Z1729⟩,(R u52 Z2680 52),Z3753⟩,⟨⟨Z779,(R Z6892 u70 70),Z779,Z779⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z7712 u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,Z2914,(R u69 Z4056 69)⟩,⟨⟨Z1101,(R Z7049 u108 108),Z1101,Z1101⟩,Z2232,(R u127 (R u126 Z3291 126) 127),(R u69 Z4400 69)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4861,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u62 Z1510 62),(R (R Z7320 u77 77) u85 85),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2501 u108 108),Z3575⟩,⟨⟨Z578,(R Z6766 u77 77),Z578,Z578⟩,⟨Z1787,(R Z7516 u101 101),Z1787,Z1787⟩,Z2744,Z3824⟩,⟨⟨Z864,(R (R Z6924 u70 70) u77 77),Z864,Z864⟩,⟨Z2033,(R (R Z7783 u101 101) u108 108),Z2033,Z2033⟩,(R u57 Z2948 57),(R (R u69 Z4132 69) u84 84)⟩,⟨⟨Z1195,(R Z7078 u108 108),Z1195,Z1195⟩,Z2255,Z3328,(R u69 Z4476 69)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5715,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u127 Z1583 127),(R (R Z7342 u77 77) u85 85),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2596,Z3616⟩,⟨⟨(R Z623 u5 5),Z6810,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u52 Z1837 52),(R (R Z7591 u28 28) u101 101),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u126 Z2800 126),Z3866⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z6959 u70 70) u85 85),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,(R (R Z2081 u72 72) u103 103),(R u57 Z3034 57),(R u69 Z4204 69)⟩,⟨⟨(R u57 Z1253 57),(R Z7152 u101 101),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R (R Z2346 u77 77) u101 101) u125 125),Z3382,(R u69 Z4548 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u69 Z4644 69),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1388,(R Z7227 u85 85),Z1388,Z1388⟩,(R u126 Z2391 126),Z3456⟩,⟨⟨Z493,(R Z6377 u101 101),Z493,Z493⟩,⟨(R Z1654 u94 94),(R Z7399 u85 85),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2664 u116 116),Z3710⟩,⟨⟨(R u7 Z716 7),(R Z6863 u101 101),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R (R Z7654 u85 85) u101 101),Z1928,Z1928⟩,(R u127 Z2856 127),(R u69 Z4000 69)⟩,⟨⟨Z1077,(R (R Z7010 u70 70) u101 101),Z1077,Z1077⟩,(R (R Z2186 u108 108) u122 122),(R (R u62 Z3194 62) u64 64),(R u69 Z4348 69)⟩⟩,⟨⟨⟨Z164,(R Z4733 u84 84),Z164,Z164⟩,⟨Z1455,(R (R Z7297 u28 28) u77 77),Z1455,Z1455⟩,Z2461,Z3524⟩,⟨⟨Z550,(R Z6718 u70 70),Z550,Z550⟩,⟨Z1755,(R (R Z7475 u101 101) u108 108),Z1755,Z1755⟩,(R u52 Z2684 52),Z3761⟩,⟨⟨Z800,(R (R Z6901 u70 70) u77 77),Z800,Z800⟩,⟨(R u7 Z1984 7),(R Z7722 u101 101),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2926 u116 116),(R u69 Z4076 69)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R Z7058 u28 28) u77 77),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,(R Z2239 u108 108),(R u126 Z3301 126),(R u69 Z4416 69)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z5173 u84 84),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1553,(R Z7324 u77 77),Z1553,Z1553⟩,(R Z2506 u108 108),Z3593⟩,⟨⟨Z586,(R Z6772 u77 77),Z586,Z586⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z7553 u101 101) u108 108),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,(R (R (R Z2771 u85 85) u101 101) u125 125),Z3833⟩,⟨⟨(R Z885 u26 26),(R (R (R Z6928 u70 70) u77 77) u108 108),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2044,(R (R Z7804 u101 101) u108 108),Z2044,Z2044⟩,(R u121 Z2961 121),(R (R u69 Z4148 69) u84 84)⟩,⟨⟨Z1203,(R Z7107 u85 85),Z1203,Z1203⟩,Z2261,Z3339,(R u69 Z4496 69)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5754,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R (R Z7349 u77 77) u108 108),Z1606,Z1606⟩,(R (R Z2610 u116 116) u122 122),Z3627⟩,⟨⟨Z654,Z6815,Z654,Z654⟩,⟨Z1851,Z7613,Z1851,Z1851⟩,(R u126 Z2809 126),Z3875⟩,⟨⟨Z976,(R Z6964 u70 70),Z976,Z976⟩,(R u57 Z2091 57),(R u121 Z3048 121),(R u69 Z4220 69)⟩,⟨⟨(R u121 Z1274 121),(R Z7174 u77 77),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2354 62),Z3388,(R u69 Z4568 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4664 69),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1421 90),Z7239,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2401,Z3471⟩,⟨⟨Z503,(R (R Z6453 u28 28) u85 85),Z503,Z503⟩,⟨(R u1 Z1663 1),(R (R Z7424 u28 28) u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2671 52),Z3719⟩,⟨⟨(R u7 Z723 7),(R (R Z6870 u101 101) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1945,(R (R Z7673 u85 85) u101 101),Z1945,Z1945⟩,Z2882,(R u69 Z4020 69)⟩,⟨⟨Z1081,(R (R Z7024 u70 70) u101 101),Z1081,Z1081⟩,Z2196,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u69 Z4364 69)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z4751 u84 84),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1470,(R (R Z7303 u77 77) u108 108),Z1470,Z1470⟩,(R Z2477 u64 64),Z3530⟩,⟨⟨Z557,(R Z6742 u101 101),Z557,Z557⟩,⟨(R (R Z1763 u66 66) u97 97),Z7492,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2725,Z3782⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z6913 u70 70) u108 108),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u7 Z1992 7),(R Z7743 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2930 u116 116),(R u69 Z4092 69)⟩,⟨⟨(R u7 Z1139 7),(R (R Z7064 u77 77) u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2246,(R u126 Z3305 126),(R u69 Z4440 69)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5307,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1558,(R (R Z7328 u77 77) u108 108),Z1558,Z1558⟩,(R u57 Z2521 57),Z3606⟩,⟨⟨Z602,(R Z6783 u28 28),Z602,Z602⟩,⟨Z1823,(R Z7571 u85 85),Z1823,Z1823⟩,(R u62 Z2780 62),Z3840⟩,⟨⟨Z919,(R Z6937 u70 70),Z919,Z919⟩,⟨Z2055,(R Z7822 u101 101),Z2055,Z2055⟩,(R u62 (R u57 Z2966 57) 62),(R (R u69 Z4164 69) u84 84)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z7114 u85 85) u108 108),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,Z2310,Z3355,(R u69 Z4516 69)⟩⟩,⟨⟨⟨Z440,(R Z6005 u101 101),Z440,Z440⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z7356 u28 28) u77 77) u101 101),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u52 Z2618 52),Z3647⟩,⟨⟨Z661,(R Z6820 u85 85),Z661,Z661⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7620 u101 101),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u126 Z2816 126),Z3879⟩,⟨⟨(R u52 Z983 52),(R (R Z6973 u70 70) u85 85),(R u52 Z983 52),(R u52 Z983 52)⟩,(R u121 Z2115 121),(R u121 Z3058 121),(R u69 Z4236 69)⟩,⟨⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z7178 u28 28) u77 77),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u62 Z2362 62),Z3415,(R u69 Z4584 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4612 69),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1364 u28 28),(R Z7196 u101 101),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2377 126),Z3427⟩,⟨⟨Z462,(R Z6145 u101 101),Z462,Z462⟩,⟨Z1638,(R Z7365 u77 77),Z1638,Z1638⟩,Z2632,Z3675⟩,⟨⟨Z691,Z6834,Z691,Z691⟩,⟨Z1885,(R Z7635 u85 85),Z1885,Z1885⟩,Z2837,(R u69 Z3918 69)⟩,⟨⟨Z1032,(R (R Z6986 u70 70) u101 101),Z1032,Z1032⟩,Z2161,(R (R (R Z3118 u108 108) u116 116) u122 122),(R u69 Z4320 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u69 Z4688 69),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1430,(R (R Z7279 u101 101) u108 108),Z1430,Z1430⟩,Z2428,Z3501⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z6547 u28 28) u101 101),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1717,(R (R Z7447 u28 28) u101 101),Z1717,Z1717⟩,(R u52 Z2677 52),Z3738⟩,⟨⟨Z774,(R (R Z6885 u70 70) u77 77),Z774,Z774⟩,⟨(R Z1971 u101 101),(R (R Z7682 u85 85) u108 108),(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z2907,(R u69 Z4040 69)⟩,⟨⟨Z1092,(R Z7041 u85 85),Z1092,Z1092⟩,Z2212,(R u127 (R Z3259 u125 125) 127),(R u69 Z4388 69)⟩⟩,⟨⟨⟨Z264,Z4822,Z264,Z264⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R Z7310 u28 28) u77 77),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,Z2489,Z3550⟩,⟨⟨Z574,(R Z6758 u101 101),Z574,Z574⟩,⟨Z1776,(R Z7503 u85 85),Z1776,Z1776⟩,Z2740,Z3808⟩,⟨⟨(R u1 Z823 1),(R (R Z6921 u70 70) u77 77),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2030,(R Z7770 u101 101),Z2030,Z2030⟩,(R u57 Z2941 57),(R u69 Z4112 69)⟩,⟨⟨(R u7 Z1148 7),Z7073,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2252,Z3323,(R u69 Z4460 69)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5673,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1578 u63 63),(R (R (R Z7337 u77 77) u85 85) u101 101),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2560,Z3613⟩,⟨⟨Z615,(R Z6806 u85 85),Z615,Z615⟩,⟨(R u52 Z1832 52),Z7581,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u62 Z2789 62),Z3861⟩,⟨⟨Z943,(R Z6948 u70 70),Z943,Z943⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7845 u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u57 Z3021 57),(R (R u69 Z4184 69) u84 84)⟩,⟨⟨(R (R Z1234 u72 72) u84 84),(R Z7139 u101 101),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,Z2320,Z3375,(R u69 Z4536 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4632 69),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1379,(R Z7217 u28 28),Z1379,Z1379⟩,(R u126 Z2386 126),Z3445⟩,⟨⟨(R u90 Z482 90),(R (R Z6271 u77 77) u101 101),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1651,(R (R (R Z7384 u77 77) u101 101) u108 108),Z1651,Z1651⟩,(R Z2661 u116 116),Z3696⟩,⟨⟨(R u7 Z707 7),Z6849,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1895 u5 5),(R (R (R Z7646 u28 28) u85 85) u101 101),(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R Z2851 u63 63),(R u69 Z3984 69)⟩,⟨⟨(R Z1047 u5 5),(R (R (R Z6997 u28 28) u70 70) u108 108),(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z2180,(R u62 (R u57 Z3129 57) 62),(R u69 Z4336 69)⟩⟩,⟨⟨⟨Z161,(R u69 Z4712 69),Z161,Z161⟩,⟨Z1439,(R Z7294 u77 77),Z1439,Z1439⟩,(R (R Z2449 u79 79) u103 103),Z3519⟩,⟨⟨Z546,(R Z6661 u101 101),Z546,Z546⟩,⟨Z1749,(R Z7462 u101 101),Z1749,Z1749⟩,(R u52 Z2681 52),Z3756⟩,⟨⟨Z780,(R Z6894 u70 70),Z780,Z780⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z7718 u101 101),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,Z2920,(R u69 Z4064 69)⟩,⟨⟨Z1115,(R Z7053 u77 77),Z1115,Z1115⟩,Z2233,(R u127 (R u126 Z3292 126) 127),(R u69 Z4404 69)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4884,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u62 Z1515 62),(R Z7321 u77 77),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2502 u108 108),Z3579⟩,⟨⟨Z580,(R (R Z6767 u77 77) u85 85),Z580,Z580⟩,⟨Z1788,(R Z7523 u28 28),Z1788,Z1788⟩,(R (R Z2767 u85 85) u125 125),Z3825⟩,⟨⟨Z871,(R (R Z6925 u70 70) u77 77),Z871,Z871⟩,⟨Z2036,(R Z7786 u101 101),Z2036,Z2036⟩,(R u121 Z2955 121),(R (R u69 Z4136 69) u84 84)⟩,⟨⟨Z1197,(R Z7095 u85 85),Z1197,Z1197⟩,Z2256,Z3333,(R u69 Z4484 69)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5736,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u127 Z1586 127),(R (R Z7343 u28 28) u77 77),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2605,Z3617⟩,⟨⟨(R Z625 u5 5),Z6811,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u52 Z1838 52),Z7598,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u126 Z2803 126),Z3868⟩,⟨⟨Z971,(R Z6960 u70 70),Z971,Z971⟩,Z2083,(R u127 (R u121 Z3045 121) 127),(R u69 Z4208 69)⟩,⟨⟨(R u57 Z1254 57),(R Z7158 u101 101),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),Z3384,(R u69 Z4556 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u69 Z4652 69),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1390,(R (R Z7228 u28 28) u85 85),Z1390,Z1390⟩,(R u126 Z2393 126),Z3458⟩,⟨⟨Z494,(R Z6425 u101 101),Z494,Z494⟩,⟨(R Z1655 u94 94),(R Z7405 u101 101),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u52 Z2667 52),Z3712⟩,⟨⟨(R u7 Z719 7),Z6866,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R (R Z7661 u85 85) u101 101),Z1931,Z1931⟩,(R u127 Z2862 127),(R u69 Z4004 69)⟩,⟨⟨Z1078,(R (R Z7016 u70 70) u101 101),Z1078,Z1078⟩,(R Z2187 u122 122),(R u126 Z3201 126),(R u69 Z4352 69)⟩⟩,⟨⟨⟨Z165,Z4736,Z165,Z165⟩,⟨Z1461,(R Z7298 u77 77),Z1461,Z1461⟩,Z2463,Z3525⟩,⟨⟨Z551,(R (R Z6719 u70 70) u85 85),Z551,Z551⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7476 u101 101),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u52 Z2685 52),Z3762⟩,⟨⟨Z803,(R (R Z6905 u70 70) u85 85),Z803,Z803⟩,⟨(R u7 Z1986 7),(R (R Z7735 u28 28) u101 101),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2927 u116 116),(R u69 Z4080 69)⟩,⟨⟨(R u7 Z1132 7),(R Z7059 u77 77),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2243,(R u126 Z3302 126),(R u69 Z4424 69)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5264,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1554,(R Z7325 u77 77),Z1554,Z1554⟩,Z2507,Z3594⟩,⟨⟨Z589,(R (R Z6773 u77 77) u101 101),Z589,Z589⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z7567 u85 85),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,Z2772,Z3835⟩,⟨⟨Z887,(R Z6933 u70 70),Z887,Z887⟩,⟨Z2046,(R Z7805 u101 101),Z2046,Z2046⟩,(R u121 Z2962 121),(R (R u69 Z4152 69) u84 84)⟩,⟨⟨Z1205,(R (R Z7108 u28 28) u85 85),Z1205,Z1205⟩,Z2262,Z3351,(R u69 Z4500 69)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5759,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1608,(R (R Z7353 u28 28) u77 77),Z1608,Z1608⟩,(R Z2611 u122 122),Z3642⟩,⟨⟨Z657,Z6817,Z657,Z657⟩,⟨Z1857,Z7617,Z1857,Z1857⟩,(R u126 Z2812 126),Z3876⟩,⟨⟨(R u52 Z977 52),(R (R Z6965 u70 70) u101 101),(R u52 Z977 52),(R u52 Z977 52)⟩,(R u57 Z2095 57),(R u127 (R u121 Z3055 121) 127),(R u69 Z4224 69)⟩,⟨⟨(R u90 Z1328 90),(R Z7175 u77 77),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u62 Z2356 62),Z3390,(R u69 Z4572 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z4668 69),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1423 90),(R Z7242 u101 101),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2402,Z3472⟩,⟨⟨Z514,(R (R Z6469 u85 85) u101 101),Z514,Z514⟩,⟨(R u1 Z1672 1),(R (R Z7428 u85 85) u101 101),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2672 52),Z3722⟩,⟨⟨(R u7 Z725 7),(R Z6871 u101 101),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1948,(R (R (R Z7674 u85 85) u101 101) u108 108),Z1948,Z1948⟩,(R u52 Z2885 52),(R u69 Z4024 69)⟩,⟨⟨Z1082,(R (R Z7026 u70 70) u101 101),Z1082,Z1082⟩,Z2198,(R u127 Z3245 127),(R u69 Z4372 69)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R Z4755 u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨Z1471,(R Z7306 u77 77),Z1471,Z1471⟩,(R Z2478 u64 64),Z3531⟩,⟨⟨Z559,(R Z6748 u77 77),Z559,Z559⟩,⟨Z1765,Z7494,Z1765,Z1765⟩,Z2726,Z3801⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R (R Z6917 u70 70) u77 77),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u7 Z1993 7),(R (R Z7748 u28 28) u101 101),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2933 57),(R u69 Z4096 69)⟩,⟨⟨(R u7 Z1141 7),Z7069,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2247,(R u126 Z3306 126),(R u69 Z4444 69)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5418,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1564,(R Z7331 u77 77),Z1564,Z1564⟩,(R u121 Z2535 121),Z3608⟩,⟨⟨Z603,(R Z6787 u101 101),Z603,Z603⟩,⟨(R u52 Z1824 52),(R (R Z7572 u85 85) u101 101),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u62 Z2781 62),Z3854⟩,⟨⟨Z926,(R Z6939 u70 70),Z926,Z926⟩,⟨Z2067,(R (R Z7833 u101 101) u108 108),Z2067,Z2067⟩,(R u62 (R u57 Z2970 57) 62),(R (R u69 Z4168 69) u84 84)⟩,⟨⟨(R (R Z1230 u84 84) u87 87),(R Z7122 u101 101),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,Z2313,Z3357,(R u69 Z4520 69)⟩⟩,⟨⟨⟨Z447,(R Z6007 u101 101),Z447,Z447⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z7357 u28 28) u77 77),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u52 Z2619 52),Z3651⟩,⟨⟨Z663,(R Z6822 u85 85),Z663,Z663⟩,⟨Z1874,(R Z7622 u101 101),Z1874,Z1874⟩,(R u126 Z2818 126),Z3881⟩,⟨⟨(R u52 Z986 52),(R (R Z6974 u70 70) u85 85),(R u52 Z986 52),(R u52 Z986 52)⟩,(R u121 Z2121 121),(R u121 Z3059 121),(R u69 Z4240 69)⟩,⟨⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7179 u77 77),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u62 Z2364 62),Z3417,(R u69 Z4592 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4616 69),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1372,(R Z7203 u85 85),Z1372,Z1372⟩,(R u126 Z2380 126),Z3428⟩,⟨⟨(R Z465 u26 26),(R (R Z6245 u77 77) u85 85),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1640,(R (R Z7366 u77 77) u108 108),Z1640,Z1640⟩,Z2651,Z3677⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R (R Z6842 u28 28) u101 101),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z1888,(R Z7636 u85 85),Z1888,Z1888⟩,Z2838,(R u69 Z3934 69)⟩,⟨⟨Z1038,(R (R Z6992 u28 28) u70 70),Z1038,Z1038⟩,Z2162,(R (R Z3119 u116 116) u122 122),(R u69 Z4324 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z4696 69),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z1432 90),(R Z7280 u101 101),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u127 Z2430 127),Z3503⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R Z6577 u101 101),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1723,(R (R Z7449 u28 28) u108 108),Z1723,Z1723⟩,(R u52 Z2678 52),Z3739⟩,⟨⟨Z775,(R Z6888 u70 70),Z775,Z775⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z7691 u28 28) u101 101),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,Z2908,(R u69 Z4044 69)⟩,⟨⟨Z1098,Z7044,Z1098,Z1098⟩,Z2215,(R u127 (R Z3260 u125 125) 127),(R u69 Z4392 69)⟩⟩,⟨⟨⟨Z266,Z4842,Z266,Z266⟩,⟨(R u62 Z1504 62),(R Z7311 u77 77),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2495,Z3572⟩,⟨⟨Z575,(R Z6764 u77 77),Z575,Z575⟩,⟨Z1777,(R (R Z7506 u85 85) u101 101),Z1777,Z1777⟩,Z2741,Z3821⟩,⟨⟨(R u1 Z825 1),(R (R (R Z6922 u28 28) u70 70) u77 77),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2031,(R Z7776 u101 101),Z2031,Z2031⟩,(R u57 Z2945 57),(R u69 Z4116 69)⟩,⟨⟨Z1182,Z7075,Z1182,Z1182⟩,Z2253,Z3325,(R u69 Z4464 69)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5678,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1579 u63 63),(R (R Z7338 u77 77) u85 85),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u52 Z2572 52),Z3614⟩,⟨⟨(R Z620 u5 5),(R Z6808 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u52 Z1834 52),(R Z7582 u101 101),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u62 Z2790 62),Z3863⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R Z6950 u70 70),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,(R (R Z2079 u72 72) u103 103),(R u57 Z3022 57),(R u69 Z4196 69)⟩,⟨⟨Z1235,(R Z7141 u108 108),Z1235,Z1235⟩,(R (R Z2342 u101 101) u125 125),Z3376,(R u69 Z4540 69)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4636 69),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1384,Z7218,Z1384,Z1384⟩,(R u126 Z2388 126),Z3446⟩,⟨⟨(R u90 Z485 90),(R Z6325 u101 101),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1652,(R (R Z7385 u77 77) u101 101),Z1652,Z1652⟩,(R Z2662 u116 116),Z3707⟩,⟨⟨(R u7 Z710 7),(R Z6850 u101 101),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1924,(R (R Z7647 u28 28) u85 85),Z1924,Z1924⟩,Z2852,(R u69 Z3992 69)⟩,⟨⟨(R Z1049 u5 5),(R (R Z7003 u70 70) u101 101),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R (R Z2183 u108 108) u122 122),(R u62 (R u57 Z3130 57) 62),(R u69 Z4340 69)⟩⟩,⟨⟨⟨Z162,(R u69 Z4716 69),Z162,Z162⟩,⟨Z1447,(R (R Z7295 u77 77) u85 85),Z1447,Z1447⟩,Z2454,Z3521⟩,⟨⟨Z547,(R (R Z6715 u70 70) u77 77),Z547,Z547⟩,⟨Z1750,(R Z7468 u101 101),Z1750,Z1750⟩,(R u52 Z2682 52),Z3759⟩,⟨⟨Z796,(R (R Z6895 u70 70) u101 101),Z796,Z796⟩,⟨(R Z1976 u70 70),(R (R Z7719 u101 101) u108 108),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2924,(R u69 Z4068 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R Z7055 u77 77),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,(R Z2236 u108 108),(R u127 (R u126 Z3293 126) 127),(R u69 Z4408 69)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4904 u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u62 Z1516 62),(R (R Z7322 u28 28) u77 77),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2503 u108 108),Z3589⟩,⟨⟨Z583,(R (R Z6769 u28 28) u77 77),Z583,Z583⟩,⟨Z1799,(R (R Z7525 u28 28) u101 101),Z1799,Z1799⟩,(R (R (R Z2769 u85 85) u101 101) u125 125),Z3829⟩,⟨⟨Z877,(R (R (R Z6926 u70 70) u77 77) u101 101),Z877,Z877⟩,⟨Z2038,(R Z7787 u108 108),Z2038,Z2038⟩,(R u121 Z2956 121),(R (R u69 Z4140 69) u84 84)⟩,⟨⟨Z1199,Z7100,Z1199,Z1199⟩,Z2258,Z3335,(R u69 Z4488 69)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5741,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u127 Z1592 127),(R Z7344 u77 77),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R Z2607 u116 116) u122 122),Z3619⟩,⟨⟨Z652,(R Z6812 u101 101),Z652,Z652⟩,⟨Z1845,(R Z7599 u101 101),Z1845,Z1845⟩,(R u126 Z2806 126),Z3873⟩,⟨⟨Z973,(R (R Z6961 u28 28) u70 70),Z973,Z973⟩,(R u57 Z2086 57),(R u121 Z3046 121),(R u69 Z4212 69)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R Z7159 u101 101) u108 108),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2348,Z3385,(R u69 Z4560 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u69 Z4656 69),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,(R (R Z7232 u85 85) u101 101),Z1391,Z1391⟩,(R u126 Z2394 126),Z3469⟩,⟨⟨Z496,(R Z6427 u101 101),Z496,Z496⟩,⟨(R Z1656 u94 94),(R Z7417 u101 101),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u52 Z2668 52),Z3713⟩,⟨⟨(R u7 Z720 7),Z6868,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1934,(R (R Z7663 u85 85) u108 108),Z1934,Z1934⟩,(R (R Z2874 u87 87) u103 103),(R u69 Z4008 69)⟩,⟨⟨Z1079,(R (R Z7022 u70 70) u101 101),Z1079,Z1079⟩,(R (R Z2188 u108 108) u122 122),(R u126 Z3202 126),(R u69 Z4356 69)⟩⟩,⟨⟨⟨Z166,Z4746,Z166,Z166⟩,⟨Z1464,(R Z7300 u77 77),Z1464,Z1464⟩,Z2472,Z3527⟩,⟨⟨Z553,(R (R Z6725 u70 70) u101 101),Z553,Z553⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7478 u101 101),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u52 Z2686 52),Z3763⟩,⟨⟨(R (R Z805 u72 72) u79 79),(R Z6909 u70 70),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R u7 Z1987 7),(R (R Z7737 u28 28) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2928,(R u69 Z4084 69)⟩,⟨⟨(R u7 Z1135 7),(R Z7061 u77 77),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2244,(R u126 Z3303 126),(R u69 Z4428 69)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5265,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1555,(R (R Z7326 u77 77) u101 101),Z1555,Z1555⟩,(R u57 Z2512 57),Z3595⟩,⟨⟨(R Z595 u108 108),Z6780,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1818,(R (R Z7568 u28 28) u85 85),Z1818,Z1818⟩,(R u62 Z2774 62),Z3837⟩,⟨⟨(R u90 Z908 90),(R (R Z6934 u70 70) u85 85),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2047,(R Z7814 u108 108),Z2047,Z2047⟩,(R u121 Z2963 121),(R (R u69 Z4156 69) u84 84)⟩,⟨⟨Z1207,(R Z7109 u85 85),Z1207,Z1207⟩,Z2295,Z3352,(R u69 Z4504 69)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5772,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,(R (R Z7354 u28 28) u77 77),Z1614,Z1614⟩,(R (R Z2612 u116 116) u122 122),Z3644⟩,⟨⟨Z659,(R Z6818 u85 85),Z659,Z659⟩,⟨(R Z1866 u108 108),(R Z7618 u101 101),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z2813 126),Z3877⟩,⟨⟨(R u52 Z980 52),(R (R Z6971 u70 70) u85 85),(R u52 Z980 52),(R u52 Z980 52)⟩,(R u57 Z2100 57),(R u127 (R u121 Z3056 121) 127),(R u69 Z4228 69)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z7176 u77 77) u85 85),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u62 Z2358 62),Z3412,(R u69 Z4576 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u69 Z4676 69),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1424 90),(R (R Z7251 u28 28) u101 101),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2403,Z3491⟩,⟨⟨Z515,(R (R Z6471 u85 85) u101 101),Z515,Z515⟩,⟨Z1680,(R Z7438 u101 101),Z1680,Z1680⟩,(R u52 Z2673 52),Z3733⟩,⟨⟨Z758,(R Z6873 u101 101),Z758,Z758⟩,⟨Z1949,(R (R Z7675 u85 85) u101 101),Z1949,Z1949⟩,Z2894,(R u69 Z4028 69)⟩,⟨⟨Z1084,(R (R Z7031 u70 70) u108 108),Z1084,Z1084⟩,Z2207,(R u127 Z3255 127),(R u69 Z4376 69)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R Z4764 u84 84),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,⟨Z1472,(R Z7307 u77 77),Z1472,Z1472⟩,(R Z2480 u64 64),Z3534⟩,⟨⟨Z561,Z6751,Z561,Z561⟩,⟨Z1766,(R Z7495 u101 101),Z1766,Z1766⟩,Z2729,Z3803⟩,⟨⟨(R Z810 u72 72),(R (R Z6918 u70 70) u77 77),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u7 Z1996 7),(R (R Z7754 u28 28) u101 101),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2938 57),(R u69 Z4100 69)⟩,⟨⟨(R u7 Z1143 7),(R Z7070 u85 85),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2248,Z3317,(R u69 Z4448 69)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z5663,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1565,(R (R Z7332 u77 77) u85 85),Z1565,Z1565⟩,(R u121 Z2538 121),Z3609⟩,⟨⟨Z605,(R Z6794 u85 85),Z605,Z605⟩,⟨(R u52 Z1826 52),(R Z7577 u85 85),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u62 Z2783 62),Z3858⟩,⟨⟨Z938,(R (R Z6940 u70 70) u101 101),Z938,Z938⟩,⟨Z2068,(R Z7834 u101 101),Z2068,Z2068⟩,(R u62 (R u57 Z2971 57) 62),(R (R u69 Z4172 69) u84 84)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z7128 u28 28),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,Z2316,Z3359,(R u69 Z4524 69)⟩⟩,⟨⟨⟨Z453,(R Z6049 u70 70),Z453,Z453⟩,⟨(R Z1630 u64 64),(R (R (R Z7358 u28 28) u77 77) u108 108),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u52 Z2620 52),Z3661⟩,⟨⟨Z675,(R (R Z6823 u85 85) u101 101),Z675,Z675⟩,⟨Z1876,(R Z7623 u108 108),Z1876,Z1876⟩,Z2825,(R u69 Z3898 69)⟩,⟨⟨(R u52 Z989 52),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u52 Z989 52),(R u52 Z989 52)⟩,Z2151,(R u121 Z3060 121),(R u69 Z4244 69)⟩,⟨⟨Z1341,(R (R Z7182 u77 77) u101 101),Z1341,Z1341⟩,(R u62 Z2365 62),Z3422,(R u69 Z4596 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22826 ok22826)
