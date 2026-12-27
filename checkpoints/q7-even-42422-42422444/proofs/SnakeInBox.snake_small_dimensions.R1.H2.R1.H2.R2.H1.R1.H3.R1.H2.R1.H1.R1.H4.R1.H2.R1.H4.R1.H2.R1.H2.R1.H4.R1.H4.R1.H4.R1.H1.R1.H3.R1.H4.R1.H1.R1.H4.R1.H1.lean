import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s32781 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 116553870278710) (lf 11208532131) (lf 11208532131)) (node (lf 42336097181763) (lf 936849882931986440) (lf 42336097181763) (lf 42336097181763)) (node (lf 7584161865) (lf 7231952427191074488352) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217805837) (lf 1026940571136852058) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1053947873035206720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 6125057699778824273932) (lf 129206375243971) (lf 129206375243971)) (node (lf 1085498367919390896) (lf 7969822193439333613606) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220629) (lf 8634031075386093895708) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 8634103163766457532500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 8781388850795878055956) (lf 44535388905489) (lf 44535388905489)) (node (lf 3490077) (lf 8191246182614638837816) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 11543707692) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 720657306387382280) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060556427418) (lf 7305739397988488773654) (lf 122060556427418) (lf 122060556427418)) (lf 3457357))) (node (node (node (lf 1138823) (lf 1080949681804935196) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 15704342582) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 999907975236206600) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857723322538) (lf 7231871364596804927524) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 385041) (lf 128651921014886) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 13690830920) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 7010528436916257636364) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1958079) (lf 7969885243834116915238) (lf 1958079) (lf 1958079))) (node (node (lf 14295670933) (lf 810742494550982700) (lf 14295670933) (lf 14295670933)) (node (lf 132503030833297) (lf 131948912361558) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933395) (lf 7453277320681902964756) (lf 5704933395) (lf 5704933395)) (node (lf 3260715) (lf 7674737355146901635140) (lf 3260715) (lf 3260715))) (node (node (lf 121506840682637) (lf 8412580087702768582708) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559213) (lf 792716001010696200) (lf 12953559213) (lf 12953559213)) (node (lf 122610177917086) (lf 6051252716781923729434) (lf 122610177917086) (lf 122610177917086)) (lf 3178841))) (node (node (node (lf 2483134469) (lf 119856096297014) (lf 2483134469) (lf 2483134469)) (node (lf 95668720124038) (lf 102262635151418) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120453701) (lf 6789068428839538032652) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929895) (lf 7969822192339821985828) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 98966515908636) (lf 1433735) (lf 1433735)) (node (lf 130304007577765) (lf 125351171489864) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 7969885229540465754124) (lf 130306155323533) (lf 130306155323533)) (node (lf 3211529) (lf 8560262121186212380714) (lf 3211529) (lf 3211529))) (node (node (lf 14564139159) (lf 7822257251347178405932) (lf 14564139159) (lf 14564139159)) (node (lf 1387139475112755220) (lf 15301804132) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 120960776315028) (lf 7969885233938512265236) (lf 120960776315028) (lf 120960776315028)) (node (lf 3424567) (lf 8781695123058330501190) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 954862082821095476) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 747687700647411720) (lf 12953575599) (lf 12953575599)) (node (lf 129757943210180) (lf 8781397861293667696666) (lf 129757943210180) (lf 129757943210180)) (lf 3506533))) (node (node (node (lf 1630343) (lf 9328967752) (lf 1630343) (lf 1630343)) (node (lf 3288637449) (lf 105561169920064) (lf 3288637449) (lf 3288637449)) (node (lf 57730333810761) (lf 6493947545257412608012) (lf 57730333810761) (lf 57730333810761)) (node (lf 1974385) (lf 7674611237864660615206) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 864776896133988380) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 128656551526476) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 7674539170375017906196) (lf 6375989319) (lf 6375989319)) (node (lf 3178773) (lf 7969930285327948841008) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 918828890037256236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437233557518980268054) (lf 693631310173929480) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 66526426865737) (lf 7305604289999667413014) (lf 66526426865737) (lf 66526426865737)) (lf 3162439)) (node (node (lf 10625612834976808796176) (lf 1053941275965571124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557105825) (lf 1044926379994693640) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755045) (lf 7969885237237047148570) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 85770966892555) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 112158239719478) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 882809985133166600) (lf 55531042054213) (lf 55531042054213)) (node (lf 16108036324) (lf 7969849211738563002400) (lf 16108036324) (lf 16108036324))) (node (node (lf 86321394720901) (lf 15301640203) (lf 86321394720901) (lf 86321394720901)) (node (lf 102815948431523) (lf 125357211287616) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314800843) (lf 7305649320498383061004) (lf 129207314800843) (lf 129207314800843)) (node (lf 811059) (lf 7231979452087373643814) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 85769960734748) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446959) (lf 116556286443604) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540220432) (lf 7231871355800711905300) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3244321) (lf 7969930289725995352120) (lf 3244321) (lf 3244321))) (node (node (lf 1279039888305635348) (lf 1080958476622889004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916399583387) (lf 828743699054886920) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 7969849206241004863510) (lf 14832853205) (lf 14832853205)) (lf 3211601))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 8053899318) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276964839556) (lf 972891874627551240) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177963) (lf 6494019616045590200356) (lf 16175177963) (lf 16175177963))) (node (node (lf 647199) (lf 128652189565034) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 14227767368) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 8560081960708442816524) (lf 114912724082885) (lf 114912724082885)) (node (lf 991345) (lf 8781559997477323096102) (lf 991345) (lf 991345))) (node (node (lf 7822230220957683957892) (lf 7822230229749414133804) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961229026328720) (lf 125358956118106) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 7305739396888977145876) (lf 1744981) (lf 1744981)) (node (lf 3391789) (lf 8560199085085080240196) (lf 3391789) (lf 3391789))) (node (node (lf 8117288054694580748428) (lf 954862082686779444) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 720660604922314760) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 7010483408616565243930) (lf 6913024035) (lf 6913024035)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 131950724382774) (lf 11074117765) (lf 11074117765)) (node (lf 95668720124038) (lf 128655343566906) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933703852103) (lf 7453151215494289850380) (lf 48933703852103) (lf 48933703852103)) (node (lf 110620845065368920025317422) (lf 7674737337554715590692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 864776894657511452) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 8053899336) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 6124994653782087483412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3178765) (lf 8560118009296671146032) (lf 3178765) (lf 3178765))) (node (node (lf 14564139169) (lf 7527136367765052981292) (lf 14564139169) (lf 14564139169)) (node (lf 103915996881045) (lf 131957099724906) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 8560199058696801173524) (lf 48934106587207) (lf 48934106587207)) (node (lf 3440955) (lf 8781623070961850581072) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 8855392017465150701620) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299262110) (lf 855774093314916360) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273482311) (lf 7453250302382673575962) (lf 57731273482311) (lf 57731273482311)) (lf 3424615))) (node (node (node (lf 221195) (lf 13691347020) (lf 221195) (lf 221195)) (node (lf 3825606665) (lf 918839883945574464) (lf 3825606665) (lf 3825606665)) (node (lf 99135754527527676485877828) (lf 7305604284502109274124) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856716849) (lf 6789194543922755797030) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587985) (lf 8633941003393546321948) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 1080976068271980620) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 6272613642368306118676) (lf 14027448519) (lf 14027448519)) (node (lf 3162391) (lf 7305766438277950718008) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 8412670155297269645356) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 765688905285599240) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777876) (lf 6272631657866327261206) (lf 1777876) (lf 1777876)) (lf 3293511)) (node (node (lf 10805829789) (lf 954865381221548086) (lf 10805829789) (lf 10805829789)) (node (lf 869299194305052832) (lf 972870983906312200) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7584161895) (lf 7305649331493499338784) (lf 7584161895) (lf 7584161895)) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 85771235541020) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 1053958868151468086) (lf 6778363941) (lf 6778363941)) (node (lf 97926681079912863791333380) (lf 891820483057057800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 7969885240535582031904) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 15704612970) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 12885884992) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478226456714) (lf 7010510422517748121612) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121032761) (lf 8191210143922015158310) (lf 8121032761) (lf 8121032761))) (node (node (lf 14295408787) (lf 131951865233436) (lf 14295408787) (lf 14295408787)) (node (lf 62126769446957) (lf 1080983764853276758) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422773452) (lf 7969741118750436147220) (lf 131955422773452) (lf 131955422773452)) (node (lf 3227943) (lf 8560289150480558047288) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638235) (lf 98961818304564) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844155546) (lf 909808493555515400) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832803997) (lf 7674737329858134196246) (lf 14832803997) (lf 14832803997)) (lf 3342673))) (node (node (node (lf 1597587) (lf 918833289358835764) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 864793391090106426) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98530627489893313900199942) (lf 1071984262045827080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 6789194542823244169252) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 7822194192156302082076) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 6845808712) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 7453313345080875483148) (lf 121509793849541) (lf 121509793849541)) (node (lf 3195139) (lf 8560262118987189125158) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044239291965446) (lf 810742497772208172) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691421747) (lf 14630715482) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 7305766418486741418004) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3375413) (lf 8781695121958818873412) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615890572) (lf 98962892193844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34638576148527) (lf 738678302235164680) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603338648727339076) (lf 7969714100451206758426) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3277151))) (node (node (node (lf 13221798021) (lf 12483387450) (lf 13221798021) (lf 13221798021)) (node (lf 7046750245) (lf 102262635282490) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964745) (lf 8559955859918876213260) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 7969930278730879074340) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731789) (lf 10469425180) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 8634031101774372962380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 6051225691885624573972) (lf 1695823) (lf 1695823)) (node (lf 3293453) (lf 8191210149419573297200) (lf 3293453) (lf 3293453))) (node (node (lf 118759605059732) (lf 8412580083304722071596) (lf 118759605059732) (lf 118759605059732)) (node (lf 103366241058964) (lf 125352379465828) (lf 103366241058964) (lf 103366241058964)) (node (lf 48934106488855) (lf 8781587009179482718228) (lf 48934106488855) (lf 48934106488855)) (lf 3244351)) (node (node (lf 10671579287) (lf 981883682867068980) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 765703198936973320) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 7010591495007622332442) (lf 61029808136231) (lf 61029808136231)) (lf 3391851))) (node (node (node (lf 1269899) (lf 14228185172) (lf 1269899) (lf 1269899)) (node (lf 10920940896786848202788) (lf 8043735284817523802176) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 58829979623499) (lf 6125039685380314759180) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192074417) (lf 7969786164642314584102) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 85769960620060) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 116556286312532) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 7231844334202947633172) (lf 14966972619) (lf 14966972619)) (node (lf 3293463) (lf 7453367412465659838520) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 11543429164) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023605) (lf 882782497342062600) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224275482) (lf 6272640665065582018582) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 12953329821) (lf 954868679756480566) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 882802288551657480) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 7010510433512864399392) (lf 66528037642341) (lf 66528037642341)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 10469212167) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 14630469686) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 1044942872669356040) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630361895557480490) (lf 6272640672762163413028) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980976582794) (lf 983051) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913990596238000266) (lf 1053947873035337792) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 7969741114352389636108) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941693) (lf 7674728331454972461094) (lf 1941693) (lf 1941693))) (node (node (lf 12147990677) (lf 1053928081826037788) (lf 12147990677) (lf 12147990677)) (node (lf 132503030849709) (lf 15704342614) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422773392) (lf 8560054943508725055508) (lf 131955422773392) (lf 131955422773392)) (node (lf 3457321) (lf 7674737351848366751806) (lf 3457321) (lf 3457321))) (node (node (lf 121506572230805) (lf 102266661453876) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107381) (lf 1071938082556772360) (lf 12685107381) (lf 12685107381)) (node (lf 1576312102422429726) (lf 8781541974282720559126) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 1026919680415924276) (lf 1409359877) (lf 1409359877)) (node (lf 6912598055) (lf 102262635036730) (lf 6912598055) (lf 6912598055)) (node (lf 113263053914246) (lf 6051198665889813790732) (lf 113263053914246) (lf 113263053914246)) (node (lf 15906676909) (lf 8560081973902582349860) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 810733699665920028) (lf 1302667) (lf 1302667)) (node (lf 130303739125925) (lf 835656) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 7969876222341210996748) (lf 121510062301381) (lf 121510062301381)) (node (lf 3318163) (lf 7305703380186586021930) (lf 3318163) (lf 3318163))) (node (node (lf 12416376981) (lf 94562832269356) (lf 12416376981) (lf 12416376981)) (node (lf 1482805) (lf 1080983765390327898) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 7969876226739257507860) (lf 121510599237781) (lf 121510599237781)) (node (lf 3506485) (lf 7969930297422576746566) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 918833285802065972) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 828750296124751880) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603338648727093284) (lf 6789149501329412243482) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375461))) (node (node (node (lf 319495) (lf 12885426187) (lf 319495) (lf 319495)) (node (lf 3825524745) (lf 12885491776) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 7305586270103599759372) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194287) (lf 6789167522324991524902) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473609) (lf 837755300651417628) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 112158239801420) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 6789095454835348815892) (lf 7449747535) (lf 7449747535)) (node (lf 3244303) (lf 7453376415266868084784) (lf 3244303) (lf 3244303))) (node (node (lf 32437673631771) (lf 94564845682732) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 128650914381926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 6125012669280108625942) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 882796790993436680) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208364209916567142438) (lf 7969849208440028119066) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3260783))) (node (node (node (lf 42333143965709) (lf 9060532310) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827831877675) (lf 8634031095177303195712) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 7231844329804901122060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057660081) (lf 7231952430489609371686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 8043735265026314502172) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 14227914836) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 6125057704176870785044) (lf 16040845519) (lf 16040845519)) (node (lf 3244315) (lf 8781532985775163473976) (lf 3244315) (lf 3244315))) (node (node (lf 8043618171440365453450) (lf 125355869110316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12886417588) (lf 972854491231649800) (lf 12886417588) (lf 12886417588)) (node (lf 122610379350171) (lf 7969741119849947774998) (lf 122610379350171) (lf 122610379350171)) (lf 3342667)) (node (node (lf 1335331) (lf 105559961894966) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1044931877552914440) (lf 13624713411) (lf 13624713411)) (node (lf 8121032805) (lf 7305676353091263610912) (lf 8121032805) (lf 8121032805)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 589878) (lf 11476967587) (lf 11476967587)) (node (lf 46734143692867) (lf 972878680487821320) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121032777) (lf 7305739403486046912544) (lf 8121032777) (lf 8121032777))) (node (node (lf 80999653353768227677749252) (lf 1080983766665396314) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 105561170034752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 6272631652368769122316) (lf 129207314784459) (lf 129207314784459)) (node (lf 1085498367650955440) (lf 8191183122324250886182) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 29139004465171) (lf 954848890963263516) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 1026937271326900308) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 6272640663966070390804) (lf 62127843385361) (lf 62127843385361)) (node (lf 3522845) (lf 8560181064089500958776) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 1026915281094344748) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 738671705165299720) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253801626) (lf 7969822184643240591382) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490125))) (node (node (node (lf 1204359) (lf 85771236081692) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 16107044918) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878448541828) (lf 1044943972181000200) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071986469458493610) (lf 7305658340891777351716) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647185) (lf 131950724382822) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 112157031759944) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 7453250294686092181516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1827007) (lf 8560181054193896308774) (lf 1827007) (lf 1827007))) (node (node (lf 99516339626117) (lf 6862999537914772619308) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 8053899350) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 7674638249566820237332) (lf 6107619411) (lf 6107619411)) (node (lf 3309867) (lf 7969885260326791331908) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 864790091347263540) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 828744798566531080) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 6125039693076896153626) (lf 6913040483) (lf 6913040483)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 1105974) (lf 4630618117) (lf 4630618117)) (node (lf 95668720124038) (lf 981886981401952314) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933166964805) (lf 7010429357724455305228) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856897071) (lf 8560118002699601379364) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695879) (lf 8633886960198017777692) (lf 1695879) (lf 1695879)) (node (lf 103915728511117) (lf 1053967664244621384) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 8560181039900245147660) (lf 121509793800333) (lf 121509793800333)) (node (lf 3227913) (lf 7231952435987167510576) (lf 3227913) (lf 3227913))) (node (node (lf 12416458901) (lf 102266124582956) (lf 12416458901) (lf 12416458901)) (node (lf 103916265447589) (lf 15704342630) (lf 103916265447589) (lf 103916265447589)) (node (lf 118761551593620) (lf 8560181044298291658772) (lf 118761551593620) (lf 118761551593620)) (node (lf 3522871) (lf 8560262138778398425162) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 765702099425329160) (lf 12953575583) (lf 12953575583)) (node (lf 129757943210148) (lf 6494019610548032061466) (lf 129757943210148) (lf 129757943210148)) (lf 3539301))) (node (node (node (lf 9740205138888510980100) (lf 128652189450312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046832165) (lf 7822338327135587500096) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852041) (lf 6789095450437302304780) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856913489) (lf 7969759143044550311974) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715085) (lf 105563585773596) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 131955086458956) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 7969687075554907602964) (lf 7449731143) (lf 7449731143)) (node (lf 3195157) (lf 8560226095687728234544) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 954857684774584364) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 720652908340805640) (lf 1515577) (lf 1515577)) (node (lf 1549287205854937160) (lf 7010483406417541988374) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3211591)) (node (node (lf 1297054836638056464) (lf 1053941276905127988) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 106115288670369) (lf 792726996127137800) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498697) (lf 6125057710773940551712) (lf 57731273498697) (lf 57731273498697)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 9060401163) (lf 286731) (lf 286731)) (node (lf 3557072931) (lf 116554004594742) (lf 3557072931) (lf 3557072931)) (node (lf 55531042086981) (lf 891817184522125320) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908964) (lf 7305793446681575456800) (lf 1908964) (lf 1908964))) (node (node (lf 95118293082253) (lf 15301959780) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 12885737536) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 6272640659568023879692) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 7305766428382346068006) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 125354795368476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362477613) (lf 1053958869091172436) (lf 4362477613) (lf 4362477613)) (node (lf 12396716465226540187664) (lf 7305658332095684329492) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3277089) (lf 8560226100085774745656) (lf 3277089) (lf 3277089))) (node (node (lf 1279038238836817932) (lf 837768490630168628) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 855765297221763080) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 7305793441184017317910) (lf 14832853197) (lf 14832853197)) (lf 3244369))) (node (node (node (lf 1335435) (lf 1053936879865249836) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 128650914381878) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1044949469739221000) (lf 1630279) (lf 1630279)) (node (lf 15906726117) (lf 7010528450110397169700) (lf 15906726117) (lf 15906726117))) (node (node (lf 647215) (lf 131950724448368) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 1026937269984591944) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121510062301387) (lf 7010591487311040937996) (lf 121510062301387) (lf 121510062301387)) (node (lf 991297) (lf 7969930279830390702118) (lf 991297) (lf 991297))) (node (node (lf 47832447049751) (lf 810742496698466348) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 14630568026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972369477) (lf 7674674278363839266836) (lf 48933972369477) (lf 48933972369477)) (node (lf 3440941) (lf 7969930296323065118788) (lf 3440941) (lf 3440941))) (node (node (lf 8117414157133615939732) (lf 98961818452020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7084401006900703232156) (lf 765696601867108360) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 7231844337501482516506) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 13221601413) (lf 9329115190) (lf 13221601413) (lf 13221601413)) (node (lf 3288653861) (lf 131953878499386) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874311) (lf 7674512144379207122956) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503521126143666798638) (lf 7969885242734605287460) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7600842271574581133446) (lf 85766739247132) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 1080992560946430024) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 7305586274501646270484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3195149) (lf 7231979457584931782704) (lf 3195149) (lf 3195149))) (node (node (lf 101165808402580) (lf 7822284272944942678060) (lf 101165808402580) (lf 101165808402580)) (node (lf 103366442524836) (lf 15704457322) (lf 103366442524836) (lf 103366442524836)) (node (lf 48934106587159) (lf 8781559987581718446100) (lf 48934106587159) (lf 48934106587159)) (node (lf 3473723) (lf 8781695128555888640080) (lf 3473723) (lf 3473723))) (node (node (lf 10805829783) (lf 12080300084) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 891802890870751240) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 7674611231267590848538) (lf 61029942616135) (lf 61029942616135)) (lf 3457383))) (node (node (node (lf 352267) (lf 1053954472319729740) (lf 352267) (lf 352267)) (node (lf 7046897713) (lf 8633995066380284166208) (lf 7046897713) (lf 7046897713)) (node (lf 1663051) (lf 7674539165976971395084) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 7010555472807673069606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 864776898415689756) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 112158239932492) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 6493974571253223391252) (lf 14966989007) (lf 14966989007)) (node (lf 3211543) (lf 7969849224932702535736) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 954857685848326188) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543159) (lf 792710503452475400) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 6493992586751244533782) (lf 1794139) (lf 1794139)) (lf 3342663)) (node (node (lf 106113677910173) (lf 12482723894) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194036617376) (lf 1044928579017981960) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500755017) (lf 6272640670563140157472) (lf 66527500755017) (lf 66527500755017)) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 918820095219302428) (lf 548899) (lf 548899)) (node (lf 3557072901) (lf 116556286296118) (lf 3557072901) (lf 3557072901)) (node (lf 117111747289283) (lf 909834881834975240) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 8560181050895361425440) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 16107044875) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 1026926275002662976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058123378647646346) (lf 7231871351402665394188) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8120901689) (lf 8560145025396877279270) (lf 8120901689) (lf 8120901689))) (node (node (lf 99516339626131) (lf 10469965852) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583834161) (lf 119854821228630) (lf 7583834161) (lf 7583834161)) (node (lf 114912791199888) (lf 8560036929110215540756) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260711) (lf 8781695115361749106744) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682651) (lf 12080037940) (lf 121506840682651) (lf 121506840682651)) (node (lf 103366643761306) (lf 936830091722391560) (lf 103366643761306) (lf 103366643761306)) (node (lf 14832738461) (lf 7969885235038023893014) (lf 14832738461) (lf 14832738461)) (lf 3375445))) (node (node (node (lf 1597603) (lf 98961818288139) (lf 1597603) (lf 1597603)) (node (lf 3691307043) (lf 918836583665827898) (lf 3691307043) (lf 3691307043)) (node (lf 98531217785703672605851654) (lf 5534689831825006821388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177933) (lf 7010555471708161441828) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 14630469704) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 8560117989505461846028) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 8781623047872106397734) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 8633886968994110799916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 1026940569861783642) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 7969849205141493235732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391797) (lf 7969903275824812474438) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 1053941275965325364) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 747685501624123400) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603338648727339044) (lf 6272631660065350516762) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3318163))) (node (node (node (lf 1105927) (lf 1053944576715079738) (lf 1105927) (lf 1105927)) (node (lf 3825606695) (lf 1053944575440011322) (lf 3825606695) (lf 3825606695)) (node (lf 57729259986953) (lf 8781316788803793485836) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090831) (lf 8560262117887677497380) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473613) (lf 1053928081825644572) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 954875279242330188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 6125012668180596998164) (lf 5436465227) (lf 5436465227)) (node (lf 3326221) (lf 7305793455477668479024) (lf 3326221) (lf 3326221))) (node (node (lf 118759605141654) (lf 8633941012189639344172) (lf 118759605141654) (lf 118759605141654)) (node (lf 846777897163456660) (lf 8855491123045232099428) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 47834326425623) (lf 8560262109091584475156) (lf 47834326425623) (lf 47834326425623)) (lf 3277119)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 792724797103849480) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208364209916567371846) (lf 7305739400187512029210) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3441003))) (node (node (node (lf 1400971) (lf 14228217940) (lf 1400971) (lf 1400971)) (node (lf 10920940896786177097736) (lf 116561118134336) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99739700883462732043010058) (lf 6272613637970259607564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 8560081975002093977638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 8633995046589074866204) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 7305631310497920057364) (lf 16040714443) (lf 16040714443)) (node (lf 3326231) (lf 7674728341350577111096) (lf 3326231) (lf 3326231))) (node (node (lf 6862900449933387776138) (lf 94566053756972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 891789696731021320) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224209946) (lf 6494001593950499291158) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244363)) (node (node (lf 106113677893777) (lf 105558888153142) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 891809487940616200) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 7305658338692754096160) (lf 62129454227529) (lf 62129454227529)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 10470088732) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 119854821228598) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 909835981346619400) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900137643) (lf 6494001601647080685604) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7527046286980775231620) (lf 1138808) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695749628042) (lf 105561170165824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 8560036924712169029644) (lf 44535388921869) (lf 44535388921869)) (node (lf 1810621) (lf 7969876236634862157862) (lf 1810621) (lf 1810621))) (node (node (lf 14295474325) (lf 85769960865820) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607919) (lf 16107044950) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422757008) (lf 6789194534027151147028) (lf 131955422757008) (lf 131955422757008)) (node (lf 3162411) (lf 8560181067388035842110) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186381) (lf 837768494790950964) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107373) (lf 738672804676943880) (lf 12685107373) (lf 12685107373)) (node (lf 1576312102153994270) (lf 8191264178321450680342) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 98965107179572) (lf 2483101701) (lf 2483101701)) (node (lf 6912663591) (lf 918836586618650682) (lf 6912663591) (lf 6912663591)) (node (lf 113263053914246) (lf 6124985642184786214924) (lf 113263053914246) (lf 113263053914246)) (node (lf 15906480301) (lf 7231952429390097743908) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 7527082315773431414812) (lf 1433739) (lf 1433739)) (node (lf 103915460059277) (lf 15704342600) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 8560172032700990390284) (lf 130306155323589) (lf 130306155323589)) (node (lf 3350935) (lf 8560172049193664806954) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 94563771793452) (lf 14563860629) (lf 14563860629)) (node (lf 1387139475112869924) (lf 15301656676) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 8560172037099036901396) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522869) (lf 8560226107782356140102) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 112162266251316) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 855771894291628040) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307766132901) (lf 7305658335394219212826) (lf 130307766132901) (lf 130307766132901)) (lf 3391845))) (node (node (node (lf 581639) (lf 12886040640) (lf 581639) (lf 581639)) (node (lf 7046897703) (lf 105559961960512) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 6051225687487578062860) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943823) (lf 7010528451209908797478) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957257) (lf 864776895194464284) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 119860458373196) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 7010456383720266088468) (lf 5302214727) (lf 5302214727)) (node (lf 3260687) (lf 7674737344151785357360) (lf 3260687) (lf 3260687))) (node (node (lf 32437539397651) (lf 94566053642284) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 131949449314406) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 6272586621870053474326) (lf 48934106603593) (lf 48934106603593)) (lf 3195205)) (node (node (lf 14966841503) (lf 12080578612) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 891803990382395400) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208364209366475784230) (lf 7305793443383040573466) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3285391))) (node (node (node (lf 42334217707533) (lf 9329115222) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831894059) (lf 954868682172563520) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 7305631306099873546252) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789224625) (lf 7305739406784581795878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 128657088397396) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 6493992585651732906004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3277083) (lf 7453376419664914595896) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539877081226) (lf 11543560236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1044912086343319560) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 8560036930209727168534) (lf 121510733373595) (lf 121510733373595)) (lf 3375437)) (node (node (lf 2617548835) (lf 1053947873035026486) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 882806686598234120) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 7305703374689027883040) (lf 7047258185) (lf 7047258185)) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 8053653558) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 1044936275599491080) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108036324) (lf 8560118000500578123808) (lf 16108036324) (lf 16108036324))) (node (node (lf 81000833945388945089052676) (lf 119856096542810) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 119859653066816) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 6493992581253686394892) (lf 120410416439491) (lf 120410416439491)) (node (lf 1085497268139327664) (lf 8560118003799113007142) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 29139004465157) (lf 981870486714236956) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719405) (lf 1053958868151615572) (lf 3288719405) (lf 3288719405)) (node (lf 12396576851988690042896) (lf 6494001592850987663380) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178785) (lf 8781541992974418231352) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 94566053888044) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 747678904554258440) (lf 105016045559979) (lf 105016045559979)) (node (lf 120960977551514) (lf 8560117995003019984918) (lf 120960977551514) (lf 120960977551514)) (lf 3539277))) (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 983094) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 936859778536783880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129758144315562) (lf 7969741127546529169444) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 385035) (lf 9329115238) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 1053954470104891464) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 6789194529629104635916) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040845503) (lf 7969903258232626429990) (lf 16040845503) (lf 16040845503))) (node (node (lf 117110136348821) (lf 7084360466799689891884) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446912544912) (lf 128650914381910) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 8560081965106489327636) (lf 6107586627) (lf 6107586627)) (node (lf 3326251) (lf 8560181070686570725444) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 8633941016587685855284) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 891795194289242120) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 6272613645666841002010) (lf 7181475939) (lf 7181475939)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 1138742) (lf 4630683653) (lf 4630683653)) (node (lf 11208507526) (lf 125356808634426) (lf 11208507526) (lf 11208507526)) (node (lf 57729259987013) (lf 7231790286609372577804) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076833871) (lf 8781478931584518651940) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433759) (lf 810733702887145500) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 125352379449416) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 7969903243938975268876) (lf 130305886822541) (lf 130305886822541)) (node (lf 3260681) (lf 7305739412282139934768) (lf 3260681) (lf 3260681))) (node (node (lf 14563942549) (lf 8855274919476792344620) (lf 14563942549) (lf 14563942549)) (node (lf 103916265447573) (lf 16107044966) (lf 103916265447573) (lf 103916265447573)) (node (lf 120960574849172) (lf 8781541973183208931348) (lf 120960574849172) (lf 120960574849172)) (node (lf 3359035) (lf 8781695125257353756746) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 954862083894837300) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 792723697592205320) (lf 12819325103) (lf 12819325103)) (node (lf 129757741613220) (lf 6789167515727921758234) (lf 129757741613220) (lf 129757741613220)) (lf 3359079))) (node (node (node (lf 1138699) (lf 131950724382792) (lf 1138699) (lf 1138699)) (node (lf 3825508361) (lf 112163071557696) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874249) (lf 7010456379322219577356) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913457) (lf 8560054953404329705510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456909) (lf 8412580074508629049372) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 13691191372) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 6051252713483388846100) (lf 7449862223) (lf 7449862223)) (node (lf 3227925) (lf 8560262124484747264048) (lf 3227925) (lf 3227925))) (node (node (lf 102815008792731) (lf 8043735273822407524396) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558581) (lf 738667307118723080) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 7305631311597431685142) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3227975)) (node (node (lf 1297071879269629968) (lf 1080962874669400116) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 869299194305118384) (lf 828755793682972680) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274597) (lf 6272631663363885400096) (lf 7047274597) (lf 7047274597)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 1105931) (lf 548875) (lf 548875)) (node (lf 3557138469) (lf 14227767350) (lf 3557138469) (lf 3557138469)) (node (lf 46734412128261) (lf 936853181466918920) (lf 46734412128261) (lf 46734412128261)) (node (lf 1966313) (lf 8560172043696106668064) (lf 1966313) (lf 1966313))) (node (node (lf 112710479126669) (lf 1106022) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 128655746220096) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 6494001588452941152268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 203416228479026) (lf 7674701309857208188966) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 10537312403) (lf 10469818396) (lf 10537312403) (lf 10537312403)) (node (lf 3288702993) (lf 1080980466855444564) (lf 3288702993) (lf 3288702993)) (node (lf 132505178595533) (lf 7453232284685629177876) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326241) (lf 8560262128882793775160) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397525) (lf 98960878780468) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466222637226) (lf 882786895388639240) (lf 104466222637226) (lf 104466222637226)) (node (lf 14832853149) (lf 7969876227838769135638) (lf 14832853149) (lf 14832853149)) (lf 3260753))) (node (node (node (lf 1597579) (lf 94567329103916) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 131949449314358) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56629748359235) (lf 1044953867785797640) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726093) (lf 7453250307880231714852) (lf 15906726093) (lf 15906726093))) (node (node (lf 81605370723245044590002182) (lf 774704901438930972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 116556286296136) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 7231952416195958210572) (lf 130306155323595) (lf 130306155323595)) (node (lf 925761) (lf 8560226090190170095654) (lf 925761) (lf 925761))) (node (node (lf 10256632915856606773254) (lf 8043591158634331406380) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1080969475564880016) (lf 128657491050586) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972254741) (lf 7969822183543728963604) (lf 48933972254741) (lf 48933972254741)) (node (lf 3457325) (lf 8560226106682844512324) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615939724) (lf 12080185396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 828746997589819400) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 7305631313796454940698) (lf 57731139264581) (lf 57731139264581)) (lf 3490139))) (node (node (node (lf 11074183301) (lf 12482723847) (lf 11074183301) (lf 11074183301)) (node (lf 3825524773) (lf 12483231802) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 7969660049559096819724) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503521126143398363182) (lf 8560181053094384680996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187857) (lf 918820090991263772) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 128650914381896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 7674521155976508391444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3244301) (lf 7305766433879904206896) (lf 3244301) (lf 3244301))) (node (node (lf 118757994446996) (lf 864785692227010604) (lf 118757994446996) (lf 118757994446996)) (node (lf 103366442524820) (lf 16107110512) (lf 103366442524820) (lf 103366442524820)) (node (lf 52232775721031) (lf 7969930269934786052116) (lf 52232775721031) (lf 52232775721031)) (node (lf 3506491) (lf 8560289168072744091736) (lf 3506491) (lf 3506491))) (node (node (lf 12819112095) (lf 98964100268084) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 972867685371379720) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 7969759136447480545306) (lf 61029942616103) (lf 61029942616103)) (lf 3539303))) (node (node (node (lf 614411) (lf 112159515148364) (lf 614411) (lf 614411)) (node (lf 7046832137) (lf 918839885153534016) (lf 7046832137) (lf 7046832137)) (node (lf 58829174317131) (lf 7969687071156861091852) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192107185) (lf 7305703377987562766374) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027202705) (lf 10469572636) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 1053954471044661324) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 6789122476433113088020) (lf 16040730831) (lf 16040730831)) (node (lf 3227927) (lf 8560145035292481929272) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776339) (lf 8634031084182186917932) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023607) (lf 828739301008310280) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 7231862349700968775702) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 12953329823) (lf 102262634922038) (lf 12953329823) (lf 12953329823)) (node (lf 869298094524989600) (lf 828759092217905160) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 8121032807) (lf 6494001599448057430048) (lf 8121032807) (lf 8121032807)) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891969896476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 704566) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311491) (lf 936856480001851400) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545429098570) (lf 7969930276531855818784) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 16107266160) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 8634103152771341254720) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 7305658327697637818380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693419987324829752) (lf 8781505954281794551846) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 117110136283283) (lf 8634103132980131954716) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703057) (lf 15301640278) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823360118928) (lf 8781397857995132813332) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3309863) (lf 7305793463174249873470) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 1026919677798301748) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 972858889278226440) (lf 104466155389082) (lf 104466155389082)) (node (lf 995415378645057692) (lf 8191246163922941165590) (lf 995415378645057692) (lf 995415378645057692)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 981883684142137396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912532515) (lf 12482838586) (lf 6912532515) (lf 6912532515)) (node (lf 98531217821735768226848774) (lf 5682263784414951669772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177901) (lf 7305703376888051138596) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 8633850931400998748188) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 119854821228616) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 7969849200743446724620) (lf 121509793849485) (lf 121509793849485)) (node (lf 3260675) (lf 8560289140584953397286) (lf 3260675) (lf 3260675))) (node (node (lf 86871553228934) (lf 8855247897879028072492) (lf 86871553228934) (lf 86871553228934)) (node (lf 3557187603) (lf 119854821326938) (lf 3557187603) (lf 3557187603)) (node (lf 1531272257522401300) (lf 7305793440084505690132) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3424565) (lf 8560199086184591867974) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 98964100153396) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893935505438) (lf 765699900402040840) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134550210374361710628) (lf 6493992588950267789338) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342687))) (node (node (node (lf 73735) (lf 102263910498362) (lf 73735) (lf 73735)) (node (lf 3288653833) (lf 1080966173204283450) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852101) (lf 6272568601973985820684) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090799) (lf 8781623046772594769956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957261) (lf 85769960472604) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 13690912844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 6272586620770541846548) (lf 5436465223) (lf 5436465223)) (node (lf 3162383) (lf 7674728336952530599984) (lf 3162383) (lf 3162383))) (node (node (lf 118759605141652) (lf 864785694508711980) (lf 118759605141652) (lf 118759605141652)) (node (lf 34638441930791) (lf 1053967665184194660) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 8781695095570539806740) (lf 52232641372183) (lf 52232641372183)) (lf 3309887)) (node (node (lf 14966579355) (lf 12080431156) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 828753594659684360) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208364209916567371814) (lf 7674674281662374150170) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3457387))) (node (node (node (lf 1663115) (lf 116557293224020) (lf 1663115) (lf 1663115)) (node (lf 10920940896786848202760) (lf 8412670166292385923136) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 99740291179273090748661770) (lf 6789122472035066576908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057856721) (lf 8781442903887011250214) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 918820093944234012) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 981901275053113428) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 7674566191972782178324) (lf 14966972615) (lf 14966972615)) (node (lf 3162395) (lf 7969876246530466807864) (lf 3162395) (lf 3162395))) (node (node (lf 8043492070650799079562) (lf 119858310889516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 909804095508938760) (lf 8120705081) (lf 8120705081)) (node (lf 1558295504352788506) (lf 6789149499130388987926) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260747)) (node (node (lf 12953329809) (lf 12885426230) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 936845484885409800) (lf 5033746499) (lf 5033746499)) (node (lf 7584161893) (lf 8560036935707285307424) (lf 7584161893) (lf 7584161893)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 10470121500) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 15301640246) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 936857579513495560) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411765419) (lf 6789149506826970382372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139275) (lf 1053967666459263076) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 1053947873974894656) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8781397853597086302220) (lf 42336231399437) (lf 42336231399437)) (node (lf 15839494332) (lf 7453376409769309945894) (lf 15839494332) (lf 15839494332))) (node (node (lf 12147925125) (lf 1053928082765594652) (lf 12147925125) (lf 12147925125)) (node (lf 106114751766673) (lf 983126) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 7231916391796985692180) (lf 5839167571) (lf 5839167571)) (node (lf 3195179) (lf 7969930293024530235454) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230797) (lf 7527136372163099492404) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 747680004065902600) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 7969930271034297679894) (lf 14967070927) (lf 14967070927)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 98965375615028) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 116560715481146) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356253318) (lf 6272559594774731063308) (lf 13356253318) (lf 13356253318)) (node (lf 8855504637150434525356) (lf 7305739405685070168100) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1695883) (lf 7822230220953321111580) (lf 1695883) (lf 1695883)) (node (lf 103915728511141) (lf 16107044936) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 7453376395475658784780) (lf 114912724033677) (lf 114912724033677)) (node (lf 3547567) (lf 7674737340853250474026) (lf 3547567) (lf 3547567))) (node (node (lf 12416458903) (lf 11543167020) (lf 12416458903) (lf 12416458903)) (node (lf 1387139475112869908) (lf 128658162139236) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330671253) (lf 7453376399873705295892) (lf 121510330671253) (lf 121510330671253)) (node (lf 3359031) (lf 8781587036667273412678) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 8633995059783214399540) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 891800691847462920) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474179749) (lf 7453232287984164061210) (lf 128108474179749) (lf 128108474179749)) (lf 3424613))) (node (node (node (lf 1237127) (lf 105562445234240) (lf 1237127) (lf 1237127)) (node (lf 7046750217) (lf 1053947873035092032) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 6125012663782550487052) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 7305676356389798494246) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288604689) (lf 7527136358968959959068) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 125358016593996) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 7231817312605183361044) (lf 6375989323) (lf 6375989323)) (node (lf 3293455) (lf 7969885249331675054128) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 7822338316140471222316) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947558) (lf 1080992561483350122) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 66526426882133) (lf 6789095455934860443670) (lf 66526426882133) (lf 66526426882133)) (lf 3227973)) (node (node (lf 8191210140627843104918) (lf 8634103146174271488052) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171377) (lf 936839987327189000) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 8560172040397571784730) (lf 1908841) (lf 1908841)) (lf 3309935))) (node (node (node (lf 42333143932933) (lf 14630838362) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831861283) (lf 12885606464) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509478091) (lf 7674566187574735667212) (lf 129206509478091) (lf 129206509478091)) (node (lf 1085498367919587536) (lf 7453313359374526644262) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403111059) (lf 8412670146501176623132) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 131955623329876) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 7305649324896429572116) (lf 1712209) (lf 1712209)) (node (lf 3326235) (lf 7674737348549831868472) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 128654404042796) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 675621309442588680) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 7305676347593705472022) (lf 122610245001371) (lf 122610245001371)) (lf 3391821)) (node (node (lf 2885984291) (lf 105561169854518) (lf 2885984291) (lf 2885984291)) (node (lf 111063963566275) (lf 891813885987192840) (lf 111063963566275) (lf 111063963566275)) (node (lf 66528037642313) (lf 8560081971703559094304) (lf 66528037642313) (lf 66528037642313)) (lf 3539321))))) (node (node (node (node (node (lf 155655) (lf 85771235328007) (lf 155655) (lf 155655)) (node (lf 93469629776035) (lf 13690830902) (lf 93469629776035) (lf 93469629776035)) (node (lf 55530505183301) (lf 1071957873766367240) (lf 55530505183301) (lf 55530505183301)) (node (lf 16108036324) (lf 7305766425083811184672) (lf 16108036324) (lf 16108036324))) (node (node (lf 81000834017446539126980612) (lf 15301927012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 981890279936835648) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509461699) (lf 7010501415318493364236) (lf 129206509461699) (lf 129206509461699)) (node (lf 811091) (lf 8781478932684030279718) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 10469687324) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477615) (lf 1080980466318491732) (lf 4362477615) (lf 4362477615)) (node (lf 101553901283135817486237712) (lf 6789149498030877360148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211553) (lf 8560199078488010473528) (lf 3211553) (lf 3211553))) (node (node (lf 10477894764999764770828) (lf 1053936878858616876) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105016045559963) (lf 792714901499052040) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060489179290) (lf 7305766419586253045782) (lf 122060489179290) (lf 122060489179290)) (lf 3178833))) (node (node (node (lf 1597575) (lf 11543085067) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 125352379449398) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 1044946171204288520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857655943338) (lf 8560036937906308562980) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385031) (lf 1080992562758418538) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 112158239719496) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920055308) (lf 7305703363693911605260) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15973728446) (lf 8560199068592405823526) (lf 15973728446) (lf 15973728446))) (node (node (lf 117110136283269) (lf 7527082324569524437036) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080969475564880044) (lf 131949449314390) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107586579) (lf 8781442893991406600212) (lf 6107586579) (lf 6107586579)) (node (lf 3375405) (lf 8781541999571487998020) (lf 3375405) (lf 3375405))) (node (node (lf 6936696433977169445004) (lf 864790092555223092) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058205) (lf 972859988789870600) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 6789122479731647971354) (lf 7181492323) (lf 7181492323)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 9060532278) (lf 10000375941) (lf 10000375941)) (node (lf 11678310534) (lf 12483084346) (lf 11678310534) (lf 11678310534)) (node (lf 40136939708425) (lf 7305577262904345001996) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833839) (lf 7305766427282834440228) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695903) (lf 837755296490635292) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 131948912361544) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 8560262104693537964044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3326217) (lf 7969822198936891752496) (lf 3326217) (lf 3326217))) (node (node (lf 14564139157) (lf 837764096744439852) (lf 14564139157) (lf 14564139157)) (node (lf 101716973625493) (lf 983142) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573102740) (lf 7674755343157132083220) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3391803) (lf 8560262142076933308496) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 8634031088580233429044) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 828752495148040200) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070777794724) (lf 7010528444612839030810) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3408231))) (node (node (node (lf 106507) (lf 981896878281670732) (lf 106507) (lf 106507)) (node (lf 7046733833) (lf 8412634137495366893632) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 7231817308207136849932) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211025) (lf 8781415882289246978086) (lf 7584211025) (lf 7584211025))) (node (node (lf 14026940557) (lf 864776897207730204) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 1026932873280389196) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 6125039689778361270292) (lf 14027448523) (lf 14027448523)) (node (lf 3326229) (lf 8781623053369664536624) (lf 3326229) (lf 3326229))) (node (node (lf 120407194837147) (lf 116559775957036) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825655861) (lf 747674506507681800) (lf 3825655861) (lf 3825655861)) (node (lf 1549304248486510664) (lf 6125057705276382412822) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3260743)) (node (node (lf 1297071879269613584) (lf 102259413696566) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 869299194305118368) (lf 855777391849848840) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129454243913) (lf 6493992592248802672672) (lf 62129454243913) (lf 62129454243913)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 286739) (lf 286739)) (node (lf 3020201989) (lf 116555078336566) (lf 3020201989) (lf 3020201989)) (node (lf 97926090784102505085681668) (lf 999903577189629960) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16108036324) (lf 7674737335355692335136) (lf 16108036324) (lf 16108036324))) (node (node (lf 112711552868493) (lf 835595) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 6789149493632830849036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121032793) (lf 7969849215037097885734) (lf 8121032793) (lf 8121032793))) (node (node (lf 12147925139) (lf 128653330300956) (lf 12147925139) (lf 12147925139)) (node (lf 7583703085) (lf 14630469718) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579089) (lf 7674593213570546450452) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211559) (lf 8781623057767711047736) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 918833285130797108) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222637210) (lf 891794094777597960) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832804045) (lf 7453376400973216923670) (lf 14832804045) (lf 14832804045)) (lf 3293521))) (node (node (node (lf 1335443) (lf 98959670804491) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 105565599039546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 1071975465952673800) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 7969759141945038684196) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 7084324429206577840156) (lf 1187979) (lf 1187979)) (node (lf 103915728511147) (lf 704584) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 7305739392490930634764) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162371) (lf 8781587019075087368230) (lf 3162371) (lf 3162371))) (node (node (lf 10256777031044682629126) (lf 98967589650476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080969475564863632) (lf 131956025983066) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1531272257522516036) (lf 8560117993903508357140) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522861) (lf 8560262135479863541828) (lf 3522861) (lf 3522861))) (node (node (lf 8117414155484147122316) (lf 1026919677798449204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356244535) (lf 891797393312530440) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 7674566195271317061658) (lf 57731139018789) (lf 57731139018789)) (lf 3244383))) (node (node (node (lf 13221666949) (lf 12482723851) (lf 13221666949) (lf 13221666949)) (node (lf 2617548809) (lf 1026922977675739194) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745223) (lf 8191020978444014092300) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503516619794991923246) (lf 7969903257133114802212) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 954848888547098652) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 131949449314376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 8559964871516177481748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3260685) (lf 7674701315354766327856) (lf 3260685) (lf 3260685))) (node (node (lf 972878685320429716) (lf 105564659515436) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 101167217803412) (lf 1080989262411513956) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232775720983) (lf 8560226080294565445652) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162431) (lf 8781695132953935151192) (lf 3162431) (lf 3162431))) (node (node (lf 14966595743) (lf 119858847760436) (lf 14966595743) (lf 14966595743)) (node (lf 4362543137) (lf 1044925280483049480) (lf 4362543137) (lf 4362543137)) (node (lf 57731273252903) (lf 7305703371390492999706) (lf 57731273252903) (lf 57731273252903)) (lf 3359083))) (node (node (node (lf 1155211) (lf 116557292945492) (lf 1155211) (lf 1155211)) (node (lf 7046897673) (lf 954868679890862144) (lf 7046897673) (lf 7046897673)) (node (lf 58829040083011) (lf 6051252709085342334988) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192074449) (lf 7453277330577507614758) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936845490254913676) (lf 1026906483658915868) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11879702695) (lf 14227783764) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 7010483405318030360596) (lf 13893198023) (lf 13893198023)) (node (lf 3277079) (lf 7305793459875714990136) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 954857687056285740) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639543) (lf 855760899175186440) (lf 8120639543) (lf 8120639543)) (node (lf 1558297154224275530) (lf 7969732112650693017622) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162443)) (node (node (lf 10805813393) (lf 918839882200645686) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 855780690384781320) (lf 1597507) (lf 1597507)) (node (lf 7047274569) (lf 6789149504627947126816) (lf 7047274569) (lf 7047274569)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 981870490002604060) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8053768246) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 972885277557686280) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098538) (lf 8560262115688654241824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 1106040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 1026926276210622528) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1679437) (lf 7453232280287582666764) (lf 1679437) (lf 1679437)) (node (lf 1941725) (lf 7305793449980110340134) (lf 1941725) (lf 1941725))) (node (node (lf 10537312389) (lf 1026906485001322524) (lf 10537312389) (lf 10537312389)) (node (lf 106114751783085) (lf 835670) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080978823360118928) (lf 6494019607249497178132) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3408169) (lf 7674728344649111994430) (lf 3408169) (lf 3408169))) (node (node (lf 103914386186389) (lf 98964100005940) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 1044916484389896200) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 8560181045397803286550) (lf 1826911) (lf 1826911)) (lf 3424597))) (node (node (node (lf 872488965) (lf 12080734260) (lf 872488965) (lf 872488965)) (node (lf 3691372583) (lf 102261427077178) (lf 3691372583) (lf 3691372583)) (node (lf 98531217821735768159698950) (lf 5903624713299868942348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 7969786163542802956324) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 774704905868115996) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 15301640264) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 7305793435686459179020) (lf 130305886871693) (lf 130305886871693)) (node (lf 3285391) (lf 8781695105466144456742) (lf 3285391) (lf 3285391))) (node (node (lf 10805764245) (lf 810742498980167724) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 1053962167626055770) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 7674728321559367811092) (lf 121510599237829) (lf 121510599237829)) (node (lf 3473717) (lf 8781560015069509140550) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 7822338320538517733428) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 792721498568917000) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1603336999258325028) (lf 6272640667264605274138) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (node (lf 7046832167) (lf 954868679756546112) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874309) (lf 6789077436038792790028) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194319) (lf 6494019617145101828134) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1080976068271849548) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 6493947549655459119124) (lf 6376005711) (lf 6376005711)) (node (lf 3211535) (lf 7969876242132420296752) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 1080989262948466788) (lf 34638441930775) (lf 34638441930775)) (node (lf 12617996333166656897094) (lf 5903651740395191353366) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3350935)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 855775192826560520) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208337187768711561254) (lf 8560117997202043240474) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3539307))) (node (node (node (lf 1155085) (lf 1106006) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 954868680964603968) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 7010483400919983849484) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507057856689) (lf 7010591501604692099110) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812127763) (lf 954848888681562140) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 7969714097152671875092) (lf 16040714439) (lf 16040714439)) (node (lf 3195163) (lf 8560172056890246201400) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539944263818) (lf 981879284820557868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 936825693675814920) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350219) (lf 7305658333195195957270) (lf 122610379350219) (lf 122610379350219)) (lf 3293515)) (node (node (lf 864779649745649808) (lf 1026926274868150326) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13356277955) (lf 972874282441244680) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 8781397864592202580000) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 1053928084040663068) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 835638) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 972886377069330440) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857723322570) (lf 7010510435711887654948) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 253969) (lf 125353654681700) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 1080969471739166784) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 6789167508031340363788) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958111) (lf 7674737338654227218470) (lf 1958111) (lf 1958111))) (node (node (lf 14295408773) (lf 1080949680529866780) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607917) (lf 125352379449430) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 7305703368091958116372) (lf 6107603027) (lf 6107603027)) (node (lf 3244331) (lf 8560262132181328658494) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638221) (lf 105565196386356) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559221) (lf 765694402843820040) (lf 12953559221) (lf 12953559221)) (node (lf 14967070879) (lf 8560262110191096102934) (lf 14967070879) (lf 14967070879)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 112159514787894) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 954865383637680186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13826056326) (lf 6493920523659648335884) (lf 13826056326) (lf 13826056326)) (node (lf 1957999) (lf 7674674287159932289060) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 810733700605444124) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 983112) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 7674737324360576057356) (lf 121510062301325) (lf 121510062301325)) (node (lf 3178761) (lf 8560181056392919564330) (lf 3178761) (lf 3178761))) (node (node (lf 14563942551) (lf 94566053494828) (lf 14563942551) (lf 14563942551)) (node (lf 1387137825643986964) (lf 131956697071716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120960776315076) (lf 7674737328758622568468) (lf 120960776315076) (lf 120960776315076)) (node (lf 3408183) (lf 8560262136579375169606) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 918833288083767348) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 1044923081459761160) (lf 12953575611) (lf 12953575611)) (node (lf 130307497435301) (lf 8560036932408750424090) (lf 130307497435301) (lf 130307497435301)) (lf 3457381))) (node (node (node (lf 1368199) (lf 1105992) (lf 1368199) (lf 1368199)) (node (lf 3825606693) (lf 1080969471201968192) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 6272586616372495335436) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317913600174) (lf 7453250308979743342630) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5436088337) (lf 7822284264148849655836) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 13691043916) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 7305604288900155785236) (lf 7449731147) (lf 7449731147)) (node (lf 3326223) (lf 8560181059691454447664) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 112161729380396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437260579666835947542) (lf 666609712007053320) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 66526426882121) (lf 7010456384819777716246) (lf 66526426882121) (lf 66526426882121)) (lf 3342661)) (node (node (lf 1318945) (lf 1026919679140855860) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 972868784883023880) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454243941) (lf 7674737332057157451802) (lf 62129454243941) (lf 62129454243941)) (lf 3342703))) (node (node (node (lf 42334217674757) (lf 14630871130) (lf 42334217674757) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 105559962075200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 7969714092754625363980) (lf 120410282221763) (lf 120410282221763)) (node (lf 1085498367919587504) (lf 7674674288259443916838) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84672462880915) (lf 954848889755303964) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040583343) (lf 14228062292) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 7674584206371291693076) (lf 62127843418185) (lf 62127843418185)) (node (lf 3440925) (lf 7969885253729721565240) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 131952938975276) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 693635708220506120) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060556427466) (lf 7305703369191469744150) (lf 122060556427466) (lf 122060556427466)) (lf 3440973)) (node (node (lf 2886000675) (lf 112155286896694) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 909828284765110280) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 7010591498306157215776) (lf 8121098345) (lf 8121098345)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p32781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427e17b8651077e0a6a7fdc0f700ae3fea7ecc5911fb142660da90989fab0e647ea4fb780e63eda7d4c0731f513db60308f6ca13b03ac7c1448d80ea123204dc06f0135025e0378096891f01d4247449380ea124a122c05f0489091e02f8246853701cc14d429380e60a4a14ac07305290a5e0398296853301cc14c413580ba04d204ac06f0129024e0378092813301bc04c417580e205d20b9c07102e505e60388178887b018421e443f80c210fa21cc3fb0871092602f8248858f0b1c34e509b85fe409a84cc06901ea05fc0af50978c5a1a7284ac2a921271cdc396c7e10e591b561d082cc835318dc34e41a783521a6c0d343118b7a108a056c0ad09ae1b543ff87050f0e07941888508a1231bb43a8508f8ca21a9a846c0eb0a291d563d98754a1171a6c1f247798eae1de237ac7ff0de904b6079812ca11301c40ea907ea10f1ab40f250858396032a38ec71d05053d8e0398f62815b038426b80ac8db71b6c056503d80b240f2841c49b01aa404a840c0ed09d2032a83fc0ed20fb13ac0655011a022021a83dc3cd03c141e6035901ca0ef1d8435f500f80aa01b4807905ea0eb1bdc3b1505b8ba6415e3f287c68ecb0fd482b46d9815a1b643f787650daa1ffc35f844d20b64182839c0ed20e11dc64008770a0e301cc17680ca892301d4248506f8642032a835c05520d53ff60568ffd025d41b605686d50db21ffc3f786bf0eca41ae03180050861125603a84949ef73dec285506980be0bbc065506788b21412832c1bf00d203dc1ad901ca0c700dc043505f89a601541fa905ea0c3015482fc44d0865417628780caa0b7001403146df8dbe02b282cc055025d415e3098478a0ab1b0c3c550538daa02b23f2c8030fca1a32828c67b06591d4e3ed8752a09f19ec1944fe9815a3fa40f2504d853a0c9281ec0f7037a01ac1be835b02be40f437686f89feb00540568ff50d611c8e3d987229ff301cc7fc475d8fde1d723b5c7570ed5412e1eb867106593f867f09028a023404405650498406089a36bc6d701593fde1be80ad1fee057a7bcc0ad0a163de436a504785e619f2822c03900aa035c0bf80630dc60422821c0e50649410602a80cf0106018c81fc6c30d9940f607b812c84ff0df413f424380be090a81dc06b04fd1cce40187328e8f200c3a3503980aa035c0db81e1025a1bb438446d38f221d5c36950378e461ecc368503581ca0afc192503391d21aac48e501780de039415f90168d771aec3c850318e6e1c663f08718a05f04e409b83e684870bbc12147a790061e9a3fac7f70fe91b7636e80ac8f2b200c3ca502d86660cf2815c333070140a6199833a8dc71b8c40086c0a04f13b4065502582ba406a811c347044d406e199901a8e3b02b47fa871c8e371ffc38d502183fe174411f47118fde1c4280fc7090d871fbc361501d80ae02b47fe8132a0370cec7eb83808e8b20143a247338e660cea365c8010d9540662d987d18d1a1f443dc50178092024a80ac8010e39404e0da8181015a0214808c6d50ffe1b22807c76b0d7702b435d86dea01b1b64056500b8fde1d92804c3f50aaa10da803c0570d6d401602b812ca00701d4800c4e701953ffe7fe80ac8d6f1adc05646ed8fde1bb27fec6ed0fde1b6235bc6b70db51ba63ff86e88df70bec120c05f04811bbe3ed86fa8d6f1adc377812c9ff706f409646f790021bda7fcc20305351d863ff87609fef1bdc7fac8010dad3fce38281e29fe302b47f4cfe90e0905de03881769fdf02cc1924fed8dde1f6c3894feb8e0e3e3e40086e28fa320143f1471580ea3e3a35cc6b90e2908c640187d0845308a400e823082f701c407e817a9fd31ffc36a4fe780be0bec121c20104853f9600f8033044d1d0e038817a8d7b1af43a14fd79fae1d127ddc3a30b263eea7f1c15d03113f863f98fdf90061cca7eec0eb03ed3f6e024822a8e7b201439e4fd983de046c0d54fd7900a1cc27eac12106993f4e28f85309fa3162c34e4fcf86623f3611d835c8fcf1f9c3464fcb8a1e1a023cbc7f70f2d3f263d687b70e993f1e3c987a5900a1e927e2c0e906493f0e0ae83829f8315c47dfc68d0f521fdc3f3479f900a1e7a37fc6ff0e6b1fdc39a4fbd86460c6c0654fbb83e602340d64fb987461a727dbc2f705253ed62c786370832131a28dc62d0b16120c26345118a2202dc28d4fb38ab63ec628e852e9f5f006c01884209f5b0e3c1c98fab80e6080c17b82949f53080c15a82929f4f0efc1c74f7787f63dda7d2c07509de0fec24a4fa39f4630a42258c1e9f473e64615844f18393e861cd83929f3f02cc05b85a09f3b13d40ec85a08e9f1ffc3a74f9b87421a727ccc4610892308a21dc06108753e5e3b38f958fb61bba7c9c39906953e460ec81348873018427784389f1f13c424a4f8d8cfa1a141798f8b89f2032a7c4c4eb1f0f073c2d04f85877e29327c1c4eb0a313e0606281f69eff03a41f1832c9efb14147bdc7611ef31ffc3c34f7780ea13bc2464f6f80ea0fe47b74f7589d23dce03083f708753dc627485189edf12a4273848c9edb13a421c4f6b844a087401a4f698b263d9e1d4869c9ecb164c34e4f6385f20a5a7b0c7f30f77200c3dd4f5f88e215d27aecafd1eb7157458d4f59866e0ebc1bf4249840a0bd41244f578a4615ba7aaca7d0abe29627a9ca150abe280a7a8c4ff15c9) (ReplayFast.packedGroup 6 0xf9a635c18502fe31aa66dc6510d01319666d818518c9476e0bf8181188531fe0c18c7e9bff02e405781f6995732ac0c08dfea3b3012c04b45578d0e155a8ebc74506fd47561008240a3a745bc1d48094a3a303b428b51cf81d20f8c19251cd89be0fd42e88436a397174421a51c981ee3ff28e3c06d09ba1dba8e2c26d235a3a128e1c0d301ba2d8a8e0c0e50562025a8dfc1d3071605ca8dec0e92377073406551b981d246de0e780caa36b13dc21f51b385da0a5419486290c3d46c617682ad235f080c14951ada35a2fe412c8e72a35b09ac129826917c146ae2d285b6a353126c24c8c44a34f1e5c3e95113a22610c28d2cd971b3217346bb51a385b60b7c68a51a1806e126c042519f8ada11ca8cec7570e4940de0ff8083206e40ea0afc1bd01ee057a8cdc2f1079146662898b92a14b011485251978c26192a8cac07305ee032a8c9cfa51eee46463168620a31f16340d746e388ba14b43718062a31b03cc07b8c348dc71b8c085518b858e089a7fec0571ff9462604782d0a30f0b640fe829f05013ffe0e880fd026904c60db8fff026146160e9838b05ee0f228c1c2c5065f039404b4327865e02d41934d798b2602440d843579d020d5c6bc51818b4616ca8bfc7c50f7145f63dd85b2a033168c80c517b82320d328bcc12122ef0ddc1a6517581f605ca8b9c6290d3945c63db87d2a2a318c43424429a2a2129220fc41f003e10a28b7c0e7012d45b61fc8420a2d71cec19d51698b1215028b3c7950f7616c4343852ea2cb08841a8516386ee0d4a8b0c16b035d457e3ea8618a2bb0e7c34e515b873e0d328acc7cf0e4d455e20c85c4a2ab3f5c81651538b1a453a8a8c7cf0ef5453e0b58580a0df0c64837514d87361a728a5c659019545260928350a28f046c2a05145820e062a8a1c3870d39450618f83e8a27f0a2c310513d828e06aa89dc28b071944e618f8680a26f0ccc1c1513585f244ce1018294a2631a8c1c7512f8b4a1862896c6351f3544ae28f8574a25301bc07180caa24f006c1134fbb8b263eec1d180cb00de06b2892c6990d36131a891c58b0b09415e82b85d4a243012c04a511f86fa0ee288ec347009a08b283ec1cf01d641f27cbc0570aaa20047cb8132a2370614041511981a612740218086a22f034c24e8043201d445601e84470866444e83b8062a223444476e845d1da5444622384511dad443e17883d720a14436179867309da197a885c1d101fa05ca884c63b0999441e2bc85a0a20b0bc48658328a18b020c86281e2a207070c1ad9004a20308a41d3834d045143fe06a8043093e021a87ec62b0c4943ee34c867ca1f3164434e50f785861a727fbc06b05c63fda38ec06b05c60df438e50f5897e068404a43e187c21a72167c2c5059d43ce3e487a90add43c61788324a0a303b482850ef83020782876c4d70edd43ae1ee869ca1d300dc22c849f00c6439e81f8084a1cb18b431250e383ae0bc4870c3d70791437e3288622a1bb0bcc3388328a10b017484246798cf21a7286dc2e5201943660648512a1af19ec28c50d583b60f22869c3bd0195434617881db20fd3e2e0ed8f8aa19f0fc421850cd8ca6032a865c6330d39432607c8134a18f0144210509b83ae017484d50c58d961c1a7c5c2ff1f15430e27a843ea1831b9436650bf8c52189285ec3f7217713d421d50b98dea0582820c6c30dca1bb48208062a16f0ccc1bf50b58cc21822859c12f1fda08fa858c12f002b3e5400a50af89d2144a856c6750d39069607381a5097e0252855c033084542a62aa8132a14f1dbc7f950a58a5a042a851c37b079142862c7869ca10313dc7b950678d6a1cc2832c3f108650b3e260809685970b3c34c82caa0c71e1c2825061833e024a82cc5bd08491b3e07b81b50d921b3c37a870b02be07841bd83cb0791414e35e868ca08b18bc16850418216156c0975023833e068434e42c980920b242628096858f0b24163502183821dba809c73d0e6140460758512815b0384056500f80ce4042804c0d120253e8e26d900e84ff01ac13f4f9981b6419a7c8c4d70a151d960368764900b0b9c832480380b64082400c4dd20111ffe07a90448fef019c82047ef8bba3e8a096c1b702591fb603090808fd706dc82c47e789aa41823f0c06720c51f7e02690228fbb118c7cc47db80ba3e42031c05500c5057e034815e810f019c043428180d60a020b0c06902c1058e03481628867016c219408380ce020a23ac06d08e910c602d8430886f016c21b443580b610d211fc059047d04ce02b8132825f015c097413180ae04c2239c06d08e511de0368476810b019c042428380d60a0a23cc06d08f11f263fb87e68f7b1fdc3e447418fee1d023dbc7f70f791df6401877c8e53200c39446b38fde1aca372c7ef0dc91dbe3ff90528d5f1ffc35747598ffe1dba39dc7590e751cbe3ac872e8e071d6438147ad8f6e1eb23cdc7b70f351e0e3db87828e031edc38047d58fc21f523e5c7e10f951e063f087808edb1f843b647bf8fc21efa35ac8050d691f3e40287ce8f8b20143e247578eae1f7a3dac7570f691e463ab87908ebf1d5c3af47b38f661f723d8c7db0f611e8e3ed87a28e171f6c38546b190021ac23adc8010eb51a363f6868c8fd31fac34647e38fd21a3235ac7e30d19005635a80148d671acc00a46b18d620052357c6af0029)) (q (ReplayFast.packedGroup 6 0x1ad43fe85ad0d29228e02f889f848200ac065489d866e05747e04895872e1a72448c5a50b61222e20385f70b61220e0e691949103120c26647838f061f0243fc5c30b8201448b6486b850e1882434c6410b4e1852432c04b0135218677c8c07088e3c12424cbd51cf2111c73d483d817600ac120802108da0e8403280bd00ea01cc430860721fa20dc32f883d1092228c45588a706de08ec425ce591cfa184c743483d817600ac12086a9114a212c454883d047619041b38e8690c3218405d802b04820084236806510ca2124451886711552196354886490cf0dbc11d8e8490cb218405d802b0482214401083a100ca437c0398071114a212c11d83371d0a39946df8d7b06ce0df441e8e93106e227c2d188a5017a01d40168073087621ec75185550aa63ad482b86a50c8222a4317862290c300842368845908a228c2f78864908b18042f488609083169441fc5b3107345ac3e1483780de01cc31c822105a500860108850906b184c73a40218042226a418c39f069520a671d8d6d06b2388240ec2e10edd01fe337851880432114032882900fe008440e91fb106222544108890906321fc0ae883080ff0194414802100ea01c403f881d112a2084448883102ba161443f48218c5233ba03fc82900421a5c032881d1042162c43f815d00fe20c603980711b892086032836f103a21a4040887300ea01bc016801900e6327c13c889121fa222c213840b1959008605e80bb017200840378019005601c41d181f1035a069c7dd86970b1a04644348837044e47ca40fc7e9102f1e6c29748138c621a72407cced19b206046204065913601944074811a3be1ce2407c82908da2252403c5b308df1efc39b446d874201bc039831f21150a7e198833c80cb0194428420f8f661b7203dcce5030230e2032c89b21be47fc03d802b053a00648f18065017600ac120829d00e63864107829f1c51083e03880731b6602ec015824107ae473c4354065817600ac120829d015e01d4037806500e6083c236846f1ae22f4472f8c8b00ae099c1308e651cae43741eb91cf065219ec7338e5b1bd6398426f82eb210511be05d806f00e6093c2378b9f16d20f5c8e78be7176a0d6c0c0881088db01cc0388db7049e2eaa14fc255178501ee03d889b04f21a5c03fcdcd112101ee86f889b053a01ec1f1807f100e09e414f846d1b69201e05d802b048201cc0388db71b8609545d5407fa3fe01fa237c24f04962f8a236c3df0d3a01d400c8073005608ac87e86310d52229a03fc3df07b20f8c05d802b04820a7403a806f003201cc1bb8227101e211403f837d104243f441c884080ff0a7400c802b044e01bc0398e2b10721a7431b88310102322c62a835b194101ee86f889b23fe0a740158835103e20fc03d87df18e6207203dc895110220d440f8817107e02ec015824100ea01bc03280730d3a18cc318889110ce38a44418e2d190638646f28d6905b62044403881308da11bc03d807f036e03dc1198ff4910320d440f883f017600ac120829d015e01cc1eb83290d3a18c4433886b9c56220c408486786ee20e240bc29d017602bc40b483f853a02ec0578279107e208440bd1730652205a410c2791121205e8fc917300ea01cc87e8817212e204c0ae8866902f208440b8880907f01d400c8073005608ac87e8890903f20d414e8019005620fc13c881f053e478c6da481f853a02ec057806f003200ac03883290d3a18cc314863110d6207c1159201113920fe41a80bb0056090414e80af00ea01bc039807118be356c6db8dc923ca36cc1528dc307ae0ca433c869d1b8e18cc6e5835b093620fa41ac06f00e601c41ee8c65106a479c14fc06f00e20a8c14f8c60906b0e7c1e883dd101e057441a8bc918e531961cf83d107ba203c14e80190056089c6da815d110620d45e4c37d18c9203e14e80190056089c05d824100de01cc408880f041a36d4715837d1083321c1508e32906b0a7400c802b073e089c1ee83d1017609048fb91fb10822f2441a4839841a084441c4831841a20c266ac211190b16942d94c7380e633546398181030633a2639ccd500de01cc61e817f18e5220e0378073190606046f2481780de208440b888301020c3c1088c849043480c3548820a40701bc039807102ba02046da8c61053e317a900c0810422316a8ffc37707460a7405e80bb017200840378019005601c411381f1035a3eec34b858d106e21a48f9c07500e6225443f8cef041a47cc4484e1f88e218525e4c073041a36d4715837d1c3e2f2412a8e329c5738ac6b4835b1c3147f62fa85b2a3f701d403885890b0947e603a80710b0947de014801906ee04a28fac20d23e709e48f8c4711c5947be2d2827923db11c430c51eb8a620cf48f4c73b0f39479e62f82a51b8536d6037807300e2316c6d982a11b69479600c802b23c70ddc11351db8a463d7a86fc0b9005204d2845c63505a11d2e13c83830c2e1f543a5502f8f7e16c26e8c2112301369634d908b027a0fa266ac06f00e601c462f8da5030a33526e2c27906de37126e6ccef112934ce13c8dcc99df01d403990de99571a6c8174c7799563742632c06f00e231dc63248958d52225265acd33030632d263bd1db19de060c63b51e18e8e1cfa632cc651b51477e3cd85309c1337647048181196940fe01b8063207e1f828eec3a303e2) (ReplayFast.packedGroup 6 0x17c226876c911b009c00b84250c6e1082438cc05088a2fea2dac67b1d8511a690488970b6a030c058806100be11a444688710ac233a460f8ea11e46116422f8f391a1a3cfa674c061028e2ff48358cec911b33bc2da888d08d2030c058806100be051c83592051dee39ec28c867b19d133be2da888d00c2051c5fe488d80c2223490a8c1e911b11a406180b100c2485479184591e72144c443c58f0a7d11a644b85b500c20094909846909fa223429d84191cca221c2fb92151e7e307c68e8efe911b13f444b8061004a21c42b0888d24223992446c06100be051c5fe876d9cf61194781905919dd11a644b85b500c211a443885610eda051c6768bfc8edb030c058920f0a32225c0308c1f1dfe1db44468f3e8edb017c0128d2088d316d444b921307fe106444385f7242a11a43b687f90d29485690a8896a41f018402f80251dfa3a7c60e8147241d485e1ad8f18a427484c90ac55f10ed484e06180b10a26009c00b84210a76399403080252423307c77f920f9aaa347668e8e4b849e392a732c06100be3a847328e9e9c97392c2318e489aab355423184651e7d355679c84671e7516d6030805f004e005c9048d0b171e355469f8fc108ca350c2da904b884633f62de8cfc8b6b48240308b8f1aaa34fc2328463112e11647e0805f1a16412c20c88770b6a221a825c061171e11946a18fc100be342c82c8cfd849e33f22dac6950fe61fc43dd879f0aae093c2da4d55a41235540308b8f00be342c06180b119ae14626aac0611a86225c446c5eb111933fe67f8d549a37095468d4237830208da5c5c05f170a030405882e905ce0b6c5cc8b8b20962e1a906c6950d6a1fc2905cb9508922e4a904c877085e22328d1c05d16fa06dc06180b10a32017c5c28061171e014c33d807f170e2e648d180dd09c6174488e8437001a00447fe511d8ece402c7ca900d001204ba804c44518292fe63d9864c97c32fe45f04d6d80be35b45ea4e518832182a6a5c0c1016219dc30786390651349e3b8870e9a4b3aac7958d1d049e3942690cd171a3b16f488e4d179a2e093c1308eab0cf639c268bce251ca2095433d8e369a1b146433d8d0384aa3b7267fc67304aa3492675c25d1a85335e33d82551a3d332631d8f9a9787093c67f482b818602c428985190cf601fc6f2805f1056342412a8d1c9057125c33d8661095212f425c90ad1a2e20ac6648c491a96019c2718bc29993345c03684db17872f0c05f80b100a6008c1d483a102e607dc12a8ceb187e349c66b803705d24022415c0bf0162017c02e8053004634146648d0d187603648d184db006e20ac14e83a90742403c0b981f7037a06dc6d1482b80be345468680c1004a0a4c3118d030542184c4154d17817e02c402f805d00a60e741cd839703ee2f0c6738d051992343461d80d7036e468c03684db006e403c80482a119a60e246814bc3978609546934bc3978609546904bc38ba20ba427180c1004a0fd45e186110c260a5412a8d16a40f481c23384511e05481e77f84531e193bde77b845f088e3c0a77bceef08a63bda902cefd1de7111c7794e3f9e1641641278e3e9d8709547615059804e005c82c4cd99ad233620d1c1a3012533b606180b100c23bf428c8b6980c2017c73d825d19da19ec7814197817e008c00b819716d20e6409450c199da39ea11bc067006e021436686c90dda1dbc11b90049b5b06148604c6998d236b40c18c7a98d306140bf8c68a407162c5b151ffa3fe3a82900c4830c3d04c61ad82e7026147fe1278e4aa3f318ec04884cea3ef009c00b86330c62108a8f9c0c3004e479a8e4c3f508e52ea60de91c896c702fc0118175176a1d0a5b0cb6117022d7c0c08b7e96c32d845b1818317512d860c2817f16c1430604290c10215479e3198629091d479617482db180e19c45f651dfa0d62ff28b6c061172e112c5c7516b9f360ca288ac5a30b61420e1d0831f07d941ae22684591ddd415e2c5915c9f8301847e0844d08b234d27e0c061171e11045c64fbb8f221412423c35b108d3d9631c869c9acf15446b34ef987e2445273ac06100be2f6c733ce2304c239b2732c06100be11242318bda9cc3217c2ad88769cbf419c19d4e338496093c5fb4e2d90724602617c061185e174460f4e299852388675582551dc138661988215203137f63ad840e9beb210c11d888c9bd7030c05885131fa2379606180b10a3218cc2894bf984962fe26bcc3a91af137362c885930841372e030805f08a6097474f4dc987321a726e3c3a71ec937165d98257176d370e12e826d1bd936fe15683249b6f0efc1cb83e89b6b163434e4db39a4a2e1c12e8d049ae347a48164d6d84962fb266cc05f17aa33647344d6984aa093c7184cef80c22ff41278e3c99db01845fe8ce984aa3b1266cc2611c39328600b8025045a0e94115407f818602c403f4c9f8d8a1d9c226906a990f0e6c1c74c838b1a06c2639c3f1088610c2632c75d0ee5318627b843a98ab37f412a8df497c712cc5e8c3f909192f2616f80d320192f0e23a86490f661dda5dac39d1ec92eae2b681628773071c17583b88e4b06f407b8132862b0b8411f420f80b61744036861303fe083c1408725202a1d5c36b83150c91083e187830d041e19225cfc41d009a17125b4c19722e922ae3ea8614914f1f543d548a58f9e1cc22d6c7310e76))) (q (q (ReplayFast.packedGroup 6 0x125c27080bf00be0174029802317262df45c28877097212a425e81c517222d7c1fa8503172e173c40087630ee211cc2b5856d16fe1db40ba86bb829206c2281c0c30162146402f8b8500a601fc33d8b99170e47348058bc8869711a405684e1032e04c402e844d08962df45cb855510ee2e2c02e8b7d038a125c02985030b36037c1a5459b8d761422281c5030b3521de033806d16be12cc5c8459b971601745be81c500a6166c36f434b82922e02056c197026211a4030834b10ee34fc0308b8f08ca350c43e805d1996071426b80db00be342c0298027002e02b443c86df0f2233f42118497216a1422056c061171e11946a1805f1a16009c00b814919e6412c0308597092e162c0568c47096615fa056c06100ba332c5c7887d038a135c06d805300ce00dc36f86db201e1e4438580ad0a12079468f86610796309243ec05f00c2342c16d82e705d2347c6988d4507ae19c4612487981860184033806d188e2f8c69e4877832e21be0a381308fbf09e47ac476d817e008c3a1839d02e908de06b8236869704c40cb814700c22e3c02f8d0b018602c428c82551a3e19ec6754197818602c43b681970a3201845b48bfc832f1db43ef834b08d221bc5c48027002e10842548bff092e030c0588519032e301482c867b1ada2f1a0cbc3f500ba2e8c02f8bd509c2014c2e788010ec61dc4239856d175a065c33c825717d921be23484e10eda009c00b87df084212f406180b100be0174229886f1b0a3a1465981c50aaa033c28c887704aa3b2243bc05f1d0a01746c28027002e10842548f0700a619cc78982e9223a4732437c76d0fbe416406180b10a3219ec66c47df8eda04c406180b100c2017c29d8b891a52341c2298d2f0a3219ec68d476d826201843b6853b171234a42268d2a8edb017c3b687df180239fc2298e3e8fbf11a43b6834b089a2e2402e8ba30aaa0714270888d0d3a065c5d680f7025e1ed6379859b8f6a166a3b6c0611dfa01843b68bfc869704c42348061004e005c34b85370842162c2588b6310de0d2c77d87df1ba521be34b8027002e14dc210858b16c612c45ff8bad0fbf15b443e434b804e005c09885370842164c25c869b004611342298d2b1e1604a482c834a8263030c05881310fbe21bc43b88790972144a43cc06110f22ff422e8eee90f311442218bfa90ef21bc3ef813100c234b46018eff19d2111c77a4875885e3a82437c7df0262030c05885130972163c43a886f00c22e546a084471a7121d609886970fbe030c05885130d3637ac5b184ab097e163c25c849708d201740a1886f10f221dc2aa8ba7088e3632437ce6110ea21ba43cc06100be01740298c1f1b263a847088cc11e6637840e280d709ba08de07b82368fbf04c42348061004a3c243ef8879244639946aa8c2f1e72116468e8f22985f018402e8e6108ba118c7908d910a7a153c437487990f2398422884490a9a110c437853d182921e690c805f004a3674223844d1a4904c6234813110f247fc0308c2f1cca340c2318d2184aa3b6a681c0611a063992617c05f08a211347104879826211a443c8c2f00c2017c6cf916b240e367c06180b10a3213f4223882b241e095402f80251a423a6a907c4fd00c2017c0128d212221481e6cf805f240e114c905cee504aa3ac2903cd9f00c2017c8b5cedd218309547504d9f90ee1144030805f00ba153c6a9cd7f04aa35da617c8790262017c6178e811a9b09547634c2f80c2017c22890c090f304c42348879241e018402e921e90f3018402f805d17ee307c5d38bdf0aaa21e412b8c2c90f3017c5ef807f185e21e268bc44f08b63042405c80b16f904c606080b100c204c43ef8d17171e2e542278443172e35345c64d1782621f7c06080b11a2e111c22984511aa634e46a6c67b20a2484c8b54d178fbe0304030805d1a5235042338d43029a0f8c82847df80c21f7c68b8d4108c634fa68bc451089a35323efc06124162e3a098c469004a04c46cf8f090fbe345c8ffd223241e367268bc3dd184a017c8ff8e1508a2113468b51ff80c2392c7324d9f818602c4030921b240e030c06080b100be017401287df07ba414428c867323fe114c2288eb11b3e3d3c2aa85d110f147fe030805f243a119c8ff521d80c2017c726824f1d45486e06180b100c2017428c86732442017c02e920f174e2f7c617855510f1483e2a688768263030c05881311e1219e428c5207a1ae481a784c061241e486c228844d1e11486e77f84631df904c60988468a433018470a87ef243611246154f1d9e3a3c8c2338f249e3b117422f8f3e9a1b111c22984511e5d04c6030869d028637940988c2523ee19dc6868d55244534366868e1588a24862686c0610fde34346ce41319bca0f5c91281311b3a11246a5921c9b3b01745d3880b8aaa21da098c4e100be0174029844d08a238547558d9d1e3a035c2aa880b026148966f280612446352c6aa522380c20174910cc1f243f2e942a78876a43b113c2288c2aa43701843f78c2ca43311342298f46a42b11bc2dc47df857a1f7a676cced0d39484e06180b1097647dc28a48758abe156c43a52118606095473a520f80c22ff4601844918013b0e1cd81729a1b0184677cc23088630620d1c0b1002e068a676c3dd20a133a60138017097214f42104c25818202c41964b77984a12745bb476d80c2) (ReplayFast.packedGroup 6 0x18474f80bf004619c434e8f3d0b1a0ba43a1837b08051b3e02e80611b22057c1bd86ce90130b0c40d46cf807201740308d9100be3a7c06b80c1017e02c41278e49064a0afc8d8829d197e3af4041903d0d9e3c623b6c1b701ae1bd47f9440380c2017c74f80d7007203040588017004a093c72484030a2b478c1924403853a0afc1568cbf206e3af2161c12d026201fc030805f02fa06141618e9f197e145480b84028a2b018402f83879a423a7a161c02302fa02fc03f813108b20b0c0ba8185034a04b403080b100be005c1c38e65192a3a5c04a84c50a2a1a721c3c07f017e05f4011813108b21194161817508c606140d28061070e32dc6618cc10a2a2234311cd4b0d39145601380170b1614dc2104387834a02c400b8095012618ec05f80231fa205d2161c17f02fa0184058805f002e31a46dd8dd31bb6025426184c510f209546e741a588d20e1c03f810100c206940d38c691035069634d86990262069428190eb0585100e1278e48870f04c4030805f08060e1c64a888d00be018464a869b0d32030405890eb064a093c15e8c8888d301fc080805d02950e1e03f818508060e1c0988039036e035c06080b1218a206c14e83a3064a20ac281438780fe018402e8d81070e3162201c0bf0162008c00b819b1d86024a1c3c6990182018402e8025030a206c1ce83a9052620946be82a10546202a096c1310186030405f80b100c2017c02e8023004a04b40db81b5037206ec6bb8d611b0e365420186990eda0e1c2be81731b1e1a941d48d990a320a4c3118d7d10e2184c8d288a0880704b40db805d00c206d46b0813100ba018402f8d77018602c42898de50a32100c12e8d968807480c856412d826201fc06b8039018602fc05880610046144c6f28519092e11a428a886f0d3a163c2c9858b097205d46348809102a21f422f8403025a1b3415d8cc30cf6223612a8ca6825b00e4030805d00a609540968d970cf635fa096c6ed01e604b411986b290fb030405f806100ba32dc6c58ddb057603cc36786cd1e2a1bb4881486f818602c46f28513097e1a7228ac0c301621464289813100c201fc02f8515192a12f425f8e97215a117c751451580ba018402f8d7701e6030c0588513092e035c01c8185057636b43668529208215a47504469818602c428c8de5026201fc06b80c1017e018402f8017004a1454234886f0cf621c473d8c951cda061490881e106860f2c1e682271d160e6c1e448718cf62da412a824f0a06202c1a183a106f121be06180b10a323794098806100be21c422f886f1d4521c628a80c30162144c24b813100fe035c01c806100be017402988711aee325475180f3030a0aec6d686cd0dca1bb408487eb025a099c198833b23d23eca438c0c3016214646f2813110df01845b48255049e09744058edf057a3932405c69b00c220ac4058e348a2b030c05885191bca145409842c3818202c416145158d3603040588b69034a140c87582c385860c92281d21100c221ba234c13100fe035c01c87070d96018406180b10d321a6c23485032236021414e84970a2a2da4405882b242221be73a8861849e38d2415c017004a0d0c113480b818202c487583248a071a6c34c80610182017c6578c9504aa09746538ced198511a606080bf0162018402f802302fa06146348c9502e609541cb839b064a329a1a5c24b17e50aee0c280d1010908de01f81830215083e08586e50df1069600b80250686462a0d1c58f032f10642a2413180c2017c6fa8bda815b163c2a2407f80c211a409880ad032e140c03f880b046e068c222834a834701740a4814716fa2e042aa91a280ff030c05885030a32144c0cb80ad08d2018402f805d00a6005c5c48bfd17aa2e8c5fd84e110e207142aa83f100fe19ec8f2886117da174421b876b10562db40d284af215a2ffc0d1820f05762f92281c197015a01842818bfd17f611046004503815a065c437850290ef19dc7bf482b80ce0b6c06986de9017051c5c745b588964022281cfc117250d2e0a38b96846f051c5c641978262018402f8197046e39ec0a38d0a846f030c1a580b10a3208dc22f819702622da406180b10a3201840a38cd71a850d2e11b8459032e04c40308efd028e34fa152c2a5010d08de0cb80ad0262018477781471a69065e2268447015a030c058806100be065c9028ef71cf216d428c4197826202b4223844d08a6051c69b882b1a7502b609880c30162009c00b80ad032e108429d82370696113422985131a9d0d2e0138017084214ec06180b122da466211bc131004e005c0cb84210a76108c0568469018602c402e85bd0a26202c02f844d1786343a0cbc1970262051c1a580ad07fe11a402e82370aaa2df466684531056333a11bc34b08d202b4270819707fe04c402f805d0a06114c43b882b199a343c0e282371896130c262887904aa348a43cc0c1016243ac87b8324846f0ffc4158497006e033c43c8d231a9608dc875805f1a1e03040588053184a0c94338829d1aa20ba4807423780be343c02e8ccd092e02fc02980230b26162c0a4817519ea08dc670487980be095468748778a06125c27080c30162017c02e8d4f1a26333c25484bd0a3207146a48c5107ea21dc8e68cfe90ef033c036805f1a26030402980250ec6402c3b886cb201a11d43f082e10c220a7414a8d188a07)) (q (ReplayFast.packedGroup 6 0x10247d94cd999b234962c585809a470cc43e44d2186ca0a7a68fc369053d347611185c49a371f243e94d198392032a687c5690299343657f86ab14e5342e55f86ab14b1340e2f58b3a99db1aac5464ceb8dfe0d0266ccccf19d633b466c4cff85f219fa102c20505ea0a6a67ec82b0d4d33b600e801b053603140b94ceb816a02cc14d802f02e53366674858b199e442c34e83a119ae15a466c4ce981f604a266cc379029d335e0e481f6999f162c8a645df8bbe38b2188c051062133360df8ff68e3b06fc38e4c9f81b6327a62acdc318a92f260338bc890cf17b44334ccb81ae078a661c1d5220d33060e28f96997f0b8c88f487981b63e8a406c0e910f1145627e880c854b18bc28a423781ea08da020c041054932de12c8d688b6b114c2da4cb59a1a3c725d5c1c1175522062c588809943138c8e54c8985e246f263fc0ed209d31ee01f911a98db0354874427f85c609fa62cc0df1f211d9626d876490070b94401480180b620023fbc0370fed30be2c4914e8edb01443b6447389a611ca161c1d505852ffe1d3917a8a07039428142bb807e0aea5f2c59323f121ae317886a978703648e14ba7873e45e25d1c5df23012e6607391d2972b073c7ee42cf81ce0b3a5c9c0e321e91f8606787e097230e5c7d34b8f8c56187a0d2c2f7034920de1d28836971b0a5417c82ed0d052e2e34b914e970302d405b82950066123a5bfc29505ee0e3a5bec38b07d12da610b82a896c708548fe4aab87320e32477c5e51ba122861778246911b00bc00d822c801b41b4000800d222521f6071906090f30f8c0fb487784020912438c62b0b8521be1cc838e90c343240aa485781ce0262415c4f305f2187432f431583fe0c52412c04d0251206e20591aa902b32d46ec40b1816231fc6d8480d889a02fa3f7c5ff0bd22b223dac7b50fdd202e1c982ad1f591f763da8c2b0fba30b2404c9af1556041c47747b59c2a35523b6c2ad0b7a1d56101822a8da3035426c900e88e70fcc24c8472857316f4028822b056a0ae434e84b90a211b3e733825510c11ade31684810c3d188e539855d1521145614582cc8a070ac4025809288d3164c0d84403831e0252200c51f0a5d0ece2b585a0858715f40ba41a5870a3ea2098c2270b8904b608585290ad1030629b8568816306140bf8c6c80ff15543da8052802f482400b4053838a15540974017802e0184029805d1b02017c73d889700fe02c41ad8842816301847628ee907b61aac42b407f8262018400b805f04aa39ea00bc0530262030c0588061002e01fc09680c11dba118c2338edb1dbe144c030805f1cda030c05884b9049e069471a40c1825a01fc029813100c2017c16180c108ce0e1e12a8ea28587005c16182551cc90b0e06180b10a26030c05884b90a0606962de8ca1215a1462096c14900a501fe029807f02610306030805f218101fe00b806100be052488890c100c2017c22e82551d2d005e03f83e30182018443b8de5002e02fe05f845908be3cea05fcf2108ca3c9200bc0c10162009c00b91f7065618ec31c842280ff018406180b100fe02fc0a485131aa902fe1f180c120a205240308027002e399405f84230b7a392a05fc0bf08c6117479040bf9e46116479c407f87c6030405f80b100fe1a748e783a903ed01fe05f80b10b2607da029c13100fe018402f812d1c0637cc0d28dfb00a60b0c15f84008587018406080b1002e024c04b85930586384c43c86770651014e030805f1be600e463d80cf00a60e1c3668083053a0ecc200c24f1bd10ece06080b1002e009428a438780a6018402e8d6501e6017c6f980390dca1bb4127810b220609746f485291c0e384c82c910f1c161164707405380c231ec02e8d6501e6017c6f98039018202fc058802302fa31a40b9837b070e381c0e182e706b6440c378824f0eaa37a41d983cb064a0a7415680531bf10e1e01180bf02e60dec06080b100c20f5c8df8df9209a014e02f80611be607fc17080cf00ce014c013801720761c7c39186b30da2093c3f0825d1bd2125c2008e130622382a0d2c131025a0692161c46508be383c25e8e0a834b017c03082551be504b6098806100be017409682c3034a0e1c0db8d52870f04c4030805f070e04c403f80d70072018402f805d08b211940f187090dca140c23482551aee3a5c2018ea288d3018402e8ed31dbe35fc201d05901e614a408541a588d2100c098846508b2202416181a500fe035c01c876d01e606dc31183d703c61c24372810906720de2311c1a5101204c4201845908ca188c03f876d01e60b0c01c81010182018436783cb0d6e14a42c8810b03621b8481a86e92206093c72346b780fe04c4161840308b211940d288090c461db407986cf0796040406080b100c2009c00b86b71e4a10846bc83248d6f01fc09882c30806116423281a51012188c3b680f30d9e0f2c0db80d700c2040406080b100a6009c00b8c25064a19c46bc84211e2a3c9c173835b09b2203435b462380c2017c01380171d2e188c751476d80c2017401380171b16365c311cdcd0c451b3e06b803900c206dc81c81e106b61c241278f151e361b94723810b0a524162201c80905860694096813100fe018402f805d1dfa3a7c6c880f30eda100c1e583d7242e40e2201c0610d9e377c03080c101620c9419686350806372c79d440380be) (q (ReplayFast.packedGroup 6 0x271c4e285a70c2a1f4c3de89a9138210bc473c5ef0ba523863bd858b229e249447089a52066041c47389fb14ba2a044a98a9c91cf041c3558a2b159a2c94690855b1023147440848e18b1623fc31f914f124a11ac474890112da2384473893b119125b647f863f020e24644a68a5b14fe2a6c4a9c55b0a3a204468f494d8662041c2d386150fa61cd43e48d1f0a3a2a0a48cc9fd13f227cc2d3851d0aba2462480c58b11fe18fc8a7846b120225324a8c5a70d692536355891b11aa242449dc5a70662147468d86149233351430a491586621ad2455c8ab1a3d24063558dcc91ff1a9c8a1858091fb1f4c3db88ee91d324946c248df86620cea467c46f068122d68238684916328944578980907316948d585b307fe1774267867d0d0a01dc31f83030c2a456415546918d2216ca3bdcd99124a454c3f1877b107222c448088ff119e237c47e88bd042e169c46987370f7e16cc2f089029073366449287e30ef611ac41c88b512da2b445828a11160229e410b80810b46234c39b87bf0e5a1e042d982ab094617746ec48b5924a11ac4748a751296298c4f8821701020cc445a873711e70d9c19d48e988d61aac57b8ad312ce085c04088b50e6e2834469c33106ca0cea45ac5a50f7e1e043ea85b31342128a457c33106ca085c19d48399b3224943f1877b13851f8e0988df48ef736648a989250ef624ec3f188f3116a2464469891511d2102c10b85a306620d9441c85b68fc711ac4929153115e25342d288f50816268c46a8909066214743f1494da2a6242a457c6ab11ca22bc46ec8dd1bd2232249dd15311811dee4928d9908d61dec49d894d14d6254c54a8a990816085c04085a30f0712943c185b6929b11ac0838b3d15c2102c4be8081094a1dfc51087351a411e1620580810f0924ee6cc877b020e24942358dcb12a224ec536840b13461cdc3cc85330d16147419f8217129922ae4558736927711ac572840b13461cdc3cc85330d16147419e833f06ca085c49d49a38b4a1efc3c087d5112212844d0cdc30c29267639a833e92a324946cc877b020e372c5738983010205f46e7848f006600c400f822f013604a41068c38929329a44f789490bc2347c10b88069267041c4fb895114ce347c04087390e02377a3bdc92508d61dec41d4925872e35e241dc9bd126627744f0840b0102168c252877f0f6e16c42f189b28ef701d4235892513a616944dd840b125e0204252877f0ef61edc3e788910c2a177431f86a70cfa19fc1e283c709ce03b441d80ca924b1aac4ce89a1124a268c040840b0bc212946fcc783112137d66e7848e9be718fc3404deb8092026a6f4c21706620da441c881a9bcb0cc41b4833a9bc306dc7fe4785894a1e143818ddfa28a055c2c04ddb8aba2c52098c033003e04c26e7c0c9016e373a6ecc30309fa1a126e7c3251a7104c61fc81309b5b10842e24d9f809202526ccc39b1b5a0e6c6cc8d9f0736454c1c68d79075a36146e78dd39226374635588e29b9f041c6e58dcd13fa2a6c198823b06ce0d74809829e9b9b041c5a38a250b4e0cc41b2829f0e621ad428e8b1c9b97041c35589f515160cc468f85a70e621ad428e8a7c9b8718fc27e8dbb8bba19f26d8c783094936666cc839b1b5b35e46864d99873636646cfcd791b3936668a9839b08d635e413b8d851b3e244c0838dad168e28942d3833106ca366430c4dad953627f42d386190fa61cd41b3829e9b3f1aac54588e313ea169c0838d1f114a18626cecced16953666452833c9b2f17341ae4d93891e34e62738d389b1b08548c04d798d3a15ec5c84d6989ce123a674c40b1f61333e1fd84ef091d08161028ccf004e35e46c8839b00ea0f141e38d69016e36340fb801b1f423ffc1bc8ce9029536461cd838c9b1b0e6c1c683c702ea0e4a6bfc55d120d35e61cd831f059a0b4425a82c69adb3e841c681d302e935a68379189019535861d0914099fb02cc67e4d3b855e1a0267ec175016e00c424a45f38be217cc5664cd98abe2c62102ccd91ed234ec10248679f920e0a102cd7f1ac235a41028d6d19fa0bdc14d83c9003a080c1d08f9b1af204a425a82d507ae219c69fcafd1a031aa457f48678c0e219c35489131a7e2d044ed8b47020e190410a8d0090cf2d145118867169934ee6c68d911a7634326c6cd8d1b23352c547ca8f0d5a1aac5a64a8f95221aa45474d8d9a76361413b846b1b17362c35589f514fa2a3454583310a3a169c6964d8b96962cc45a38a250a3e169c1988d2c9b0f0cc47df4d8593b63606355899e934b278c35589a49aff00bc018829b019212526b0c0c5018e35826bec01f0459009e0138d7c83d307a40654d7d818612526bccf9b19fa12c417b8d2b053535de3cd87c09adb35a435382f7053600cc24a80c70a1a44e41e44d6989e60be46b04d6587f217026b0c29b006612526aac5611575354e0e880fd02e9354610485c49a9f1fcc7ef8795067a1a2c2984d4b877e33f26a4c175190d35168d385308fbb03b419647b58f6a1f726a1c51f22563f1c2974d418b462d0a69fcb431442219c5a547aba2be1eaa69dc28907360c7c69d8495006234fc7cd84ab0d02427c6434d3f871605d469ec1c907d134ee2868d3989e61a0266cccd90b163d9a69bc86102a534d618e82d49a6344dc697cfd7205134b63e487d30c3134ae10185c49a53) (ReplayFast.packedGroup 6 0x62401384930062124406381350e820fe40ce87e3045d20a64588a90845f124c0198491019209041fc803109e6139c063846b02ea08bc31a8fa10cfa1a0413b85dd055a17145a085a5225e1f4c3db82150b6508be1fc801f006604c4117883f16821a6c29f8545028e2b944c08a25157e085c2038828804f06743c18d8503121d040ce87830c66163c8a688d308d62d0401386331522260451282171071009e0c48741033a1e0c319858f229a234c2358b410b4a139c7b780270a8a18fc08086150fa61cd45488d21144922ae02380e501251d060c487411156124427989250d4d22ae3a0819d0f06361241fcb7f07251d060c4819d0e821e0c24884e709e6128c46e47838c66163c44a4741831206743a0878309260fe46e887e38b22046c2a247838c661d045da8dd08e830624235817d0fc620fc2488493018e13cc01881750f061a9c1d68fa104ee44bc35587d3151627d43a0888b86620da47e64783831220fc249803102fa1244063817507f200cc0ce80c90fc61694235829507261a6c2a281010d56342c4a7894901021e0a41fc19d0b1e18cc3f185a5229a1aac545894f13ea178410b833106d220fa41dc0c702e91f8e0be81891076124424980c700620fe40ba87e30c6a0e6c69c880b0b8a268241dc19d0c66163c8a687e2889f118422d844f1e411f8e46989a08faf157c58a4189833a16242c0816f03120f3e1e788948f07101c6d8888a8e073d8434a43cf877e23a20c4c19d0b121e0c0c48631229a18c43f141899076276c0ce858910761e0c318914d185e11ac1e7818912250f3e2c48631083215140808a9b0b4e23fc31f89fd0c2a455c19887d3041226720c4c58908321514080858102ae11ac3188981041a22ac3e987d70e6a1c0c1a083cf031122ae5a385a70c2a18fc47f483b8f0618c40ce858908d620ec20c854502021aac6c28a8b11fe27d42d3863f115520ee0ce87830c621f8c31889188f0706744a5883b1b0a258c3c185890b0205bc44b898108f618cc03a846b11fe18fc32c893a8f070674617883b1226258c2d2894b10763614235898115ca085c0408783080e2afa4b1cb411077252c6c286ab1342253c545883b13e925364038340929718d40ce89198b1245321afc58900a201342a2419d833a0d7c57d41318c6204c21afc91906bd23966958294918718c4248849309ce13cc89c81308adf148c4b144a38c6a44e21afc19d094625344728a7b14ee27c41b485a7066215bc31888d3129612441af84e709e636ea2b7c19d13e20cc453b85a706d2128c53a85e106be252c461435f94e211ac24884f30d4e0eb453785230fd21a3435a87ad0d7a1fc42b7835f0a9e1a52472c19d136520e6472883893671aac57f494d833a270a499c3311cbd06760ce8d9d1233128c1df88dd0d4e252c48c48179122205c3e042058a3e1474589419d8946067410288d3129624ca469c63111a524ce0ce82050c62128c24884930fc6031c69c8031003e0fe42e2813506f215a4156893302a1081631884a3077e23743538205123313cc248419d9366128c0ce894b11ba11ac4e080270c7e26f44e38913020e373448c894d1535271e6e58dd0938318cc6e749bd8c662ed2013c49507f200cc319802700ea1a9c1e283c7052a032c5da850f19fa1a041c980e50d36133a4d9c19d0946252c6c288dd872e0efc353838d09e6196446e8494929718cc102419d894611ac2488493019213cc01986a7077e36140ce86990c6a0a541c98157134616944a589b31662289428f8d87225526ce35589a58aba29f24a5c94b15ca102c6a18b3092971aac542894b14c9268e5a089a18d562a224a5c40b1a850676251849109e61a9c1df8d85092600cc00f846b1a720efc05b80c9033a0c92499c0c7026a04a41ce81530d3a064c1c9419d873645342ca822d033a0b4c13b8d8a833b0e6c0ce82b1072524060f881b0840b3da410248f58816459a46ec0330529234e0988dcf09291e1605b80c906491dee279867c894711ac3bd86970c6a18c4319878512a62e2c47483bf11a6128c45e88c31205234e4e388c31615128e4e188c31612284c569896f160629ec2d382170102234c39b87bf094617748c048c38d56252c53a8a7713e220ee10b85e106620da471644a38e5a1e043ea82ab0946185418184fd0c7e1a0a3c2c77b0c6618c431a869708d6254c47483bf1716237441d903319da2bb45aa8785130d20ee41d88c291bb1dec3198b8b0d2e254c47483bf0c62240449989a111ba245c47a88d511d6085c40d88e588de234a46ec6ab11ba23924d0c63513422e2c45b49a18c6a25b6355894e92671a5c4a988e9124b0efc6c249018ef61a5c4a988e9077e0eb431986310c6a11ac6c28901124a24cc3c28ae49267373454b4925820e1aac49985a50f0a2522480c1071b96260c4b0893f130a25542d2840b066234841b287370e621efc3ea873d1122365c30a48e98c6647cc31a869900ea1a9c1c684f30cb22e0406548e784ee44ba470c3bf07191ef628e86b48ef736643bd858b124a23fc31f88e111d22bec23588e714ee295c3de8a6e91cf239c4808af908d6169c30a87d30e6a083446948e788d6283c5058a010f7b169c21786150fa61ef4473493ba0ba24ea4a9c16f0b0124ee2d282170c2a45c441c49018d5625ba474c8e10ef6162c47f863f08d6))))) (q (q (q (ReplayFast.packedGroup 6 0x184c72a48fd87ee10f2479cbc71c3a095471848a788e22b62414c7f30d29206e28f851d162116b62d285ac8f570cc4568470388161c0a3d4c7d117451c0e2048aa68adf148c83341998a3e15ba092c12503322cf45a0839d0d52268459f8fa7077e26f40ab816b15ba2cec5948471071a2c542d382770a461c0a311c8a71ebd17ae1018fda86e31a2c45841af9f7a0fb2092c12506e225f410b81af11e62cb45a58b190a4628845a185a314c50dc631186a90b4a06bc1b888f3024a17ac4b88975127a25fc29183310f061ea44af47038f563d7a2f5c371077e17ac0928217035e0dc42c8839d077e0e3413b85b70e560a9c181868f83e20fa2311c1251302085c0d788f31662169458e8523144a0cc440d43719b3a06bc47981250b4a188c355894f042e1aac5428a7d0a460dc2311c1af11e6049459885a5163a148c31141658f2614c2092c39d035e1a3c4eb8d9d024a2e441a888f302ca20a2347c1af0b2229dc354839d0b4a1c0c2ac868f11fa36144ec83bf172226f41c6816b137609dc4e784710c321f4c3db85b107fe14fa47ec5590b2204942a047038b4a06bc53b86a9073a1c0c4978d8513b20efc5c889bd071a05ac4dd827713aa273c23888fd225d1c0e1ce812506a208241a683630bf21c0c2d94b058b2e1a9a579c4130a8929de53b89da951b01442118a81806608aa53bc39d035e04941a88fad02d62cc40b2815704122d2c4148b1d0a4629dc3dc87a51ebe2a3c4de8ae494ef3214499c5fb157d1c363c8870c8b6f1edc39a83410676040434485b70a8923ce0b5839d071e1a8c617482994ee0efc101838c90371a3439d88f28f7b1ef43dc48178c66133a0d7c199073a06bc40b8b3d15ee206c4e988291f4e05ac5948a1d0a3e0e7419886a9167e2cec2d387a915ba164c8654829835e06644d08816903729ac0cc89a0902f06bc0cc8b4086e327d41b889328b5f1d6436441af873a06bc7d3816b150220a440d85af163225c44e58a15161e169410b833106d2147c72f45af903620a4540855d0a3a2a342d78a211a8216b22d7ca811052206c546851d0aba16942d68a1f0bc2205c2048a028b5b0cc41b486b5103e16b43f8833b0b5e1a52546c51d0aba275c4ea85e1102e10244d64829873a06bc7d3816b077e2d2c4c08a0b144a1694535882913b52a061ce81af1f4e05ac57d8aff12ce2bbc5798a0d0b4a148c40d89c3042e298e19883691cbd20a610b833123ba0d8c72f481b94d606be0d78d9d1a1a36142d2837110361aac4a78a7d13ea085c28e893290372c7428e8623944a2c1441441af873a2a046ce8a8f137a2a6468681af0d56260408c835104223eb440d81570f721e9453141af951a29f431181ae8a6747a42994b7f8cb23ef446e80ca96a7102c2048aa0960b0cc483341af950a06bc53245b787fe16da580c5a50c2d2b4610b88409587169c32089c1847617524a4c4f10b41239e2998d77112106be238840b0802350c3cc81570faa239c1c94199835e29ac1ce883912922a3c40989c10332064c7ff8d0e95332b9454ac6ab14c92a26198851f23d52a061ce816b1f5a29fe08c835094f3031c2894a77877e2aac53a8294938318c44e04a7581920be45374a7189f21682537c5a10d4d29ae1bb8bfe94d313c42484a6789ce124252cc331041a23ca52bc149227906be1ce81af02d6295c7d38a8e94af16341ce8812941f13c424749c187260e3c17b8a5692a310147d941af907225240d78a01138636144dd89ad139e29a44eb47fb938215d22f5c36323b906be5078839129206bc5128ae5157e282c5988b4b066210142f589f1080117ae3c98951168d06be0d78ab3143225d42b0833106d22cac2f584a58d2a1fcc7ef88b0835f1aac4a4851f14ce29ac198836913e2147c3558a6f08e206bc2028a590f52169c55c41af873a10046a187990f3a1e6c0ab87810e761fec252833d06761a5403b8101041217740d786970b8529be55d840508022d0c3cd85eb0ff61a52535c9f91442280c4fa8a6988e210144e08d4294cf2b845508a070ac20cc41b48adf0bd6169c90647a98f921ea45334a0f92922bfc5068aa906620da457c85eb141e1fcc4f88694941f3f7c507833a94cf27047af4a6395ca282c5988f5f169529760d581af01c6025a52dc4711a85295e4728295133f0074019842086db267c1b6899294230cc41ae4a0f841a259a505cb310a3e2bfa500c9db13f726b42b089c293f328342b08a0286e30dc448c49f7804a081c14680ca93e327e44fb89f093f32bbc57f855f155127de2ae8561155d27c655f855b163927be74089e19a9a300a4eec9db138f1aa44ec49c182ae2e424cec5a70c82185a4b1c2ed01ca0ca24a5c07100e60e424a4c39d0b22204c3f1841902362a3c1ce83bf03e206c41f480e523b124ee06480b7065124961df83e6923328941b28a9092030bb414a48ff8a462852474c0c90b4123860858feb03c523760f983e891a7046c48048b1841a0cea1b8c36906e227d241cc637176917f61fc84928be320e42f885fd158520e65a985f715951d061cb8d4b11c10f3e0238092833b1ca43f94027879e06740138741092213cc27384a31b391d061e7802711ba36720cec027033a1e0c6ce43cf833a16242c0816f079e009c6ce422f8c6a45320c4c2ef0cfd009e0c48027092213cc35383bf1b0a) (ReplayFast.packedGroup 6 0x39cc33e50c5808a43128d2c333234709e41c1519985160a44115518ba282228433f5189a062370a8bdc1c917211756198823b06ce22c42ea916f8f8a1cc287cc3a921f142ae10a836706622102804c3bf07c93e5e00e90aa9e8b011c04d4ee98c72170a76bc4591dad14fe2c784190a7d39ce27c8f969c7307547744be184760cdc1ae4adb8b26163456d4bcf9c722f845e74e399ce609541278e389ce7389c1308e72974b015402b805b17493cde02a80d905b21b6a754c6970d3206b2753c5890d39238607981b711c136ae34b869b05a131961f9847518ca10426d3c04922dd318e6d58c630306369a74ec07305f23f026d5c18518c531760c2817f18b933de17c829a99cf08ec8044ce389d210fa63ccc791d4e3cd42e88f4498f331e474e85cb1d5131e62e785cd1e6d319e633818302fe31e2633cc67030a36aa669ccd3188d31d663a8c3a99bf3134671818119ed334e679818119bd31d6669818119cd318e63a817f18c52d6e01881348bff17fc5ad4b4f841a08444ef45ff8bda17e42ff8b4e96b72d6c5ab85e916a12d6e2f285f516b5218e3098862a2f3095464d412f8076018a041c037010503de07b812ea2e318ac761907ea2db0e8c0d6516b89e215f45e844a58abe180c1b984a4a2cf13c45e8515f8b7a183a6afc1b91abd45661fa84db0865454e01b8062928b006c8a94381866e0e0249ac935205a25128abc1d502e5454e0188422a29f18e42e0514d81be078a8a5c8d1047624328a4c3f9141d451e3158620a28b139432746d58c6a1b5200ac361224e015c00a51438d321a128a0c2fd048d44fe083829ea27b134c2835139806a043c1a6513187320d42893c35d06c2070c097511f89e2123269ccd390ca6187a88ec48b0afd446e1cb839107d207247e0511380a2393a888c56d1b7144262e885cd1e0540060e4807101d64002883c1c902e53c9e01c80f502fe035c0b08f2700c5440e0e2854f1c4131ce2708c72a1ef13542a88c72a1eb136c1fa8430a1d303d40da8160999706ec66550d381fa0b0a371c0390dc50f561ea869ca153071485450c587e2110c296840ea183039c27384af012a007c246504b8bb6412c1b0506d8ca219fa830c6510c4141762c48580a0b308ec2ec4eeb86b63baa827c2150bbd412e2a986b4a08f05ac8a9839d226108f611e85d4a08316448a3503d8c3a123a81cc4471e5940de2c88fb8a06739ec2aa8e82a04f0ccc35a489797aa17445fe4843a2fe175a00bc8971086005a804c337075e0d727fbc7bb046246045808ff3841209dc1664fef8ca22e3a7f1c635063e19fa7edc39b2275210e1b788429faf15dc30f485f8c5e44fa00bc01710bd330e2758cc2997f06fc65f4d438122350a53bc58d14ed0a9631b915681a70e6c152404181a60102440c62d110131ee0688c7a9dbb163476e4f098c723c227e8c3990699132e2c4853e8993132c34b84c8993f116401e80628fd7327c2268f950fd600440019112975301a45d44fcd863a0c5c06545718a4605742b84fc9820e40b27e3c3a50d393f0607590268dff3f8c37f902c9f4f195c8a54fa388f615fa7cbc2f323713e461e183c1019524961cb89249aab355457d4f7f85aa0b4c18b829a9a6b022c69a4dd9996a305c6ec8c2c9ecf105c2e04f61834e3cce7ff814a9e4f1bdc3604f1d89ce144a78dc9f914493c2610d85c29e0f46c414d80b501920be428986829ca7394c616824f1d613bee4e18401139d3bde16982d506320a6a452c6551d861a02153c279054d185e13c8dbb114a185a6e5c4910f0a372a77ac73b0ffa1a52777c4170a8938c63188e309c7f18c42e2804f1c7d393e03a8e4e9dd3076c1c74e3f8c6238fc6d64edd82d2160276dc2ed052d3b26098848e9d870bb4179862090ff21fc5c74ebd85da0a4a53cc0b314f13a2e2f68ab89ceb03147f74e6784060a62732c0b50192144c3404e6183a61d0a72fc2791a6139560179126914f2c4c4538b249c9f0fe401a4e4b87f234e42464e49946a158451e4e47892638fe1fc85c49c6300740198dac9c5f08ec57c4e2181e604ba70ac31f05a923fe47f8a189c2714343404e11863e0b341f482f70535278e4f189369c1f184c1404e0b831e06540aa4e07a41630b26fdc555175137a623f84c69bbf122c5c74dd9888a307a6e7ca0f0b0937360b385809b9734e424848f38072018a137c26f11e5370e10682709b77083481449e3933609e44f14db1889611945fe4d998fb6052a6cbc6250caa0a4a0cdc19b0d39362e1d391489a9707640a9426f9a9609ba6c3c4eb0a2535de6bb86849af30bf41204d778a2613b433f4d4d9d0239041278c02961f1fcc3ca852f080214745874d4b84c2092c5ea4bed980a3b2412a8e84934b2a444d28a7284df39a465b8bec801b016c006425ba35a09bc135825b17a51aee317869c83df164435d854083d307bc0f44d4599fa39a412e8bec9a87164c8844d418fde2b1c2f68ace9a5716342bf4d2186660cc44f5471d83fe1c7268dc2f3065933f612b826d17a924661b68918934f18bc1458621075230ba48cc919132e0dac4d34c2f8d420e321b6c37306d90eee1dd90d297ff08ec1394bc78d523d725d1c3a901160c741684b8b85da0ca25c0c4ad0d392cb67ff814c9623485419d45b7842e16dc39582a694ef05ac2c2495f8cd2166a4a7ce2f1c9e)) (q (ReplayFast.packedGroup 6 0x1e1265fc03109b2138c6258f6d188d1c86034803b01e21c8480a86ef0dae058c27184df0ad6311c7d28c4898c30a6c64382948e270c543898753197d1bf623c837b24b500ee01d82d7015700bc120403b98760b9c16d82e1188630fc61e8b5f00760e2c1c280ab101607ee1278c38815730ec1738c4305d2314c92f8c3b05c230f41748c530c3a312430882e7188600ec1c58c3506f602ac07880310ada2eac37e8779014f11e41fa80a598c2311a01dcc3b05b630fc0d9802905ae00ec1738c430046032c1708c3d005e3edc18e83c8807730ec1748c5309e6312427b8c4707ea13e462782e1187a0b6c61f82e71886029c05282d701e200bc32d829505360ab41bd838b187230d40fd8bab0df21acc01d8b5ea0e70ba462981b309da41ca939c1bb1ef149c63098c3c8e4b0ba42aa85d10e491fb626c84e309be312c6238c4900ea1fb291acc3f05fa475491f4ff189b20bac8064f7b80b230f403586bf0ede4944626cc43038630cc0dc92348db3491461f443589c6016c172806b0db2071c0e281bb188630cc61b8e0f05e211342718ff101d2435c196813f0cc231342a68f7b08691b6636c8ff18ba20eda36cc06b05ca138c02d90d70db1383e1e590d707b630dc0dd8ff120393096309864e8ea30b9470743b7914230ea007c2e700ba30cc0e1835b184a0f2c1db87510ea61bb400786daa4d31a9462146b98d720c521fdcc4709a631241fd84d918c2314a8afc6ad18b1435e06d8b5e836706cc62380c7087d20160318005086506ce9348c3b100a30cc0eb8c4305ce06cc0e88c3500d2435c62581cb186e037c0ec8c4f00b22d7c2268f790cc21354806900b24e210cc127825d07e230e4628915f188949c686b8c4b100a30cc0e58c3701be074461a8069036649a461d805903ae310c17381d9189e2d7c2268f790cc2173c933c60d18a1463622090ce900b435c62584d524d230ec0d98805186e037c9388555189e076c0ea8c43186a4634173835b24cd49c686b8c4b100a30dc26a80df0fd71fac5af4805a1ae312c26a9269187607240e781cd16be30d46278c4301b6155440250d7a1ae2d7a937cc4907f6318286bd269187649bc62880c70166095486b8c3ea4df49a412e8c3aa4db19cc28c526b81b22d7a934c0c5048d499e0349006a4cb0ab4194526383ae04d2930c551200a31340db8149186d482e2788c4ea16703a4842501d81b6482a11fc4d307e611d2007c0092009002e0e1805706b6002c806901d0e22003c11f400b8012002c8594725847e3fb4392525f8d4a313a92ec55524953de626b8f78a1c34384620525b8c220a6a92cc4391891495e3308326a4ab06e416e876ea4a701ac171900ca4a30964620507385b60b8461f90731879493e12a8c3aa49b095461f52398ba248e2925c135186549262268b5ea33b0b94140919d0c91491e61e91851869491612a8b5ea48718cc33f52418afa3e9291fc261187148f60a08b5f08a2313291dd235036a3ffc61a52398d4a314a91bc0d7246b04f461b5155a2aa40aa919c38507523eda918c3a9011606c2631cc63182e11347954c638882111c614480f98c6203a5e7c39b179d37362c68dcc9a8f48c46a3849d189548c624f84991891489e305867ca32f0144213503f819e40fa094c047025145e624c908b0c261e243b88474a27b013c094508b893244f26e2c06f24560b4a6d9c0db08c6142c82a80629a8b1b4c2834ca98492090c1694c5585ca465a5f6c16f10dd00460088430979f3e840e9838c96f72dec5e78b6b04ae2d9a5e7c25d04da32325bdcca922f22dea12dc25b1a8a2fb25dfc1d50af205da5cbcc551b8a2efa131cdb304c62e5c12a8d1284c7422c12b8b8484a32f3c128922724622f3c1289227178909465e7826304ce09445e9523184ae2f02917c6291d86195433f522d889a110460c518f88ae3ce242ec4b10aee459a422c89b231e2114355885c908b2114849c46d212600828c7c5ed1135387e2d38e1e99bf01bc038918e98bf14742ae853090b71aac42d485384f201d4037807300e202046518c5f08e2057442940b18162337a915c019005608b2914c02d0875422e12e826d1a093da631d8f689b4302042534ce580de01cc8454cd18b4e148c48a40bf8bba114c05f407b80f63342637cc6f1b42060c672522784ba09b41338e1aa1270efc90e415b9b76424c153415982b2056c7fa5031830631c2669d031205131a66348cd2a44b18d41cd82d0817702ec05c80210791488e0c081e2a44314ec212521fa4124876039807107230e5c1c8507580e601c41cc83929003200483a8baaa43718dc2e14d3b8d32194469d9060a43318dc2e04d238a4611c469187d30c29485e2c883a31025455e018912322ae15fa5bec39b16fa0b4290ac0310516217c87e8fa109e605c4246521380e601d487e4d1d8c72107468e40d385160e6c069833d85a60cd6072809482070cd4081833ca4230924310520f8d52288a905c1bb03c948262368020a40f13cc2bf520586de2732901c37323ff0dbc4c951fd8afa3e1a8fcc9d3042224ba8fbc215041a25e280fc6890675079e031901f03cd1cce399873e8f9b1af43e651f381ae018a8f5c7610f4147962518124a0ef41dc87a51e38b461f463e885b0a3a72aa408388eca39712f489051c3820e26fa8dec0db193d46b608388f0a34f) (ReplayFast.packedGroup 6 0x174444742f5814a32fc61940ab8156027462782f5187a0bf4629806b00760bbc61f926b014a30cc02b82fb1886070c36f877908ee03240d985a088ef058c61a871d188e15ac2be876518910ee627891fc8767008c01481b3019a435c06584eb189509fe4508c3e813b1bbc9228c3f0e3a311c3278c530ba209fc0528c330aaa058c61a803b03662d7c1d9806b013a30f40058259188631041eb838b07910ece9228c3f0e3a311c3278c530ba209fc0528c3303660ee41d98cc106b60d648708c4284ff1c7462380a5186603c417682f1187a310c1ad827f21510ee63278c53248a30fc38e8c47014a30cc078837b08ee0bc4621835b07724244854447796be491461f871d188e193c62985d1014a30cc1d990d71982312c1ad84771885193e9228c3f014a30cc0e2871d188e155401d80f105e61c847fe847982c630d4018802f00d601b461e8c4909e6187414d817109290ece0528c330076071438e8c470aaa03c47fe41638766058c62984791876029461981bd00d21c74623803b01e2008c01481b305e61c8432780cb01da312c26a8dfb200e2eac627464f82c6314c0528c33037a01a438e8c4700ae00ec26884f309f213b436f8c49189e312c3b583f50aaa492421843b38dfa30fa0b1c47918760294619864f02c630fc9358d2516be0d6c6308c4282c7193c064871d188e11e461d80a5186606f407881b305da0bc461e8c4303fe0df41ad87251006313c38786f70766058a327c71d188e11e461d85d1014a30cc0788023005206cc32780cd21ae49ac66080cb189630fc1ad835909d6139c6218c41189e31241eb90a31001193e23c8c3b0db202946198479187634941ac8c4106b6310c38e8c4709c606f401d806900ae1b7c3b586dd0f661b5c37b85d101e200c40d983d707920dec326864f02c61984308856b16be0cb43ee80b7189612547d0d05f1891349638e8d25188d330638e8c47014a30cc0788023005206cc06690d70196312c27584e7189e33046244d2589c602946198069037a32fe078803b200d3186178924c97570d6c93447d9814a30cc0118029036643440768c4320d20d6c61d471d806210f213fcfed06290296052827f18a60bcc61f82fd0e27491461d427f8e3a1c3c05286fd187e0bbc61d805901fa30d41788c4305da30f413f806900761c4c36b87d9188e200c1aa8c41246e2d7a3ecc0a5019200c421d471d81fa30d405286fd187e0bc462182ed187a0df41778c3b03fe09fc064803b01e200c480a86f70506058c30886130ad6125462446fda48a1bbe61d8479805e091213fc0a5019203f461a8023005206d40df8c371886322417d8b5f249e30fa052c27f0062029421d8c46814b00a401181b304fe032c06680a5188602ac61d805901fa30d4034803b01e200c423c8c530ba249142718c3f191203b45af8c37189609640da8c410db61b7443c90e30dde1ecc624837b02c615ac3278611092911e605286a1188509fe0528c43015630ec07e80b708f209fc9228c3f16be096462090e307ae3e8419244ff89e2312223cc0a5188602ac61d90d71896491461f8b5f08ef096412e8c41221e314213fc0ab187609fc5af825907f748ec620427f89a202dc0528c43015630ec02c80fd186a01a401d86db0dba403436f86ef0f66402c3bc827f18a60fec27784f109ce311c6278c4b0ba211dc1f88c45248a30fc23c86110c9219841968e0f16bd11e60788031005e0a6c14a837b070a058c2b584930c7612c434e44778fce2d7a1fdc0fd186a01a401d84d1015630ec02c86db0dde1b7c3bc827f014a310c078802f18920fec14d837b17561a8c62743fb9892314c26880690076016436f8779201a402c36e87b30c222e3c1fd856d189e13d42758c47189617441fa8649086613fc23a43fb89a200c400d847908ee0fcc24b8423188909fe26880f1005e13dc27c84f3188e313c624856d17560fd437e40a5815630ec02c80fd186a01a401d80f1005e0eb40df827f0e420fec37780a509a213dc27c84f30dbe311c6278c490ef215b45d583f506fa32fc23c40a784ba2d7a052c27f0d3e09fc39080fd186a01a401d81bf015630ec02c8031014a1b7c3bc83fb0dde0eb4078802f189e1c74624856d17560df461e8c610c22029a38ecc350e3a1dd624a8d25091d1c7602c86110c3a1c7461e40a58d3e029462743fb84fe1c8407e8c35037e02ac61d805900d200ec36d877509aa0fea3bac03104fe03f461a81bf00d200ec0558c3b00b21c8436d8029004606cc0528c4f189641fc36c40a589c20292390c023005206cc06690d7019613b4625427f81fa30d40df83ad015630ec01d8023005200bc0d98c5304fe033486b80cb189613a427584e7188e313c62485d10ada1c843ec8775228a1d9465fc61118c230f2390d0d7189613ac62784e7189215b405187b10b3109fe62980fd186a01a401d81bf015630ec02c87130dba1ecc0188721189e09fc2e8843d188d09fe01d91450c2209fa390c0ab18761c4c01890bb188e1c84620825916bd1c860558c3b0ba2016407e8c3500d200ec0df900d0d86402c91e880516bd1c4e27184df24b2311a13fc0fd186a06fc1d680ab18760164034803b01e200c40178c61187a07fc1be87130e420d5413f828318820a743098c4916be32fc36d86ef04aa093c0b18c3f187215ac72a849506ee))) (q (q (ReplayFast.packedGroup 6 0x17491d81c518650176309806b0dbe1b743ab87230c921d44330829d065100ee5af82591882093c61c80251896435c61f800f00c2099c6288055036641c41d980c30eda13d427784f70cc20f8c1eb8c45189e31246298c371886116403682e903723de2012cc3f04ce314433d8f71001f099c0078c510cf600ec28c400f8076311c23b826718a22d7c0d98c4b21ae113426a800f1892417c805878b00be30f4039907120d230ec02e80250cc2141c8d4876d03f5017602e8c3316be04ac43c82e718860f5c928412b836e070c17e405f988e11dc5af8c4b001e3124095805f18760b8427f887904b20fec619405f807606cc02f82ef113d04ae13b800f1892311c5af8c4b089a00ec0d98233187604ac834862710c6314a119c47716be417c3b1901504ce31440ff82e110f2096423c8c4118a631343a882f12099003e6238c4b09aa2d7c86b803b04ce314402a800b036601d48348c3b0466003c0128c3d04b20cb423c8c4105e2314c6218c4d24a61c44401843586b6492a012c2ed0659003e01d81b300ea41a461d8c4709aa435c23b8b5f00aa10d462982f30196009402e8c3309fe30f430e829b077e003c62144ff89aa2d7c86b805504b231041eb8c43189a0d6c9298711062910d626a8b5f089a435c23b805505d2093c12c8c3918820f8c1eb8c37188606e41d98c3d1ef6494c805880487670bb49324233807606cc03a90691876311c23b8b5f04b231041198fbd07ae01746218847186508ce5af826718a219c46298c4b04b231041278c390cee030c61e8435189e08cc34e82bd068608a47f291470b7a133c507423396be093c61c80c3187a10d462784d521ae11dc42e8ef91889030e1768dbe8077311c23b826718a203241d986970d36182401d847920a20cb46298c4b0cc2030c6548c3a81870a742688b5f049e30e41568c3d086a07fc27f403b8c1211dc1338b5f0796192c61d864f186e00ec62580c318a613e43268c4f0ece1c2c80e40c396be0ba412782591872310415683d7187a313421a8879046500ee5af864f186e035c26880c9018602f402a800b036600ec83f84e720e6314c6278c49037601b4806900b24ba4732327cb5f07c64942326cb5f007613cc7d08c4a8c97182434d86971951182613384770192314486e832918a62d7c33d8c4b089a435c330878509a201543048c3b048630e41328c4107c60f5c61b8c430372092461e812f0d86494a304cb5f089a1344174825918820f8c1eb8c37188606e443c8c4909e2313c62c8bf90f1d0ece1338c47019231445af860906521e1433b90eb1882099412c83b28c132d7c30482c11872093c1db4609853a099c23b84d1019231445af8f9b08f241441968c531896198434e82af057a30f461c81fd086a13fe8ce8c4f0c2613fa17ec2fd188511de4508c3b04ce314423b847918a617446238609189619ec7b8460988ee228461d8b5f0c120bb419282ad03f5182686b826718a211dc23c8c53114230ec2e88c47087231245af8c3d0c1223f462246098c2613f426f803d08b2351c1f98c6522f216ac85a44798ce2346a23bc8a11876099c62884790cc219c433d831b063e314c62582e90ba2311c86b81b30fda0f2c5af805508ee10e427a8c49189e01b47078c43038e1b6c36f87530eae0ed43258c5506f6184476d8c3c88f3099c933447780c248a4065426796be097413383b39876090c61c42fd87b630da17ac2df201908ce9058c4882c7002c0d98134826713542209064815710e45c786090cea187a01dcb5f015600ea052c0eb014904ae17e88a2815703b462880a58cde13b428c409d8376471a01dcc3f04aa48d461d400b8e3a311c005802389c61384629869f189d002e0058c53015630ec04e8c4f004600a401d8c371ce61b6201dc1330016314c23c809d189e0ecc09580a5186600ec0788de0801702746278133076604ac0b18c350e3a311c0528c33004608cc61f90891896002c3f58c36801704cc04e8c4f0046058c61a8233187e4224625812b014a30cc0558c3b076600ec38e8c470ba2002c621802923720f6c074924916be13c43c2832d1942093c62486610ed230e43d982ad24e21922119c0ab0e2504ce09580ab18761c7462380a5186600ec099823318a6174400582f5188504ce064812b015630ec04e8c4f0e3a311c0528c3301e2027c86b926b189630fc3ec82f305da04cc6298c3d0de2174435c4233825602ac61d80a5186600ec07882ff05f2310c61e81c306b641e2095c0ab18760274627871d188e06cc09590d724d60ecc6258c3f01921f6417982ed0b42314c61e85d1062a349c23b412b8e3a311c0528c33015630ec04e8c4f02c630d40788023005208cc0db81c3025630dc62186a516be0ee46298c490ba20fd4326907d18961f9c3b38f9504b24984620464d816a03247c383c102d2335a119c0ab18761bbc621823305eb0bc436c4233846611e43278c528467029461980ab18760bd41ac8c410dde310c38e8c47013a313c0b18c3500ae00ec0d986df0dae1d5c80a92390466491461f86a507ae314c8c283c9187a0dec81d864d053a495a17ac0a5186600ec07882f48ddf029461980ab187600ec078835b05eb0bd43778c5308f2401a377c0a5186600ec07890070c9f1c7462380ab0c9e30ea17ac0ab18761c7462382f500d630f417c8c530c9f) (ReplayFast.packedGroup 6 0x39d26f6c1a7036216347304de980d60b648064de781da14626f1c2170f65378614591469007148c0ae88029b7f19c48a34dad8752244a6d5c60d10e1365e2ac814e9ae347a47e94d6d870235768f08cc09a8f07540bb4d399dea40b2694c6ab145d27a606a8d289317169c4e048e798aa239a463c98b118e041c4f44d359f5e44f2694c49b09a6403a693cd711fa50e061d7838085cf0ccc1db42e385ce0b8c72c4d25a3d20cfa68dc6a91635047e3c785848223044408f8034987b06d461e403b81d600ea67ec1b51e4d33a6225922c99cf11fc8ab48dd87462372660c36b19cd32fe0358f36995318a469c4ca1874634d253ac0c514e9311e12a8c46993f136c8e4423f893208fa4a6c0ed1299322e26a918c836718ec0d949638562258a2f5c2b70bd52bce2c78af298e7033c8a946d5863e1b52632c54d18e5318e0bf90e898c318a48304c438c6a310a0e4c5890afd06360c681c898af18ac2e0417b83a205ea62ac0e723950ae610182b898a718d47084c5184063c1a627c3a11efd31363148d96989718d477b4c498c6236b20f7c11b03dd29d61e08a74988f0c0c8e24c458b1637a2452c6291149310e1d08e1484d709ac67e4a1186d228424a9c59f12a53106114822d040636aa61fc0e32241100e071840284ff15f413f4c3d81a2488a07bc1bd01ed009615f8024987707b41f540838542020a61cc39d07523af261bc04b07f212cc2114c3587a61a72619c57d0e29309617c861d226508ce1198c6308a211242218c14846708cc612845d08aa3072612cf2108c63042119c2331e45304e8ef8efc85f70bec1234b118b4617842ae8b10976f18d487c4bab8bde2eaa5dac63b17692ece2cb842f0aad2c465888fb09763055c2c24bab885e41625b1cb111a512d7e2d189c0807713b401d4b11a05e1e62561c5ef04763a8a119c2331e71099e1d0826694bb1bec124838c8a6b041c29a494d89da49b24a4c0cb0b3a196c2bf86970c3d239e16a82cb073633da467d1a70d09228e0279220913f3954412488f848e0bec1c648818bd22b0a43cc333067d218e10a88cf16c5211e31885c2900b39641be8e76900711c43118614900318ac2e247ed872e40223f5c3370fc91f9e10b87bb1fbe407c2d947dd88161f323ecc66d0d391f361998b1080c3029c31b85c51102080c02482b700c11ece2f08e2c8aaf155c2eb478f82e605e40ea857e8ef3305424d8c128ed300cc4cf921b08491d96267858b092a13223b1c37710611d5e270854d086247ac2b140a38ec61b0421880a300c51d46273848c8e4b45347f590a48e4703d4371472189ba467a38ec1ad008e06aa389c1cd03ee02d41e447118816239a387c39b051648544d38d6c8dfb2f843e689c0894f101c2f18df9094d1bc61d086351d4d1bbe11081628dbf03ec0ba41c981f607240ba46dd808e025236cc08104f21ae611d8c8a8ceb08542fc894c8c9f189416984f317c5193631692008c97120c85f44bf897e42b2324c6490c962edc1278dec8c9709841258bb28c93379c5d882551bc51826017801b04550c56317828b07360b4a091c1230629146e31a831f0d0913fe32a90cc88f345f438b441b883602b223bc39f22c510d63558a8487f701340a843b7842a2102196c3a522c90c5610f913085fb139c257849085eb01d427891b685d31a641f2427f83aa2522133c31f07c908ce6318459183d07fe1d1839702e507ee0768f828367162c7e341638c721712095c55d19d1044e10491aa8187006c0898a5c815318bc1458624814f120c8724061812602d4073851b0529017e073809280bb135c0e3876e80770bfc8dd402581ca012404b90170b263ee481a402381ba0bd2007cd5d0302315a005c3a307d1002606f90ec8007000c5af805f18760b6c17482e705c2029c1278259187e314c6218c3d18a230e462083d70ce20ab41934003800630fc5af82551876000c61f800f16bd000e0018023188e002c05a81b301da1fb46258c5309a649ba001c00300be30ea001c00902c630cc00580cd016e2d7c02a825504b230fc62080ed01d20f5c6258c37036e01743b7900d0d7e402c64f803b188a0014001900704761f9c012405d80d601a4923403b8016033405b803b16bd00260b18c330016033405b8b5f00aa310c0e1805d187e03b4625805f18760d6c12e824f18a2002461c405f84fe01765af826104aa017461c82011875017600580b516be09541208c3a801300243b790070d7e000c01dcc9f00c6311422680259ee6311a004c00b01da312c0b18c33019a2d7c0358009187a40143b68f95188a1b1464f400b80161c4c5af800b001f21dc91f400b987e0edc0128c4b187e003c03081b300ba002c26c84d318a6312417980750195002e02e8b5f04b2310461f800f00c2099c62881b30016314c1798479019601941eb921c801730fc23b803b187a0b840128c4b21ae2d7c02a805f00d64034388831500ba003c030800b036602a4624807501960bc421a8c42815330fc23b803b187a0b840128c4b21ae2d7c02a805f00d61b7c3ab8c2480bf017401d8c3d03fe2d7c12c8c41187e003c030847704ce31440d980a9189a0bc41eb80cb08f20cb4192807518a6198414e8c490c26467202ec03b187a07fc1708b5f04b231040128c4b21ae30fc007847700aa032426884f509de13dc6278c4918a6)) (q (ReplayFast.packedGroup 6 0x2b062f68ac090cf11c4291815d10ce15d2580cbb70b222c02658c6510cf9188e31191ee96030e7480e47cf8f721f3c5804a61947229841d78a0498fb02d47c04b7799ee0b425bac0ef1f2125264a4849b093232b24a4cef1093e32c23bcc77916ee126424f8b748f3302ec7c847698cbe1a9a1dbc3b7157516b628e8798831b16b46858f3112920efc1cb818d0c1631f40f68d6107d208a471c80b3018a0efc1cb908f0d4e2e441c68027129a1f640b782950b2a00743b48093099131f61cb83bf243a31f4191831f1f7a3e9c353859d09e239cc5c88175005e46ca63ec3e903ea3e9c3538c7d0d0506362b4818ca1db1674353502182ea1b7c304913092930efc46e831f024a41cc847827f1721237682383bf243a002c46e81eb1f4e29bc35384eb195247923f6d021031b0efc90e8ebb10de0ddc3b18fff0fda24947e882ad07f6080c17681ed03ea043c0c68035052a122c4a44c6f81ca026200bc01718dd044600b81109293005c4a4403b802e00ea467c017119d0bd600b82f489ff005c27f5003802e400a874c0172225438e00b91709d3b005c74e4fcd802e3f327c8c0171f213f0600b8fc0a003005c80050e1802e44e27d3c0171f4d435e00b911a83d3005c0f44e4f802e393a1ddc01707752dfe00b8b7e835f005c0d74883802e220a838c01720e1434600b91b8a153005c8ca4c89802e3222837c01720dd422600b91289f17005c7c5507f802e422283cc01720fd3ef600b8fbc9f1b005c7c64f6b802e3daa065c017019500d600b8034a0b3194442f4cb98af642fa554c7c71381207e11887c68b5b2aa42d68f31103e32e45a9858b0c66342c8ae8a35156e2afc5578abb135a14742d2833323a61fa4693c79b18bd32e66858f31103e18cc2d6858b1f712d4e328864c903f2aa440f8d271a16107c79886510c5227c42b48ab71fa6403c5508b5311da255c0408cb8a01f215c04c80e50d013f4e3288e138c163f8a693c5ad1e62342c562881f946a27c455b8b53155e2aec501851d0b4a0cdc40f4ac5874616348b94809a11e16048c28c608f530e9c8b947998b461ea23c9c8f510511a460ae8d6c8b5b2aa44f885ac8d13182c34245ad95661a447988d0b0b5a28d43c988091e62342c2d68a350d221e4c3cc88ed12ae1a244d649af840631823c9cab711da057428f8a03066e255c3c98abb0b4a09e483e874907051e4e0ae900f1fa61e4c3a2838304ee3182404cac512b626d482c821721511e664d7880906e6349a348d0791e62342c31985931f711a2610b81071fa61e643ce87bf0e760cfc1a086890d2116b655490791e62342c4f88f69146a2acc2d688f102ba384c4da81071fa6349c3c983630e8a099c1d6902a8b5b2adc28f90cd1c262aec4d685ad1405433618f86330ca21a047cd84ab0c3d384e1bb801708da0c7c319826721060f0c0fa8f911f4e384a85ac6510c6641cc255867c91b7236c47850a99ae221e2851c2770c413cde79b8c84a12323bc108830b1e6f3cdc3e15079954228d45599079156d41f619b87c8a0f32aa4205851f20f22b2450285a3066e2d443e850798bf2147c55c840b0b461f4419b8a02a0e718a4328861e82cb04040b2506d8d522b32798cf311579236e35588daa0d310745cf8544a0cb026c43280491001418e1ce8db48bbf085c2ef4703955a1c0c5625061802e447401a505f873a458282cd1ad155941462c59096a09b07dc69b504584fe187a81ec62920d92dc61c581768ef31de45b8503b888e3a6281cc3f1081d40d61108ee89e1f1744787502f8c664282810c3771fa20514492501f8a3a1faa80ed173024933ee3178620970f34145c3824f19f52d8e20485a316c5405604082aaa027427c6b0500f820240261cf91769c33179470c50078bca44527f6c62b0d393fae2c485449ae7093c6b94fe1972e06145bd4fc78ad605827d2c63921f13e8632089d69f070ffc26540918752024431d82d49eff027c0314f7b8376078a722ce451c792f161298bc49ef346646c84e458ba239127b8c6351f8d33a61308bde96a333a45a885fb159133a62f785e51589145628a8c2b20723cea28ac51519d2308a7a4c3370666264a79cc637083217022a3c5910a8d3b9e80983609a3308042e14cf592e215744b34c7da486361a62dcb3d04f22912335d1f723f101ee62d807a8cc7198c0c1818119e9198e001817f18f917ce331866b1dcd17c62f88b550be62d72637c0711a31316e637818502fe316a79bc72f054d3cc63548abe888b11148c74acf9e5e3cfc2208f4694bf2b3c52f86a914c12b3e35586ad159d366e16f91169b2b0c2c18989888da7134c24d85050da6021a4f9c06b00ce01b4651437586ea0dac1b78a8286eb285c1ba89f29b1f366c6c784dd1b29366e27084db1b3529565168a9f075e2952464cf3111920dbc4754f3186d60dd446a44d989b219a42854f2981d20f6c1954f27904a44f42e24da9898644826b1c0c70919357e7ae8b4c9aaf355c0de81b7038636a26abcd57036a06fc6b14d579abe355a790c39b05164112783c4f320793bde0349020813b134c06f809d20c53b6e7f086949d770efc739c3970719398601381c89c5b3cc475d86131e51385602b80591af5384608681a69c1f160434b86209bf73c4c8848e848ccb3d243328ee09bf3325473682a11cb9075e0eb81cb07ce) (q (ReplayFast.packedGroup 6 0xd665ef82691ce10d5e72b8bde86ab0d5c1aa8eeb1b050d561ac83551b110d5e1ab8e8e984f2f7c750844d1d552d266138c3095970f6c8dc45f18d522d222f3c76306ee15a42f3839f0c1a0d3408785f11bce2b2c3da88fd1c352b2e8368aca9c372c6475f8603169517c61cf85691c360ddc0eb860d0bce17c41774e1b8ec615a41bb85e7073e088430785f105de386a540ca8108493bce7978c2d1bb211646718f469d7f3cbc6168dd908b23d1c28891571ed9395e74d84471d41179e1bb85e7106138b61bb8e568bcf0ddc2f386030ad218344f88f0d185a3afc78682431de5379e288905b2399075e8dc81d707d50bbe2b489f1185a0ddc7868ebf0ad227c461683771e1a07d480b8de706520bbc7794de793e215a46638c2d053a087c1608de707c2109420f84b907ee125c602c7b5207d184e3098e2d088e3012779c2591d61379e4f88cc7185a379c79786c10d9643fc3f08f47092e144275fc2691dc93a5e05f818c9caf0e7c72b4de793e215a47978cc7185a46f46398f47196a13a46f34e578ad2386e8dc83e683af054c0eb8d369b6343a41fc821d084933be134826504b2386a618cbdd17b211045ed4c27984e11642268e96984f40ec74f4beb807200dc00148359cae20d4737451581ae079205fc0bf0a29184e6138beb0c2630c2609ccb519dd30167a08f350c263afa600cdb118092fee6098bfb1de6300282dc0af017a1462785c637214117ce2f98f4f1dca19a47a34c05980a3c2c2268f028bcf1fb455f8aff168e289458e8a4d169a179c82d4bfba0d611045fd505b8b4e190419b851d085e416a58ccabb15f6156c58c522391220fe42c24a6594ca102c53952218b4e409a676cced2329479609081a299db4794676521980e601bc1694dc58c6a01cc6e251a98a3e46a2905c6391b6948061b78792a3cb1aac8f251d382420cb241bc221106e0e946d19131021e1bbc20a80350366474a89ad1350d4d47f62af8b16a3f31f2c2eb51f79cea47be7e28d36a3cb0dbc8f251e99dde3daa8f2c6031eaa1a543fc87cb1a1629f454585a7238d47867ef88dea3bf082442051d385120e4c5e786dea39b455c7b5921a9b9f204c54748919b9e4172295c52b1121311631b84151889472e10a88de8b8f18342e351c98e2a009a8e3c23b085e175a8e2c8a1048e450473251bb8b22204a560cfe704922aaa470c5a70fd508f606f88e082db169c323823c822b20dc31c8f671e120452014c02902d90ede31983b68f330efc3cc44d995822d42070c0e109b1020e067808296e3074c5b8505f8b1a417a794c2f11e51339e2c58ce682b301a40ac464f8c9e188286bd21d21ad2dfe1d18b7e8ceb0dcc33a4c538742314a4fbc02b13ed438e06e9254801306ec00440c3874e030a069c62f01a53f4e90990e28e3b3f4c24780c722ea1c72213c04f084d199629187ea8be717cc33241678166059a8d1c33723450cbe15f832ea373054c07c926292231aa44884c5f820e317a8dbc0c50b4146ce0738e8aa35b17b45a240f982aa03e40a9511b874218d488d86d4a3570ab45555031a0de0ab45e7416d87360e341c7828502da032a2c1c0270b05368e10f811d22611d2e2d3874a98eb167c0e44c5d98ea31748188da2a35311c46964ddb9bb62bda8d3caf9077a2c5a549c5f91525467e8ba834c94b7057452d519d87323e4c899838ca32b1aac4fa4d2d866e34b28c7c31f11b93a2e88d82cc8c07180c745518d824244c28bec0e305a116d62da8d76a2f315648204efd9fa645a260ec63b214116d607382d0817f02fc2da8c1108ae30726d8cdb11802114c77e517781ce367a651c47104f2020465150578c6e415a8b8c081020e000a693c3330a610ef67e481071a4e1ce21ddc39f06ee0ef41dd81f5035d45961f283e703da3ef28b1c145028e0f9a474c0c511d145861d48f64a2af105490c515381ca1b728a2d14721fa196c24641b183d206c289ec56902a544e632b867c901f203c6e84ac7818a02cc19447ef8c061fbc2f68ac687a30f4434e4115822a0cb2473cf090b8e21c44734d79849235e43104189848235e40c451299afe23ea88eca0f004d3f7653c8fdca237367c168403b9fc6146c01d8266a22f1a14889c50f0a1a032a887c0b7018e07da884c51b074212e44094d038bee340a422c8450bba18d48378684952717b454950f38066007c11548d38746234a38ed05d09e23f4a0b3c1eb074616340b3871d012e45b2560c5f90c062b02822c513202203b41f54fd38b123f2e08f80fb0b09320e1d18c82824f00741d2821f06a2011c6254115824e04527c0c6970cfd045608a80349a4b1aa459f45318a3a041c69285309bc71cf45084d2f9a5e42da6e3c48b0c3d2ec63198dc6956f0cdc433c27910cd1cbe29190f28bc31944314908f208a0e3a0c6c18d157d0ede1918fca831b342c1db8f31031a1e0c5d88ab71f022c04476895715422ae44d680810b46178410b85b30f861cbc154c2a904ee3aea5d8c18d1e62342c1db8ba7077e099c55b836314062ae44d68331042a1eca51ac46b17610ede51a8ab71f020edc5018337135a0da44ab8ab91bc626b21dbcf81146a2adc50183371fa60edc1b489ac876f2ae44d685e1076d3f4e7988fd31a154076305903c9f0306345d38d0a86ff47841bf4d2d84f234b2311c15d0a46188a778c3310f65) (ReplayFast.packedGroup 6 0xcdc5ac87df1aba20b22adca051412285c50d8a2b080a156c52d4b59966e1a445ac4bed94a227b45218a3b14a608ec23880811cde31bc64b498586ee2a3a300c93f130a251c45b869112ed0c4e288877b06263b8c3008d409613052460b4af5847602046464a3f95ea284c5848691147d2dd66b18be896c72dd41f44173818e05ca2f3cb591456179c48e4b238b4e34b2590c23b02ba36f2311c981163a29345988b4b1226188c57249af944a2d1c2f3891290ff29d48d7450d8ca22bc430490f3135e2c84286801d0c1621fa590c68123621882578c651043a451c57884871ad126be4d78b2095e32c842868c61114a46ba556c3c717d9293e1cc8c1c8ed30e6443786df018e38e43b448a9866e414a2d6cb470b5a2c72442c01d012521b68b98a8e90a73f2c2478a0f018e45d42c0444f885e113a381caf1161210bc556440988121c0a416c85314a118160c684090bfe181465d882d1bba060470681451c66115a42aca4f16a9214e48d8b23166a2bac4338984905b246c484890316c6245a312c6250c3e19748d748239152208c42a882d10da214c4424e57a28a0fe487e4e3795ca102c6864e3399c6304a68bc7510cf92ade8398d1718c123ae4aa88eb13fa29b45418a31150e2adc54e4e2d8ca21a04860861e9c37251c1d7893e9c07007c00e865d0cb60a4c24686249ac73edc17b83c90066358a700c59d0afd37362cf8dcc890f121c6f6c65b0c3d011e06980470629379e19b8fc29bb31a7c88f861e97d312348b38be896231aac68689a314fa29945888a8a9b8f304c0c64db18c4201cc6e38034964318a43288b210d023af4630450d8a1a31846b4d1af1f6e03145f8c5a1211d2c863a88bf0960f447c24686a7018e0f22574cae9164204ac5834d4b80be131a68bc6290ca240f433e8ebd00661d42679c5a30fd533c631690a099d310e486181c899bb20fc63386de996b0e4c61886de98cf031414a8c30989b2b345538471156930c61c681d3072530ae21c90810c3d30a68da8ce30cf930560e58b5a97eb352c69b4a4f949e09e44c14acf826a052a2e9cbb917ea3802227c5a30ba645fc2d9444b8a3a478a222c445089e305479684491e49111656784451e56112c7914c1588aa110c79d4b038ad24132573c51f0fa10cf619e82cc88133054581840508122b9a60ac40708122b4a3bdcf51157d1dd62c085870d2e35a43bd877497eb111c7014bf18c52313430f4be98cb61a9a4acc48121c9094e7588f0d04a63b92233d0810f690bbe2de860a84870bbc12141d783ae119c22e84631da9119e5fa845517e1075e0eb8bf688c31fcc3fc87290e3209c42309015183111864ac823b1271116e03d8b6088af2fa422b846708b6118460a4c139bb232d468b8c1296f330a45bc844708b23c62614cf171812113478a4c19986227fa60bcfe104c5000e6348b61088e319c0018c170302337260bccf1088e33ca5c1cb8304962e125f4c45717d2117422a8c2a97d330642318f2c894f18342e144658102129a22fcded07d1115e232845f08ae1164616445f9852117c7a3413794d604da5eec5910b26107a09bcba7026d2f668a08680979b18c42e2407b80f6093c62e4b7998161104606403b8076420a540c439236a2e3a329c2492282451a17cc2f917a913fe2c784cc87770eec2e685cf1e090eee73d85cb1d0d0e7e4008e4f21f90bbe1778bdd08ba3a62177c46308aa2f62115cf4d198e3b947a38eb11c2e06ec26b806705b6016406841378ec60bbc5409009021e04741bb81370c520e7c0fa81ed007621fc27f802b242608aa1cfc2ef15024024087811d06ee04dc314839f21060fb41f3887f0ca619cc21f83bb217e36c462b8e96877701cc1dd91b090ff18840398755239a21fa540c13705de1d8c1bb839f0c522de40fa81ed069a013454083e50c16484c27f8621195242a2540c3770c520e7c18f86710c4201cc101875520e22a048704b7986ee18a41cf900921060fb41f3804d0ce21884039820323621d5487083bb1503121c5c748318eaa1882177c2ef0ec50be673d844d1cfd0bbe3f683770c1a04dc1cf834d009a043c1779035043a315c6d890fd171e0be414942ef9c5a18342ff82ee8bcf08ec62e44659e5e3cac2328c16899313247198bcd04aa38da264ce7119d23892151c485049e2de41518be8890b389464c82a31cc51096027842483af3b5c770413786ee20c4804813706ee179c1cf804d021e075c0f681f5028a27c401d84c907ca0c6c8ce919f243e3ef46f38a810c62204c7b591cd1f1a1654242858695032a0426c8ef30319379e2f38377243e0e7c1f28cab863619cc83c86a689930ddc09b81d707b63f9c12d403b88da00ea0ebc3770bce0e7c841856903ad0d562558f1c8487386c5ef413786ee20c409b839f06ee15a44f883e51fce0d6209bc377073e0d342f3831f06ee0e7c121813b026e075a121c4c904860ddc6f383db028a27c41aa8a028993179c18f810f063644cc33b915d195613246f383db1556441a6f3c377227932ae9318caa8993179c33d831f009a36246f38677087245741cf8fad2412405c2648377227a07b47de859509ea161a70dce9b08b23aaa6f3c5e7063e01346c4867b0ad208ca6c4c5bd150103460688fe89b07387464782a31cb135a62558d68986308ec551435993de0d64129825917ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293457f8a0b0a1a0d8c5128337169a2d1c2d685a304121ad40b283528a1b244c242873f0f8e28942ff8b31066e2d1c58e823b0b46175c1b08555113912165a385a30fd628921fec381069a2f1c00e834d07020d3c2ff836b1a4a0a9c1fe8d3e886b147c28e890487fb1a543f986a910360ff43f58a2287fb168c5a24381869a00747b886510b2a42d43058221171e12c4400436b8d52292a1a7c2211b550d3600e862f074a3a9c1a68ba7147d0d361a68ba7232a0dbc1a78d29066e10d43558a8b11c629f42d1823b0a461a3444e86bd0a9e0d821a7c36f0bf21a543f987f10e8e1cf4694834f06d62a2c53e85a30cc90dae1c08cc102ba24321a7ca8519822caa1a6c01d23a604dc4d14349826a167c2c3401d826e00721a2c97301022b62153c36f241d00761a48345069a2a3c1a783fd003a2d4c348401d868a0d3400e82a706922a3c1a783fd06d61a421feca970c0229ea1b5c36b20e6122c21386290ca204744188981134638dc1088e3a869f33b45a98b10869b0d141a482a7003a2a3c1a68ced07fa0d3c673843d06d615a44f88ced1dfe342c5a3842f16390ff66768a90869f33b41b58ced1e8a244c1a7830b15ca02045128b47194a08ec4508c8e869f33b44c0434d96a629b21a4ca8f068a0d241a7862286930d1454782a706922d64318865120e62bc440084a90ad222948fb868086930d14547801d16ea165467688eb10260d242ad8912868b048400e42a7803a0d1c1538763068a051c090834d151e18cc34e858b069f3234304434d831a136430589f1083e3bca153c01d068e1d8c00e8347068a04845478813054e33b41a6858b147d0d3600e812113e200741a38121151e0d1440982a71c620a641228ced0b2a3d140a381430272132473a91751c7e161c351891319da38245488e1b054612146b7835b14490a9e8398801096238fa00ec01d069a456c1a786990d360a9c1fe8a8f0a1a1b666768a508d2333b436c89808c1333b468689a3197a18063de89548a1b1824328850d1012167c09a814b18fa2e547e2868087fb182434d8699151e0ff430586011fd6047c2549143116a39d47e28ace8c03182c5f6872687fb188c1a1ca8d1fd50a9e00e834d0d361a641a7915b044a0d0c1fe882d19da0a9c2b489f102a2437c88586010b021a4440a80b1122520564678b950b7a205a348c87d02a918064f885691cce21dc30088c919da0dac543895514622a740ae8d3286d70dac512460199da1a4474089fd04762a6a153c01d22b60d3c1a6869906860ff44168ced10ee082434d82a7122637ac2b489f102a2442c40a80b1182a37d2153cced1b9623ac1538600905b1944578864d14d90ff61a1801d069e08741a6869b0d32456c8f28eef07fa37d441691fb1fd6072440a85bd119e052a416ca5b0a890ff66308545052616f49174343803a456c547401d86ee20b44c283fd003a2d4c3198ced06862946686898113461b643dec9fd15362a0c51883370b461ef4477434386ee33b4674818d0c16462c5288ac30686260200ec3fd06ee00746768cbb930233b454886d9949a0d0e65d8b4a803b0ddc416898507fa41cc36c8b2d003a0d4434d880904fe18a4328900f08b6374a00ec6510c520d0c4189173003a15ec2bb908f1f6e383a596c24918c11b6632886290e2631f48e7908f172a1a021fec985105a0ddc31883fd23ca162c5a9869d0ad227c41a186d9165a27c42b48ce7087a33b4489814d1a5a442c0584d2d895e12cc1198d0a965b162c0a68815a216161236ccc7d239e091c26443fd905a26146b48913105a26146b486d914da18c41bb8a9107fa10e46fa801f07f2026c2e2856913e234b41a188130af602c43898233102a28141d78a3887fb20b44c28d690db227c41fe48cf972a233a1fec377105a26146b486d90ad2358c6f58b2d130a08944168d690db20ddc6ff813d221e31f48e783fd02ae441c00b803101d610ec2108233159228146b68a3887fb089407f85871ed6430c5ca83fd1b1245426b1ce31048a132473a880d18de2cb2536c651228e2e3c6ae84891ac51b6631883770b1245a47f58eef029221946de889102ae37d44898589023e00bc14c82451bba25544fe8a9b146229b436c8a9c9bbb28945a38d6d149936f63288809171e09fc32989ae9ad30ddc6768651228e2e3c2448d6906ee33b4328914704922e3c83286310b1245a4753880902920d0c13f845b1ba135a66ae8d63816a144c4524d5da35e38c41494d2d9fba2cb659680b095eb26045128b4715ea2b92416c377130a20b43118633191a1c9a65ecced0d211c9e676818d0c16462c6148727158727f454d8ac315051c9e30089130e4e294465dcb4721222d02528ca5113da2904561c42f158532363198bf18c162fb6328903d0cfa1e1473a80ed21e22fc2311cb7519da188c5a04b758c521944630861f1ac6423c278911f0b4200cc0628292905b26141bb882d16b333b451fca910d23244c5268b31144a1a445a34727947e294a153c91319da23ac1858bed147e0a9c13c87270e8a3d645124a5b99da23ac30088fd10ca29344898ced147e2cc45728d0b08e202045a38b1d085e32f251fcb59145520b631883770ca22bc44009147171e0fe47b78b75114a1a048f291cf052639d42b4802f0fbf04d40a6455b8c6238c472382450c020c2c51f8bed0ab6) (ReplayFast.packedGroup 6 0x47408c88370c721bbc774833d04920a2472788fd062627c4264906f0ce219ec2ce84fa823300748988f93023a043c0018147231a0e6454788130c62211c2c589f1013638c471f8a5d018633b426489010ce22604151894f1695030e3288db0817f365454f8d950701000e00180c3151e2edc7b8801d137a0e6453f80bf023233b426c8bdd13e215a430584091e5d046600e812310be1a847bc40c3817e00740018a8f024a18a45f840bf803a0e640018a7f04422a3c4de8631024a19442f09147078a0e2c08c8125073229fc83a80bf065e3f140d340bf99521a040f48da7034d000e061801d00062a3c1cc834f196a02fc1248425068e0ab426c8399205e094e30589f10ad2094a212c399205e09247c9814709b20dae30589f11ca502fe001801d07322a3c81780c3196a0d3c1b58633049202fc019828d04063e4c0a384770f0a0c9407680e5084a1d9223bc9f109910dae00e90750ca20a4435b810f023a00d21a7c003003a20dc00e8a8f0732000c319869d205e030c65a8249069e33b466e803304062f3421e84b90ad227c46858a2506d62d1a1a7c01d20ea2a3c1cc80030c661a7481780c3196a19441478b8f0d6e12ac25885690d0220047e2834701f23daa061c01d00060e6483a8a8f0c660d3c0618477071a2f3c1e291130d42489a23bc34f09b2007489880c3055a0a1413b8003151e4164676834f04120e6482c86330d3a41d423b83c722261a0431f844a88ef4164643844b0c7e1a9c661868088972d2c1968b408187000c00e8a8f069e18cc89880c304062fc405f434f803a0e640018a8f0c661a74817913120ea20dc10e834f107e319c6a9856908960e341e29113074e11867e2814c88973eac89980c9084f1964537434fa05e18cc32885e117da46445c783c5071616f42558439096a27c42b486811f8a08cc05888da866b06344f885691de50cb63e78c84817f0e64225883e8007000c05f8121065a16547b8432d817e000c00e8399196a0a2c6768da3050a09241898607066a04841cc8cb50ed20e2c1968604866b0cd42f58250865b048420f43138c72088425340bf803a000c1cc8fd122620cb443b8a8f1ee218d482c8ced0b2a109c2308543031a136461480bf0626299c1a782ad129a184c5a5434f8c6a19fc584863f122e235448d834f12391186898832d20b20e6483a894508c240c441d880a88c318d433f86850d4229e46a44427865a182a189d177017d02ae1898b4c800700741cc8a8f0006040465a81210492165434e881322e6118466e8ced1f2600cc0a3842701561e1433c86770876111455f40ab941616548b9881304a22d045a585dd1a1a1c445724003803a2a3c8988461000616540558a9088c30e64409917301863eb4101844b98ce4082055c003003a44c443b8fd1151e0e640558e75101a112c1c9838d0186354c0ba90f1102600c4076843d029a14dc6858a25168e08ec5a4444b803a2a3c0558e751fa2203400191311bd621dc1cc8203120217841bbc38b135d02ae00e8003226221dc6f5898112260c2c57a4003803a33b4547865106ee18a48988deb10ee08247e88363073217845f683c70716177435580ab0d0220343b6861f1eee3d5400140ab8bba33b46f58877041202ac7ee860b1eaa16f4001c6951ba2000c62e8b6104aa11821d3c6310d421a020cec19d0d290dde8a380c282d3183412840c387320e4c6189020803b030c22581b30186112c00e811902d20ddc23b9057220105a600e80c317622a3a061c01d14d6112c2c680c31ee22a3a061c55b01861b64225801d074e16346e740c3889600741d381190186337c2c685ad068605a22d6d1e91b15156e225801d074e16344364169874e29fa061c58d02d2030a286c65d0cb6032a242cb470bd22d32225c01d14d6112a197c049065d06664b4896512d60664679444b951e121400e8bb708962ec42868a91141629344d1855b15d628242d188a91981156e5058d0d081628945a383370bca478a286c01d090a2a3c5d8844b176e1aac5498a2f1346343454589f5150a29942d1833715cd12162428ced089632ea242c01d151e2ec45ba444b803a0464196801d151e2ec41d38b7519da204c2c88d0d1b3a2b94598851f08e228945268b471646260221ac62919b50ff611d85e5108623ba1a8c427232e0d421c0c30f12a90dd69078d3f167e48045714353886a23dc29188f882cb21a440f8880803b04dc0b2801d024f33b4512401d803a05941a98a8f19da049c0d98a3e86d708ec613412799da049c5268375075e2a42093c3a5044238c4625824513e215a4264812706690d4e5d3801d06d63dc42c48353147d0dae5d38a8e86a705945d38cec869f16947fb8aa8869b1aa45a24165803a18bc1a68165069e3dc45a9835306d60eb409b8381149a28941bac33713462bfc572840b168e168c80387b90e7a2f842f287d10a3a0dd21c0c01d069e059409b834d16a60d4c588436b8ca23f5c84743538ca208845c78e3f06590d3e00e8165069a0d3c2ff835306d62d0451281b3066e34fc5728b47163a102c225436b949a0d4e1a68bc7241e0dbc1b5801d069a05941a785ff1a7e06cc34a87f30f2a1aa469288f515d22b5c2d1901e82cb0d3400e83a507020d3c2ff83fd149a2d040b28913144a282c24287c716622d1c58e85a3047622742a685d682cb)) (q (ReplayFast.packedGroup 6 0x22ca0cec00d13e105b61df8be88207003469f86a9001a000c30189d91eb60e0200ac1070a6644fa006c00d0c7205541d08ea7002a310c18f816d0ab2040c1f4819d0daa0bdc31c8f9b077e0f0c14d802f179a14f43ef419d8c7238b20b6c155001a005436a8249063e18e42648f9b0a6e171200ac155001a0e8431c85c7083a0cf41b582490c060052081cc3f0b89005631c85c71f3614dc3068e52801b000c901800d0606000c301801506863d4c0b6820d14b21cdc38c872d1b860aac11d914b01022b7a00ac19d127a06741d3860306621a543f987f90fe23f7c3e5873d0f3e237c459882712ae084c105810312f608ec00a8971142218fc21783ad160a155a0cec3a7001a0c0c301820d088a281c4688081033a0aaa222cef514b110963289146874f000c497800d000631bc0aa8603132623044d689bb01021a543fc87f10f961e7c45089d5139608ec5d5842f191e18fc2ab83d71609003600682a986e6000c8ff410586de263a006c105001a05b64ab855f12e100360828603084a0aa42ac820d088a2a8455c8a0311da0e9c11d8a5906622aec39b87330b4e1c643e58a1106c21754531827104e605b42eb81c30c8a1524186800c888b04142af8ad5020a157c15486031ea6083452c87370e321e04483837704e608ec58b437788ba118c6d042a980060d0c082c0030c060aa449788b3127a209c4ab897b066208ec34a87f30ff21fc47ef87cb0e7a1e7c0818d1f11be2844082820b075a005431f86a7176625c2154c1550c060ddc1068edb0d2a1fcc3948fdf14b2281c46889eb01020aa21bbc003135a000c2128603132623044dd89d504761a543f987f90efa1f2c1bb89d70b4e175c21789ca86ef200421a83ff06ed10b61cb83bf0bc1005611d87f10e7a1fe43e585d9175610b400a442580061aa49078abd13b225fc19884a516350e9e4008871086a0ffc27e83211b4245a43bf81010e6a347a1cfc5a720cd0e661d08f648703483c1b486950fe624447ef8369227e34fa1bbc4fd1b410dae3548d1b0abe2af21a3c1ed03ea0472157c6a9241e0da44ec415599da21c440082af02aa18343288347171e34ec258881286a30e6c145864e866b18ac75343158d360b52157c335055e27c2069c0d300960c5219acced055e18ac4388003151e0de448c856906690c96328832507f22e3a1a7c6ab1ea90d0e4e5855f13590abe0aa8ced10e2000c1a1858906f22464329860d18c245cc157826e86970754065434399da200420b81551a3a034c8a282871b560c963288b07171d0556676834f02aa2d4c676880110e20d3c0aa8347000618ac6308651171e1a0445284b1064a45cc1d583851f3e423a148c651068505560018ced06f220041488d351f5e15a40aa8151039604d2148cced1002107420b88650c5621c41a7800312320de49098c610ca20d0c75383ab07120a440889169069604fc40742538c5620044cf8faf04a619747018293073d0d3e6d58cec86970a441c480ff00690d1e254866f171d0d0e5c7862b06421a043c28bd0866b300c720824f04c23a04763867124210c863378f6f171d0c4e48083d707190a8e75e8dbe85132b4c040896e84a7451c5c7829301922f42112c25d1ce1087e609866f0465087642d889a8433162c86541b3a0de4072061c671018505a620f860b088a063208ed2130a19007627684eb0d4d000e00e87ed0005046613f8740821f3ef43ec90ec81571aa457140478d9e0d2c5ed4003803a000c8238003023a06cc08c84d9023a2a3c02380ab003a000c556810f06422c0a087c047003a04640b480ab1582094a023c119008e33b44d18933003a0474547863502d20d1c10f8003155a0e6410e810f07263ffc10c82d1101a053210cc4030299043e08c804719da043c4d1811d151e18d47b88169068e0074560820900062ab413b82b7055a0e2c10c85e7065a18fc3058f80843307dc0758df3043108760558568821f04745478f71003a05a410480470232000c555810f04ee18fc26c821999da112a055c11d003a293c00e8fd5023a000c2c48f71003a05a410c8ac1008e33b408c83470a8a0634307894521d223f40e48ac30d4646ac055411d803a0e6408e80030b16432c547411d803a04640b4811d073243cc1a8860b09b20cd208ec01d000604640b4811d1fa905a600e839902d209244474169808e33b408c8b5102320074898918d1f26051c1b5410f90de15e435340c38cde03bc7d340478232000c00e8399018618bc8288047043e05a2023c0472261030e001801d0732414408780c2823b0d1c1a140c3803a000c08c80c31bd62b041cc811d02d2013454791730bc20f1480e8fc516220ddc65c839282d300741cc9199043904761cc8ea68187030c087c629151d030e00e9131023a043c0018399043a0a44061832702d108761c686a10c4105a612481688233000c00e83990232048e2c581a8823304643188a8e823300740018119073208840918fad1ffe2ab454788131d4e15e42b481e9071a0f14350821d044a47bc34042259fba054a10ec01d078a08841a38461074e3f740a641e99f5644d2091c01d00060e64828801d0732000c08c8123044a08743158ea70442026c54785e101860e2c0878fd101fe050409e89f10162374a091c38d0d42451a08cc01d00062ab41cc90751f2644c48c68147021e) (ReplayFast.packedGroup 6 0x1486248866b12f22b745948b3d18b647c2250c2151a4217544208a21149211143e685591f061762174c9d7000624bc66a89990f723d2413c91d6835f180c0958601024a06bc25081250423000c17441af801a180c095858d0c02043c1e183ad024a00841d1800313a608440ab85810b3a3e440f981af0746295c7ec8ddb0a410846335901b1489043e09280210c06000c29786a70606165c087856f0422128610a8d210c121752108c9d70b4a08444918921124e24ac4968337094108461088f371331043e1d181670b1a043a300c00d0a93182c2a3d073207a1944314831f06360c8c33e90030786423c83f859f17222ada095c5490a8e04ac32782150d523484300464f8a921782095c12b0a92151c1d08003077e44ec90789c7215617c2311c18d0c4315841d3454982561524006860a8c270efc1428d6122f6422432b801d0945182656887b31685055613c89988257055409585e1042a1aa4302d20f066218063d98b448bc3000c4e3412b82aa04ac2f082151a4221043d9833b0e6e1cb44bd85e715be2434630808104ee2da22f0c00302aa04ac174c92f1332264c7a489d50b4623bc11d83fd0f721cf435a83610aa6272a095c12b077e0e5c2f08b9102ae08542ea87e70fe61a542ec82e90bce321485587b911fe28643d28f5f140d179e5108ef1168517666aa90ab13f1175649e90ab12f904ae1df83970bc2000c4eb8b9102ae04ac174892f19aa1ee43d289bb1396476c4e7412b925e33543e0879b1376272c09589c28b8f24844918931125624a42d6c3370b46156a2aec2171de1151e0068d2482ab00342d68d25001a000c0aa89790cd62b74485854718b615720aac00d00061944314900f12f219ac56e890b010228745968155167516b669283bf072e000c2f08b910ade0ba42d6456f93a62cf450e8b3b16522c542a383310b4e15ba174c3bf243a0e5c0b785891d4e043c17483e9028605248b445ad9bb61a543f98fdf0a8d157604090948ab7157428e920c8aaf1ccc5f04549863e1b5412482508a8f19ac4e988df1439102e205866b0b7114d6203818c8a430f5c290453385be257a297c3a30d1d148617d84c88a3f122401345018236151a253c0d50da51286238872e88ef336455d446182223faa22fc51d204d1006367804717950dc635489111a7e0e9c4ec43259dfa45a426583f90e390aae2c888d283270e8c08d81f108bd05b61d18db4801b0034001816d06e6264a0b6c36f0019040e49281931721003600682ab020633b41d191bb02da483a081c16d241e00340b6800302064652155c16d241e00341558ced074618c47188db5064a0c7c1b886d4864b0aac0b6800d19da0e8c3188db51c8e38c400181250532264c5108a07143224f48fa89ea855705b400680030c56200420082ab0752269c3278287064a483a200c00d0b1a4584155c00d02da000c155920e864b20040818324870329d414b4253925e468c4cc416d84a60dac1c0800d04a605b43018fa5088a0c821c0c6a904a63d74354838108c2180c34a87f30f2a094c23b8d3f08022cba23bc3ff02c511861c0800d08970ea490543818d52094c0b6860312fe3d7422243218d5225fa129c00d000618c41298591242e2edc676837910e22004329842520e61074148880904fe09bc7618fc52382046c0d34253801a000c718825307520c84676831f0daa482c1b8ca7511ba0a6a190c3a91c62091431888010206269c1bc826f24163b0c1924253801a000c1558ced0c620e8c6da812502da180c19089f10d2a11143f9896712f625d412989428643003400182ab02da180c4be8d5508890aae31888711002040c148906314d9094e28f88e082db000c4e3800d02da33b41d191bb00062804301800302da003467683a30c6236d40cec6950fe61e544e189bb135a101477d416d80063614315800d000605b408190370d522722081c62b206e040a0b6c00d000614a44e3810387462004438862b1b6a1944190861f094604c40b68252801b0aa400682ab141a0674081415584763202081c15502060e041b8800d1c6211da1c0c381001a0aac30186950fe63f7c52c896687030034155800313850dc63018103001a0aac34a87f30efa38c4122863102aa000c40083ff07022194615837108960ffc3be86310ca2109430f846b094213f4452842d1ab9112e222895c86e3271445e89b7135224a411d80811b4232542268b6685570dc400682ab1e350dc6225800d020638c4122815506e20c7c23043a7820e129a1b8c3a70556180c1b884a7020e233420288ca894f353c34a444b874e0034155810302aa000c301880107fe34d41c0886506e2158446589ff22e224e21b8c8291fbe1e5429a852f06e222b21d3c00313260aae00680030556180c22586950fe61e541d3880107fe3ec44e543a78c060034155844b0d2a1fcc3ca8003074e22ec45c84051f6622fa1d3c155001a040c71882ab089618c41d38477863e0914230c26f0992052462983bf1ac10e9e00189d713aa180c34a87f10e7a1fe43e587f30f2a1df4001823b0b4e27042eb805b074e0ffc2e243a79f620e9c495444b800628021d3cfb10a5e26e44d588330d1614846d0836106ba449c28081c30dda3fc21c0c31f1886315421a42ab801a040c718824502aa067430182ab063e15a426442ab888a1a543f98fdf227e))) (q (q (ReplayFast.packedGroup 6 0x16ac3168b5317e10aae547825382aa29ac046c253011902ae2ce8fa2811b480c0aa808d015640dc08d82ab098a02b2046c1550156164c664808c832b164c31d8fb8811b05540f8808c821b13d427b86a6811b0554055859307461a740aa83a309420efc1e180ab0b2618b4319808d08d245b40868743178e16b2046c4a1015618cc0aa808d074611f41f685930c5a1314260879905823ffc0ca8d0e858305542d581ab14ae04045e386950fe60b0430785f309ee371a23ec1550156164c1d1869d02aa0e8c05584a10b2644140468469020218cc316847c89430554055859307460fa429a808d0aea049434e8633158e24ec19482f314de16b425089fa8b5b1a543f985ad0fce271a2d6c155024a12842e345758b260e8c84b453582aa0e8c055859308d2040484b869d0c6611f65e386950fe61aa4160cfdf02aa04944ec87e71269064e2418a76815705542d580890366223429a80ab0b2240dc16382c1032502ae0aa80890b5606cc29a820908fa271c35480ab1a7e1f745254535877e14bc1568eba891300cc6be447d82aa16ac04481b3063e237480e8635063e182c23c8c51174511e63058d76836708a404441558006480c00181b302aa2a3a0d9c47902aa33b42d58489104214d41cd828b227642fc1e3847d036514d623c815519da2d4c328853508f20554676862d1a421aac51788e3150a2a2c53e815d0b46148c3f487ad0aea11ac30f453582aa3602244c15512da05546c283218d56085c29a415582aa094e2fb81998b5606320aac00308f20c842c78cc90642066423c815504a61e0c354920f0f5625fa129c1990b5a0556190847902aa1e0c4e3415583320c842d28479132605544cc8253139e12243a4907d0a46272a129c1550b1e094c2dbc7f30a570d0c34a42538e8e08c41298a35225d05560aa892e86430664190852b0b7216dc69f8a0d0ab60cc48ef45b7a15616da2dcc52b064206644e3855b041232143df87f914021a522adc6d50c26310a295c1990b7214ac506833115a2259a295c5b70a56156a2dbc5a50b6e23422dcc19913f616ac34a87f30f7619ac642432183320c8485585b88a570cc42d2913f074e1cdc39887bf0a561ad22dcc3210332234450685a50b6f041c33a45ad8b5a42ac49e45ad9a422b422adc8d106622b444594321833216944e189991e92156c4e5419988f2066431d83210b1e3e6a190c199064216b457d890f1aaa0e9a2d6c479219a1aa4488855d9a7e3d741d3432183320c844eb4521877e44ea190c9c7219a11e20ccc1990b5a16dc2f884790b1e18b444a8321042e157429045b7938e16b60cc85b90b5a11e43c186330b1e16ac328861f232209dc2db92270952221c0568559020234e44a145b78b5616dc181901c8b7311e40cc878313ae2d4c328919104ee0d0c34a87f30e8e122646089931332379c4e74199833212244888d3f0aba0e9a244c9c703330664244842d0b5b25f410b85e6891310b44eb4199891216b40cc85ab0c462bea0ccc5ab0bb216e42f08cf5074e1a544a081990fe5178619887e7042e1fcc3d98695234e39222dccb5308f116b64c989c31332272c2d689d48913230447d88b311ae085c6bf8eda88f316ac001848908f215bc10485b906620da43d98ade8b7311e45034489937611e6355860308f20db423c856f0412122429ac9f506621ecc54544899b0211e690185b90ade082423c86a90c0a08a410484890de2178450f853511bd17863d991810d160cc469087b9143241643d287fb08e2179a244c4890bb3283478d83a688f315bc104899313aa168c8c0823b08f21ee43df82730f8a1fe42eb86950bab11440c645b9918216e42b782091182234419887b3121916e61b488d08913237c39b87bf091216e22b7c5d50ade00344d045d58baa15bc54a45d58d5617542fc800d0bb2085410885358e6e1efc29a85b88bb315bc0018d848bab15bc4fa410586e604122b7c2a90111157634986a9241e25fc2ae8b448a431aa452582af1db514061b9836f132912262d5853487fb168c1fe440b8bca2d7a1bac5f116950ba62c49222858b1624448421186ce472a0d8c63911cd06be8bc89f082cf037c939412b863e446a08bc1f507d502260b38088821f18bc7cd40bb8cbe13cc27c8d2a81130034301812b011214bc08780bb21f20b1415540bb8c0602ea044c0892282043c301800d0c0e000c4e38d25042a1aa49078e2704762d12044c6030256043c044811702cf0bec087800d0c0e0034301810f1a4a059c10a8e4307ae09420b3c10f0bc1045e29786a7158e24ec2d04089821e0034301812b011218f40b640898c0604ac0b386a3011102ee3548f5d06e902261df80bb078216341d18edd05f615fc0b6861b0912081c3cc90610112045c0d84167801a180c095810f0a5e24ec8e886a703e247740b3811b028e430c0b441678b1a0e8c64181ab12c609fc313410f801a180c095810f0c6a0c7c2368ca10a5e0f0c7d38e12821f0034301812b021e19440b381250c06000c205821082cf043c328800d0c0604ac0928659052e195c00185210ca2049441e865702ce1a845bf410f801a180c09580030c02049408783ad035e0ba4205c125042a102c69085d51082288452484450f9a15641ff85008817085469085d51162210439b8ae115f61efc20541af8c0200340d780030add) (ReplayFast.packedGroup 6 0xaec683446f88de40a2046c08d0a01064e0c98124875f0ebc3208a54823b047432f43af99da2a7451583af14a51976254851083cf035c0f346558b7a107a233c46708ad193e3618c728c7b23540838a128ba709543bc45b986e626422d7c367240913fe2be911e897f0fcc24e87210b5e0212230c06b21b511360c08cb284bf097c49b43fb872e3fb21b2c365169e085449b4387958e34f21b2cb4f13050d460188033024a18220d4c3a30351034e52f8137135a0d9c50140a78c72269c145880106a2029c069435b866208ec7738a5886170d9452c830b23110bb618f83a106620eb41e18be11f4e1ccc3408fe3041212fc04442db86620ce416383ad0dfa2f8431f8733076e082404442c784ae099a15ec5e9061e08ec8c48a5884d30c3c0adc20d02b50966226823884972d945b5824b16cd095e1bc81f51ac108e65f58062846b44a4489415991a2020449e4105a36219fa023c047020a308c12b8bda820b09b41c340479dbe2fcc12e8e6c801f18c4007908f0ca213c40238c570cfa19fc5e8859f1fa5011e0078425008e080c2de8003211e13c403a8105086a05641bc8605202210b46b091ae82b310d40018425049219448478159208a24620acca790b42377c230856902b104161018003055a46c472a8fe5044e05ac88f835f0586167c2b48b91026a0de41fd4047801e000c2128249211e13c421c80750c6217140068bd110ba15f42cf804720de3ef483882ed20860de40748bf50ad214ec7b08104808f000c12484350c0a404428980e7049a0de4124852f1ac22254149802f133e04d4082853b0992011c58e410588b6235445b88c5121223c448d820d085e08ec711400f80ea18c466784ff00620fe42e2810509e229a40018ec90afa15dc2cf822f10260b1c7cd906f001d05664f889ee801f000c43b813519da24641bc82bd1b5a1a7c340901118ee298442485d306b6003a082c6310b8a170400185b9043613fc35380270c7e19bc2798cf70ce21244225863102b224641bc8ced004e10e40828bfb14c105666b083a10b8d041631885c50b8221dc01382090bba0fbc21c866116f20b6c082826902b2095412c8ac9136228dc5588ecd1da2153476d415980aa0824134823904aa08d411d82591d963b3c766898d1196279c01e84d501b6056480d426980aa39ac7448e8d1d22396c134849f00d60b6473b8c9102ce0de46cf81f51be104165518aa5154e27fc51985a7020a1bf216dc43916f218c42e2887717ae0b6c60c44ff89fe123a2dccfe51d9213fe50784f30d4d0b6e24b84391816016c604801f006618c42e085c50cc2303c00186a70cb2009c11391d50cde13cc67b867117ae30345bc849117ce2fbc16d849f089601ac0b38b6f1776131e0718d9e84df016c03684db20190936126826e8583094c67641a7966a08ec50d41a589fe41ca0b5c203098e18a40d2816b1f6e48cc2dc8813000619441df861f0b1a3f943a8848d0f0a10d20b5c4c70ca2069426381a704060b042c6863d10261a9c61c843502d6361a31ec2c1034a131c31482030eaa0134024905f052646c473242c1898e069416085b98c16069a290c78519510b065c780030b721a9a0d2c4c70b2614842c984c7034e080c2de8813137a19441608c39034a32a414991b70d4d069e0d384c7824a399a0d3c1a70b26080c26385218f5208a2263c813187240f20d3c203034e049458084c718ae000c11444ff8c52187468b44c79f5e43a483941a784060a4c8d88e670caa18a433f416b816a46bc899850f034e05ac1c58613211d069e05a91af073a44cc07380eb0a1e19bc0d681a70b1a01343aa8b8f00063f943a843a587361482160c1930906350c27f4197843618dc2c782c10222065a15ec39b13da0e841d28379123236b41d4869b0d320af421c8ce3087e23f42ba843d098e02dc0638a1b003e28240bb815d012a25246ea42bd942e28a4502842f0bde0e841d2837912320ea434c8f030c1a182c15e864f1c7a18f473d82cb18aa186a327ca17145210bc1d083a512320de415e86990b890af615e88771d8a39ec12a8bfc8c7b093c5fe463b873637841458c2e8c5b22048b7829e8c4f17942d185d68267127c7be81328c4b134c24c8f988c4701ac40e40118dd21d842aa84e10022014a300c4ab1701011e30086230c4a092c0238551173918965e585511735188e367826104aa359a300c6010aa235ac6b98ba08c3722845ec46139f3e361a25fc635097e19ec16a460f84ae2fda165c24911420b2a304cc6702ea20fa302c0b521b118060238e348be32d842f8844d18d1111e6578b6d088e32b22fcce7b09c23a0a2f9c3a9035117c63318daf0cc631ac67045e7a1120b522f0cf09006a088c90d45d98c72086c2e245c7a2fa3a2a048c091001916e6098911e8b5b18c41f04575a18610e42bf4535937e28ec575896115da0ccc3a544ff8c6e2004241862489ef25bc4b988b71a4e251a227c2a50019099647e85c0840308046bc41a98b2606a212fc96f020e22da126c24d19de2f145e0424d84be09341328bd2842f085c2f1844e8813144420f8569081113d687d838c8983012402f4409881227c479584a18ef62d32240c58f1a9613fa23ec2290add11a68fe8ab8882701c4039806f1d520b4a160c58f12b2104c24082b709990aae1558f6902a90aae155825319da)) (q (ReplayFast.packedGroup 6 0x33405b80b5007a018c35f86c70d861d643c8809d0cc219a474386a50cbe39dc30881b924a608fc72c861d1cf902760208e7f01c637bc0728e6909aa016c04380cd211639f413f8db900d206d487180231cee1a94743405da186001202bce7907f2311c188824c800b010473f8e83010e015c73d8005191e02746f780e917aa39a401b805d1cfa197418284a680bb2f540748e6900ba010473f84d7010e033409985050f12093436587e1053a0a841e6413381d239a45ea80411cfe021c05b8497093e04cc73c8e5907f2123c30881670c9e1c7a0b3c3f9230e38741888c46813b02745ea4133892e127c78383f91cf102760dd80411cfe135c04380cd016e03843c587af0a0a125c24d849f1cfa39e41878bd080bb010473f84d7010e03345ea805d1cfa126c0b3850480bb3a1c02e8e6917aa03a46f7805b010e010473f809d026631640b3c0e10f1504ce02e8e6901d237bc0dd8bd5008239fc26b8087019a02dc32181331cf203843c587af0a0a166424b856b17a10386043864e813b2f546f78067008239fc04380090d7e31ca02ec0411cfe021c070878b0d86198a002c0571cf6016c7418087008239fc07280e31cd237bc0028e7d00da017474382df0cd2059a02ece7d07ea038c6f780e51cd22f5402d80411cfe3a0c043863f013a017473c409d807a189424c878b0f12027413582610eba1dc416c8411065a08fa02ece7d00da038c6f780e51cd2016c0208e7f010e02dc05a805d1cb20b640b386610cbe43f40c6405d8096039412682b70eaa16f412d400581c637bc0dd80e51cd2016c0208e7f09ae021c06680050d7e1b1c36187610f2237a41ac850501c239641f784971e0e3a1a002c0e31bde06ec0728e6900b6010473f84d7010e033402e850b01c21984743882b1cb237a4002900b06b100160718def17aa021c00291f286b3021c0208e7f01ca39a40708e8709ae033428284970a1619840718def03762f5405b80b3086215546ba882b1cb232fc3d885990ad62d6c246405d81c637bc5ea80411cfe021c066800101ca39a416e82df1cee1a8474340579d06015c02e82b8861f15ac2cc405d808239fc26b808700ba1e2c3c486c30eba1dc41878e6901ca198c647430f85be0b645ea830f04da3a12187ce87010e010473f85dd210239e401e849907e608fc20882610659017604380411cfe0334282849b0932323c73c80e51cd20b7c33b4057808239fc741808700ae323c07280e317aa39a402e80e108723a1c73e90810c4a39e202ecbd51bde010473f8087019a000602a878b0f0e1b0c004800100c5015e0208e7f1d06135c04380cd016e019c02e8d7500ae07143b787870a0a127c187405d80ce010473f8e8309ae033405b80b5015e0d646f790b317aa39a402a868b1dee01746dc86651ced19de8408e868ccb03f45ea80371cd2021c0208e7f019a31cc36086c70d961e4433b86648d17021c0208e7f019a1e1c282867781c2127c74390811cf119765ea803700aa39a403380411cfe135c04380cd016a126c2538505053a0a843c3824d1cb23bdc02e91af1b720e2c73b435980ce010473f8e8309ae0d64004850180aa2f521acc087008239fc06687870a0a126c15cc4391cf9021e04380b705720c3e7b98e788573010473f817b88b22f52043c2f90083033407680e701d639a46478def17aa019c01b805502f63a1c020826100c6387433b868d188e0d6433780871cf6212428082b90d96396432e82d91cfa136c36b408782f646d4743404182f63a1c0758def01ce323c0768e69019a1b04365830f0cee1a2c6838bd5006e46d473d884908a6013c742866f0a22125c02080871c3a0a7415085bd0d1f1d5472c468d88ba114473c8655a10239ea187c0ed1cd2039c6478bd502f63a1c36086cb061e195412d84970cde144232ad03f00820a741508e1d079b309472c430f9cfa0f341878e7a879b0f3474086bf0ec205ec7438bd500aa039c647806701d637bc0768e6909b643d4871854d0ca90c3e73e86c10d9605ec7438bd501ce323c0768e69188e42043378e79061e2af21e6c17b1d0e03ac6f780e7191e033433b868b1a0e46d41e6468b8d8a1c2c0c281e28cef06ec0dc86559d061a9473b43cd9cf61b14385817b1d0e2f5402a80eb1bde039c64780ed1cd2033432a84db0bf239f4352827f1cee36e41e690ee8cab1afc03390e31cee1a947418011027704ec6ba417b97aa039c6478037019a1954345884900c61a2c73d84e30cee3a0c0768e6905be2f5402a80e7191e019c0758def019a1afc0bd876f036a36e2345c67721863a0a187c30f223119de0758def0376039c6478bd509ca03b4734865500aa2f2436186630ceb338c424466398e62f520bdc6c10d961afc32a8e7901da39a416f8bd500aa039c647803700ce03ac6f780cd0cc6438c3b78e77036e35d407e8665093a39f42be90d302f605f4041838b1cb119960438085054205f48df8e588cc7137c73e857d1f3d19560768e6905be2f5402a80e7191e00dc03380eb1bde03347ba8e7b09c61954740845123e61afc3b781b71aea03ac05988608cab3dd473d84e301da39a416f8bd500aa039c647806701d637bc06686630dae1b2c126850180a200dc62385bd0a0243cc14e808718f6125c683853b0ca9198e0758def036a06dc6dc8fff1ae9140621188a3092e) (q (ReplayFast.packedGroup 6 0x1d401e8d0717aa033c21c8e7b08a231cc0968db903061c8c0418007060e39e2096c46b025a07061dc8e8282f711ac096cbd5019e015a07ec005095e13bc28940f181ae2f52057c0cf17a9015e7408e7d007a341c5ea8039015e39fc23184d700c636cc35f876101fa03c473c8c6500ae39ea07ece7d09e6199c74340f19d0202bc73f8bd508c6135c01e8d070072018c36387910a0a125c35f86e9220635d436287a300ea01540028bd10ad645a402e80cb05ae3bdc6dc80fd083e267c21c90e91cf600342a6856680bb00f468381cb03a201746f740af9d022f5400284e70a26139c01e8d070072001424b84af095612a42568c8f1cf21174031811b0d7e05f40c281830e9e1ba46f78db92206005c66b8d7505ae0f2c1ea910b1cee0dec0e383b4813b41dc031408588a63dd473d4007800e096c0038e6917aa05ec12c80510b7a0c443fb829d05421a3a003c17b013a04b414e800705f20fdc49d843a800f04b414e8bd502f60964028803d1a0e021407a8db900e203cc6ba800701e2027473f80d5007e001408d8c73092e126c3618e7d07f2393c27f82031d06396426b81c11bde02bc7948e871cee071c2304259813a0d64096cbd502f60c443fb408582f6027473f803d1a0e00fc0428e81025a0fe412c8bd5023631cc3fb84970d823e3c0858529218e0d6614e8077000a09345c58d8284b3112409dc4391cf504b6042803d1a0e00fc73f8e811cfa126c5ea84630235021673f80d5007a341c01f8bd5010a39f48d086cd0dca04b2042cbd502f639fc06a803d00ee10e473d82f904b21afc37480851bde04ec7418053010d04ee01e80d500ee10e473d82590d8e1e4426a83f900ea04ec13f83f2810b39fc042817b9cfe39e46368bd4813b0d6474086611cfe00f4683803f079a39f424d84d302f602721e6c43907990fce2b580831b710f361ac803d1a0e00fc73f8e7b09aa3a043308db317a90d663308e7f007a341c01f8bd518da39e41ac8c7302361afc363849709361bd43c88e7d00ea10e473d83cd1d0609fc8b38db90ad6318c0418dee879b316400880871bdd0d6673f8bd518da39e4188c8fd05f10c3e25482c8838300f468381850109020e01e8d07030603d435f86c10dea1b2c0418160837f00f46838db903062f5473c8c6d1cfe139c8084083807a341c0c18005038206fc7418e7709e2220c644808285ff00148578d8720650bc601e8d0702fe3a041878bd481bb0aec6474023800a400c273803d1a0e1be484c80231cd241c41788804804700f468380f5036a1be40b0856b000a400c17f8e8701ba39dc17b8023232639ea011c1b500d2016c271802285ff0bcc17f8e6901ba39da187c03d1a0e06d48a68e7f01ae332c3918e831cf242f47b78e7b0ad6114467e43078ad63dba15cc1df007a365a06ec0dd20f501fe079807e830f125c24d84210096323a0b3cd9f0add057e8de90550c4904ee278911f17c6125c64780d50a0904ce0c084be810b033c63980850d8a3a0c3858f7a810739640418e68825f06f437486f50ede3fec0af82d707620dec1e48e7682433a1c16f8e68823731cc06790e6810b037c01b8c730d821b14365870b010a468461e849702cd00060dd80df0f161e3400086c30e1631cc0978515191e0c1c70e90171cd103de002802305ba3a1c7c58e7681c3361c24b8040807b038401e89f11d01038601e8568809f1834305867b026500f60808529009e39fc01e8e8101c239ec09d8d7502f62f5406d82b907ee048408d8153135a23b40ef830f0ac61e843d186e90d8a03dc639812f19d6061a187c54f21763a0a15ccbd5009e39fc0708e7b1cf2015e02b91bc827700f4740804f1cfe04ec0bdc46317a904ee01e80e11cf605ec08d8439027505ee85e84cb1f3904ee73e8e8303922acc6a9911081c300f4740804f1cfe1124557854d0aa23a0c6ba81d9219100f601e849701c100f60278e7f0a7639e40bd852917aa00f48de86c10eb640e42078e7b07e60ae2070c53b1cf2013c73f8529027639ec21c8bd51cfa116401e91bd09320fcc070413b8a7639e40278e7f0a52001422083f102361b745ea8c8f007a46f424f80e19bfa1b02027c00501c2013c73c90af1b0e39ec741830f10922abc2aa813a861f3a0c73d8e810886153455742c9800a3c72135d1eb0ac9013e0708005215e39ec29d8e810a7a013c53c86050a22144c6c3900309da3a0c73e854d04d642b45cc8c8f03322f52135ce850776180c5a340e181c209ac73d8f75110d09ae070888701c23a0420c85d517a9066622880e5a0ee31ca070c4970a7639e45ea8529028a37bc33a80d7007a018c360875b2072103c73d83ef1ed902d65ea80db016a0f541f08e77199a396412d824d0b7a17aa05ac04b000a0b242629183049902be17984f32109027606a8d450109021e09f8d7480bb33f46dc40578d8e1e4431282b8808306642084005813a323c02e8e7b17aa00140208e7f09aa021c0668c731f761b1a002c0af016e001405a805d1cf602740708def21a239a45ea8c8f008239fc24b849b093e015c73e40e1991e2f540208e7f09aa021c06680e10e121e2c0728e790a0a30f424b849b02cf36e48b58e7c81cb135424f8504813b001402e809d1cf2039412d80e5010e0634099c5bd049902760718def01ca39a45ea80411cfe39ec26a805b010e) (ReplayFast.packedGroup 6 0x4c0ef8005002239ec2748f6d005a032c02e814a802300f468380450142018c35f82d7000239f426e800508563be40088d7500ea39a402e808309da19cc08e818c81073a1c1dd86431d0a013c55e405d800239f40e8911100b901d600282dd05b20b7c73b8e591d0e01cc84d404f8cf619bc090402380462f54042804f1d09008e0118bd5002606ec01e8d070072035c03186c50e16078a011c03d1a0e05f40c28c55191d004e74190c300260be40098e832186212474184eb000a144c28c84970026000473e90c31cf60fd426d803d1a0e12e425e8c8f05761b243ac847500022f542298e850cf619bc856824d109601442de82b50ea9004e741803d1a0e00140098bd50072035c03186c10d96008c2758513092e12f406e4023807a341c7418bd50072035c03186c70f221afc37a86e90d86004c0008e7d218639ec26d805b00da39fc0038c8f009601d46ba80f3036e40143b7802303aa076c6dc8e770762426203ace830026001c647804b1cfe430c73d803d1a0e2f5401c80d700c61afc36387910d86076401181b51ffe36e2011c06f000239f426d83f50ec210cc02d806d000a1dbc16b80f7019639a427c8e8708c2190c72c80af0a0d001e01e8d07030a001a009c0f1000239f48618e7b07ea39e400986c1007a341c022806317a9004e3ad803d1a0e01140008e7d000a004c0708e7e80271d6c24c8040800310e40008c8f002637bc01e8d07030a001c0118e79008a0b2424b8bd51092046a000c13b002637bc04184af1cfe00f468380871b7201a40da817f01260354000809f00ea001416b80cb03b639dc17582e305ba3a1c734861d0562221414a40d5807a341c0098def010e36e40bf81b500d2000404f8083095e39fc25a802300ea00145f281ab073a024c16b80cb03b639dc17582e31d0e18747b1409389aa016c06f90a6810f020c25b84b50336027c002807500020754065857d0586351c00d8093078a00a2000c083095e39fc0118e79088213540098def01be125c74180870376078c282817d00022f5204fc083095e39fc0118e79088213540098def01be125c01e8d0709e211ec74180870376078c282817d02fe1e1c6dc80111aa635d2041c13b17aa0b2473f84d5004639e41f8805b0106027c2cb80131bde037c01e8d07008a11ac8de8ef90d7e1d8437a8c8b04fe36e403480f5036a05fc3ff816121321abc7ab8523066616a47df409f802637bc1648e7f01be008c73c8e830376021c0f181e502fa2f5422c800122bd021e0118e790e121b0c8de8bd48107008c73c84410275004e0418c8f0026139c2579010802739fc09d8013013e021a057c4972381027e26a8013013e008c73c8bd5237a1afc37486c301b6015400280531d0609fc17a8db905ae01a40de900c813f00f468380f3010d020e011808308722122041c03d0046341c0418db903062f5473c80450236125c0df408380ce004c01e8d07027e35d407983b91d060714041900105ae10e473d85f90aaa02bc7fe4083802604fc6ba83b91d0600f468380f3004639e473f813b0882135402bc0530aaa1bcc3b590ce8047004c01e8d070046323c21c8e7b061e39fc00380d5030a060c6f78db917aa0be411c86bf027e35d400881c08047012c00284b3012a47641fc84211f4a30da009c0131d06020c6478e8108d600145ea805702f6036406b8e7f1cd237bc27384af01fa0cbc73d8451004606840cf86790a2d008e2a6803d1a0e31542b78e790a5a09ac6324013807a341c0418c8f1d02004c24b84af096639fc73c8bd5237a1b043ad90c50275004e278803d1a0e004c6dc80f50106323c7408005041e39e40118099012e05f400f8bd5214a1c8c24686e1013e15ac85c4023807a341c1078e79008a13c40098db901ea01a40418c8f1d02001414e8023003e01242468a0f17aa38742b5861100aa117467e8def05ea0b5c1438e5903fa0a0438f86c30d6646f41f88e7f01fa39ea011c20f1cf213c401e8d07002636e407a8083191e3a04002809502fa429437086f5004637bc0d081c7092215ac0b0809f0dc62f52011c03d1a0e3a040098db901ea429437281b50e4a39fc01181d90571083e0418c8f000a476442e91492242071e1d486ba825b03d40bf820f2131004e0418c8f00ea00140e38e8309e215f40ea80cb002605f41618177003600c40498c331fb63e2c4354013825a39fc7408083191e071c74184f10afa2f8c73c8455007a341c296804503aa001403a80cb04b235d407990a50dc21b9c38d87610ebe43dc73d8f772482125c207801304b6351c0c7823d1bdd096e30882d706f60a3c1418e5884b3071c7418083191e382c86941c7825a39fc235817b97aa036c02b412d8106323c235800509ce12bc0968e8302f615ec0e3817d012a215c5ea8057003e036406b848f1cd237bc31783e119ad071e0bd803d22d200140418c8f095e3a0468381c718aa367c73c856f0a5a240a0e3c0050106323c0968e8308d6063c6f78bd501ae015a0bdc0050106323c0968e83095e139c740803d1a0e2f8c7bb848d1cf239ec1f7852d08861d5a096c4af00ea15f40ea84ff05fa00c400f8743012e143442f408382f63a0c041827f1b71020e0418def02f63a0c01e8d07030a001c74080f5036a0ae40ec80230dca42941788e790e0e3dbc37b8fc680471c2401140839d02))))) (q (q (q (ReplayFast.packedGroup 6 0x162c31980850c1601d2042c3890d3901d6319806300ea120c041828d08fe01cc3ba86330b3e444c34f867c81070a544808cfe80eb18cc2c5869d0712448a031c39b04310176092810307f5015e104853080ab06a400640538152086c1119215091600d2027c63f0659012e484842f11e101163c28e7520e1010644b8c06807b462c713402d8c5e37b2011c02312ce00b401e828b00822bdc2128d3e80832bfc1298d0c807b343451e802d15fe008c4b3887304a62bdc69f803d075a00e201ecaff04a62bdc506800313860da4198802312ce43340068af90412155a016caff141a000c4e183690046259c4398afb0c0633b41608af70c7200b451e8d3f15f2169c01c82db05d900e618f83a11eca358429781f503da3e9c35384a3177e13ac80884ab22463e22016caff19da180c506800313860da401189670d522bf42ad820911be27c477a40239a7e26cc5398023085a28f45068af915fe000c2f6836f138608344f88eda80472bfc3018afb15f2169c5068aff15f2000c4e18373041a2964717835b14c61cdc57787cb0aa6175a009c9db06ce2892008cead1e96174479d40099d5e173c79e400797be183c6164005800a10fc0038e7917aa00140008e7d09d2057c73f400791fa00160038def001239ec5ea800508a204fc7404005807a341c01c8011000a05f400980011cfa39ec1fa805b000e37bc03680e521ea028c647876b1f1e063c3638db911e603d406c86b1021239a410590231c3a0124167401185f239fc00880011cfa004c73d90f50ed61b1c02a4005802639ec0008e7d007a341c0028e7f17aa0be401c80db0139001600980071bde00240008e7d1cf60fd401e8d07000a2f5409f80391d0206642288c8f21ea028c62a87670eb639e43d190c50a5a125c0b385648027001c6f780091cf600f400980231d021534741802d1cfe3e248b48235000e37bc0e58001007a341c00281351ffe006c6dc912303060254647402d9cf6008c740801317aa11440008e7d09b6001c6f780011cfa00f4683803901b6057c0318e790d8e1e442828497093630fc6474023800e37bc09f80088027001c6f78009027e06bc74040099aea39ec0008e7d007a341c5ea80390026002401190f48013004c020803d1a0e2f5401c80091aea03cc0008e7d1cf60fd426d805b000e37bc03682f908a63a140528e87005a3a0c0e2805321621bac37981f90ee21dac23a84370c22212c3238ffd01b2033c7348c8f05622402016c03d1a0e03cc0038def000239f403680051b0e427425e84b9097642b40278c8f019e3ff45d481c31b7239dc0c883d519ad004e0208bd5001235d40008e7d1cf6136c0038def0aaa3a0c00982f9085e114c84e8f891d0a19842b580a5009e327c7438bf90eed004e0038def039e00f46838039000239f473d83f509b6004c73f80db00c61afc36387610eb21e448ac8c9f08ea00b428340139cf6001c6f780011cfa3e24009856b097a327c647864f0ee5010601e8d0717aa00e40048d7501e6000473e8e7b07ea136c0038def1cf2212402b8e83008a39fc7c4856b193e1dcc3ae8040808b001c6f781cf000239f426d91bd01b61afc3638ef90eb21e4411f8473211600b6320856b14e23a1a009c0051b0d002601e8d071aea03cc0008e7d1cf6136c0028497001239fc0098e791092015c6c38e8280471d9c3b58f950d8e3dfc71040139aea002473f84971cf6004c6478bd5019e00f468380f3000239f426d806d000a14446c382ff1d0603940e284531ffa013c74240139aea002473f8497000e37bc62a81a1033e14448568e8510261362004c497000239f40038def000a126c24c8c8f1cf2012c61f91d9080605f40d08db90012004606d8bd4801306f401e8d0701e639ec0038def000239f400486eb0dda1bdc137816105ae15b474181cf211213e474382df05ca39a41588e58801313f401e8d0701e6000473e8e7b09b6016c0038def00da014c74181cf17aa0be401c8063016a04bc35f4007800a004c0dd80111cfe001c06f8c8f004639e40048497224205f40f1870900ea004473f8007191e008c73c80050012125c890804b012e0ea40008e7d07ee061c21185911ec900262808013002239fc06f80011cfa13740dd806d005a00242cd8705210d00b60088007191e008c73c80131cfe037c0008e7d09ba06ec0168d75008a01d48408e8705be0b947348e5900ba140c330817d0a121c340f1407580220be436180111cfe037c02ac03d1a0e23cc5ea40458022001c64780231cf2004c73f80df0376165c000803d1a0e001438481e302fa05fc6d48db90afe354a016c011002639fc06f81bb005a39a402a866100ba3a1c02286ed0e12421a022c03d1a0e03cc0118e79008a004a02ec2d70022001c64780231cf2012c00282eb05ca39dc72c91c1056213142618c350655015601e8d0701e6008c73c8011002639fc06f80011cfa1374284878b0dda014c47e8e7a805b00f468380f3004639e400980111cfe037c0008e7d09ba06ec03685331d0e00b4284878b0dda01160298654805b00f468380f3004639e400980111cfe037c0dd830903ca42043848e7b0dda014a011c0111cfe000473e815f17a90046008803d1a0e008c73c8045000239f400984dd037601b40788bd500aa4034361867500c500465ea80230cea008c16b803d1cf2) (ReplayFast.packedGroup 6 0x1774090813b2406024c16383ad02b605ec011913f0e6208ec6f1417b8662113c10487331115056e1d68a0302b60efc378844f01f228641049024812719bc2ee817d02520c7c1d0863902fe02246cf82090b7a3d940bd81811406281c0c185590a723b6c8da80f901262df42f84183843e090c0eb84390ba506062ee88df0e6e1cec3e587fd0d2a18fc4c5865108ed05fe1d08f0b02f7008c4f883a682e304840be813b24060c7c7f1851b0c7e06c410481670046041c1a087370e761f2c3fe816b02e244243018c570d2a35544c58f1a82e30c7c31c8d7682d73c2428d803b1fc618e412b850f213e03da0b3cf091fc60c7c31c8f391aee03dc84f82c6827704a4901831f08da18e4090813b1fc6146c78484ed02ce24340d8816b00463ce47b3901122ee044460b416b8a363f8c18f81b10412287c198890d06761ce43cd8c5f162d059e09d8fe30a3613b4901831f08da18e409080910a5e08241d683bf01f240a43988745216e09dc5d18f9082772ae409d890d02c31774901831f074204844098591012214bc0118209077e15840afcedb01f104ee55c85dd0242287c901815b089e082409d415b8c42008a09dc33106761cec3fe84690d2904864ed89d5023a361409089d9063e18d409d920302be35dc07b815b058d057e4ed89d50bda480c6c2825313a6058408e8089024227644c9823b024e04a44d685bd02be358416381490286090c2a190af14020d5a0b0c9db1b0a04844ec811d0742204c2c8844b068606720afcd8513b6094c4e99203011216f408e89d5132608ec09089d9025226b418f86350742056c1688e8b22ee02dc21f8b4882b70eb44c98d8504ee0efc09fc0f91e920dfc5f0413b823a36141d08c1d140215a44d689d5139610bc09089d91b0a04744c9812904763a848da8ce3094504be1df80f8825321dc12486d4824f099c17d800482431aa44ed403d8bca00f208ec9db00030484000815513a5000690189d5023a36044e38651084a10b45c78249132608ec000812916a6049c4e58a8114ea26b47d483dd085e1002094c00d001e0f048d741278ca210944098b8f0c0212c421a91b1100104766c289d513ae169c30192030d52276409389ad023a1a543fc87cb1326471c4e54127824e180c4eb9203024223044ea892f025e04a42db412f935a27543c189931fca21dc50089cb0ad210f411d8874825308c43a385a701f23d2413c83830c32055c0ae846b2246273a093c92f13aa048446092030c0626ec006820913ae1aa44ec8d85024e37ac0408631132621dc72a8fe50476364c64d8c970b7a11c44d68c93139e10140118ea70b120b141cb878e824f0c0c80a872b0fea14aa090c6a913b2049c090842502d600340d48d84824f274c1298d84824324bc09280f90582274c4c98ced13ae275435485a713b218c40d4921702da26ec01191a9139d04762ac800d0a7e280203ec253123101e6238815d0dfe455481681b90e6e1cc439c87d50f4a1d143808f5f0ae644dc0c586870a4a149c13d827d00fa01e430a84e51fe9042631a85dd22722112082c981144a03541b382bd168d029e1b3815a80a7014c053410384aa30b207ec63905a503e652380f90006266207cc0fd020603e45254103949a17b44f5823b06ce3484426884f0796094c522810914220d840e181031286296439b87190f96370c1868305076a1d4c08286db149219144c54103949a27ac11d8d2106ce17b41298a45021228441d6810282131af439987fd04121a5400685590a7e3922082ca4d0bda27ac11d83671a420ce4329800506f204141d6835d0e660824106800d219a250a082c33913d60d9c329800506f22934081894314b21cec3fe86950ab219445c789f10a7e003a081c851007103f651786ab149903e63548a4c81ef0e8418f85b50a3503d61b380f184760012072c4f7126d03861a2890881bf261c320898881bb000c1bc40db90f227b206ccfa113c902ee05d86a681af0ccc4f640d58006276a067c027239102d6205917f222902be566842f164902a614480812385029646383408147375c2268e0481433e441f5409f82621c5204ec63d132d025e51c8acd12b626d404ac5a70c2d024e10f814917f5021e4788a39136a409455a404b80961002018c01b0062395462440758c5204148a34063877637ea013c6330b1637245a9802700ea018c2c586331b92064c11488130126021c2de889500a2089c01588cf0832227c72a89530ad21f7a043c0872249024e2c580750c66372444a8b53123233b443b8379168e049c11d80008107080c04140878982133203acb530b1618cc03a88951072372404381710126009e013857e812733b45a38379123218cc093823b000a0de41238c7d054a3c9c6cc40878b1618cc03a8dc9010e162c319889519da160c5a383791232211c2e284152176024c04a800504920bec1ca4095849e3912049d1410ce232dc002408780ea162c319889519da37242c18b4706f2246441c82a5010e2e5462290bb0c361a7c02040878b1618cc6e48075112a33b441c891906f22d1c043857517722eb45b68bfd0302012a043c58b0c6622546768b47175a01d441c8bb90b1618cc6e4857517fa012c0bf8b89025215a407c4085918a247448b90ab11a901d603a864b0b1618cc6e480630c163aec48c837909b233b41b28e4280eb)) (q (ReplayFast.packedGroup 6 0x66e2ce859f1f79024e10c83231142000c2c484cb2082204c3ec917305d208a4353832503aa16744fb8092827708640198d6103a2000c044813b045218c4753413b8066358400181d1011208a472a8631001e36d444f814d01533ffc1a44033831e072c1f181f503da3e9c353859d019602a401986970b1604ec3404033871e1a9c2ce869d22e644b42c291e70066075a054c003031e07d40f681cb1f4e1a9c2ce80cb028605248b481f107c6074413f85791026432c8b9912d045202640448b4706ca076c0cd8133013a08ec12f8e25190202a411a41db8f1e00bc0ebc24505320c020c7c1cb07ce0f94074815903ae063c18d81df0b16003c0ed86a70b0e195c00b418f83a2063c0f1800483233f9472a819083c7078c907803a83c708ec1a68b4683bf0c6c3ec86a703b7167486841c1968e289c4cb89ed042a11bc0e041d783a2063c002803b04a6075a0acc1d1031e0014001803b02b2099c090920f01ea0d320ebcb3b047628720acc15907ca165c35382f307ce03a40e583290cae45920acc1d1031e001401d81d107ce0f940c781d70006077c0f185ed000a08ec1298121127a287410681e51e16113c503832f1fca1aa451186312376076c21e8a0302b216f422341e584a628740018121004627e41d38edb2296017407c41e38006287c08e8b47066225ec2528ab883bf063c58b8005047628520ebc1df04a6099c0f181d71675078e0e881df04ce18e40f181db0699078e133860c83bf099c0e88b4703ae18e430681db800a17040ef810d00c61a7c0ed41df9f0e3dcc0edcf110b9e3c020ebc1d10bfe181c0eb8f11021a3e1a0ecc60d1dd1075e2ff86071e221a7c03141d18006073e90180030025045e191811681ab073c1b7836701a9073e9078012830316bc0c040ad83da07d42c491fb0c1618343188fa707c21a043538d871ca214fc0a280ac82a7162435385810afe15d44a68fff02a6052c29d91751156133c0598ac721ba003c74b415397ea16047ff81528397487441e41c789d60d2a07ec3a101f907062f28d8c82d745cc2128fef070a003a040c9bf118a020449b40cf93ae26fc46289d11336328c49b406b8a1a1a840ee40699e1e3bfa033c8990d56019a029c0530e1d019e03381c11125019e001806711320dbc0674067800605ac42c806900d600a408e882700ce083469880f882d7226442c82531111033e44c8373105d01b609880ce80cf22640b58631112a0e5c1df842d172205ec0e5902f0ad20e341cb8631112a05ac1df842d1722072c013806d00ce29d41a888e5019e071a0e5c899001a37ac0078e5513e6080c0f485790c11071e2618cc483831aa444c418b8aa638620aac1bf04a605540c5807d80fa0aac12985ab0d56343454c818d134a17dc3c9418b831625b203ec00300f906fe1298003024201f419041bd800604820ddc58b1991060e0c18120836300640d841b79e86331c24d8f46836b094c69241b18056484c0d7c697045a48620d5c33b024106868ea8bcc833f025c5a3419d9e7e3a8412e8c1e8337092417d8e7283331ed447e84568327252c0324191891e047a0c7c2fb11420f920bdc9f10582061c0bd800319da00a41b5417b831e157c4ab818f1ea615640bd8209000604841b4847708d2169c531854b06b5063e1608ced000615643018a1502422c541b4817b0412379468d87370052485c38c878112e22abc23489070a7e2b541bb8bfe83172edc54741878fae06320c1d02d01f104ce5c38b8304c2095467c4043808604ca0c0c5b9142d05fe2d18211042a1794403417b8a7e00320b8c3a11e1505ae216812482cf0cc42ef4053a426014a067c0cf2239046e01b811a82c30d9c15e405980b2188a0adc877059504fe278851e827703ac6c3408d811a0db2097c629196102ae2c580aa82570ea42094129938e2792093c1471611034603380d081270f74189409197d2124a03ac07510e100ee512823b168d00a6090803b005228945a38013066208ec04883ad06ba1cfc3a380930b7a1b5413b90b71f09024e01d8013012204845a38a2504760cc41d6835d0e7e3f7c46f820902c50246014803b002628945a3823b024e04a455f831f074204846b082c70a5e05240a189131eca024408380230a8616f46d48c42812334445c28d0508ba098468485bd19f100a623683a10c723f8c28d8f090122143c8ab85e122123d940958c57003613b418f83a11ac200a45c98b7681233f8c28d84ed2022404c07b403b863e04a409d8093012200ec0b3816b004604ac6b0852f0292452c2f68d7f1d6104ae7f1851b09da11b47c840918126480c31c812102560b1c1d68091041204fc0b08ba3140609dc097412b812604ec901846d0c72048409583ad0122082409f8161231e280c17680f8827f23448a583310e662842048c0930276480c18f86d5012209dc468855b027d04ae049812924060c7c09082671ac214bc0a4814311a2452c476812b001a0a942648561004504ae1d08f65066223b440c831f053a082411185bd0e66150c1218a1106c2008c33783551726070c6bf8ea51ce2326474d8eb309be366a049d203063e04840be81710bba024c251815b02fe022409585130c0a086c654829b077e00720adc12124060c7c1d086390a1e039c163808905a2082413b815b025f0eb446f87310e8a42dc097409382e2) (ReplayFast.packedGroup 6 0x9e472e412d9212229c096411da406025a07ec631206e01345cf81a30006006c2e085dd179a0124104801f087a05e40c581a103a21a9c30990690a861a0434d8559060605640a48069012f057c08e4069968e01e42f88c5d18d2174404b404d80061094034804d085a03f45e69049235e0d7c53a40fd809a10b43188069206e3fbc2128419001e3edc0179263237e05ac07e8e4a82d70f6c1eb8c350a7a052a026c06900063fbc0988425009a10640b58291034905ae2128fef001e461417b858920ba05ac86a404d80d2000c7f78131084a2f342909049009a0d7c20d848c80d315a47f78651084a01a421681ab179a080c8d78fb714ea193400741ab8ad23fbc034842d00ea27c421282490c620bbc0d58435054638c425890eb03a235320d5c4a90c0a267c1494069800619441bc8425049224640028fef087206ac5a389f100d106ae4f88425049218c4001836d06f200144f08ec323ed062e06280c90782109a0c0c51b1f823f8a03cc8b7118a236448e80a711a9019e033807882fb2bb44b08279147505be0908d2f01f105a60b481d300060eb431790f90752055c09080f9004640ac3a4874d0f2e1eb467d861f050e11ac89583c90d3a05b456d8951156505a658e86ab000629f468d825300522c520aec6a7177e1a720a1c3ad0a5d00e60018181139a21ec1bd815d027600e44b9413b841a397a096c17d16260f0c1df82fb142e05dc5908a408257041c6b8833e8247498c0a5410fa45604aa07ec6a320b903ee319911681cb45ec6db40df8cb20c6433f40db8fe63f7c04040758ca201d206ccebb14ea0efc32f86a71c7229ba05dc88d02e902d605a825504da3ac205ac2251dc90296875832681270bec049409d82ea07fc00a407f848a024c01781fe80f71aa4016cb470bd2198411d83a1012600540c78003190e3f6c739807f0d3e38e4016807b0dbe0f8c15888c501b237dc64e81851a2901fe7398285190e3ffc7ed83a101260054353865f018e134408686df0c1a3ad46bd8ea31a26071403f407b807a0e84049818f002a072c5a3823b169a17a414e86a711d200b41f1831d013a02d4158807b190e38e47ff8119038e3f340ec810d0c0e3a4c6bd8e2718f23adc70a8ead1936070c109864313d101ee01e83a1169a2d1c11d802d002a000c0c7809307c60c742f4809d016a0acc34e82b106061a9c2cb83670662351c82780bb014a1c5c3e38275110201ea05dc3a10d3a1a9c30f885d0b8a2d0203dcc4f123a2d5401785d900f614f479340b58d4e165c1b38331168e39cc67d8d47209e02943e3888116aa0e640b18da901f9029611d836706623f7c3d3823111be0a7c10980a50b4e19044ce87e51d2a37dc6e0820506fa04b2052cb37123a294c2b88b24813b0c0c1b3820904e2478438b402d8742005435388e901262d1c2f483e903ea07b453782f5021a00b43068eb71d4619040574093802a2284123914107d203247c386a6807b2d345a385e906ce000c1bc80f505f609248a08d9119f6183477683af1e250056019803d00ae024c00a809d021e3f6c2c4800313ba074457f89130006041c58e88110305027604e85890ad202942ce86a709e6161c7ff80c9048e007404e85890d2e00cc01e8093002a015c0c781bb000602d40a680fb1e4e102205ac3e30169029604e8697007a06ec0198057012600540c781cb014a0fa42e38149211a092405ac4a11c51027602b803d037600cc0c781cb0732027405283e9028605248b48408814b0c5c18e865f0196167c353409d8b3a481c3534093839614bc2c68dcd062e1aec7e6859d01750056019803d00ae02945a3809d0ab206ec0c781cb03a202d46af82351a7e041c5128b1d0c5a0cc428e8375209e0054087862f16820ffc6a88092816b162475391690d76050c19283e9056639ca052cb47013a156400189971402162426583990d760ffc4ef80d9016902762ff83990b1217a46af409383a21a5c2c48d5f0476237c39b87190f9609c4440830316320fa42e381f503da0a1c28690ed0195015e01e803303a2015a040c1211a4206aa02bc25300061aa49078d25138e346c19883990246024c22585890112244402b8d3e807b00cc0e8803d04a6020469281230112082404991ad0133000c09486950fe63f7c6f2920e81273d7419a817a81031aa401ec033000607445a3803d010218fc3538093020a04a45168b2713122d5c1ad818b07f9024e3158b8f0aee1a72040cb47000604140948a2d164e262452c87370f962eac55e403d968e00cc00181d1007a04140948a2d164e26245ae823b14b20d6c2d387370e621f2c48a85530bb500f65a380d901be00f45168b2716ba08ec52c835b0b4e1cdc39887cb122a154c2eb85ef1a8100f63208a2b13ae05844c340338006063c0e581d1006635841f4830311420c8c18d821903361a9c847863f0fb219b47d386710b1a026401e85890ab205040ee815702de0a5c04082090112170c1b240818006020430186950fe63f7c08e8de51db60292040cb4701ca14d404989970102278c35c4093813a1cdc3969015122500f60198d6104320fa419181cb03361a9c33886731f4e19b418d818f1142000c09d8093007a08a47f290c70b81027646f809d01b500f62e1908f007a161c21c8168807b000c1b28b4703a23ffc0b78297038238ac11d803d10a9))) (q (q (ReplayFast.packedGroup 6 0x3f7c040869900d30efc02b40618c56180c0bd8637001a16ec31882a71e19005e227806900c216241cc80170c1901a62c48397077e22542df8feb22c6132a030c58907323ce42278061000601a42c48fe51caa06440b982c480d3113c0308f390b120e64001835f0136005c28882090c56412410087ef228e01a434f834706c6029403c85590d52026203cc3cb06d608aa034c62b00c20d7c2c483990006395482491470d3e1a841a3905d02a630ec04e406781b61a52030c16d0b7e1f8a028c115007100fe34291b305a1002600485cd0b963a7a01cc00f0c72037c7848241005200fa007c0290072003c6764039805201441108038801f41640308051005210947f7800f055a0a1c21a8a790791018e2ac853f13e1018601480510442246443b8379000a0184676803a80c300a4028803500c2088448c82090bba036c1a7869480c317cc02885bd00c200a4110803510ee24641bc800504122d1c0d3805f00ce018c19880d680cf0144909819680c703d446a8f1b0256284a02fc23b132d00d60288029044224641bc863b19da00d2028c06300a200a4001891901ba017c29f89f102b63532031c05100be14fc4f8802901ba000c48c85f3011e018c06282471a99018e06e904c80bf0144152856880a300a406e8639238a00340e880788053000c014404b820e2a22023c1d119a609ca020c1d11f9d00fe6768040800f211c026800719da00fa003c0430006001c023863104ca2abc4f88569033a01440e88603168e26d44ad8a050b9e17242e5820d0095014600381d100be000c3188047008601346168e531e1a02d40418e551fca014418d802507ba0f8c75d8421198e086424b81a902f2046c41280b0800f18c4132805f008e010c2b487b513e2001c00181d100c63c3472990eb1fca014425c842080c7180c2f78b46800f15a44f880b5000d017e31885c080b30da476d404b8662237c39b87310f961cf4825404992da2602023c6311a320622021c017009a18c400180430b1e106481790690fc6120403683aa808718c400b804d19da000c8e2804186f2246403c403f800600e648c8379006b21dc03c4017809a18c400190370082106420b80170b86020c75d80350b123a9c16280671caa1e3a01ac631002e170c0c591d5206e010420c804d0006020c75d820911fa107404d8e5502f200fc0e880350cfa18fc34f819f0332300429d8141007100d60019037007e07445a381790316424c47e8a790c2604d401a853d0a76010c0318fc11a6d010e5a3903700060d8c1e890eb0d4e18fc5bd8047033e10bc070403f8c06010a01ac613006a00e40a6901107b2007201cc8fd0bfa0f2c294853702920f448758d77019a049c6ab826316f62e5c01f81e10e121c14372810b046e03cc6ad8d591b1e016201ac151029614dc80883d50039005e02f818b009201043189037009a005c5c888951d763ffc29b8295029a00bc0f68174802f0104024805f0316091c20c804d05de113c47e8631206e107404d84170702208c103803500721a6c29b804b0cae19c433786a116c636940fa801701fd012e0e8818b168e01a4025868114f205dc07f845b027a01e601d800480d3000c181807900d22b2c0c74069a39e0f5c0ae845a8073000c0268631206e017c0208419083a026c177844f03a201240c5824711fa00e403f83030cf643ac2d68f3300d101fe126868107a2184c3534039968e0134001863f0ce21a840cf804b080202bc2178b130072290202fc04900820bbc22788fd083218c481b841d0136105c02685891d4e0b1444a805f00cf18c46c983d3001d017e8fd8589168e047c0e48c75005e1a7c0cd86a300fe0a6402580ad168e04cc2008649015e0614125803b1902098441a4049809a18c481b804108320bbc227853d112a105c42988230a7a214c1c0818b05de04441238206808318c481b804d000601048fd858909963fac44a8fcb02621c740558049028e051402f84cf079e0edc350811680bf19ec28780a0809318c481b804d0082162444a8feb00063f2c0988f390e3901063189037000601340c588e50082195c75d863f0d421a7c5e685c103a2487c8da82091caa3f942ee866f02f212547da8deb0086067c31885c10cde074410f8bfb029205040ee80c280830134318818b11ca3aec0c581a1009a18c44729037000600840248bcd0b82082472a8fe50bba05e421e80670d02017c04b86a70786444c4618041008705ec08e40418d4e0eb40018b4703a2021c096842f00823b4c75c8ca71db212740be40418d4e010c1ec809f0081010e2178bc3013e30445b98bbd1842306c0218bae813f10bc12a8df91301025e318809f0902184a033cbcd00063f9421e8e55012e0f0c35387db174a019a04bc6310b82062c5e68c7f00063f9421e8e550042013409a8fbd174a019c35384fb07a63c2c4614067831618c45e680250b8231fc181804900063f9421e90371caa05e42ee8209009a0684472809f0d4612040e8809700ce15142a180690d3605240ac40678202019c119814717f5019e00180671565025e0bd809680cf033c03c8acd154e019c51c40498006007c31890370316068402688e5179a17045cf843d041201242ee81a3118603f41d685430ab204745a380cf03a2021c096842f02be348407c8b4b13022b94433891282bf290c59b81a712ee) (ReplayFast.packedGroup 6 0x240008ebb17222d1c53a8175019600bc086801d052a01840c781490c1a1ed45668abd189a0594502400b942e2c9c4b98167163d00260e88009001600342a385ff00220efc17d8001168e000c07881c08023004401583e48023000400183a104520d940e88e42801b0024305400b8012182c1ef83d90012002c353801502923e240cc818c80170f7c1ec81ed03ea064c286400980fe14443158001168e128430688710b82080447e834700120042000c00b001a00a4000860d229d0006005800d005207642de8017062e18e4012831d07660e840498399053a00043f788fd018200fc7608cc71e7e3ac4616802105c2016c00f80370d3e21740fd802b1e3e3d3c7a381b71c2e06e4368403f82f6018c72b40218016003401481d9002e1fbc18b8639004a0c741d983a101260f2c7608cc71e7e3ac47a682e100b6138400f802b1e3e385c0dc80d0803f0f5c5654017801a0e84001801f031e480c00b401f801a0e840058639003e0b4401481d90732000c1b180170a5e0fa426381710fde12d487e817b06e1005e005800d0052007c3508cfb002d007e005800d00521834005800d0c72007c01481d9000229d47fc83a10042187c15b8277043608241cc8003229e35947b790e9096202441d6803f00aa165429b819901a605ba02ac1f11c2100fe005800d0c72007c01481d9000229d47fc83a10042187c6b2914f073212c4048816916e1007e005800d074200a414e8001077e0e94301817b01b2056475d8b91003a043408c81d9055a0adc6db81490c1a331c0db8c05185900663068f38801b000c0058019009a36ac72a803f026a000400f887f1fca4514006805500ae14fc44f814c80af002c00c804d1b56082400f81d100061fbc2ac806680ab002c00c804d1b56000400f887f068e451a01fc00b003201340008dab003e21fc8a383470032002c000801f009a36ac43f9147158e008405980030fde1a7c350800d1caa05e490983eb00d6050409c869b0a8201346d58877009a2b1c4f8860d1c0d008635080790015007e006800b003201340018397077e2e446d58e55070e0272006c00b001a01741b1801e801b002c0d4800d00320004001887f1fca451200fc00b0352003410480190c5640dc026800302421aa49078d5f1bca1cec3fe86030d29006600580010006180c0bd80190086048400f80f905523b6c010820900a90086011817b0c061a541d387f106a62434910890e803f002c00c8043004600040c5863102f6180c01f8ebb06c6239434a83ff161d006600182af002f000c000817b0c061a543f886a9138e0dd4907834d1a363344597400b802e0e8c00585931ed20082005c017001607ac1e18253003e3584692400b8006002c00c800b002e0e8c2c98021a196015a00fc003003302340d9400b802e0e8c00080030032002c317806907821a743508f690c3e06c43a8900309ce3f3400f808b18823282005c0590c060064129801700060204044820900160efc010400b83e2000c00e8065001501667b480168033005c0f8801880570f8c0c7401980b2005c1d180030102006400583e71ac23f340868f6900560224244806f03de465a037c6071d2d01a600b8001000618bc0348019001606547e6865b090e3764353406983e2005a02cc059077e005c0f980691f2248240da4069802e01640f98253017a01a202cc253002e000c00c8059016e01a669280619f4e128a015c2bf011100661d180710056006403781af0359016600b8fcd1f22022c077402182f6008202bc6a91a4a06fc4bf403f877e0e5c0ac4017836a005c1d0860b000618d428d8dc5063e3f8c06f903d00ae01646b083c301f615bc628803e80b3005c305863501be000c1d08dc503da060202bc3bf21ae36dc0728e9c802f000c129818d030e094c0908d0312f228741b484448003005c129818700ae0004301801704a61bc403480030cd6008602c81208003000403480170006094c0908a1d01f2008c4858b1506d20ef2000c0010b3e16740348017000607c4129806100ca00840cd8d2480cb043c7e64061800201840bd86030106005c12986950fe63f7c0f8858d07461674034800300160fb435280651f22021c91881010305021e0d983b71a49020e00b808080c32b1402b400184a6005c000806900c10206001808c80c3000c6928121143a2d4c3148651211e0da42b783ad0412428c0b7400184a601a400b8003000234940908a1d01f21bc41b4802300c2242c1de8b1480c318d41d08db4800301a4030808102ae180c12980170006000450e8979167a03e41b491a50e921fd40bd8694810316342c040618006005c030847c80b3287402c80f880c3015c04080610c7e1a9c1db80ab0f3102060018253002e180c82e817b0002242c50e802306d20e9a030c06904a6005c0018157167625e459e80f91e921d2a02bc2531a4a005e00b85690102015c030816d010601a61cb8068810705ec2ee80170006020c01480010046480c07c8f49074e22cc47684a5120d020e00b85dd02f6000c1538370810301fc306805680ff00a40264057802e27c4301805680f30d1c1f4405780f200a4784800300ae1bec758807f07ae0354786407f82063b9202bc3a100ad01e6030816d002e000c003920f0d52271c48883690ab9018600186370c560034301817b041201841b186950fe6)) (q (ReplayFast.packedGroup 6 0x4030880300b1003e00b80030242002401b80110bea007a006c009006e005c0018121003a012a004c003039e001c001806b02420034004801700ce17a4033800302420e8431780050082194c01d80f5002a0fa418180270e6e1c64010800e804f00148148021841236aa00ac3a106f60eb41eb80150e7e3f7c3a390291fe60082006c01700220ccc0068066802f009c07c805b000600140358129009a083400b803d14b21cdc39690150052015a00bc0050606005c032402781f201040038027077e001403d804680530014013806b008d009e01383bf000d009e1ce8007176a005c1c68013056640da000c589000100960e88862803f0744173401d83a209a200ac1d117c1003e0e88270801b07448274007951e001600280310c16001a002c025001e00a46c8824903a2037401d8004800f009400680070c6a19f40978003007208bc00a80130a6e30a474b400d8026010c003812f000600ac21f8e97001a009c7308f970d461a7c5c684f4801b007c06083ff0026010c00e8007025e00dc092802d0cfa225431f800c805b1a643198f97128a1822015c007025e049406386570d0619f434b802b0f0a2e4475d8175005e2e32015c003027e380200fc0070332007200ac4670039001e0038249002a1a644474015a316001e00a839b0c6a001c00990a114f1005600a80030026010c0154015800e0f1c33986a7017202cc06281c7072a2e44022400d80ce00442f185a7000616c46c280490f86085c39d8a7d115e018a003c007019219641e286a70b42009c30240078006007c889801d001a00b40038635007208bc0198d770cfe039c31f9225002a09dc1048067006e00442f1832c806741e4886800f0d4d00b681e907301da400a006c3bf001a32ac6db402b84520942003c125003e007488984fd00ce00dc00380110092374c2328a98803f01cc038801f043900960018025005600e4018402580060044012866b005200b2012c01100ce009439b87bf09b24602012c01100ce168c001802500be014c02a81d10bca0cdc2d990190f721cf43e2805d06c2154c3134025802207441089029007d006e217801c801f00940148635073600cc0099059001e0f1c5db8c1d009e0b34169833d22a6006c06e8122809f0e6c31a8ea700062edc1cd804e801f003c028404f81760e4a019c003009e00941cd803305620e2c0d685910025013e00e8029051600e4019891905620e2c012804f01ba01a430580a2809f17ec008403380660e6c60e8012806700cc1cd86351d4e004a019c28b006e000c01c80110b4a007413b839b005218d40008a9923da101c01987d300ee1edc03640338b4a11c48f68407085100960e68025009e00a40198b010025013e01481cd2336009603780290e2601d40e680290c6a0e6c672806f18fa07dc88780e3004a0b44790820904ee000c01b863500720044084804f0d0101d60e6802901d607dc037cbb7002500a6009831f005218d4344806f00ea0e8418f80290c6a0efc60e860b01ee35dc62880e7188501d61d0802919e21522037c3a1183a35840fa831f005218d423c406d82260b52008c0111681002e008800a80bf004402f406b8022041201dc011007501a6008808480cf00445a34065802202fa031c011142d01860088b1c80bb00444e6405b80222b9202cc0111225015e008891e80ab00444cd40538022265a026c0111311012e0088980808f00445a640418022289201fc01113d900f60088a2c806f00445a5403582da0002012c1cd1912179a00fc3bf0721005634b83148017002c4e64011803e004c00880430022000c00a401182aa0092000c001150a1aac598400196621aa40008037006a2ccc0088a1a806f000459c8029006100d6001800113a100ce07481f6803b2afc00e818d00563cc2018c043002500b610a8d84804b00044d04021824242dc07c401f80022a3a00ec00119d9004e009807d0002268c009800119da00ac5474017801a36da00ac00f007200d403a4013800604845a389f1002a00843308025163a28940b0898100262b9401680f900a600745a590470c82169c6918b308027000c0098a250be6005c00f402d963a000c0098b47144a05844c083310cc2121401d86ad151e0e84049802d1f621e7439d833b04120762016ca8f15ca2604512833100260ffc206840502c6082419d8531008e1cc448987f703ce1cf40f88c7100820cbc0a140259a02008600a8021161a0094015c651009a37840154025968e284c11d800300722c2c4b780070b4e29642ee87370e0647e2010cb4d002a2d1c4f88003004200ac01c80070bba00940e8802d148225cc592835b014e04ec04a8305061a19145d4402d86621474016894714a60e7c52c402d8a3a08ec016895b130e10bc2d387eb0f8e175a016c51d04760744198820d1b760c2c29887370e621c6439e902704e201042d38303075a24742978a9c804b285c01289ec805701340078074804b074451580390b4e24fc22f87311b7500865128015006a013409281d1002a00d44f88003004200c400f80150c62000c79380350ad2013403680a9004a0efc1cb8032804b2d1c001837901ea053c63e8246804327c4013801f9226012c598401d8cc200f41df802c802f06ec01e401596822894008c17f168d00361df800d072e0052006c3bf243a0e5c0fa81f122f6) (q (ReplayFast.packedGroup 2 0x4dc00980050bfe181c000858f199219ac11481bd00ce00440bf803d00ce00442d180010026163c664813703a200940808af3087a393400d800a800300140238007001a003c00b8009006e016c0338061073219042d38001004618e400181210666147422f87c90e621f4c70f81cf006a3f2402c40019f4a) (ReplayFast.packedGroup 0 0x380030026001400c80008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32781 : (runProg 6 (evenMask 217) (s32781,get4 s32781 0) p32781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h48 h64 h68 h76 h84 h100 h112 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32781 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z5444 u91 91) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1713,(R Z6843 u68 68),Z1713,Z1713⟩,⟨(R u20 Z2685 20),Z7445,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z267,Z4628,Z267,Z267⟩,⟨Z1046,(R Z5621 u107 107),Z1046,Z1046⟩,⟨Z1903,Z6946,Z1903,Z1903⟩,⟨(R Z2928 u128 128),Z7593,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z440,Z5017,Z440,Z440⟩,⟨Z1177,Z5775,Z1177,Z1177⟩,⟨Z2043,Z7094,Z2043,Z2043⟩,⟨Z3456,Z7751,Z3456,Z3456⟩⟩,⟨⟨Z654,(R (R (R Z5296 u48 48) u112 112) u124 124),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6733 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7250,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4112,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R (R (R Z5490 u48 48) u91 91) u112 112),Z908,Z908⟩,⟨(R Z1760 u100 100),(R Z6866 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2767 u113 113) u125 125),Z7493,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4694 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R (R (R Z5656 u48 48) u100 100) u112 112),Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),Z6973,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 (R u123 Z3255 123) 127),Z7614,(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5193 u91 91),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1224,(R (R Z5808 u107 107) u115 115),Z1224,Z1224⟩,⟨(R u57 Z2093 57),Z7122,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3522,Z7798,Z3522,Z3522⟩⟩,⟨⟨Z693,Z5346,Z693,Z693⟩,⟨(R u126 Z1541 126),(R Z6753 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7293,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5557 u107 107) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1819,Z6891,Z1819,Z1819⟩,⟨Z2826,Z7527,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4945 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1115,(R (R Z5693 u100 100) u115 115),Z1115,Z1115⟩,⟨Z1966,Z7018,Z1966,Z1966⟩,⟨Z3352,Z7683,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z582 76),Z5225,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5841 u48 48) u112 112) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7154,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3575,Z7832,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),(R Z5373 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1588 127),(R Z6793 u68 68),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7331,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4496 u100 100) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z5596 u100 100) u124 124),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1835,Z6921,Z1835,Z1835⟩,⟨Z2878,Z7573,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R Z4982 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z5734 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z7063,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3412,Z7723,Z3412,Z3412⟩⟩,⟨⟨Z621,(R Z5266 u124 124),Z621,Z621⟩,⟨(R Z1365 u59 59),(R Z6715 u68 68),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z2256,Z7181,Z2256,Z2256⟩,Z3642⟩,⟨⟨(R Z779 u12 12),(R Z5408 u115 115),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1646,(R Z6816 u68 68),Z1646,Z1646⟩,⟨Z2668,Z7379,Z2668,Z2668⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3899,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5462 u91 91) u124 124),Z864,Z864⟩,⟨Z1726,(R Z6848 u68 68),Z1726,Z1726⟩,⟨(R (R (R Z2715 u84 84) u100 100) u115 115),Z7457,(R (R (R Z2715 u84 84) u100 100) u115 115),(R (R (R Z2715 u84 84) u100 100) u115 115)⟩⟩,⟨⟨Z284,(R (R Z4651 u48 48) u112 112),Z284,Z284⟩,⟨Z1054,(R (R Z5632 u48 48) u112 112),Z1054,Z1054⟩,⟨Z1911,Z6952,Z1911,Z1911⟩,⟨(R u57 Z2946 57),Z7597,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5027 u107 107) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1191,(R (R Z5781 u115 115) u124 124),Z1191,Z1191⟩,⟨(R Z2054 u48 48),Z7099,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3471,Z7759,Z3471,Z3471⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5310 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1481,(R Z6738 u68 68),Z1481,Z1481⟩,⟨(R u126 Z2380 126),Z7261,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4228 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z912 u84 84),(R (R (R Z5501 u91 91) u115 115) u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1764 u100 100),(R Z6874 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2800 126),Z7501,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4716 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5665 u48 48) u100 100) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1951,Z6990,Z1951,Z1951⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7622,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z491,Z5198,Z491,Z491⟩,⟨(R Z1231 u84 84),(R (R Z5817 u48 48) u112 112),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2136,Z7130,Z2136,Z2136⟩,⟨Z3528,Z7806,Z3528,Z3528⟩⟩,⟨⟨Z700,(R Z5353 u100 100),Z700,Z700⟩,⟨(R u126 Z1546 126),(R Z6764 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),Z7298,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4360 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5568 u48 48) u112 112),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1823,Z6895,Z1823,Z1823⟩,⟨Z2848,Z7547,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),(R Z4953 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1121,Z1121⟩,⟨Z1972,Z7040,Z1972,Z1972⟩,⟨Z3372,Z7695,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z591 76),Z5236,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1331,(R (R Z5847 u48 48) u112 112),Z1331,Z1331⟩,⟨Z2191,Z7161,Z2191,Z2191⟩,⟨Z3593,Z7845,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),Z5379,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u91 91),(R Z6797 u68 68),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2616,Z7337,Z2616,Z2616⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4528 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z987 20),(R Z5603 u115 115),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1839,Z6925,Z1839,Z1839⟩,⟨Z2888,Z7578,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z368 71),Z4987,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5744 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z7070,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3422,Z7734,Z3422,Z3422⟩⟩,⟨⟨Z632,Z5271,Z632,Z632⟩,⟨Z1398,(R Z6719 u68 68),Z1398,Z1398⟩,⟨(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124),Z7203,(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124)⟩,Z3649⟩,⟨⟨(R u76 Z785 76),(R Z5421 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1656 u128 128),(R Z6825 u68 68),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u20 Z2673 20),Z7404,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4064 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R Z5469 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1735,(R Z6856 u68 68),Z1735,Z1735⟩,⟨Z2719,Z7470,Z2719,Z2719⟩⟩,⟨⟨Z293,(R (R Z4660 u48 48) u112 112),Z293,Z293⟩,⟨Z1067,(R (R (R Z5636 u48 48) u112 112) u124 124),Z1067,Z1067⟩,⟨Z1921,Z6962,Z1921,Z1921⟩,⟨(R u64 Z3089 64),Z7602,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5039 u48 48) u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1197,(R Z5793 u107 107),Z1197,Z1197⟩,⟨(R (R Z2077 u100 100) u112 112),Z7103,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3501,Z7766,Z3501,Z3501⟩⟩,⟨⟨Z681,(R (R Z5318 u91 91) u107 107),Z681,Z681⟩,⟨(R Z1497 u125 125),(R Z6742 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2393 126),Z7273,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4272,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u84 84),(R Z5519 u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1787,(R Z6883 u68 68),Z1787,Z1787⟩,⟨(R u126 Z2809 126),Z7512,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4927,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R (R (R Z5675 u100 100) u107 107) u115 115),Z1105,Z1105⟩,⟨Z1955,Z6995,Z1955,Z1955⟩,⟨Z3319,Z7628,Z3319,Z3319⟩⟩,⟨⟨(R Z518 u12 12),(R Z5203 u115 115),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1239 57),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7138,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3563,Z7817,Z3563,Z3563⟩⟩,⟨⟨Z704,(R (R Z5358 u100 100) u115 115),Z704,Z704⟩,⟨Z1564,(R Z6779 u68 68),Z1564,Z1564⟩,⟨(R (R Z2581 u54 54) u58 58),Z7303,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4396 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z974 20),(R (R Z5579 u115 115) u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1827,Z6899,Z1827,Z1827⟩,⟨(R u127 Z2853 127),Z7557,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1126,Z5713,Z1126,Z1126⟩,⟨Z1977,Z7054,Z1977,Z1977⟩,⟨Z3378,Z7702,Z3378,Z3378⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5241,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5855 u115 115) u124 124),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2198,Z7166,Z2198,Z2198⟩,Z3609⟩,⟨⟨(R u71 Z742 71),(R Z5395 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,(R Z6806 u68 68),Z1633,Z1633⟩,⟨Z2632,Z7353,Z2632,Z2632⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4562 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z992 20),Z5609,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1879,Z6933,Z1879,Z1879⟩,⟨Z2911,Z7584,Z2911,Z2911⟩⟩,⟨⟨Z387,(R (R Z5000 u100 100) u124 124),Z387,Z387⟩,⟨(R u71 Z1163 71),(R (R Z5759 u107 107) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z7074,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3428,Z7742,Z3428,Z3428⟩⟩,⟨⟨Z644,(R (R (R Z5278 u48 48) u107 107) u112 112),Z644,Z644⟩,⟨Z1407,(R Z6723 u68 68),Z1407,Z1407⟩,⟨(R (R Z2318 u46 46) u61 61),Z7215,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R u76 Z796 76),(R Z5433 u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),(R Z6831 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z7414,Z2677,Z2677⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4093 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,(R (R (R Z5481 u48 48) u91 91) u112 112),Z895,Z895⟩,⟨Z1755,(R Z6861 u68 68),Z1755,Z1755⟩,⟨(R (R Z2744 u54 54) u61 61),Z7489,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R (R (R Z4667 u48 48) u112 112) u124 124),Z297,Z297⟩,⟨Z1074,(R Z5643 u115 115),Z1074,Z1074⟩,⟨Z1925,Z6967,Z1925,Z1925⟩,⟨(R u126 Z3208 126),Z7607,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z5047 u115 115),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1212,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1212,Z1212⟩,⟨(R (R Z2081 u100 100) u112 112),Z7116,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3512,Z7777,Z3512,Z3512⟩⟩,⟨⟨Z685,(R (R Z5333 u48 48) u112 112),Z685,Z685⟩,⟨(R u126 Z1533 126),(R Z6747 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7277,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4292,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z924 20),(R (R Z5530 u100 100) u124 124),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6887,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2816 126),Z7520,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4940 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1109,(R (R (R (R Z5688 u48 48) u100 100) u112 112) u115 115),Z1109,Z1109⟩,⟨Z1961,Z7012,Z1961,Z1961⟩,⟨Z3326,Z7636,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5210 u91 91) u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1288,(R Z5835 u124 124),Z1288,Z1288⟩,⟨Z2175,Z7148,Z2175,Z2175⟩,⟨Z3569,Z7823,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R Z5364 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u63 63),(R Z6783 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7322,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4443 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z978 20),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1831,Z6910,Z1831,Z1831⟩,⟨(R u127 Z2860 127),Z7568,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4977 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5723 u107 107) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z7058,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3385,Z7712,Z3385,Z3385⟩⟩,⟨⟨Z602,(R (R Z5253 u100 100) u115 115),Z602,Z602⟩,⟨Z1349,(R (R Z5864 u115 115) u124 124),Z1349,Z1349⟩,⟨Z2242,Z7175,Z2242,Z2242⟩,Z3620⟩,⟨⟨(R u71 Z749 71),(R (R Z5400 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R Z6810 u68 68),Z1638,Z1638⟩,⟨(R Z2638 u59 59),Z7366,(R Z2638 u59 59),(R Z2638 u59 59)⟩,Z3822⟩⟩,⟨⟨⟨Z262,(R (R Z4602 u107 107) u115 115),Z262,Z262⟩,⟨Z1032,Z5613,Z1032,Z1032⟩,⟨Z1897,Z6938,Z1897,Z1897⟩,⟨Z2920,Z7589,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z415 65),Z5013,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5769 u48 48) u112 112) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z7082,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3445,Z7747,Z3445,Z3445⟩⟩,⟨⟨Z650,(R (R Z5292 u48 48) u112 112),Z650,Z650⟩,⟨(R (R (R Z1442 u84 84) u91 91) u124 124),(R Z6727 u68 68),(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R (R Z1442 u84 84) u91 91) u124 124)⟩,⟨Z2325,Z7223,Z2325,Z2325⟩,Z3670⟩,⟨⟨Z811,(R (R Z5438 u91 91) u115 115),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z6837 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2681 20),Z7427,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5447 u48 48) u91 91) u100 100) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1714,(R Z6844 u68 68),Z1714,Z1714⟩,⟨(R u20 Z2686 20),Z7446,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z268,Z4640,Z268,Z268⟩,⟨Z1049,(R (R Z5623 u107 107) u124 124),Z1049,Z1049⟩,⟨Z1905,Z6947,Z1905,Z1905⟩,⟨(R Z2929 u128 128),Z7594,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z446,(R Z5019 u124 124),Z446,Z446⟩,⟨Z1182,(R Z5777 u124 124),Z1182,Z1182⟩,⟨Z2049,Z7095,Z2049,Z2049⟩,⟨Z3458,Z7752,Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z5301 u124 124),Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6734 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z7253,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4116 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R (R (R Z5491 u48 48) u91 91) u112 112),Z909,Z909⟩,⟨(R Z1761 u100 100),(R Z6867 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2769 u125 125),Z7494,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4700 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R (R Z5658 u100 100) u115 115),Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),Z6976,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 (R u123 Z3256 123) 127),Z7616,(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩⟩,⟨⟨Z483,Z5194,Z483,Z483⟩,⟨Z1228,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1228,Z1228⟩,⟨(R u57 Z2095 57),Z7123,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3524,Z7799,Z3524,Z3524⟩⟩,⟨⟨Z695,(R Z5347 u115 115),Z695,Z695⟩,⟨(R u126 Z1542 126),(R Z6754 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z7294,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5564 u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1820,Z6892,Z1820,Z1820⟩,⟨Z2832,Z7529,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z329 71),Z4948,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1116,(R Z5694 u100 100),Z1116,Z1116⟩,⟨Z1968,Z7020,Z1968,Z1968⟩,⟨Z3353,Z7689,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5228 u48 48) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1325,(R (R (R Z5843 u48 48) u112 112) u115 115),Z1325,Z1325⟩,⟨(R (R Z2186 u105 105) u122 122),Z7156,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3579,Z7838,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5375 u48 48) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1589 127),(R Z6794 u68 68),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7332,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3783⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4500 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z983 20),Z5598,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1836,Z6922,Z1836,Z1836⟩,⟨Z2884,Z7574,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4984 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R (R Z5735 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z7064,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3413,Z7725,Z3413,Z3413⟩⟩,⟨⟨Z625,(R Z5268 u107 107),Z625,Z625⟩,⟨Z1394,(R Z6716 u68 68),Z1394,Z1394⟩,⟨(R (R Z2264 u12 12) u48 48),Z7193,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3644⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5413 u124 124),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1649,(R Z6818 u68 68),Z1649,Z1649⟩,⟨Z2669,Z7398,Z2669,Z2669⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3939 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z866 20),(R (R Z5464 u91 91) u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1729,(R Z6849 u68 68),Z1729,Z1729⟩,⟨(R (R (R (R Z2716 u84 84) u100 100) u115 115) u124 124),Z7461,(R (R (R (R Z2716 u84 84) u100 100) u115 115) u124 124),(R (R (R (R Z2716 u84 84) u100 100) u115 115) u124 124)⟩⟩,⟨⟨Z287,(R (R Z4652 u48 48) u112 112),Z287,Z287⟩,⟨Z1058,(R (R (R Z5633 u48 48) u112 112) u115 115),Z1058,Z1058⟩,⟨Z1914,Z6959,Z1914,Z1914⟩,⟨(R u57 Z2947 57),Z7598,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5036 u48 48) u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u20 Z1193 20),(R Z5784 u124 124),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2055 u48 48),Z7100,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3472,Z7761,Z3472,Z3472⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5313 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,(R Z6739 u68 68),Z1487,Z1487⟩,⟨(R u126 Z2382 126),Z7265,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4238,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R (R Z5504 u91 91) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1765,(R Z6876 u68 68),Z1765,Z1765⟩,⟨(R u126 Z2803 126),Z7503,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4724 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5666 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1952,Z6992,Z1952,Z1952⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7623,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z512,(R Z5199 u107 107),Z512,Z512⟩,⟨Z1232,(R (R (R Z5818 u48 48) u112 112) u115 115),Z1232,Z1232⟩,⟨Z2138,Z7132,Z2138,Z2138⟩,⟨Z3530,Z7808,Z3530,Z3530⟩⟩,⟨⟨Z701,(R (R Z5354 u100 100) u107 107),Z701,Z701⟩,⟨Z1547,(R Z6767 u68 68),Z1547,Z1547⟩,⟨Z2560,Z7299,Z2560,Z2560⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4364 u91 91) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z971 20),(R (R Z5569 u48 48) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1824,Z6896,Z1824,Z1824⟩,⟨(R Z2849 u63 63),Z7548,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4954 u91 91) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1123,(R Z5702 u100 100),Z1123,Z1123⟩,⟨Z1973,Z7046,Z1973,Z1973⟩,⟨Z3373,Z7697,Z3373,Z3373⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5237,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R (R Z5848 u48 48) u112 112) u124 124),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2193,Z7162,Z2193,Z2193⟩,⟨Z3594,Z7848,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z6799 u68 68),Z1606,Z1606⟩,⟨Z2619,Z7338,Z2619,Z2619⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4540,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z988 20),Z5604,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1871,Z6927,Z1871,Z1871⟩,⟨Z2897,Z7579,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z369 71),(R Z4989 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R (R Z5745 u115 115) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z7071,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3424,Z7737,Z3424,Z3424⟩⟩,⟨⟨Z635,(R Z5272 u115 115),Z635,Z635⟩,⟨(R u20 Z1399 20),(R Z6720 u68 68),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2295,Z7204,Z2295,Z2295⟩,Z3651⟩,⟨⟨Z787,(R (R (R Z5424 u48 48) u91 91) u112 112),Z787,Z787⟩,⟨(R Z1657 u128 128),(R Z6827 u68 68),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2674,Z7411,Z2674,Z2674⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4080,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z878 20),(R (R Z5471 u91 91) u124 124),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1743,(R Z6857 u68 68),Z1743,Z1743⟩,⟨Z2735,Z7472,Z2735,Z2735⟩⟩,⟨⟨Z294,(R (R Z4663 u48 48) u112 112),Z294,Z294⟩,⟨Z1070,(R Z5638 u115 115),Z1070,Z1070⟩,⟨Z1922,Z6963,Z1922,Z1922⟩,⟨(R u64 Z3090 64),Z7603,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z472,(R (R (R Z5040 u48 48) u112 112) u124 124),Z472,Z472⟩,⟨(R u20 Z1200 20),(R (R Z5794 u107 107) u124 124),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7105,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3503,Z7768,Z3503,Z3503⟩⟩,⟨⟨Z682,(R (R (R Z5320 u48 48) u91 91) u112 112),Z682,Z682⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z6743 u68 68),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u126 Z2394 126),Z7274,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4279 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z919 20),(R Z5521 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1788,Z6884,Z1788,Z1788⟩,⟨(R u126 Z2812 126),Z7513,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4930 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,(R (R (R Z5680 u48 48) u100 100) u112 112),Z1106,Z1106⟩,⟨Z1957,Z6999,Z1957,Z1957⟩,⟨Z3321,Z7629,Z3321,Z3321⟩⟩,⟨⟨Z519,Z5204,Z519,Z519⟩,⟨(R u57 Z1242 57),(R Z5826 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7141,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3564,Z7819,Z3564,Z3564⟩⟩,⟨⟨Z705,(R Z5359 u100 100),Z705,Z705⟩,⟨Z1574,(R Z6780 u68 68),Z1574,Z1574⟩,⟨(R (R Z2582 u54 54) u58 58),Z7308,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4408,Z88,Z88⟩,⟨(R u20 Z975 20),(R Z5582 u124 124),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1828,Z6900,Z1828,Z1828⟩,⟨Z2854,Z7562,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z337 7),(R Z4962 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,(R Z5715 u124 124),Z1127,Z1127⟩,⟨(R u7 Z1981 7),Z7055,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3380,Z7705,Z3380,Z3380⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5243,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1340 u122 122),Z5857,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2204,Z7168,Z2204,Z2204⟩,Z3610⟩,⟨⟨(R u71 Z745 71),(R (R Z5397 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,(R Z6807 u68 68),Z1634,Z1634⟩,⟨(R Z2634 u59 59),Z7355,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4564 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z994 20),(R (R Z5610 u48 48) u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1893,Z6934,Z1893,Z1893⟩,⟨Z2914,Z7586,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z389 1),Z5008,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R (R Z5761 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z7075,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3430,Z7743,Z3430,Z3430⟩⟩,⟨⟨Z646,(R (R Z5283 u107 107) u124 124),Z646,Z646⟩,⟨(R u20 Z1409 20),(R Z6724 u68 68),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7216,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z798,(R (R Z5434 u91 91) u107 107),Z798,Z798⟩,⟨(R u1 Z1666 1),(R Z6832 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,Z7416,Z2678,Z2678⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4094 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R Z5486 u91 91) u124 124),Z897,Z897⟩,⟨Z1756,(R Z6863 u68 68),Z1756,Z1756⟩,⟨Z2755,Z7490,Z2755,Z2755⟩⟩,⟨⟨Z298,(R (R (R Z4668 u48 48) u112 112) u124 124),Z298,Z298⟩,⟨Z1075,(R (R Z5645 u115 115) u124 124),Z1075,Z1075⟩,⟨Z1928,Z6969,Z1928,Z1928⟩,⟨(R u126 Z3209 126),Z7608,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5049 u115 115) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1217,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1217,Z1217⟩,⟨(R (R Z2082 u100 100) u112 112),Z7118,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3517,Z7780,Z3517,Z3517⟩⟩,⟨⟨Z686,(R Z5338 u124 124),Z686,Z686⟩,⟨(R u126 Z1535 126),(R Z6750 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7280,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z926 20),(R Z5540 u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6888,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 Z2818 126),Z7523,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4941,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1110,(R (R (R Z5689 u48 48) u100 100) u112 112),Z1110,Z1110⟩,⟨Z1962,Z7014,Z1962,Z1962⟩,⟨Z3328,Z7665,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5213 u91 91) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5838 u48 48) u112 112) u115 115),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,Z7150,Z2177,Z2177⟩,⟨Z3570,Z7825,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5366 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,(R Z6784 u68 68),Z1581,Z1581⟩,⟨Z2599,Z7325,Z2599,Z2599⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4444 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z979 20),(R (R Z5593 u100 100) u115 115),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1832,Z6918,Z1832,Z1832⟩,⟨(R u127 Z2865 127),Z7569,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4979 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R Z5725 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z7059,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3386,Z7713,Z3386,Z3386⟩⟩,⟨⟨Z605,(R (R Z5256 u100 100) u124 124),Z605,Z605⟩,⟨Z1358,(R (R Z5866 u115 115) u124 124),Z1358,Z1358⟩,⟨Z2244,Z7176,Z2244,Z2244⟩,Z3633⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5401 u48 48) u112 112) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,(R Z6811 u68 68),Z1640,Z1640⟩,⟨(R Z2639 u59 59),Z7370,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3823⟩⟩,⟨⟨⟨Z263,(R (R Z4616 u107 107) u124 124),Z263,Z263⟩,⟨Z1038,(R Z5615 u124 124),Z1038,Z1038⟩,⟨Z1899,Z6939,Z1899,Z1899⟩,⟨Z2923,Z7590,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5014 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R (R Z5770 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,Z7084,Z2024,Z2024⟩,⟨Z3446,Z7748,Z3446,Z3446⟩⟩,⟨⟨Z651,(R (R (R Z5293 u48 48) u112 112) u115 115),Z651,Z651⟩,⟨Z1447,(R Z6729 u68 68),Z1447,Z1447⟩,⟨Z2330,Z7225,Z2330,Z2330⟩,Z3671⟩,⟨⟨(R u1 Z814 1),(R Z5439 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z6840 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2682 20),Z7437,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R Z6846 u68 68),Z1723,Z1723⟩,⟨(R (R (R Z2713 u100 100) u115 115) u124 124),Z7451,(R (R (R Z2713 u100 100) u115 115) u124 124),(R (R (R Z2713 u100 100) u115 115) u124 124)⟩⟩,⟨⟨Z269,(R Z4644 u124 124),Z269,Z269⟩,⟨Z1051,(R (R Z5625 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1908,Z6948,Z1908,Z1908⟩,⟨(R Z2930 u128 128),Z7595,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z457,(R Z5021 u107 107),Z457,Z457⟩,⟨(R u20 Z1183 20),(R Z5779 u115 115),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2052 u48 48),Z7096,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3469,Z7753,Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z5305 u115 115) u124 124),Z663,Z663⟩,⟨Z1475,(R Z6735 u68 68),Z1475,Z1475⟩,⟨(R (R Z2346 u105 105) u125 125),Z7255,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4226 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R (R (R (R Z5492 u48 48) u91 91) u112 112) u124 124),Z910,Z910⟩,⟨(R Z1762 u100 100),(R Z6869 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2770 u113 113) u125 125),Z7497,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4704 u115 115) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z5659 u100 100),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z6982,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z3257 127),Z7619,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z485,Z5195,Z485,Z485⟩,⟨(R Z1229 u84 84),(R (R Z5812 u107 107) u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2100 57),Z7126,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3525,Z7801,Z3525,Z3525⟩⟩,⟨⟨Z696,Z5348,Z696,Z696⟩,⟨(R u126 Z1544 126),(R Z6757 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z7295,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z5566 u48 48) u112 112),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1821,Z6893,Z1821,Z1821⟩,⟨Z2837,Z7530,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z330 71),(R Z4950 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,(R (R Z5696 u100 100) u124 124),Z1118,Z1118⟩,⟨Z1969,Z7023,Z1969,Z1969⟩,⟨Z3355,Z7690,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z585 76),Z5232,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1326,(R (R (R Z5844 u48 48) u112 112) u115 115),Z1326,Z1326⟩,⟨(R (R Z2187 u105 105) u122 122),Z7157,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3589,Z7842,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R Z5377 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1594 127),(R Z6795 u68 68),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7333,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3784⟩⟩,⟨⟨⟨Z194,(R Z4504 u100 100),Z194,Z194⟩,⟨(R u20 Z984 20),(R (R Z5601 u48 48) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1837,Z6923,Z1837,Z1837⟩,⟨Z2885,Z7576,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z363 71),Z4985,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5736 u48 48) u112 112) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z7068,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3415,Z7728,Z3415,Z3415⟩⟩,⟨⟨Z628,Z5269,Z628,Z628⟩,⟨Z1395,(R Z6717 u68 68),Z1395,Z1395⟩,⟨(R Z2266 u12 12),Z7195,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3645⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5415 u124 124),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1654 u128 128),(R Z6819 u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2670 20),Z7399,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3947 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z875 20),(R (R (R Z5466 u48 48) u91 91) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1730,(R Z6851 u68 68),Z1730,Z1730⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124),Z7466,(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124)⟩⟩,⟨⟨Z288,(R (R (R Z4654 u48 48) u112 112) u115 115),Z288,Z288⟩,⟨Z1060,(R (R Z5634 u48 48) u112 112),Z1060,Z1060⟩,⟨Z1919,Z6960,Z1919,Z1919⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7600,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5037 u48 48) u112 112) u115 115),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u20 Z1194 20),(R Z5786 u124 124),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2059,Z7101,Z2059,Z2059⟩,⟨Z3475,Z7764,Z3475,Z3475⟩⟩,⟨⟨Z679,(R (R Z5315 u91 91) u100 100),Z679,Z679⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z6740 u68 68),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u126 Z2384 126),Z7268,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z914 u84 84),(R (R Z5506 u91 91) u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1768,(R Z6879 u68 68),Z1768,Z1768⟩,⟨(R u126 Z2806 126),Z7506,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4922 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R (R Z5670 u100 100) u124 124),Z1103,Z1103⟩,⟨Z1953,Z6993,Z1953,Z1953⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7625,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z514 u12 12),Z5200,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1233 u84 84),(R (R Z5819 u48 48) u112 112),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2151,Z7133,Z2151,Z2151⟩,⟨Z3531,Z7810,Z3531,Z3531⟩⟩,⟨⟨Z702,(R (R (R Z5356 u48 48) u100 100) u112 112),Z702,Z702⟩,⟨Z1553,(R Z6769 u68 68),Z1553,Z1553⟩,⟨Z2563,Z7300,Z2563,Z2563⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4393 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z972 20),(R (R (R Z5570 u48 48) u112 112) u124 124),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1825,Z6897,Z1825,Z1825⟩,⟨(R Z2850 u63 63),Z7550,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z334,(R Z4955 u91 91),Z334,Z334⟩,⟨Z1124,(R (R Z5703 u100 100) u124 124),Z1124,Z1124⟩,⟨Z1975,Z7048,Z1975,Z1975⟩,⟨Z3375,Z7698,Z3375,Z3375⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5238 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R Z5850 u48 48) u112 112) u124 124),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2194,Z7163,Z2194,Z2194⟩,⟨Z3595,Z7849,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5388 u107 107) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R Z6802 u68 68),Z1614,Z1614⟩,⟨Z2620,Z7339,Z2620,Z2620⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4548 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z989 20),(R Z5606 u124 124),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1874,Z6928,Z1874,Z1874⟩,⟨Z2908,Z7581,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5748 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z7072,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3425,Z7739,Z3425,Z3425⟩⟩,⟨⟨Z637,Z5273,Z637,Z637⟩,⟨Z1401,(R Z6721 u68 68),Z1401,Z1401⟩,⟨Z2310,Z7207,Z2310,Z2310⟩,Z3656⟩,⟨⟨(R u76 Z790 76),(R (R Z5429 u91 91) u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1658 u128 128),(R Z6829 u68 68),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u20 Z2675 20),Z7412,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),(R (R (R (R Z5474 u48 48) u91 91) u107 107) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1744,(R Z6858 u68 68),Z1744,Z1744⟩,⟨(R (R Z2740 u54 54) u61 61),Z7479,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R (R Z4664 u48 48) u112 112),Z295,Z295⟩,⟨Z1072,Z5639,Z1072,Z1072⟩,⟨Z1923,Z6964,Z1923,Z1923⟩,⟨(R (R Z3095 u58 58) u59 59),Z7604,(R (R Z3095 u58 58) u59 59),(R (R Z3095 u58 58) u59 59)⟩⟩,⟨⟨Z476,Z5043,Z476,Z476⟩,⟨(R u20 Z1201 20),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2079 u100 100),Z7106,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3505,Z7769,Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z5321 u91 91),Z683,Z683⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6744 u68 68),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2396 u112 112),Z7275,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4284,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z921 20),(R (R (R Z5525 u48 48) u100 100) u112 112),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1790,Z6885,Z1790,Z1790⟩,⟨(R u126 Z2813 126),Z7515,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4933,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,(R (R Z5685 u100 100) u124 124),Z1107,Z1107⟩,⟨Z1959,Z7005,Z1959,Z1959⟩,⟨Z3323,Z7630,Z3323,Z3323⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5205,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u57 Z1245 57),(R (R Z5830 u115 115) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7145,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3566,Z7821,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5361 u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u63 63),(R Z6781 u68 68),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2584 u58 58),Z7309,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),(R Z5584 u124 124),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1829,Z6905,Z1829,Z1829⟩,⟨Z2855,Z7563,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4964 u91 91) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1128,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1128,Z1128⟩,⟨(R u7 Z1984 7),Z7056,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3382,Z7707,Z3382,Z3382⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5245 u124 124),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1346,(R Z5858 u124 124),Z1346,Z1346⟩,⟨Z2207,Z7172,Z2207,Z2207⟩,Z3611⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5398 u48 48) u112 112) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,(R Z6808 u68 68),Z1635,Z1635⟩,⟨(R Z2635 u59 59),Z7357,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4582 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z995 20),Z5611,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1894,Z6936,Z1894,Z1894⟩,⟨Z2916,Z7587,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z392 1),(R Z5010 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5766 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z7077,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3441,Z7744,Z3441,Z3441⟩⟩,⟨⟨Z647,(R (R Z5285 u48 48) u112 112),Z647,Z647⟩,⟨(R u20 Z1412 20),(R Z6725 u68 68),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7217,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3666⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5436 u48 48) u91 91) u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1672 1),(R Z6834 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2679 20),Z7421,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4096 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R (R (R Z5488 u48 48) u91 91) u112 112),Z899,Z899⟩,⟨Z1758,(R Z6864 u68 68),Z1758,Z1758⟩,⟨Z2761,Z7491,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z302 7),Z4680,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R Z5648 u124 124),Z1076,Z1076⟩,⟨Z1931,Z6970,Z1931,Z1931⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7612,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5052 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1222,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z7120,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3519,Z7787,Z3519,Z3519⟩⟩,⟨⟨Z687,Z5341,Z687,Z687⟩,⟨(R u126 Z1536 126),(R Z6751 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2441 127),Z7283,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4308 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z5544 u48 48) u112 112),Z935,Z935⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6889,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2821,Z7524,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z326 71),Z4942,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1113,(R (R (R Z5690 u48 48) u100 100) u112 112),Z1113,Z1113⟩,⟨Z1963,Z7016,Z1963,Z1963⟩,⟨Z3339,Z7668,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5839 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2180,Z7152,Z2180,Z2180⟩,⟨Z3572,Z7826,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),Z5369,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,(R Z6786 u68 68),Z1582,Z1582⟩,⟨Z2602,Z7326,Z2602,Z2602⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4452 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z980 20),(R Z5594 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1833,Z6919,Z1833,Z1833⟩,⟨(R u127 Z2866 127),Z7571,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4980,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R Z5732 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z7060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3388,Z7714,Z3388,Z3388⟩⟩,⟨⟨Z609,Z5258,Z609,Z609⟩,⟨(R Z1363 u59 59),(R Z5869 u124 124),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2245,Z7178,Z2245,Z2245⟩,Z3635⟩,⟨⟨Z754,Z5404,Z754,Z754⟩,⟨Z1643,(R Z6813 u68 68),Z1643,Z1643⟩,⟨Z2666,Z7375,Z2666,Z2666⟩,Z3824⟩⟩,⟨⟨⟨Z265,(R (R Z4622 u48 48) u112 112),Z265,Z265⟩,⟨Z1041,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1041,Z1041⟩,⟨Z1900,Z6941,Z1900,Z1900⟩,⟨(R Z2925 u128 128),Z7591,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z5015,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R (R Z5771 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z7088,Z2030,Z2030⟩,⟨Z3449,Z7749,Z3449,Z3449⟩⟩,⟨⟨Z652,(R (R Z5294 u48 48) u112 112),Z652,Z652⟩,⟨Z1461,(R Z6731 u68 68),Z1461,Z1461⟩,⟨Z2336,Z7231,Z2336,Z2336⟩,Z3672⟩,⟨⟨(R u1 Z817 1),(R (R Z5441 u91 91) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z6841 u68 68),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2683,Z7442,Z2683,Z2683⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5457 u48 48) u91 91) u112 112),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1724,(R Z6847 u68 68),Z1724,Z1724⟩,⟨(R (R (R Z2714 u84 84) u115 115) u124 124),Z7454,(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124)⟩⟩,⟨⟨Z270,(R (R Z4650 u48 48) u112 112),Z270,Z270⟩,⟨Z1053,(R Z5630 u124 124),Z1053,Z1053⟩,⟨Z1909,Z6950,Z1909,Z1909⟩,⟨(R u57 Z2945 57),Z7596,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,(R (R (R Z5022 u48 48) u107 107) u112 112),Z459,Z459⟩,⟨(R u20 Z1187 20),(R Z5780 u115 115),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2053,Z7097,Z2053,Z2053⟩,⟨Z3470,Z7757,Z3470,Z3470⟩⟩,⟨⟨(R Z673 u30 30),(R Z5308 u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1476,(R Z6737 u68 68),Z1476,Z1476⟩,⟨(R (R Z2347 u105 105) u125 125),Z7258,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4227 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z911 u84 84),(R (R Z5497 u91 91) u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1763,(R Z6872 u68 68),Z1763,Z1763⟩,⟨(R (R Z2771 u113 113) u125 125),Z7499,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z4712,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5661 u100 100) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6985,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7621,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z486,Z5197,Z486,Z486⟩,⟨(R Z1230 u84 84),(R (R Z5814 u107 107) u124 124),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2102 57),Z7127,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3527,Z7802,Z3527,Z3527⟩⟩,⟨⟨Z699,(R Z5350 u124 124),Z699,Z699⟩,⟨(R u126 Z1545 126),(R Z6760 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),Z7297,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4350 u91 91) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z5567 u48 48) u112 112) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1822,Z6894,Z1822,Z1822⟩,⟨Z2838,Z7532,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z331 71),(R Z4952 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R (R Z5699 u100 100) u115 115),Z1119,Z1119⟩,⟨Z1971,Z7032,Z1971,Z1971⟩,⟨Z3359,Z7693,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z588 76),(R Z5233 u124 124),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1328,(R (R (R (R Z5845 u48 48) u112 112) u115 115) u124 124),Z1328,Z1328⟩,⟨(R Z2188 u122 122),Z7158,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3591,Z7844,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z5378,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1595 127),(R Z6796 u68 68),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2612 u122 122),Z7334,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4524,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z986 20),Z5602,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1838,Z6924,Z1838,Z1838⟩,⟨(R u64 Z2886 64),Z7577,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4986 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5741 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z7069,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3420,Z7729,Z3420,Z3420⟩⟩,⟨⟨Z629,(R (R Z5270 u48 48) u112 112),Z629,Z629⟩,⟨(R u20 Z1396 20),(R Z6718 u68 68),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2267 u12 12) u48 48),Z7202,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3647⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z5419 u91 91) u100 100),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R Z1655 u128 128),(R Z6820 u68 68),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2672,Z7400,Z2672,Z2672⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z876 20),(R (R Z5468 u91 91) u115 115),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1734,(R Z6853 u68 68),Z1734,Z1734⟩,⟨(R (R (R Z2718 u84 84) u100 100) u124 124),Z7469,(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R (R Z2718 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z289,(R (R (R Z4655 u48 48) u112 112) u115 115),Z289,Z289⟩,⟨Z1064,(R (R Z5635 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1920,Z6961,Z1920,Z1920⟩,⟨(R u64 Z3088 64),Z7601,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5038 u48 48) u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u20 Z1195 20),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2072,Z7102,Z2072,Z2072⟩,⟨Z3500,Z7765,Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z5316 u91 91),Z680,Z680⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z6741 u68 68),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u126 Z2391 126),Z7272,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4255 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5514 u48 48) u112 112),Z915,Z915⟩,⟨Z1773,(R Z6880 u68 68),Z1773,Z1773⟩,⟨(R u126 Z2807 126),Z7508,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4924,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1104,(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),Z1104,Z1104⟩,⟨Z1954,Z6994,Z1954,Z1954⟩,⟨Z3317,Z7626,Z3317,Z3317⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5201 u48 48) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1234 u84 84),(R (R Z5820 u48 48) u112 112),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7135,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3534,Z7813,Z3534,Z3534⟩⟩,⟨⟨Z703,(R Z5357 u100 100),Z703,Z703⟩,⟨Z1554,(R Z6772 u68 68),Z1554,Z1554⟩,⟨Z2576,Z7302,Z2576,Z2576⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4395 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R Z5575 u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1826,Z6898,Z1826,Z1826⟩,⟨(R Z2851 u63 63),Z7553,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4956 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,(R (R Z5705 u100 100) u124 124),Z1125,Z1125⟩,⟨Z1976,Z7051,Z1976,Z1976⟩,⟨Z3376,Z7700,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5240 u48 48) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5854 u115 115),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2196,Z7165,Z2196,Z2196⟩,⟨Z3606,Z7851,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5390 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u64 Z1625 64),(R Z6804 u68 68),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2623,Z7346,Z2623,Z2623⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z990 20),(R Z5608 u107 107),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1877,Z6932,Z1877,Z1877⟩,⟨Z2910,Z7582,Z2910,Z2910⟩⟩,⟨⟨(R Z386 u68 68),(R Z4996 u100 100),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1161 71),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z7073,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3427,Z7741,Z3427,Z3427⟩⟩,⟨⟨Z641,(R Z5275 u124 124),Z641,Z641⟩,⟨(R u20 Z1403 20),(R Z6722 u68 68),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7211,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R u76 Z795 76),(R Z5432 u91 91),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,(R Z6830 u68 68),Z1659,Z1659⟩,⟨(R u20 Z2676 20),Z7413,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R (R (R Z5479 u91 91) u107 107) u124 124),Z882,Z882⟩,⟨Z1746,(R Z6859 u68 68),Z1746,Z1746⟩,⟨(R (R Z2741 u54 54) u61 61),Z7484,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R (R (R Z4666 u48 48) u112 112) u124 124),Z296,Z296⟩,⟨Z1073,(R Z5641 u124 124),Z1073,Z1073⟩,⟨Z1924,Z6965,Z1924,Z1924⟩,⟨(R u126 Z3207 126),Z7605,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5045 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1210,(R (R (R (R Z5797 u48 48) u107 107) u112 112) u115 115),Z1210,Z1210⟩,⟨(R Z2080 u112 112),Z7107,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3509,Z7771,Z3509,Z3509⟩⟩,⟨⟨Z684,(R (R Z5325 u91 91) u124 124),Z684,Z684⟩,⟨(R u126 Z1530 126),(R Z6746 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z7276,Z2401,Z2401⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4288 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z922 20),(R (R Z5527 u100 100) u115 115),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1791,Z6886,Z1791,Z1791⟩,⟨(R u126 Z2815 126),Z7518,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4935 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R (R Z5687 u48 48) u100 100) u112 112),Z1108,Z1108⟩,⟨Z1960,Z7009,Z1960,Z1960⟩,⟨Z3324,Z7632,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z573 76),(R Z5206 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),(R Z5833 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z7147,Z2173,Z2173⟩,⟨Z3568,Z7822,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),Z5363,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u63 63),(R Z6782 u68 68),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7320,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4442 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z977 20),(R Z5588 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1830,Z6907,Z1830,Z1830⟩,⟨(R u127 Z2859 127),Z7567,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4972 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5722 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z7057,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3384,Z7708,Z3384,Z3384⟩⟩,⟨⟨Z599,(R (R (R Z5251 u48 48) u100 100) u112 112),Z599,Z599⟩,⟨Z1347,(R Z5860 u124 124),Z1347,Z1347⟩,⟨(R Z2210 u59 59),Z7173,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3613⟩,⟨⟨(R u71 Z748 71),(R (R Z5399 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R Z6809 u68 68),Z1637,Z1637⟩,⟨(R Z2637 u59 59),Z7360,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3809⟩⟩,⟨⟨⟨Z247,(R (R (R Z4594 u48 48) u107 107) u112 112),Z247,Z247⟩,⟨Z1023,(R Z5612 u115 115),Z1023,Z1023⟩,⟨Z1895,Z6937,Z1895,Z1895⟩,⟨Z2917,Z7588,Z2917,Z2917⟩⟩,⟨⟨(R u1 Z398 1),(R Z5012 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R (R Z5768 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z7078,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3443,Z7746,Z3443,Z3443⟩⟩,⟨⟨Z649,(R Z5290 u124 124),Z649,Z649⟩,⟨(R u76 Z1432 76),(R Z6726 u68 68),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2323,Z7220,Z2323,Z2323⟩,Z3668⟩,⟨⟨(R Z808 u112 112),(R Z5437 u91 91),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1689 65),(R Z6835 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z7422,Z2680,Z2680⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,(R (R (R (R Z5489 u48 48) u91 91) u112 112) u115 115),Z907,Z907⟩,⟨(R Z1759 u100 100),(R Z6865 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2766 u113 113) u125 125),Z7492,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4688 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R Z5650 u124 124),Z1077,Z1077⟩,⟨Z1937,Z6972,Z1937,Z1937⟩,⟨(R u127 (R u123 Z3254 123) 127),Z7613,(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5054 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1223,(R (R Z5805 u107 107) u124 124),Z1223,Z1223⟩,⟨(R u57 Z2089 57),Z7121,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3521,Z7792,Z3521,Z3521⟩⟩,⟨⟨Z692,(R (R Z5345 u48 48) u112 112),Z692,Z692⟩,⟨(R u126 Z1539 126),(R Z6752 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 Z2443 127),Z7288,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4328 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z5549 u124 124),Z943,Z943⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6890,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2825,Z7526,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4943 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R (R (R (R Z5691 u48 48) u100 100) u112 112) u124 124),Z1114,Z1114⟩,⟨Z1965,Z7017,Z1965,Z1965⟩,⟨Z3351,Z7671,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5220 u91 91) u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5840 u48 48) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7153,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3574,Z7828,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),(R Z5371 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1583 127),(R Z6791 u68 68),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2605,Z7330,Z2605,Z2605⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z981 20),(R Z5595 u100 100),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1834,Z6920,Z1834,Z1834⟩,⟨(R Z2874 u115 115),Z7572,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z343 7),Z4981,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5733 u48 48) u112 112) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z7061,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3390,Z7716,Z3390,Z3390⟩⟩,⟨⟨Z620,(R (R Z5261 u48 48) u112 112),Z620,Z620⟩,⟨(R Z1364 u59 59),(R Z6713 u68 68),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2250,Z7179,Z2250,Z2250⟩,Z3641⟩,⟨⟨Z758,(R Z5406 u124 124),Z758,Z758⟩,⟨Z1644,(R Z6814 u68 68),Z1644,Z1644⟩,⟨Z2667,Z7378,Z2667,Z2667⟩,Z3825⟩⟩,⟨⟨⟨Z266,(R (R Z4624 u48 48) u112 112),Z266,Z266⟩,⟨Z1044,(R (R Z5620 u107 107) u115 115),Z1044,Z1044⟩,⟨Z1902,Z6942,Z1902,Z1902⟩,⟨(R Z2926 u128 128),Z7592,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5016 u115 115),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z1175 71),(R (R (R Z5772 u48 48) u112 112) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,Z7090,Z2042,Z2042⟩,⟨Z3454,Z7750,Z3454,Z3454⟩⟩,⟨⟨Z653,(R (R Z5295 u48 48) u112 112),Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6732 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7241,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3674⟩,⟨⟨(R u1 Z823 1),(R (R Z5443 u91 91) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z6842 u68 68),Z1712,Z1712⟩,⟨(R u20 Z2684 20),Z7444,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32781 ok32781)
