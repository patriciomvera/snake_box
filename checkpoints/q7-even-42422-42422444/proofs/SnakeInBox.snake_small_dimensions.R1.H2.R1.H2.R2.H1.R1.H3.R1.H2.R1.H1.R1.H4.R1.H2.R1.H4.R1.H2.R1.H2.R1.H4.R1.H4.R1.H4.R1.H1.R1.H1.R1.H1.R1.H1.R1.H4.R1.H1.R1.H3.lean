import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s40784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 57349) (lf 57349)) (node (lf 120407194820755) (lf 85772107743256) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 102263037575220) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357382309134366) (lf 118759604838488) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 110510650499205) (lf 3391845) (lf 110510650499205) (lf 110510650499205)) (node (lf 88521156264080) (lf 918820090991345692) (lf 88521156264080) (lf 88521156264080)) (node (lf 98531217821735768226848774) (lf 119858981978166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6778593321) (lf 972878683977744396) (lf 6778593321) (lf 6778593321))) (node (node (lf 1187857) (lf 85771235803164) (lf 1187857) (lf 1187857)) (node (lf 58826892337187) (lf 12214255656) (lf 58826892337187) (lf 58826892337187)) (node (lf 59928551710789) (lf 116556688949312) (lf 59928551710789) (lf 59928551710789)) (node (lf 991349) (lf 747685504442744864) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 12214255627) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91880723694654925561987088) (lf 94562295382060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 118761551708308) (lf 14227783764) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178773) (lf 972888582535184458) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 10478164982626875817996) (lf 10201071640) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 69823216705591) (lf 1053954470104891444) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 101164197117960) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 3309935) (lf 1663115) (lf 1663115)) (node (lf 12013887651) (lf 8486457122796149047324) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 7527172404258653405242) (lf 5436416071) (lf 5436416071)) (node (lf 131407411962059) (lf 8781370836397368541204) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 4295294987) (lf 11879587985) (lf 11879587985)) (node (lf 8633913990596238000266) (lf 119852807749672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 125352782102592) (lf 6376005711) (lf 6376005711)) (node (lf 16577773750) (lf 7453250307880231714852) (lf 16577773750) (lf 16577773750))) (node (node (lf 48929945346069) (lf 1138752) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550824099) (lf 109962706092076) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 116556689244244) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293467) (lf 118753162035268) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 2080595991) (lf 85765396955164) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 1026940568519524404) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876194) (lf 5903624713299868942348) (lf 1876194) (lf 1876194))) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 125355869642914) (lf 8634103132980131954716) (lf 125355869642914) (lf 125355869642914)) (node (lf 14497161414) (lf 981886979388653626) (lf 14497161414) (lf 14497161414)) (node (lf 69826438324271) (lf 828750302432985110) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013756563) (lf 819749693805658123) (lf 12013756563) (lf 12013756563)) (node (lf 792728653582860428) (lf 13690830888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396576851988690042896) (lf 119860189937736) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544365527102) (lf 891813892429758502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094462601) (lf 14227767307) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957911) (lf 11543429164) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189259) (lf 14630715482) (lf 52233044189259) (lf 52233044189259)) (lf 3260711))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 8191210140627843104918) (lf 8633850931400998748188) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 102266795671606) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 7453160222693544607756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 702645114081869848) (lf 647215) (lf 647215)) (node (lf 1035923583015338118) (lf 11543085096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 1026922978078392378) (lf 129206509478091) (lf 129206509478091)) (node (lf 974947) (lf 999881586957123606) (lf 974947) (lf 974947))) (node (node (lf 86321931657349) (lf 425991) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702695) (lf 14630469672) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 112158239801420) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 8781505959779352690736) (lf 3227913) (lf 3227913))) (node (node (lf 7969822190145161560200) (lf 15435874311) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653869361651925142) (lf 1035922480751755308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489179290) (lf 15436071014) (lf 122060489179290) (lf 122060489179290)) (lf 3260721)))) (node (node (node (node (lf 548869) (lf 3211583) (lf 548869) (lf 548869)) (node (lf 8043492070650799079562) (lf 83568655400984) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 126450682822708) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177917086) (lf 693629114774667272) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 7379382255801213173892) (lf 3228009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3422855203) (lf 85770363207708) (lf 3422855203) (lf 3422855203)) (node (lf 127007486173379) (lf 126456051843126) (lf 127007486173379) (lf 127007486173379)) (node (lf 1621361843396739112) (lf 909804095912099852) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 5435957261) (lf 10469212171) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532267569981440010) (lf 100064014286888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 1026940568519524416) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023543) (lf 101165807730720) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 954865381221548043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 1053936877918650412) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 125358553464916) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326229) (lf 999917876880851032) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 86322065875085) (lf 8486421091800106762264) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251527134608588390430) (lf 1026937269984591924) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772442819) (lf 7969849198544423469064) (lf 15772442819) (lf 15772442819))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140078338083) (lf 981870486714236956) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528713) (lf 8633977048683239768122) (lf 4899528713) (lf 4899528713)) (node (lf 130857656139946) (lf 828759098391920660) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1812111379) (lf 116553870016523) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131661) (lf 128649974513704) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 8456699968) (lf 7449731147) (lf 7449731147)) (node (lf 1007707) (lf 891813892295540772) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 13422878792) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387172460461703204) (lf 112161729380396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426865689) (lf 15704342614) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473693) (lf 8781560015069509140550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 4630618117) (lf 4630618117)) (node (lf 6375596055) (lf 954848888546983964) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 15704342580) (lf 5033730115) (lf 5033730115)) (node (lf 1876132) (lf 6493920523659648335884) (lf 1876132) (lf 1876132))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 125355869642884) (lf 1035913684256079900) (lf 125355869642884) (lf 125355869642884)) (node (lf 118760746303624) (lf 102263037804602) (lf 118760746303624) (lf 118760746303624)) (node (lf 13503584176538181550126) (lf 828753600967917590) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 29138736029715) (lf 981879282806915083) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 112158642372648) (lf 1433647) (lf 1433647)) (node (lf 1513254010118275088) (lf 13422755912) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3227907) (lf 999900283486847014) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349909) (lf 1035944471856726100) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 8634058105779951190060) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1026940569861783642) (lf 52232909840411) (lf 52232909840411)) (lf 3195179))) (node (node (node (lf 1237127) (lf 3342681) (lf 1237127) (lf 1237127)) (node (lf 35736342732817) (lf 954848888547082268) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042021381) (lf 100061330014262) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071983720075411622) (lf 7453178237092054122508) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433745) (lf 954846693215076376) (lf 1433745) (lf 1433745)) (node (lf 26940786663461) (lf 94566456066088) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439491) (lf 1053944575440011322) (lf 120410416439491) (lf 120410416439491)) (node (lf 1007667) (lf 828750302701420570) (lf 1007667) (lf 1007667))) (node (node (lf 702645114753925252) (lf 125351036878859) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 983080) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 126457528238156) (lf 51133264076869) (lf 51133264076869)) (node (lf 3178765) (lf 104465953325118) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 15704612970) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416630936) (lf 100059853537332) (lf 12416630936) (lf 12416630936)) (node (lf 6241869901) (lf 1035953266674679908) (lf 6241869901) (lf 6241869901)) (lf 3391797)))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 1286173) (lf 6862963498122637312024) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 954873077803057204) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483))) (node (node (lf 1138699) (lf 3391851) (lf 1138699) (lf 1138699)) (node (lf 6644097059) (lf 7822338307344378200092) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177416278150) (lf 8486529194683838267446) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930564976683) (lf 6272586620770541846548) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288604689) (lf 1035913685531148316) (lf 3288604689) (lf 3288604689)) (node (lf 129204227498147) (lf 12482723880) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679562) (lf 15301640256) (lf 1679562) (lf 1679562)) (node (lf 8121147447) (lf 999900283084193824) (lf 8121147447) (lf 8121147447))) (node (node (lf 6715326495144419672198) (lf 1026922976333217803) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 102266124582956) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 14228111444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 104458973904958) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 87971467575436) (lf 10201251864) (lf 87971467575436) (lf 87971467575436)) (node (lf 860289795624386718) (lf 116556688949300) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806341) (lf 7969885227341442498568) (lf 6778806341) (lf 6778806341))) (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 55528894308389) (lf 85769960734748) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 918836586618650682) (lf 5973286981) (lf 5973286981)) (node (lf 7315742797) (lf 972858889278619668) (lf 7315742797) (lf 7315742797))) (node (node (lf 5570224147) (lf 327691) (lf 5570224147) (lf 5570224147)) (node (lf 11068532859376786292772) (lf 954873077803057192) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 918844283200045128) (lf 13893198023) (lf 13893198023)) (node (lf 958557) (lf 7969849213937586257956) (lf 958557) (lf 958557))) (node (node (lf 10330573015638421454868) (lf 981896874993221643) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499191) (lf 918828890037256236) (lf 1499191) (lf 1499191)) (node (lf 12691900403601361141784) (lf 125352379449430) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211553) (lf 8781650087062056714310) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 12819112095) (lf 85770363011100) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 1053967664244621364) (lf 6644359235) (lf 6644359235)) (node (lf 6912794663) (lf 7305577262904345001996) (lf 6912794663) (lf 6912794663))) (node (node (lf 253969) (lf 3359103) (lf 253969) (lf 253969)) (node (lf 88859811084653856798556166) (lf 94561490010152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 125356808634426) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943791) (lf 909828289865531414) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801155093) (lf 1026915282369413164) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 1026937269984591912) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1053952272021405768) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 7453376409769309945894) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007061) (lf 9329115222) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642841239) (lf 128654404042796) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584816600607743361050) (lf 1053962167626055770) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326251))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 22541666230281) (lf 22541666230281)) (node (lf 10625612834976808763408) (lf 1053928081825628188) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681115943860034904068) (lf 112162400469046) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8121016421) (lf 828752500785184780) (lf 8121016421) (lf 8121016421))) (node (node (lf 1695883) (lf 1053925885017407512) (lf 1695883) (lf 1695883)) (node (lf 3288670247) (lf 426024) (lf 3288670247) (lf 3288670247)) (node (lf 8634004080183119200394) (lf 954875276826345536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 111830139851395718072385586) (lf 855785094605422618) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954848893111279748) (lf 9329115188) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16040583343) (lf 125352379449384) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 8634103159368411021388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293453) (lf 111063023042628) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 1138808) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515672) (lf 1035927976698888244) (lf 1515672) (lf 1515672)) (node (lf 6241755165) (lf 125352782266468) (lf 6241755165) (lf 6241755165)) (lf 3522869)))) (node (node (node (node (lf 548899) (lf 3522881) (lf 548899) (lf 548899)) (node (lf 18143888187405) (lf 100065759117336) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 981896874993221684) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181459523) (lf 747672310303211528) (lf 7181459523) (lf 7181459523))) (node (node (lf 614411) (lf 3539307) (lf 614411) (lf 614411)) (node (lf 15235063971) (lf 8633995046589074866204) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 100064014827574) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609002) (lf 6272613642368306118676) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10805715085) (lf 9328558120) (lf 10805715085) (lf 10805715085)) (node (lf 129205167022243) (lf 102263037575208) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679500) (lf 1032256) (lf 1679500) (lf 1679500)) (node (lf 7986798679) (lf 999887084515262496) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 102263910498362) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873587) (lf 11543248940) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1026937271729553492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162395) (lf 1071961172301447230) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214846491) (lf 128653061865496) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 128649974693940) (lf 105015575691422) (lf 105015575691422)) (node (lf 7315693605) (lf 8191327221019652587528) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (node (lf 88255274378863047984037892) (lf 126454307012636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 8412670162993851039802) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315497005) (lf 909808493958610964) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 128652189450280) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292621) (lf 1035937872303685672) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 8634031099575349706824) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 828755801064947750) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307280507029) (lf 1026932874555457612) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437512784544503578646) (lf 8486457131592242069548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311240331416) (lf 8456699990) (lf 119311240331416) (lf 119311240331416)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 14966579355) (lf 774704903586414620) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 128650914381876) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 3473791) (lf 385035) (lf 385035)) (node (lf 100617059360931) (lf 918828887084204072) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385855918090) (lf 12483280954) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1076488969238724782) (lf 8781505945485701529622) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980840614172431630340) (lf 112155286732811) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243495) (lf 704552) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 8634031101774372962380) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 855785095679164458) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007049) (lf 1026940568519524363) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505322647) (lf 1026915281094344748) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 128658162139236) (lf 122610245001371) (lf 122610245001371)) (lf 3522861))) (node (node (node (lf 79791760605864921497911300) (lf 3277151) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 725166411895472272) (lf 100066027552796) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630687948871) (lf 8412670160794827784246) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121016361) (lf 855785093665898508) (lf 8121016361) (lf 8121016361))) (node (node (lf 1433759) (lf 837755296490422283) (lf 1433759) (lf 1433759)) (node (lf 2751766537) (lf 837769590141796392) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 116554004594752) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7453340374375221149722) (lf 1859795) (lf 1859795))) (node (node (lf 47830836387863) (lf 954863182198259723) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622121) (lf 128651317035048) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400518164) (lf 1035940072937799756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3244303) (lf 972886383511928902) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 125353654730852) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751532957909018) (lf 1026922976333217844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451407) (lf 666609718919331852) (lf 69825364451407) (lf 69825364451407)) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 120409073901723) (lf 8486204919017992585240) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 112155286831156) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967062734) (lf 5460866824533992112136) (lf 14967062734) (lf 14967062734))) (node (node (lf 110511187370117) (lf 3424613) (lf 110511187370117) (lf 110511187370117)) (node (lf 1335331) (lf 10469507100) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 981884782378696758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8120770601) (lf 999900281742016524) (lf 8120770601) (lf 8120770601))) (node (node (lf 1140957193) (lf 981870490002604060) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 1026920777309929512) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 704576) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 828755800662294560) (lf 958565) (lf 958565))) (node (node (lf 84023517438318590189256710) (lf 1026920777309929483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 918828887084269612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295908500) (lf 1053958868151484500) (lf 14295908500) (lf 14295908500)) (node (lf 3195157) (lf 999910180299456586) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 10478164980977407000588) (lf 109961363914776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705567) (lf 112158239719476) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772475619) (lf 972878683709308936) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 15235113123) (lf 8634031075386093895708) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 7822320309438543102010) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 828752501322055700) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 792721505079361672) (lf 9328656424) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8633913991695749628042) (lf 524328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 126451891093568) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583256) (lf 828759099465662500) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143619768329) (lf 125353386082368) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 900814491930394668) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 14630469718) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326235) (lf 130849266335812) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 4228112411) (lf 819740897712603164) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 1053962166686400564) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369781412) (lf 6051198665889813790732) (lf 15369781412) (lf 15369781412))) (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 1026915284114751620) (lf 1026906485001322524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118760746303624) (lf 12482953274) (lf 118760746303624) (lf 118760746303624)) (node (lf 69826438291535) (lf 828752501456273430) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 837764092583575563) (lf 14161240211) (lf 14161240211)) (node (lf 96768634470540) (lf 1026932871938015272) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396576851988690042896) (lf 125357748158536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162371) (lf 909828290939273254) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507017) (lf 14228217940) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091751) (lf 94566053756972) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 14630764634) (lf 52233044189211) (lf 52233044189211)) (lf 3309863))) (node (node (node (lf 319495) (lf 3211609) (lf 319495) (lf 319495)) (node (lf 1318945) (lf 774704905868115996) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 8412553067204515938358) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 675616915288408076) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 83571943735320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1035927981061849222) (lf 1026915279751708712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 8634112156672061128762) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 909809593470238742) (lf 974931) (lf 974931))) (node (node (lf 117108525703317) (lf 1105972) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 15301640232) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 119860458373196) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260681) (lf 104465953226814) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 15435874315) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1053936878858616876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410617757850) (lf 15704457322) (lf 120410617757850) (lf 120410617757850)) (lf 3309873)))) (node (node (node (node (lf 155655) (lf 3244351) (lf 155655) (lf 155655)) (node (lf 8043618172539944263818) (lf 10200875032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155389082) (lf 128649974513716) (lf 104466155389082) (lf 104466155389082)) (node (lf 14966964382) (lf 6051252706886319079432) (lf 14966964382) (lf 14966964382))) (node (node (lf 900799099506311300) (lf 3309929) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6644080675) (lf 109961632350236) (lf 6644080675) (lf 6644080675)) (node (lf 927851487757353094) (lf 128655075131446) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 8191327223218675843084) (lf 1925227) (lf 1925227))) (node (node (lf 2214731785) (lf 10470121500) (lf 2214731785) (lf 2214731785)) (node (lf 102816082665643) (lf 102258876825640) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551661581) (lf 1053962166686400576) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523817079) (lf 909828290536620064) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615582834835) (lf 954865384912748602) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686289) (lf 94566053478444) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 126458065109076) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 1071975470918910040) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 88521223348365) (lf 918817894920978456) (lf 88521223348365) (lf 88521223348365)) (node (lf 96114251522628260181950494) (lf 1035944469373550644) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 74772159954952) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894275619) (lf 10469687324) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 112162668904506) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857655943338) (lf 855785094202769428) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3422724115) (lf 119852807553035) (lf 3422724115) (lf 3422724115)) (node (lf 24741897609229) (lf 8053588008) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 112163608428616) (lf 6375989319) (lf 6375989319)) (node (lf 1007675) (lf 101166076264484) (lf 1007675) (lf 1007675))) (node (node (lf 48930482233365) (lf 1053952273028038728) (lf 48930482233365) (lf 48930482233365)) (node (lf 1387172460461703188) (lf 8412634126500250615852) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426767385) (lf 983126) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 972886377069412422) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (node (lf 6375858207) (lf 10469310492) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 983092) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 3473789) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1368103) (lf 1053928082765594652) (lf 1368103) (lf 1368103)) (node (lf 14497161352) (lf 119859250413626) (lf 14497161352) (lf 14497161352)) (node (lf 110621361574202983892762670) (lf 828759098526138390) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801122323) (lf 11543085063) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 116554004594728) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 13422805064) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394325) (lf 1053958870366240852) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802102669479) (lf 981879285223211052) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 1026940570264436826) (lf 50033349713947) (lf 50033349713947)) (lf 3244331))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 87045020344130017658339344) (lf 10469408796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926090784102505085681668) (lf 12214337590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 6272613637970259607564) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695889) (lf 981868290979348504) (lf 1695889) (lf 1695889)) (node (lf 22542605918217) (lf 100059182432296) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 1053944575842664506) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 7453205266386399789082) (lf 811091) (lf 811091))) (node (node (lf 954848893111279762) (lf 125353654517812) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 1032232) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 128656551526476) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195149) (lf 972881985465417790) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 983047) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515702) (lf 900819985864507444) (lf 1515702) (lf 1515702)) (node (lf 6241869853) (lf 1035953267077333092) (lf 6241869853) (lf 6241869853)) (lf 3424565)))) (node (node (node (node (lf 548875) (lf 3375425) (lf 548875) (lf 548875)) (node (lf 18143888236565) (lf 94568200896536) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 13422362676) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 828752500516749320) (lf 7181475939) (lf 7181475939))) (node (node (lf 106507) (lf 3441003) (lf 106507) (lf 106507)) (node (lf 11208532131) (lf 112160655638556) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 8634103147273783115830) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 7453178241490100633620) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436088337) (lf 1053928084040663068) (lf 5436088337) (lf 5436088337)) (node (lf 129205167038635) (lf 1026922976333217832) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758972044) (lf 15435874368) (lf 13758972044) (lf 13758972044)) (node (lf 8523800679) (lf 1071957877122252832) (lf 8523800679) (lf 8523800679))) (node (node (lf 711652314142883974) (lf 1026922978950807610) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 8412553061706957799468) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 8486529211176512684116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 972881979022803006) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 86321998758028) (lf 119856968712216) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015844192430) (lf 119852807929908) (lf 105015844192430) (lf 105015844192430)) (node (lf 6778806309) (lf 8191246156226359771144) (lf 6778806309) (lf 6778806309))) (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (node (lf 55528894341157) (lf 119857237147676) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 918836587021303866) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 999880487445495828) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 125353654517800) (lf 10134659219) (lf 10134659219)) (node (lf 11068532857727317475340) (lf 109956934729768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 918844283602698312) (lf 14966972619) (lf 14966972619)) (node (lf 893021) (lf 891802891542118436) (lf 893021) (lf 893021))) (node (node (lf 10330573011789929414664) (lf 13690830859) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307680279) (lf 918828890439909420) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307448473) (lf 125352782102614) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244321) (lf 8191327257303536304202) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (node (lf 14966595743) (lf 774704901304713244) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 125352379449396) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 7453151215494289850380) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (node (lf 88859811120682653817520134) (lf 819749693805658152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 126456320278586) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 972878684648833046) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 100059182432267) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 1053958868151468072) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 116561923440716) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 8191246172719034187814) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349897) (lf 8456421387) (lf 101715631349897) (lf 101715631349897)) (node (lf 100617327796375) (lf 11543707692) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 1053962168028708954) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375405))) (node (node (node (lf 40134926082057) (lf 3539291) (lf 40134926082057) (lf 40134926082057)) (node (lf 88521357631641) (lf 85769960456220) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 8412634131997808754742) (lf 1630279) (lf 1630279)) (node (lf 6913040457) (lf 7453223273088327909388) (lf 6913040457) (lf 6913040457))) (node (node (lf 1302663) (lf 85771235426332) (lf 1302663) (lf 1302663)) (node (lf 2751782921) (lf 125351036878888) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478226456714) (lf 13690830912) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023651) (lf 101165405077530) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 8456142859) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 125352782102568) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1026932873280389196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326221) (lf 12348686404) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 1032199) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 102258876825652) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 126452293894246) (lf 1826911) (lf 1826911)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 51129505521685) (lf 102264782405656) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823350956079) (lf 13690830900) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 765686708812726280) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155211) (lf 3162479) (lf 1155211) (lf 1155211)) (node (lf 11476983971) (lf 918820093944234012) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 12482773050) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261412394) (lf 828750302298767380) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11879456909) (lf 100059182333963) (lf 11879456909) (lf 11879456909)) (node (lf 6862972516324592599178) (lf 109955995140136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1035953265466703936) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 6494001601647080685604) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 102263037575179) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 1026915279751872556) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 8634112170965712289876) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 8781650082664010203198) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 2214846487) (lf 10201530392) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 8053768244) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778560549) (lf 8781623031379431981064) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692565667) (lf 128653330300956) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416009) (lf 8634031091878768312378) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 972858889278717972) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 8456044555) (lf 10403111059) (lf 10403111059)) (node (lf 95119232770189) (lf 109959216431144) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 954873080219074632) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529118) (lf 828759099599880230) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88520954929289) (lf 1035940073810214988) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 8634031084182186917932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564262040) (lf 125358956118106) (lf 14564262040) (lf 14564262040)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 12819095703) (lf 94568469331996) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 128651317035060) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 8781316788803793485836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 3506559) (lf 647179) (lf 647179)) (node (lf 127005875298467) (lf 954857684640038952) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 8486529196882861523002) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 909809593067536406) (lf 1958065) (lf 1958065))) (node (node (lf 86321931657363) (lf 116553870114827) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 125351037157416) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 954875279242330188) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 972878685991010346) (lf 3383707) (lf 3383707))) (node (node (lf 6789122479188201341064) (lf 15301927012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135801968320663) (lf 1026915281496997932) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 15301804132) (lf 120410684874907) (lf 120410684874907)) (lf 3178801))) (node (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88521290514584) (lf 8412535038512355262492) (lf 88521290514584) (lf 88521290514584)) (node (lf 98530627489893313900199942) (lf 12214517814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912811049) (lf 101164465553420) (lf 6912811049) (lf 6912811049))) (node (node (lf 1695903) (lf 918820090991050763) (lf 1695903) (lf 1695903)) (node (lf 3288670217) (lf 100059853537320) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 14227767360) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 828752502127362080) (lf 1859763) (lf 1859763))) (node (node (lf 47832447000599) (lf 954863185889493046) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 8456699944) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 1053954471044661324) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260687) (lf 999907981276201030) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 1053968765970890854) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957843482) (lf 1035930175722176564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418639) (lf 101166076616740) (lf 69825364418639) (lf 69825364418639)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 120409073868947) (lf 819738698689347608) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 524340) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177917086) (lf 828743704423596040) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 110511187435657) (lf 3457381) (lf 110511187435657) (lf 110511187435657)) (node (lf 2617548835) (lf 1026906483658850332) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 981884782781349942) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621351947657871400) (lf 972854491232108556) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 2214731789) (lf 10469212167) (lf 2214731789) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 1035927976698888232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162629) (lf 125351037157440) (lf 59928820162629) (lf 59928820162629)) (node (lf 958549) (lf 828759099197227040) (lf 958549) (lf 958549))) (node (node (lf 84023517546404981246148614) (lf 100064014286859) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11215908654132681342992) (lf 11543150636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14497259668) (lf 119860995244116) (lf 14497259668) (lf 14497259668)) (node (lf 3227925) (lf 118759604551760) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 88521223397525) (lf 8412616101106624823320) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672815) (lf 112158642372660) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 999900281473581064) (lf 15504007363) (lf 15504007363))) (node (node (lf 42333143932933) (lf 3482023) (lf 42333143932933) (lf 42333143932933)) (node (lf 8338730055520019054755) (lf 954848890963263516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 900822185827434554) (lf 5973286983) (lf 5973286983)) (node (lf 129207851638955) (lf 7969732111551181389844) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 112155286634507) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 125351036977192) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 126452293746752) (lf 5302214727) (lf 5302214727)) (node (lf 1040507) (lf 7453277329477995986980) (lf 1040507) (lf 1040507))) (node (node (lf 48930482233367) (lf 125353654517824) (lf 48930482233367) (lf 48930482233367)) (node (lf 837769598262853778) (lf 7822338316140471222316) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882073) (lf 15301640278) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375389) (lf 999917870841004100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 6375596059) (lf 85766202261532) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 15301640244) (lf 1597507) (lf 1597507)) (node (lf 15369781412) (lf 6124985642184786214924) (lf 15369781412) (lf 15369781412))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125355399856260) (lf 1026906485403975708) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490503816) (lf 1026922976333447226) (lf 13490503816) (lf 13490503816)) (node (lf 69826438291503) (lf 738672807629848598) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 918828887084204043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119165653132) (lf 1053954470104891432) (lf 95119165653132) (lf 95119165653132)) (node (lf 1513254010252525584) (lf 126457259802696) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3187075) (lf 101166210482214) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007063) (lf 1026937269984591883) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091735) (lf 119858310889516) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278219) (lf 8486529214475047567450) (lf 51133398278219) (lf 51133398278219)) (lf 3326247))) (node (node (node (lf 581639) (lf 3227993) (lf 581639) (lf 581639)) (node (lf 35736342749213) (lf 774704906270769180) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042054213) (lf 8486340043499488362550) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 6272586616372495335436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187979) (lf 83572212269080) (lf 1187979) (lf 1187979)) (node (lf 1035927981531652230) (lf 1053936877918584872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206375243971) (lf 1035930176930496570) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 8191327228716233981974) (lf 974899) (lf 974899))) (node (node (lf 117108257235077) (lf 425995) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040468655) (lf 15435874344) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8634058123372137234508) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 891817192172601406) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 15704580202) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 1053936879261270060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 15704506474) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326257)))) (node (node (node (node (lf 548871) (lf 3277119) (lf 548871) (lf 548871)) (node (lf 8043618171440365453450) (lf 1026904284635398168) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 8053588020) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610177917086) (lf 828750301493461000) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 900803497552822404) (lf 3342697) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 12214796342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084363) (lf 828744804740546580) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288473609) (lf 1026906483658555403) (lf 3288473609) (lf 3288473609)) (node (lf 129204361732267) (lf 900822184887795752) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114947140) (lf 119854821228608) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147495) (lf 101165807829024) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985504407) (lf 981886979388424203) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318457409680) (lf 100067101294636) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641470487) (lf 128657088397396) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211543) (lf 1071978769453793374) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 720662262378037388) (lf 116558433779736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 1053958868151468084) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 972852292208853000) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140078370853) (lf 1026906483659030556) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416069) (lf 8412634134196832010298) (lf 5436416069) (lf 5436416069)) (node (lf 129207784521898) (lf 972878684514615316) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5570207763) (lf 327687) (lf 5570207763) (lf 5570207763)) (node (lf 26941055082509) (lf 8456241192) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8412634141893413404744) (lf 7449731143) (lf 7449731143)) (node (lf 1007725) (lf 972878685588357156) (lf 1007725) (lf 1007725))) (node (node (lf 48929945329673) (lf 109960223457352) (lf 48929945329673) (lf 48929945329673)) (node (lf 11363716796102272647188) (lf 8486421102795223040044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691760790363645214744) (lf 1032278) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522845) (lf 999907975236288582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (node (lf 10805829787) (lf 1026906483658653724) (lf 10805829787) (lf 10805829787)) (node (lf 6644342851) (lf 1032244) (lf 6644342851) (lf 6644342851)) (node (lf 7449927751) (lf 7010429357724455305228) (lf 7449927751) (lf 7449927751))) (node (node (lf 139275) (lf 3506557) (lf 139275) (lf 139275)) (node (lf 56628540153895) (lf 1053928083168247836) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 8412697184591615311930) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 855785094336987158) (lf 16040943847) (lf 16040943847))) (node (node (lf 29139004497941) (lf 11543085067) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 981901273039798312) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1026930674257133640) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 7453340380972290916390) (lf 3260675) (lf 3260675))) (node (node (lf 101715094446217) (lf 116556688949259) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 125355869110316) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961290) (lf 8634112174264247173210) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260715))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 10625473221738958618640) (lf 1026906483658752028) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681079912863791333380) (lf 1035927976698970166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 828750301761896460) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302667) (lf 1026904287253135384) (lf 1302667) (lf 1302667)) (node (lf 2751782949) (lf 4295393320) (lf 2751782949) (lf 2751782949)) (node (lf 129207314768067) (lf 102263038083130) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 828752501724708890) (lf 811059) (lf 811059))) (node (node (lf 954846693886673028) (lf 126452897726516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819226791) (lf 1035953265466703912) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 13691191372) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 999903583229689918) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 1106040) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416630936) (lf 12214255668) (lf 12416630936) (lf 12416630936)) (node (lf 6241820749) (lf 1053967665184194660) (lf 6241820749) (lf 6241820749)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 18143888236557) (lf 10200973336) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 1026930672914726964) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806307) (lf 6494001586253917896712) (lf 6778806307) (lf 6778806307))) (node (node (lf 221195) (lf 3457387) (lf 221195) (lf 221195)) (node (lf 11476967587) (lf 8412634117704157593628) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1026920779055136822) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 7969687075554907602964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 94567328481320) (lf 5436219409) (lf 5436219409)) (node (lf 102816082649251) (lf 1053944574500093992) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758972044) (lf 15704342592) (lf 13758972044) (lf 13758972044)) (node (lf 8523800663) (lf 8781505950983259668512) (lf 8523800663) (lf 8523800663))) (node (node (lf 819738705199775878) (lf 1035930178205564986) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557187619) (lf 8486340038001930223660) (lf 3557187619) (lf 3557187619)) (node (lf 103367511405016791359471638) (lf 8634103163766457532500) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 999903577189679166) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 87971467526284) (lf 125354526933016) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015844192414) (lf 704564) (lf 105015844192414) (lf 105015844192414)) (node (lf 55531981545509) (lf 972852292208951304) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112709673787525) (lf 3408249) (lf 112709673787525) (lf 112709673787525)) (node (lf 55528894275589) (lf 8412697168098940895260) (lf 55528894275589) (lf 55528894275589)) (node (lf 4899512329) (lf 8043735281518988918842) (lf 4899512329) (lf 4899512329)) (node (lf 7315693645) (lf 1071938082557165588) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 126452897726504) (lf 10403094675) (lf 10403094675)) (node (lf 11068532859376786243596) (lf 13422362664) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714443) (lf 116561655005256) (lf 16040714443) (lf 16040714443)) (node (lf 1711434936395595868) (lf 8191327236412815376420) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88520954929301) (lf 13691347020) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 116559775957036) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360392) (lf 126451891093590) (lf 14564360392) (lf 14564360392)) (node (lf 3277089) (lf 999917870841004112) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 10671579287) (lf 7527046286976412385308) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 125352782102580) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 666609716033650700) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (node (lf 88859811120685952419553286) (lf 837764092583575592) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 128655343566906) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 1071957876451164182) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 102258474123275) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 116556286296104) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 8412670172889455689804) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 8781559997477323096102) (lf 3449251) (lf 3449251))) (node (node (lf 119307817394313) (lf 14630469643) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642742935) (lf 11543756844) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 119855224127578) (lf 122610245066955) (lf 122610245066955)) (lf 3391789))) (node (node (node (lf 79790579942186610048679940) (lf 3211615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88521223381137) (lf 85770363109404) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630687899719) (lf 918834387595395126) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040425) (lf 7969732107153134878732) (lf 6913040425) (lf 6913040425))) (node (node (lf 1433735) (lf 774704900767711243) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 8053489704) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058123378647646346) (lf 1026932871938015296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023635) (lf 101165405175834) (lf 2023635) (lf 2023635))) (node (node (lf 30238247673875) (lf 9329164340) (lf 30238247673875) (lf 30238247673875)) (node (lf 26941189365801) (lf 126451891093544) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974708232082422267924) (lf 1026932873683042380) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162383) (lf 118759604551748) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 1035953267949748324) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 900822184887795764) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 128651317149802) (lf 52232909938767) (lf 52232909938767)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 51129505521677) (lf 8486340027006813945880) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823350956063) (lf 1026932871938015284) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772459235) (lf 828759097586614280) (lf 15772459235) (lf 15772459235))) (node (node (lf 1269899) (lf 3260783) (lf 1269899) (lf 1269899)) (node (lf 12013854883) (lf 116558702215196) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 1035930175722225722) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 7453205263087864905748) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715081) (lf 102258474024971) (lf 10805715081) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 112155286831144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 1053967664244621376) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 828753601907441700) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768341) (lf 1105984) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388643) (lf 94566053576748) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 1053958869091172436) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 108857020432452) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 4228128799) (lf 10201579544) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 8456421428) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162274341) (lf 5534689831825006821388) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (node (lf 125905692565637) (lf 10469965852) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973286921) (lf 954865383637680186) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324327) (lf 8191327227616722354196) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 9329164328) (lf 12013723795) (lf 12013723795)) (node (lf 97318390243469) (lf 954875276826345512) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 13422477384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 14093884496544902529086) (lf 855785095410728998) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715631349911) (lf 14227767303) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091763) (lf 954857687056285740) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 126458467762266) (lf 1794139) (lf 1794139)) (lf 3211559))) (node (node (node (lf 738671712145571973) (lf 3424599) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 14966579351) (lf 8412490002516081475612) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150531) (lf 8456699956) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941383) (lf 828744804203675660) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (node (lf 127005875364007) (lf 94563771711528) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455107) (lf 8634103149472806371386) (lf 113813212455107) (lf 113813212455107)) (node (lf 1949872) (lf 82468741349398) (lf 1949872) (lf 1949872))) (node (node (lf 117108257235091) (lf 116557561364532) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 8053768232) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 954875279644983372) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 999900283755282474) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161576596) (lf 15301640203) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7010591510958326464662) (lf 8634112148975479734316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244874) (lf 15301853284) (lf 122060489244874) (lf 122060489244874)) (lf 3211569))) (node (node (node (lf 79791760605869320014209030) (lf 3342687) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88521290514576) (lf 102265050841116) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217785703672605851654) (lf 1026920777310191670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121000009) (lf 909828289194442764) (lf 8121000009) (lf 8121000009))) (node (node (lf 1695919) (lf 918820095219302428) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 918834384642424872) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 1026937269984591936) (lf 59928820162635) (lf 59928820162635)) (node (lf 1728691) (lf 7969732118148251156512) (lf 1728691) (lf 1728691))) (node (node (lf 47832446984211) (lf 100061329932299) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605713) (lf 819749693805723692) (lf 35737416605713) (lf 35737416605713)) (node (lf 14497259730) (lf 1053954471447314508) (lf 14497259730) (lf 14497259730)) (node (lf 3293455) (lf 1071965575314260038) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 126453166358630) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104749883086422042) (lf 1053944574500094004) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913148743045081579550) (lf 101166210785318) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391803))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 286725) (lf 286725)) (node (lf 6862900449933387776138) (lf 837753097467265048) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 125351036977204) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967062686) (lf 828744803935240200) (lf 14967062686) (lf 14967062686))) (node (node (lf 684626317392527492) (lf 3211625) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2885984291) (lf 85769960554524) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 125356540198966) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196221107966115880) (lf 999876089398984716) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 3288473613) (lf 10470088732) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 1053942375476805672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 14630469696) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 855785095008075808) (lf 958517) (lf 958517))) (node (node (lf 84023517546408279848181766) (lf 918836583665713163) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11215908654132681310224) (lf 1026915279751774252) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721031) (lf 8412697198885266473044) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277077) (lf 122058139484240) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 88521223397517) (lf 112160387203096) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 14227767348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 1071957875511640072) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351717) (lf 954848891365916700) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 8412616119798322495546) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857656139978) (lf 828753600833699860) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1543675923) (lf 112159514787880) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131685) (lf 126450682822696) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 128650914381888) (lf 6375989323) (lf 6375989323)) (node (lf 1007723) (lf 855785095276511268) (lf 1007723) (lf 1007723))) (node (node (lf 48929945346057) (lf 126453166161984) (lf 48929945346057) (lf 48929945346057)) (node (lf 29140480991253) (lf 8043699245025388494892) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 15435874390) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 1071975465952673860) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 4228112407) (lf 918820090991149084) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 15435874356) (lf 4765294659) (lf 4765294659)) (node (lf 15369781412) (lf 6272559594774731063308) (lf 15369781412) (lf 15369781412))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1026915284114751620) (lf 8634112140179386712092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118760746303624) (lf 102262635151418) (lf 118760746303624) (lf 118760746303624)) (node (lf 13503516619794991923246) (lf 7969732112650693017622) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 954857684640038923) (lf 1220629) (lf 1220629)) (node (lf 96768634421388) (lf 112158239719464) (lf 96768634421388) (lf 96768634421388)) (node (lf 1513254010252492816) (lf 128656283091016) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3195139) (lf 972878685722574886) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 1026937272601968724) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505339063) (lf 8412697176895033917484) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 8634103167064992415834) (lf 51133398212635) (lf 51133398212635)) (lf 3162411))) (node (node (node (lf 1122439) (lf 3277145) (lf 1122439) (lf 1122439)) (node (lf 35736342732825) (lf 918820090991247388) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 837769594302578742) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 828747003226963980) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302673) (lf 918817896196046872) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 94566053412904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 1035930177333149754) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007699) (lf 6272613645666841002010) (lf 1007699) (lf 1007699))) (node (node (lf 117108525670533) (lf 1138740) (lf 117108525670533) (lf 117108525670533)) (node (lf 11745452199) (lf 15704342568) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 125358016593996) (lf 51132995625029) (lf 51132995625029)) (node (lf 3326217) (lf 909831590682116158) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 15704342539) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 94566456688684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1032312) (lf 6241869909) (lf 6241869909)) (lf 3375413)))) (node (node (node (node (lf 155659) (lf 3309887) (lf 155659) (lf 155659)) (node (lf 8043618172539877081226) (lf 83570937102360) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 8456241204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683))) (node (node (lf 900803498022609030) (lf 3359083) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3422871587) (lf 8633977032190565351452) (lf 3422871587) (lf 3422871587)) (node (lf 1035937878814244998) (lf 12214845494) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084331) (lf 8781325800401094754324) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5435957257) (lf 1026906486276390940) (lf 5435957257) (lf 5435957257)) (node (lf 102815948431523) (lf 102260353220648) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 119855223881792) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147479) (lf 972878685319921696) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488019) (lf 12482723851) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 14228062292) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 909831583300091966) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 87971467575444) (lf 8486457120597125791768) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911309471) (lf 116556286296116) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693667) (lf 891787498379329544) (lf 7315693667) (lf 7315693667))) (node (node (lf 81000834017453136398098442) (lf 3539315) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 55528357437477) (lf 1053928081825906716) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 8633995063081749282874) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742821) (lf 855765297624760340) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 1105960) (lf 1812127763) (lf 1812127763)) (node (lf 11068262641749675245580) (lf 918844280247222312) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 8633995070778330677320) (lf 7449862223) (lf 7449862223)) (node (lf 1007709) (lf 999900283352629284) (lf 1007709) (lf 1007709))) (node (node (lf 48930482233353) (lf 954875276826345483) (lf 48930482233353) (lf 48930482233353)) (node (lf 1387172460461588500) (lf 8633995055385167888428) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103972048106303450790821912) (lf 1053967664244621398) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178785) (lf 8191327255104513048646) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 10805829783) (lf 1053928081825529884) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1035953265466703924) (lf 5033746499) (lf 5033746499)) (node (lf 7449927719) (lf 666609715228344332) (lf 7449927719) (lf 7449927719))) (node (node (lf 139271) (lf 3539325) (lf 139271) (lf 139271)) (node (lf 88858040197222780681601030) (lf 85770363666460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174317131) (lf 981886981804605498) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943823) (lf 101165136642070) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 1026915279751708683) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 14227767336) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1035937873511891016) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 8781505954281794551846) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 8053768199) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642841255) (lf 126455380754476) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 1035947769519194202) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 10625612834976808796176) (lf 1035913683047710748) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681115941660810297348) (lf 100063611715638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 7453205258689818394636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 1035911486507892760) (lf 1433739) (lf 1433739)) (node (lf 26940786663433) (lf 112155286732840) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 1026930672914726976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 128652189450292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452263) (lf 1053967664244621352) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 13691240524) (lf 51132995510293) (lf 51132995510293)) (node (lf 3260685) (lf 1071961177267748926) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 983051) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416630936) (lf 1026920777309929524) (lf 12416630936) (lf 12416630936)) (node (lf 6241820701) (lf 1053967665586847844) (lf 6241820701) (lf 6241820701)) (lf 3506485)))) (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (node (lf 15944730714125) (lf 1035911484024455192) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211743) (lf 954875276826345524) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 828753600028393480) (lf 7181492323) (lf 7181492323))) (node (node (lf 352267) (lf 3506539) (lf 352267) (lf 352267)) (node (lf 12013838499) (lf 8486421093999130017820) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1035927978309894198) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609034) (lf 8781343814799604269076) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 9731940489) (lf 3489988619) (lf 9731940489) (lf 9731940489)) (node (lf 129205167055019) (lf 102262634922024) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758972044) (lf 983104) (lf 13758972044) (lf 13758972044)) (node (lf 8523800631) (lf 972865486348386336) (lf 8523800631) (lf 8523800631))) (node (node (lf 819742003801809030) (lf 1053944574500093963) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557187603) (lf 837764096744439852) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215052822) (lf 1026937271326900308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3490073) (lf 972881979022901310) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 1302559) (lf 126454038577176) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 125351037157428) (lf 105015844126878) (lf 105015844126878)) (node (lf 7315693637) (lf 999873890375827464) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 88253503491431971867082756) (lf 125354795368476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 116560715481146) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 8781541973183208931348) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 126453166161960) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292645) (lf 1026930672914726952) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 8412670170690432434248) (lf 14966972615) (lf 14966972615)) (node (lf 69826975227999) (lf 8781623046772594769956) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84122774184073) (lf 1026932871938015243) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 8412670155297269645356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564360344) (lf 128650914381910) (lf 14564360344) (lf 14564360344)) (node (lf 3326241) (lf 1071975465952673872) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 12819095707) (lf 7822194192156302082076) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 126452293746740) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 7969660049559096819724) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 3441023) (lf 253963) (lf 253963)) (node (lf 88859811120685952352403462) (lf 94562295316520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 12483231802) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 7453340372176197894166) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83418980732527781374738436) (lf 109960223064116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 116556688949288) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 8486457149184428113996) (lf 6107586579) (lf 6107586579)) (node (lf 3514795) (lf 8781650069469870669862) (lf 3514795) (lf 3514795))) (node (node (lf 119309428072601) (lf 14630871130) (lf 119309428072601) (lf 119309428072601)) (node (lf 135802505322663) (lf 8634103141776224976940) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 126459138850916) (lf 122610245066907) (lf 122610245066907)) (lf 3457325))) (node (node (node (lf 79791760533807327459983364) (lf 3244383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 725166411895472272) (lf 7527091322972686172188) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630687883331) (lf 116560447045686) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121016393) (lf 828753600296828940) (lf 8121016393) (lf 8121016393))) (node (node (lf 1695879) (lf 85771235524636) (lf 1695879) (lf 1695879)) (node (lf 3288670245) (lf 8456142888) (lf 3288670245) (lf 3288670245)) (node (lf 8634058124478159274122) (lf 112158239719488) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 972878684917268506) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 837769590141796363) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416622125) (lf 126452293746728) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 8634112166567665778764) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211535) (lf 122058139484228) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 125352782102539) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909034) (lf 12482723892) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451415) (lf 666609718516678668) (lf 69825364451415) (lf 69825364451415)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 10478164982626875818004) (lf 837753101628162072) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 34638576148527) (lf 1035940071326974004) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 855785093397463048) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 3285391) (lf 1400971) (lf 1400971)) (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 102262634971194) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176132714901618730) (lf 7969714097152671875092) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 11879456905) (lf 102263909990440) (lf 11879456905) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 5771886632) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 125352379449408) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 828755800930730020) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 524299) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388627) (lf 94566456229932) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1053958869493825620) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 972888576092618820) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 6375612447) (lf 774704900767809564) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 14630469684) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076771388835266596) (lf 5682263784414951669772) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 94569074278532) (lf 10470015004) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 954865384040333370) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324303) (lf 8781650059574266019860) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161207443) (lf 94561490010123) (lf 14161207443) (lf 14161207443)) (node (lf 96768634470564) (lf 112155958018088) (lf 96768634470564) (lf 96768634470564)) (node (lf 1513254010252525640) (lf 1026930672914841672) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 14093884496544902398014) (lf 101166210383910) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119307817394327) (lf 14228185172) (lf 119307817394327) (lf 119307817394327)) (node (lf 101717107957927) (lf 954857687458938924) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189267) (lf 128657491050586) (lf 52233044189267) (lf 52233044189267)) (lf 3227943))) (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (node (lf 14966841503) (lf 8486276978811053899804) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 837769590544482358) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 675616914483101708) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647199) (lf 1105931) (lf 647199) (lf 647199)) (node (lf 819750800901554310) (lf 981879282806915112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 1026922977675739194) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007735) (lf 972859988790247446) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670547) (lf 119852807651339) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 8456421416) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 13690912844) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 855785096081817648) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576584) (lf 15301959780) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653869361651925158) (lf 1035922480349102124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244826) (lf 15436021862) (lf 122060489244826) (lf 122060489244826)) (lf 3244337))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (node (lf 88521290481808) (lf 837755300651417628) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 100063611895862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8120999977) (lf 101164465651724) (lf 8120999977) (lf 8120999977))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32438747504683) (lf 954863182198259752) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 116556286296128) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 828753601639006240) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47832447049751) (lf 981884780365135883) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416572945) (lf 837764092583641132) (lf 35737416572945) (lf 35737416572945)) (node (lf 118761551708308) (lf 112158642733132) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326223) (lf 111063023091786) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 9329164408) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 102262634922036) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357382577569822) (lf 101166210834470) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p40784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25488e511f876a418288ec12f076a428288dc03d01591df6071877d10f622843645119a1461f2a88ac51d00be113c88a511780be4456251847ca227038c3bc90a300f11dfe3bf80e2a2231ce4215510f80be068c0c1510d8d2a136a885c3b105bd442685188468e97017c3a550d38346434a883c77501c5441616482d0a1ef43dc07148a9918e22a43784af9882a2be2881c05f05d6010403a510187ea109a87fd0a30fbd43f602f8043096a01da87dc43d070d43e639c86c8a0c3017c848887b0f860b3c00a800720c1424602f87650f264242843d08705a943de3bd880d913e2032833c0e320ce09c287ad08b0f3941a600d80e320d21d1a3e7c87b0f9d43ce09990f0832b01a40ca50f180d209740c9482191622082877c295068520c64088830a1db21ec3d05083a106038a875c059067643a614a82be8eef1ddc071506b87ea038c83581ea9fc3038c2a38fe10ee9439e8648442a1cb046c1c650e3852641d2870d0a30ed90c161fa8304a09301ac82450df86c610da86ec0970609436e1bd8442a1b3105421f50d78492091c81f83f921ab23543fec8c70ff9434e02f810b047609ac0c090d1a1161eca867c89f0f99433642688110ee51dc63e7887b0ee1432e08d833d0719426e04d811b067a426a864c8b7102d431e1b082dea18b1cd445a88c71189423e07380f3211d430e034813303291d5e3ab8854a0930d8482450c191aa21b6463886c987317dc61c50bf8e220edc178843ea05b422c3e547fba05a1fea45bc8b9116d42f63be80e2909f231c42750bb8e0e0e4c1d550b9887e40c681887faa16f0e4c1d450b584ae10ea859c39908420fe283fc11920fd234646988d1207d1e0e3c188c10ebd42c608e81bb010d42be29d86088f77045c3dd504d81ce03b4826509f8e0e427a856c06904b60f140c850ab823a09da84fc393213d1f2607190690f911f1e45f87c6a1530a3432a82d6a14f22c43df50a58f66428e4588760a143018407190890311427e1d4902707f1414646987fa8fbb1f243ee83828ed723043b54fd7a0a20e0a461c6f10e6a3f5c453473f91861cfa84ec701118640fa3adc75b11a21faa84dc0590189426646087c8a10f421c3df509580c64252841c775117e1da23ddc09b00a203123a9c05100a608ca3a7c83101c61d4c3bf47458f761f0c3a2874f0eba20bc841482b8ef2038a3a5c0e30eea1de43a2874b0eba20ac841d08300f1425e458882aa12b0a341685093889e163c241509180ea00140c047dd91821f72847c053010d423684480e2a10b4214071508b91621e3a844c78f210f22c43bc50858ef63fe40c047e38e9e1f8a841c00908f9420602c82bea0ff026c115904c8f1722fc3c5507d80c2418a83dc19b010d41e603080410216068c83bc075209f038c827875ca0eb0db403583c305bd41ce44f879ea0bb41743dd507184820602837c8bf0f7541b603380868f3723043cd4827917e209a835c79b20d323043bb5067a09e1eba105c09d04154196073838ca0c7038c3ba87450f5e09b23c8c791113e1f02830c18100ea417e3c5905d917e1d7282dc7b120b323043c14fef81423fba82bc74f0f85415646a8891918e2242164c7c301c61d3c3be42c18582008c164420f813a083a829c28d059d083e09d820ea0a3038c3ed904f917e1dd2826c0570189412e035836d20930a4c16f408d80ce0232823c025006e0afa822c73d118723443ad87f991861cd221ac09d041d10ce21a80f908651d663ac87f8a04f409c3fd5043853a0a7c37f47578eae22ea820c0b90a3140fe38587eaa07b22d43f4c8c70fd140ee1b9843ea0731d1481bc8430a8540d612f843701fa182a819c299007140c63ad8812a05f1c5c39f502d8eb6204c220502b88820ee440987f391a61fca3f5c7250e7d1d563f584410eaa205a814c8d1204f234c3f3502587563fce39a8ff30fd51c8e3808722a04705ec1dc48ab91561bc2428c8b910a121ae43588d30f491e5e3ab8796a04321c443f8802a03f234c435501d82420e323fbc7550fee0ee242cc8d310b1406e204840b07420c7280cc8b90fd5405e0bd8592a02b0da418d501386ce0c722abc54f0aae11ac00d881d117e1d0a808c4e70a21403e38b8419076d4036382859d0a9a15c2805c297052a1032804c409081a027c14a83690639401e033811f010d3f7e2298fdea00b0284298845309ed38c659e8d5b0cfe3552717ce2f1c6a12847184e2f896e1294717500382d200cc162500187061eec45f87da9fff039c0758604900f22fc4034ffd81d603ec13c448b80da122a7fdc82d1ff3227c3c84ff781e203dc01c4ff58e6a220c7f9c8b911910a6614b82990dfd3fc6036853109153fbe29984f69fdb14ec07f4feb84a618127f4c11d049e06ec13c4281823a019c0e9808684f70a04073827a9fcf03e413e4fe580ce047c0454fe3904e3f8645f88429fbf028429884ee8c0f094c13b46038c0e03ec3014fdd8e6a10fc46288c710293f6e2f4872909a21ac47ecc5cd0e6a21ac7ebc8d311853f5614d831a9103231c4404fd386623f4639a87d7114a232a7e7c7290bd213442e84fcd8cc23ee27e5c139028608ba7e4c8b31f8f234c4684fc58e021c3c2d287229f87050c1044fc18e021c443914fbf8ab6157401c4fbd8e021c8c37283a89f771cac1cc841307ed3ee614d836705cd) (ReplayFast.packedGroup 6 0x45de43f877f0eba20c403c800908f543462c4826d21a2060a8bac34d0c9e400680082d08d0f0b443de87c5103e20c4446846f08fe167c34351738b1e06228b8c56d02ad45be0c190f503d945b63b880a8a2d71f8c1c351698c96124a8b3c3f303d545968518078a2c71d443f3516180aa41b28afc65122bb111c23e515b826606428acc53901fd455e1b88436a2873fd431f51418b22217c453513b8f1641c289bc3f3086144ce1e28196a233446403c51218e6a447640c8440a237091443f511780ea417c838510f8a46150a886c3710871441e3f987e68fbb0d2c19382870fba0c1a15bc2b70f721f2a882c11d038e43ee029906ca1f304cc0c943e5834641c21eec3dd0dee0f923bcc06b0ef143de12590f6a1db14bc87c507d848a41f286bc0932275421e03191048e7f018c84345578e4a1cfa2aac5550aad42ce2929136a153090486b474580ca1d1283cc23b20f1427e1aa90eca13b018c8a14305812e0c12849c10f224140be2908546a0070d3c87d48d381324432467c099226523361ac911c9197019485448c78a4e424a462c7252139230602d9002917f08ec8a048b98476443a458c51f222d22ae049911a914b1cac84f48a38e5642ca450c725205d01e602f807880eb017c03a407b80be01ea03bc05f00ed01f602f807c8d3f1c9c34f469b8e4e1a6a34ec7270d391a6639386988d2f1c9c34b45d38e52174a2e6c7290b9918fe381863e83d702540f542cf80c60b3a056c093015902c604980b0860f025c18341ed812a07b20f8c09503e111fe032847e88fb019423e40a9812602a226bc09909ad11ee032847a89070194241448180ca12020f7c09503dd0b4e03182d285af018c16b42d180c60b4216ac06305a906260308188830701840c1418580c206120c3c061030d0606030818089ab026426a44d981321362055c093015502be04980ae875b1c1c1d643ab8e0e0eaa1d7c707075d15d638285748af31c142bc45778e0a15da2b9c7050ae50ea638383a88613025c18444db8132136a39dc7250e750fde39583f68ba31ca42e845cf8e52173a1fec72b07f90fee39583fa87f31cac1fc45718e0a15c239ec7250e791d063928740810f01a4043489f917222aa42ec8b910b9220e45c88829137231c462483d918e20f23eac8c70fa91e9e46387a68e9322c43a4488991622222432c8b110c91ee645887b88f0b22c43c2487f917e441a3a1c8bf0e8520ce45f889a903722fc419481990362062402c81b10091fc640d87f08fb3206c3ec47ad90361eb2438c87f10e1217e43f885e90ab21fc42a484190fe21023d5c87f0f5522564528894907f229441f4885914a22123a8c8d30ea1223e469888e90232044451488d9022223243ec81110f921a64088868909b204442648259022209243dc87b1141222e43d888a90f3227c43c4867913e219a3dac89f0f691d1e4608746903f230440f4735919e1cd2464c8cd0e6923164628734915f232c39a48ad91921cd2378c8af0de1229e45686f08ea3229c378401b8ea2006a3a6c74d00351d263a4801a8e8f1d1c00d47438e86006a8aac3f504860d54213513180c644c2838c12f00c241c28a6c2392299454e08b805120d9431e03590c6a16f1c1c85b5013813e404a80ac09f202913be05084ee8193026c0644fcd80d63f3216fc06b05bd13c605084f089eb028427a42e780d60b9a171c06b05c50b8603582e085cb01ac1724323813e0c8a18dc09f06350c7604f831c863f027c18f4fd5813e3f52190c09f06411236036848c832301a40c8419980d20662044c0670111023e033808e818f026c06340c581360312065c09b0195064e03481928117019c0454fc3813a3f0a104c09d0411081e04e8206841b0274106448f80da123a248c06d09213fc62298ff09fcb01547f24fb980d63ee2858c06900a242c28a8c1af04d9453e0cd90c2a29b0254094821303d5452e3148038a2931fb43ebc8a50fad1d863b088b10fbe43ea0cbc069032d3a76034824f03760642737ce6f042a084c7294e6f9cde085c74e5147869e044421e8380836f01a412781bb036d43b604b824307ea43b40f5514585d20e0a83dc051022e019c83d4385887a0e1287bc5f5214206242fc8793101e10aa2fac5f70bea43dc215449380da124a880d08b101543b63cf8308a19f094c3054ffd9ffa182a3cfd0cf0f3d414e848880f90f6203a3dfc35900c6090c88087bf20a51f0e87687c2a2870d6412183f520a610ac3dfc7bf1162202a768cf43076a3b4241dc8111075401e02a9006810f014c0434799917e1e628a0c127033a060289fc24f01fd1f263e483088ef70dac36c45cb80ce015404545c78b96171c46140e38ef6038a140c055050144f62a88fdaa277420c05641b7836e0642885c1bb00d2064c0dbc0212161021e0db80868f1f03fc01681928f0f227c3c3477980be038c02f877911621e3c885818084d710f41354ae995ae2b5420a8ae8a273025c8505039904e1d723bac0e320721dd289bc05f01321d3c88a51358f3620a2899c44f2219421e84380e2a2630d4c829512f9086151a41ac8c1106944b604f835f01fd13ce05084f2a257017c0718775117e1d7403c8007220944a61c580fea113038c8448182a24f0f5421d51258236448a27bc0a109ed3f8e7f18546a24701ac1b080fea24312bc2a0511d8486)) (q (ReplayFast.packedGroup 6 0x204436352f7a5ee1b1a350c5350d42116c278486b915e225434b478f80d21e3a110c86b0441215e37186e510ad4c8e12892a0a643139c28b531f8c36190298ec61d061a1aa298dc0c306854c6635b82af06f60cd298bc41908814c563838e98893b385c79f849d1e814c4e79c8f430d2a3d2a988c14707594176456901907513b7682e80789d973b2c79d83b51ebd398e050809d0bc1397e76e8e6309f6397a76ec4ff0a063b72987c44f20d14c361b98334914f229c42a8570a6171aec39e530982a24c1e1d593058fe222f439153038136007c04f802f26030b141a252ff8136027c1a152fd910a1fb297dc391029a0eaa97cc39107554bde43d90bc93eb27d44998671126d27d633c867f13e949ce93987349d333fcc85b4e6b916a1fa485b4e65813e39947358215042e3a62735ce650136027c72382131cd52576268869691ef13442e648e98142027477348e591ee2574472815311d125760a7814d12b923de47088f702a223fa811c71d2045215e2b983ab0fe2215a97ac09b013a08c2773c5590bc53a46076802d0331200644a88009ccb026c04f809d1cca3b9c10c8e90a3f314948fc52f3a4461a62978c72b11354bbe38892ee8fef1fdc46b52eba5d60ee2977c3b925db1c8c975c75911794ba61c99024a5cf00f403b90e111554b9638883990756441c1dc52e3913e235a970d26d0ae11d3e3a7847aa5bf0d9c14d82e0a5bb12d417c863b166d4b6e87e92d9a0be060296bc36125994b565a88b3d08c62cc2969c2a105461bfa968c3a10dfe0a8c20652cf812e0d2c85e52cd85260b82965c65509014b260979088a58f0d64125882aa58b046c19c80c8a587095c2018206a5831c4c39e52bf8242094407f52bd82424aee12980fea5730d7c19b92b7852a0c6a95ac11d22c14ace2208815102e1fa445b8fbca563015404448d191a222ca957c6130c7d4ab695080ff013a1032955c4ff09f6393a862d0c51f8147968f2847aa18343042e752a98232395281cc51f094640e424047dd8d2a1f72953c5c909a94a968848542a547043c28e9088a2e301348b852a1813e0da407f529f8d5240123c1c4b30ada1e0c03b529d824e04bc71f47838f06055a94dc141086942260309088a1eb09040f590f503054a66143832b21b94a5e08e81d501114a5631292938e3e1bfa948c0bb06854a3e1a58287064e0c1a946c52d0c9a11f2945c0fd01d60b84011808aa513095409d8198a4eb14c493a508d847642340c3528788064052942c69908220bf42035283a032205a940c39b080d17e62fc86bf0e7549fe0618234a4fb3f1c39d4171826a081a0b5c171004205aa93dd2570af949e61b48438a4ef15642be527588a61232939c7ad044549c6376863ea4df0e443f883a8a4db2154464526b8ab215fa934c8b52471499e2f684670a1d49962fb85d2a4c710541fd5261818607f4119525f8ab2160a92ec6b30d371fe4447869aa4571c2c915525b872210641dc5259915e225434e52578df219023e9c88f0fa549560fe925389ce178a928c5f3207d493e3ff901921754936189840ca49717cc2ef52498b3e48f42b952478c3a1a9a922c4110811490e27385dca48307f42ef523f871e0eaa91ec855247722ec39152398e161c8a91bc369086d48d640f8844a46722d4391523182ce160a917c6210c3e00e2916c5590bb944a61c49128a40b179c90250c9a1921102915c59b0e4548a60b1857ea44f054c11152258b3e482a911c895115d48862088440a43f0ff490ed0510f49486e18986a8a4331cd436f8722a42f1fe41c9905107f948561898406a4270e4c1fe5211852a0c72907c099012e481a906c8b71125482e8628722a41321bc45b8722a40f184c34e52058a9e174285ac369080642d2901c063105e425c82b882b00220b42900c0990a5221fa8ffc09b023203fa8fec021057d47ee1fa842aa3f3113c25491f788fa40e681c8078a3eb14dc12685d70c0947ce030858f118e3fec0c451f1808a018408291f1117e1e2c3b451f1843202a28f7c34f087a109a8f6c043021a0bec25a8078a3d7188c35351e9869e10f485e880f084d479e021849d08fa479681c8076a3c7014406351e182763a728efc2550276081a8eec5d71f85476e1b1838c858f1bfc14c80390c3e0b1a8ecc247076a06028ebc135049a089410351d58212012428380aca3a716240c451d184b6064a8a5c62b2295473e2de8604a39b00d409b81390926472e32b865d0dfd472622b84550dfd41ae04b835520d51f2604b835507ea1f228e3d0990611417682e82d09da33b447b351c5913e21bc2e651c3a0160b128e0c2852206417416751bf897e02228dec52110fd46ee034825b01fd46e601e84af0a0e01dc87080aaa36f12e403b91b58ece46ce4268546a36309740c851af804241b28d6c61d0c8146ae8cf8436a353070480351a786ca0e3289fc069227d46961ab882aa3470fd41aa87990f8e468400a8308a3430fd412181eaa33f10e48cec39b08193fb612f8feca337111c23d51998d9e03fa8cbc8110f8946560998198a3270b4400c847ca3230f641e886fea31f14dc249518d869a193c3634fed86e23fb28c5c61d0d5946260548155230f1e143b6518584b643e28c1d0a504d9460629b848aa2ff1e640f6517d87260fda8bdc507015510c61d88430a2f30ea43f48815087d) (q (ReplayFast.packedGroup 6 0x78c26f82fd0142133419280a306760ce405d9423285a50a48ef92170c8e183c37d86f30c364f0407c834906d60d9c1f38801243e24143d489bd196e362c6c88c7719f609f435e84211e2a3e647a78f611f3609940898521059a3f5a482ca7d120a2afc55c8a790d7a10847cc8f4f1db23d847cd8521059a092408a8fd68f53489c3d487a5112a414434f92132857334c35e8cd8a43f487c6c6480197ee31246238c4d17da1af445188010d3d485ea0c8707242e1c1c90f942b0e4e489c93987a50d5e41449098cd0a8333114a079419189150b64f28963120e26fc39392730d5e19244ed5217996e362490b8d8ca8572adc53e92178d5e485a90fcabb243e3352a14c30b040603faa13c9db13ca258c48389bf0d5e1c9c9395425a1aa1cf2a11c3692586095c01380fea84330a4616940f28331c0ca0c541f8e4e50663579418a83b15cca0dc6ef0755485e3959216a833184c92c521f82a60e4c90f8222a4e71c140a99272a82f1c94385920aa82b1a74376861307fa2fe2a09cbfd24c6316aa08cc0b0d5e301aa07c72b0e4e2ff234dc7270d355036392872718b5502e126827ca687043c9a148398a5220e2a04c25d0331434611f90d0a0d7090c83547c984861f220acc04d02b14d4e0879352a58f018c96351518216454281cc10f207147ce12491f2a3f70d548fd51cd8a7247328bac2f122e942ce08790b2a1531c9485453cd8d5e4f329ccc04727314cd61229334a3a709248e952cb8a5a4b2a8bdc10922f54afe1b192bea1eb04bc87a52658aa249928dcc10923710c161aa8304a05f044c81750038222400a467c525119d232e1ab88ca918f019446353c38a3a4f0aa03c259277d4eae12c93aaa73f01149cf532f849e4cba957c6af255d449e12d9126a80b106445053ff84be443245fc061117d22ae08188aa8baf09642eb532580a24c928eec25923b93f561b38fd4a7df4fbc06347d3a7fe024c04b894d13ba1f4c4f35403a7da4ff40645401a4be13ca9ffc94d05662772190c4f309e200dc22c924106414ff6011802527f70c7407e84f0a7f319543a253f783fa17829fac1fd27e7177c37e840ca7e3025404b9212a7df009402b925f09e94fb607480eb063a00dc27853eb8a760dac07f53e985660cca9f3c1fd278d483e14982de8fa70ccc3e9920ea7cb0e6c1ef53e386c20b920acc56d02b14f860198021058947de14982e285a747dc16953df8e3e0f8c9eec6fb0cd54f6e30e8642a7b3068c88f53d7821a1d129eac6fd07c54f4e82f8076a7a3111c23f5195832e46540f04745a3ee1d12995c28d26554f3e02d816ea79b119c9574f178e321c3c38a8df29dbf3c5c76f91f11d0938be38f861b0cc90a461488e2ea797103419b9008951b305469b815315190a462548290965f119c2328b2e8baf050c2eb51e3822e478a9e4cbcd08ce2ed29e3c5590bbd05c612c8170a78b189c01c53c3889213ec26a50138536404a9e0d2d30dfe1a94191404f809e12b431d846ca77f14cc9ba53bd8c52139435353bba7764ef452982b114b94ef615682af14d94eee51f8a4d056629029dcc12104fd4ede67d859f1a2d4ed6189833ea46b0d8417045a18956141c084851f088e16849a49097108e15022d0c4ab0a0e012408485a108d648d42a053b38b4216946c753b1804a122a9a2c39111851ee632a934485731db43dc82b8a75f179c2a78570a75b1cec7e48722a70f0a149c353ab8bb208229d4c23b022242229d3c2bf0c8d4e961d890b49f1b1bd437e83e69ebb3e347c186951eb94e8e12493a18b1e060a91dc54d10bf1c3c2c8885f24754e7e10c810501554e760ab87850f39461e0228105230d4e6e32089ed8df2160a497c9ed0d0624ba9ccc32d01594e5e2fe887d0f294e564278574a727066c1d883eca7231fc41d7538f8e1e1c8a81ed03d07554e3608682ef069a21fc844875d000a01d29c5c28d210d42561a99094a3830bac8e05389876210e29c3c2e9269d4e160d2823b04e14e0e0fe934aa60b4c1485d53818dca0eaa7d5c8b50fd24be2148c4bb097a3eaa147c291051e1d429bfc82d212e3fe4415800f0305447e1ac911e8cdb1fa41d746698cda1bcc334537d8bba08228c3c219230d4dee3c58180a6f31c2c39d537789ce1a9a9bac5d90c114dce0618518a6e3105481f536f889e1352964c24125914db645a936b8fd20ea28c3c0ab230e055a8fbc019000e47da9b4c54d0ae145e61c89178a3cf111c8f35367a2c60ea29b2c41107cd4d8e40f846a9c47388c0d28e069f6306747034e8d9f62068c0d48e8c9f633a6c0cf8ec09eaf0b5c3c881889ea73ec47a9864d1ead3ec6328864f1f614d8620c88a126bf10fc9aec81911b94d6e0fe822ea6b31fa41d55357866e0e329aac2ef05d63c8a9a9c763105a128c23d800900ed4d4635186a50cc947be11e91eea69f0d3484347458e8a0b42815c241048640aa9a6c32326970e6c2045349888e126423d5347850a4d161ad82d0a68715048b2d165108d4d0629c848ca67f03ec07581bf04fd4cf636b86230cc9449e1b69126a67703ac07486d8a673048413e45d78bae10d299bd04305bd20e626b86c710f620e299ac5c903e14446125835d22214cce120812f03114cc622d86fea65f06d40c9532d8bb23f7a995c35305ad4ca61148170a64f091c0c45325822e022a3e8c3070fa2) (ReplayFast.packedGroup 6 0xac17e948d2896078c01580a1099a522c76c945d026a00e422d86ff0afa1c242cd8dbb1bb636949048ddca8bb133476c81e30afe166c6dd8ddb1b4a51746ee548fa6165132a46c30f0142160c09a8f4f0071522e0f184cd0afa166ca44cde31b5236fc6f2945d8e1e48269049264a89700840129443841203ec27b49a98142156427184df0bbe26a440080c303f607dc918944b288550662cd857ca6171c043818c52a427484ca2848018ab2177c4009213826a160a400c5590bbe26a405084df100224140f184e305fa1334a21945105460a5496986470e12122ca0c8707290e507ca2e8cd11a86376c6ee9213082a19dc4028dd711ba4c2c33454879bc6376433e8d46a8331334a0c54798b4636a24d4c4df014207f410294450ab20074a28892f925e26a24d6c92f1359432620c90c8935724bc4d554518afa160c2d98168a88b50b4a1454218e4e1c144568f992032183ca3c541181fa13da974c257086d481e0a390baa1cf45f486a87eaa04f1c14a0f8ddaa04300cc21a4ea9828e0eaa07bc0c324fe08c40a381e307561bbc2e8402b805603da3d4d3730f51374687387229b9b0bf4a0f4dcb8b3e36926e3c6af240d3716383941f1be1361e0f1920496f319fc5bc4d838dde0ea2671c71708321cf266ec27301fd333613a816c90e7051c0f1823281ef03dc27b480385fa1334a2847a98f523aa440188729977409c8be4ab58e561c1c97448038e0e0bf426694111006507c6c494111006133417e8707283e2ad455b84cd05fa1c1ca0f8dcd19a12ad6a098905200a0bf42668d87156a33346e5815321761fb444a86690d3e3712401d41105fa13346e38cdd1976367c55181e52426200c4388d8299bb50446e39413120a401417e8cdd15822b2c3388669158d33762668dcd200a33a466e86710cd2338a6e6c1e5240a40849094dc7a82624148028dc71ba219c43348dcca82714d41b5948690e73aa43d4887328232ff419180fd281f13dc7a7c45b0c812ff6151944490e70bf426694210e0a3d3c5fe941f17f231045368c5503ca4814439880507f610546034bfd97fa310c538948903ca21cc402941328213d3e382940f0ff2407ca44941f1e9e2fe462081e514d952265fe8c4314e207949025487864600dc27b4d83a4ca360aa42c5a71a8d520e2cf8da8a903106497c947fa0521cf2a3ec7130d7a1a7ca3e9437912a1044a1b547d8a9e1c9c30b87130d3e224c44b889f10e20e3ca399204a8f7095409d8208a83b1c8c45a87e9109e5072a3cc6ed075a0a9c32354778eaa4be2a3ac59f155d51ce0f18408a8e321542bb546fa4da15daa36c2df0cd151ae21783e0a8d3224c80c83aea8cf185c7cc4ea9a8ca3aa2a1ed43d1b2119b633688b4a8cb14d4a30d4650db92916542867f148951566de94498bee369aa1ecdc31bce36b4a1e8abe9d5351943d484f708b6190418787a909ee009416284cd0f5213dc0158035004a05bca2a834701420c2c05d80ff068e02ec187830b05fa3aa4991934d07d65144383944928c242343578dbb156e376c6d2943d8a9e50f2a30cd151bca36fc6458da9083217dc7b64ea9861e0c2c17e946104c210bc16f83eb28a61c1ca2487072876507c5b18ab702a63aa475382e91d455186187830b05fa096c9a683eb28a21c1ca309449a8923632a30c70728ce5184a0f8ddd156e321c0a984191d55519e55d8dd916ce054c1588ea2a8ab5154a32c3390a315176a0f8d10a8ab1ea427b845b061e51541a3864128b9518e2a6943ca8c34234a2fc6af1a21517627b945b804a0b12a2ac7a909ee078c22d82fd099a028c19d864728a65154a2cc707283e36243d2c7a5244e2ada3d2c7a5203e515e9028dbaa8ab363455d92270f4a36fc80f9204a8a70bf4a28d415289a31223d4d3730f5146568ca81dea89f1c14a26d41f1889512e014829522520d1aa20c0c3061607f493082310bbe04e499786f50dfa50b4204932304a209fc0359431887207241f147a98f52177c37c8561286a50c427182fd01421334a208d8d28961c1ca24d41f1b1123464688722a8830bf405084cd28965082a18c7a9286a177c2b086f90a965104a2494308d3f185c35e869ea893138c0509449289750cca229442a8931c1417e84cd283e369455b943d1bb5511e20a8cde987b1c3c61e543189c60bf42669419286650c4a22c2950c8d51063d485df0a963124a208da8a8870c8c07a8038a8832aec6f1943d82a64922a1ac5df0ac21bf437c8409287a50d2924c70f249150f6187830b05fa50f2a1fc8b50c2622a2a1ec4df0142138ca168707099a50e401c92ad286610bca1d941f1b1240f655b8da5190e40f46ed543b9b1a36a455d8de3191640f62cf903c9f573eac7e0503d8722054c81e8fc0a87324bc0368067098a26a2a1bc8d90e7943268648fc0a86b177c18785610df20bf4624941509c61334a0f9431188a50ce15e8646a86302844abc03900ce01b42628956a85f40641d5542d81761462a11c89f112550563808705185d4f0612680fe8f531ea428c5259a63e311a90fc8ad20324be290bc2a7075d42363938707283e22b47cc8d89156e4064376815307553e6e030908c9f331c9c92c4f61882a22927a7c735115e201444a941492af24bc4ab4f15985230b476cc703283d241614d8367064520060118021064603e410347a98bb6)))) (q (q (ReplayFast.packedGroup 6 0x312c6268c1b0e161ac490594d38b3e30d2a68c0e901fa0e242788343004a031aa67c2a70c91302635e8c08a8ef1064a3b54cd81460dcc1a14c178e0a200c980943b099a305c6ec8de5157635ac62486b50e4a119c0a988c90dce0eac42a94c98dde15da60bc7050e4e532ca648ddb182e35b2a64d4cb0e4e532453594af29895326a6587270e0a532439a81530fe20ebc1d582a7071e0d1420680a303c649caa65c6b10d5e359aa64c7270e0a311460d86af182d531e35886af1ae5305e46488af08ce2104442850f182e4abaa62c7050e6a232444d920b0fe2215445a86e30e163ef42b8863b15893a8635886af1529305e15380a3068923662da8f4690074c0440188d905fa4c7c6c684cd182e1c1c2668d5324da362a60bd415182e49b461548d991b23a846f154c382a6215ca524ea1a602200c46c8c4928763a8455d546d81421904324845b057a00e2a10c2a707513a861878d6b1d42078c6f287250e16520c0a994630e4622d43d3884f0446142c2bc4ea1955a02842ef86f908b22794a19803891b3200c98088d928d93a5e74b8ea1042a396a46cc2fd2876133498f88d90d62485c55c870524d9485e0a9942091b34c7c17e943b099a35b446c83370c9123665498d6902a61c346b786bd0d3e224c44c889520321eb446c873d082252ec0f192270146485c1a354b78c36190aa36c803260252fc187830b05fa133460d86b10e0a49b434d94b7188e1aeca3654b78d621c14936869b0d7638bc6234aad8ac208142ef47ef8b3e2ab2373c7ef0fe2215439a86e70aed519e60e8c5124da313aa0dd41b0aed200e17e84cd100652dc6c454638e0e482a936c6b128cd200e401870705fa4c04a1d84cd28c63b6455794b31bea2b2c6bd8db70e4a054c23386b50a9a51ba557ced90e0e2abc0a994891bea35ec39284670d6a49b42bc548990ae1c8c45a87e928365222557c70715962abc5668a990e1e1c94a61546390064c04a1d84cd1b5f36bc38382fd298a52cc6ed4daf9bda36bca318ac0a98b2adc6ed87270e0e054c42b920b0d62359aa61c6b5241553061cd9294a897512c34d54bf88a614c427854bda8963e62a5dc5df29731bf420454b79db23632a59c59f1b52507c6d25489909e1c1c2b9857102a6522456084671531522644887271b8e226c3588a94a8971ac476c8c1c98b3314c76c8c58a87707f42ef93f30ac2116418784f101d603ec7fb80bd046608c40b0827ea603237c9fa87a58f4a4c04a1d80fb281d50eea1d88df289610341cd910d08720e2436e544b8f4a4c04104803509ee14d428c86dd287b426c324543b8f4a237c203919f8df6190281ec209233d1e9646f93012896523c3d28c270e0e36343938d851b12363c6c88c771b02184c357870b0722154446147a591be512c98085190146523c2668705291250ec39387a504ae10341c7943d2966153c81e86130d5e230ca5ac70b0e2e3232a59cab31b46518c6e047a58816078c3938705296e50f43d2870b0d5e482c93994af8b3e2aaaa1dc8df2876523e1cd842f080d522698088df291210446248c45189a312c61f94af186952263828407073631246228c05189a312c5f68c3f186a1abc3858419291d512e46f93012896102c20683a1073610e407e838909ee516c19f544b91be4c040f1944b04120e8c2038411291236346c28d891b1e36446c094af8d5e17dc46254898066237c2668705296a522439394b3295e0dcc162834501463f7435787a4a96f1c9c6ed8abd0d5e49caa59cd071a06344468c85f70e2a52caa44d4892906378aa5ac705189231146268c4b187e30d4357870b291d52ce3578556a9631c542ab54afa7c20cfaa56c40728cb095c104530191be028427184df27e6081410193012872279e89489e705760cfaa2ecd8928b3363ca13c67f169d4c0646f93f303c6516498080a3284d4c0600e80292601516605088df09be4fcc101820509c62426894890913ce0cfc14b840706e21b729b6c39126d9514e62294359896487633f8af093cf44a401c898f81820d0a435c7270c261abc4354909a2524a4407f48dfa6e61ea446f8965138202540498909131e489c90e93f091bf279c46f946509ee116ca2e49e791be1ea404a809305fa1334a29945913cd237e18787a90142138ca1a82050a32030446f8038a957051c2c14b6d8d0619dc5b6541384ce28d24d4c9a9294e504ca3054a99db2376aa53d373241152963368722a9471bb434e54a18142527e7df857ca93b057c01c5209a9324822a4dc7011f32183c32054998a320cec32454978bee1732904c30f014226a401594931f7e4822a4ac715291f17dc2ab548d82d2160a904c9a92412524ca46857d0056523c01a946509ed523e26682fd1db2523c2cd830f06160284a2880390b76116c26e8583028e072c0dc81cf292a098421783ff0dfe1c246ed8723116a1fa41d58391190d52364d49209189215f46f1948d04f6072c2c1548d86160c3ca49802b014252342dd949709ee00e407d83a302ba10240a2818b0871525e2cd830b0142116c26e8583028e06e40e7949504c210bc1ff86ff0e121c8c45a87e907560e44645549581fe44a405d8122a927030428c549181f610e2a46c51906720304a28803509ee522e29a86dca4130c3c4d4802b0142512c7df9208a8bb191c19d8518a41326a4a258405061e) (q (ReplayFast.packedGroup 6 0x4fd405294bf0fde26fc27885351c5e29b2538c6b11e2929b63938705099a296c35988af112a2afc52ac50915711fbe398832127ea029452984cd0fde298c39384cd1536241c56147efa7ea1fbc52a4a67856629661c883a88fdf1c9c7508a59120e1fbca624a598e0a1c9c75088ad11061cd43f88a950566364ca62856d255d29569fa8a5514ba29943858a67116a1c8c2cf8a5894cf22046b84a538e0a52fc266940d14ce29d45298a710d6229b44df84f10a6a38bc78a8a6e94db29c4a0684cd14ce29b4483c4670d621c1446488ad283e2104441850f06564f32052c3210e6202944838de50e4a2f449f98d6b03c61ae40539272a4bb11649984c598e4a2e0e9c88734920f1c14266940d18422e2435c8907274d029619094bf0e6202945c189bf18b213c25efcbe70a122f7a813c6b31e2b22bc44a850898b314d471787270e0a316435988af112a3c54053927303c64fca78ac4cd1ade14246b44e2fa96e19a436e8e2f209131663938705099a2f545d486b10e6a22bc3f888950a12054c1d78bcf054e52da5c1c0a506421cc45488c591705364e15983ae98b31c1439387350fe24fcc0f19273014e054c1d782b31acd2e0e38287271522232442a87350fe22ea40a983ab27925322548c6af18b1029639880a509d21c9c3828b85120f1cd43ec8906937f00dc01289be920f306c05386410c921a84153869ba61a1b72284c6170d7a1a5a274c6b30d622e0a052c0a50e621334629921f0e4e1c1446488411846119c28780a717150ade35d8664814b1334a27921f07e6311460d84670e4e1c1446488ad10d6210444183570a1e4f3405380a5050e4a6433f82b686431cc426682fd27f6241c34d84e926023c54190850915450c869fd93fd2806404c05083208a131ccc52b8a91153e0acc6e388931132220c3ec92af0a120cca274c69b0bda35b46b584cd05fa1cc49fd89070d3617b46b38dc71126500c9fe93fb0bda306c80980a11b260c8619081fd046203f407d84e91fee177c119901b05421bd40b6932f2861364e45b90190bde17b452a82b31f7a15ac1d7469b8e624fec483869b1b263c546c682fd099a3b6439387072806028454f8c5919fa0c840fe82310e6a03f4131881908823f46208901a9e2b1cc49fd890727fa500ca5f8a69185207f41188233185e05b40e3867d0396130c6084d938d361cc49fd890705fa3c543838fd10e0e404c17e94bf099a364a78ac4cd0e620bf49fd89070d363c527e8cbbb1b3e35646ca8baf05663f426c9c7271db235545db926d24ba364c35d86689af749bc39a4d71a7764f325d7cd710d6e1ad45d74d7197ae1ae46b84c598d661ac45d5469b8e624fec483940320260bf4a5f84cd18b2508c382869b15962f8c6fa8d7b1bda07f411986b90e4a119c2ef81471192152ca38469ba98e507c7cc869b1586183c30b86bb03fa409c6f4542398b21cc49fd89072806404c17e84cd284650eca148ac128ea2abaa1dc1fd046650ec0a38856a853133417e8705283e2adaa11c705297e1334a0694231712308453886b903fa08cc46485df2876051c42a854b0ae5508e382944b297a507c35d860f14da519c0fe90278cde1bd42ef4c598e62508c9fd8705120e0bf42668c59204e2f8c6fa8d7b285237b2813c2fd099a409aa14c2b30d723f4639280a71fa20ccaa11c4cd0e620bf49fd89070422508c0a994890e0a0bf4a14543b8e0a50a626694b2a847133417e8705281a51349d3c705274d4fee019803527f54e9e5c48c5118421ae423380a7119221042874907a7fa241c01b89bf88b64e9a483c4f117fa3fda401c15310ad1cc6a1d84df09c6200c556873127e6080c0fe8907014226fc48449078bde028448389088e6350fca1d8803285a1cbc3988d8f061e0c2c17e84df09c62ab405084cd1b2226fc6138d8d0e1603fc01c94292976177c217854b0df231dca1983911b12184ca118dc6a87f50ec40184df0bde50fca208abca87f200c2f7943b0142138ca1684df28821cbc398830f06162ab4535890715762afc07f803928521c2ca5d85df085e152c37c8aab14f250cc2cf8391156e50fc39154df8cfe2922a6ec059018d50eea1d8803276f33e454e93018be2354a67cc5ed0bde2a4a60bd4d1087126f61c894209007305c6c693012876305c54e9301182e200c6138d8f0e0e1c9c4de8cf10d62226c45a8d010e161c8c9db8cf8937b50ec26689bd169e19e4a6dd31f1b1526f63838727137a0e3c1cd8d530d621cd440c87f107520a9c19f8373087e364420c8c769383106489049bd8e0e1c9c19284070822354c35887350ff23f7440c8fc7088236444de89c1211a362481f826504d20d2c435852f0cfe3f5aa6cc2b11655535e1588b7aa9ab0dcc19f4bf197de19c45f84c17a60250ec60b8abb1bc631240a994cda906215a60bd3012876305c3938705157a2afc549870b0d6252bc905541d8d621abc67a4c17982e301468b815310ae4edc681485790ae507290fc6b10d5e307260bc7272602200c38284cd182e53540a9921f1ada379c3588735115e1fc444a83ab075e1bb41538697296e492635e8ddea43f054c393870524921c2ca0e859f299a357c63d86b1243d53363938705073610342038d5f03c610443589273299a3f72924c1530e4e1c146b786b10e6a1fc41d586ef249236b2a6ac7270e0a) (ReplayFast.packedGroup 6 0x30647178c1f28fa0bf469cd03d081533e62c78e5898231c1c82e46c1911620ba15ac4670bda1c9c382886b115e507c3608885107e4f34287850d056a4a64084916c97e3008c8634acb84c64882563c6af0d662e1a552cfc117e11cc635d86dc81731fa444894a30755029656580b9182236446c78731176a36340508731014a2ab456386b30c920a9c5528d350b463602666c7070e6a20643f883a90dda0e3c7cc869705fa1aec2038c598dba30b6208903a954b1c2c2668723116a1fa44488a590a1231dc5528d8a982302e46134c0985622b6a565c0b928b92b2697e83ae94c7509c6c4496d8e4a1c2ca3140b998121cc405280b9177e02845568ac712da133455f8a630e662a2c55e8abb0b4e1c2c39188b51122142498f8ab894c7298c60885a71515298e3928705099a2b2c53186b3115e2254284931f15913046385872528c6296c3598aba981302e44b6873114d62efe0fe85df0df21bf45dbd0090c8d2b1e56386410c9207f437d9008952b1c7c1f1496d976e345c4b681530e622edc05c85ef0e0a133454a8bd30e4a13346f186b30e6a22bc3f8889525f214246468aa51bbd2a560a985ef0e0a37945ea87270d661cd43f892f9191e0e6c54a4bb98e4a1c1439a88c90fe221542b986ef299e0eb25dbc96d02a6028439880a5155a02e41088ac70bde215c566c59f0b4e34f2563c5190c821eec37d84c500da2202553c51915471eec265496d95463124a0685ef01721c140528aad0e62028426686b3115e2254626850912d92a9630d94b70e3e0e6c552496da63e25b432086fb11012a9680485db0dfd2a8e3988b849103146432086490df21bcc02c82c684ef04841c680f904ed087e38292e0817302e46f180b9043e029455684df0e6213346ed8abd03fa4fd42ef82fd0dfa371c204889306d2406418e8023005218fc950842f189632345338bd28acf184c393870507221c5c52c87ed0fce22143a88567255d02e610f80a509be1cc405c8881155a376455d81fd27ea177c37e840906d20c7401180290c7e4a84217948317a2322c54fc2b314db4db47e04881910202e410f80a5155a137c39884cd1a222a0c0fe93f50bbe0bf437e840906d20c7401180290c7e4c8c11880a31b8e22643ec86af27d22e62440c0b9043e02943988aad09be02842668a9f110207f49fa85df05fa1bf46e384091126226420883692032206418e8441004600a4131863f045e03fc0a3842f14d92206a5786af0e4e531455f8a5b0e160acc2b7c723116a22043f492af0ade0eba54fcaad156e07f49fa85df0dfa372c2048369063a008c014863f01fe4c8c217822f028e3eac64340b99892087c05284df0e62133405c8c4514d62fb49fa8c3505fa167c6e3920d1f8102e61cd8aad14d6258c54f81fd27ea10241b4842f063a4ab401180b902da09d41184a9f94d6258c0fe93f5045e1024119811926452a6608d86dc8c7f02e41188ccd0465087e05287310c7e087c54c81530bde1c146f68be305661adc62c8df49533054c2f794cc843f029431f85ef0e0a133410f8ddb283e0bf439385ef0d5e4fcc0f192730146146254ac7270e0a17bc35987350f5a22b480c8153075e0eac3768f9905fa0cac19392271fba078c208840e94eb1abc456901910a229c61d783ab0dde18ec2bb421f899a1cc4052863f0e4e054c2f78705043e252c35788ad203229b697c8d931719252e39381530bde1c146438bcd25f21acc7f9421f8e4e054c2f78705073629b4357941f10d622b439a809705fa0d5c80c87ad27e6101c6c981e3082249cc10f8105173217bc0a987050e4e1abc45690191b2609945ea894b075e3f7435f82b11fad29b60a985ef1b96215a31fc63f1891295e13184428c7f18fc52b4a698822101a52bd40d0bde1c1462286af115a22dc6258bed29a63f02529cc09181d210662686bd188d18fe2f78705155a137c27180a1099a3114a0f886b05fa4fcc2ed839b05fa101c216948f189a258c35e92ad188e1c7c37f862700720c8605a8518814b0c849fa80a50c7e2a7419080a5260218fe9fa8cf8814b0c849fa8731014a18fc553872514d21c1c5518a570d6652fc26688af112a14245508841153e26fc27885351c5d2106a6f8aa48c7f0294a5f8731099a18fc5dd8c2d1b3e356438387250d72029c52989bf09e214d47178d9b1b3a1c3446488410a1e1c94a31869b096234e2529c731014a18fc5dd8d59014e367c61694bf099a365435c87250e0e2324420850f08c634e46ce869b8e161c94a31859b098118fe05294bf0e621334393863f137e13c429a8e2f1b221a6c3838a5314c31acc45788950a12362a529c727174a29c45dc469b8e4e13a461594151e2918fe0528731099a52fc31f8c2f0e0e13345488727177a1cd43ec8d97056621ac35d8d5b014e1a6a31fc701152218fc530870b14da1c9c38088c910821cd43ec8e31014e143c52994630b3612c42608d3694db2edc33f8ada94c31c9c54887350fb235745df8d99014e294e159886b066a1fbe35d86eb86e61b7231fc701186230a443586bb0d7a30ac33e8c110dba19a42628361023e0e32052c32127ea52fc39880a514a61fbc54c8acd14c21ae4392863f158226fc27885351c5e2b1c565870d159651d4a31463f8d720acc2338acb0e4a1c1446488ad10aa220c31f86eb28ea15c23f7c7310642))) (q (ReplayFast.packedGroup 6 0x1c9c3829345171930e6a608439080e1bdc60ec2df0cdd05be0a894a481ef03dc052816f200a30744df84f70a6a03f46f28dbf1bc61c2c68a86dd06e630e4391859b0982521261cc0a1099a22d445e886d1032481421f81e31fa118c631888c2983b31043828dd91bca1c946248de317a21c2c61c86b705661cd4457920b0fe222142b69271075105be05280f71882361c05280f702de376460e9373157531062f38dbe983b40144298de51892378c6b586b50cfa1a6c6a34be18d6a119c10f46e18bce2aca15ac6b10d5e35d207bc16f014a03dc75b9005137e13dc29a8e2f056a1b842f38dbd1b8219e45b046e1899a1c9c3828c1d099a1c9c38286e10a9e2f2c35988af119222544388509289217325e5cbcf0cf22b825cfc1e305fa1032370c727178a409c6de469d88224a021d3c727170a409c62342b5937e13dc80285351c5e03ec07e87270e0a02842668c51189a0e9c5f38dd51be61acc30b88c91f3221c417e82b4874f314480283a70b36169c2608d4a874f13345e583a70e4e1c14a3188c90ff21b84386871110e2223c34e8c97188248121d3c54f0e4e1c1405084cd0d662f845cf8a650c2e1c3442b8723028e22d443688a9240a0e9c0f1901b045e104413192b297971c9c5e58dcf0d663d3e38694629d6f3adc07b4ebf8d7a1c4c39d4eb782de029475b85e710a64dcc5594eb7814a361a747cf4f09e9361e3d28d5d89ea00ac01a803728d929d61c888a924651ea62e687378bee369207bc0f702de02942668d871aba3adc2a785e70e4e1c1453a8ddb0d5e184c4358ed90ff20bf480f85cd240a1cdc0f187a894eb153c2f387270e0a1c2c75f86af0c2629d4456896d118615b44418e8e9d7f2f343598dcb12d93ade6d78dc09d1f0e9c9574d5d91be30fc625854f158e1c9c382870b188a184c7cc87f911860bf480f838f1ab9361e2668c4d1b86314439387051b0e37c45f38dc50d5e0acc17e88ad0ff2406480f8a59240a32640f1919c9b0f153c62887270e0a0fcc6ee86af10d63b6453a87f906ae052c80f85cd240a14bc12281eb0f4221ec33886c89883078c17e919c8f53310446142b5a40a078c8d5901a81ef1c9c0b78705014a133407b9453056a3a3c55e8d171bb637044f786af0bce153c3d4886b0ff24c6c80f83731b0e1732747c0a50f4a179c6d7cd711b751e969b987a49b3f19fc5914d718cfe2d8252bc38f080d0ad6192900507e6133452b94c71bb60ad46b64a5790a60c941f994cb14ae1a6c15a8c5b8cfa34aa52bc96d0d36169c6a148df8bce30fa429c5e70bda358a07bc7270e0a02942668c4d10a631443d288df155e4c6c6f88d291baa0dcc35788ad11361fe480c8815203e295c07b4c518bce370a557cddd0cfe2daa429c7270e0a13344298df11baa35fca6385e7115a220ca6b93cc90a737746b78dc30bda153c4298aa78b3e36b24a5c15110ad214e35784670ae2214c442883f112a4f342878dc7054e028c17e834482df02940b7894b155e26fc27a8c491bc6054c2f7821110ae166c5539484955f05bc052894b155e17bc0a98c511bb230e6392870518722f42628c7051ba637bc5f2872918730acc35b8b82955f17bc38284cd1886503462d8c511712153c35b87f9203e30e42e6494b8bde0844052802b0f4a13d401b803528da05bc6f184cd014a05bc2f782110f4a13cc4a587251ae213d401a80fd01f6307c17e90051bb22abc6b594850d6a1a6a6b8c5ef0e0a310c6108c510a9e1ad423388ad0ff222bc428901f107e15dc90282170a1d252e2f787051ba637bc62d8d7d0e52153c0a986b508ce51ba0b7c5ef042235c43d287270e0a029480284cd02de252c4df84f70a6a38bc6cecde7183b2f4c35987f9111e2ee62848dde929705bc2f782111ae21e9460e80a5099a054c39385ef0e0a376c357941f115a1fe417e9019203e2f4c15983ad071e10340f192051b8105be2f782111ae21e9460e8153014a133453a816f0a6a13dc4df894a82df029480285ef183a054c6b882110f4a29d43938705099a36744df84f701fa03ac07d8e2f1b3e05bc35987f91772223c2cd85a70a122a9c6a2416f842209f40a99005179e1af40b7831d183e0e8c206813502763adc75f8e8f0b1e2f020b7c211004600cc0b780c504123a5a6cfc7270bde08443828bd50d661fe490b901f05fa307c1d1840d03c648146e14a758e4e1c1453a4d9d899a252a6cdc39b081a523c104494b8e4e17bc382894b07362f3435987f9203e366c17e840d03c6515a6cdc5ef042242326b8c0a51ae230726c3c7391fb935c610884f309ea00d407d80fd183e116c26686410bde0bf476c82111b5d307660e8c4a9abb361c2064c5783c631061c7840c983b1c9c2f78705014a40142668c1d0d5e507c43586bb188234e42f787050ff2407c62b4d398dee1bec3324c5785fa10340f19205187d31062f786af0e4e1c143fc888f188219c462b4c3785fa307e1048d38983b1c9c2f782110e0a029480284cd183a1e9461b87f9203e223c60f89bf09ee14d47178c4d188314246234c1f8bde310462a854f183e173261bc6b3170930762669005042213cc07e80fb0a6a13d401a8d5d0bde13d422d84f30a6a1c9c3829005099a1fe44478c1d0c821c146208c550a9e3f6c60fc5f7186d30766128c1d0a1238bc60f4d5d84121c14358921f184a) (q (ReplayFast.packedGroup 6 0x4f9c2ac84cd263e487c3858a650c1e487c3998a5494cb1c2c39985590be235a4284860f912622dc34e421b803a1c9c10d860f14c9279e101944513cd299605285590b06051c2be859b0e0229945d0d463115a1b94a174a65814a200698f855927ce177c4848c470cee304a307c0a50ab24f9c2ef821b1212007498f860f100119b639182a70cd920063598bcf0cee2e82307c0a50ab24f9c2ef890909be138c1018aad0142200449789e68437029400e87270436183c2ac931f283225b4a31869f8e1a3782307c6b119e61ac40528559099a4c7c15a8d6f1ad2183c34ed4190e45183e35e86b1116a22cc4488fc70d3e338c96082fd0d3a31c215ac70b0e1a35e210dc701003a086c39387f9111e1334626850924b1086e3588c1a803b029415a801d27ce2af200ec0a5003a0ad4625860f1bb62f4c10d8d16843b3fc4334421b85662e8c40a821b21b62da210dc2b3043608741d787ed0fae4c645b4460f814a007415a8c4b0c1e2f4c15986af0e0e15643938a01915a1eae80c8a648c1f376c15aca01003a0ad430780a50ab24f9c2ef87ab121215f42cd921305662e8c45a87230e1648ae33e8d4a974715645d152138cfa2e82500c0a527ce007415a860f0ab2177c3d58909179a350c5008fbd8b463692500ca0118b70ab45b14a018ab237743858c5b0e451eae3d58559140215f2564cac9255d28069568a010cfa2a2a500d2ad0b66296c5008aab05663f1462dc8b517471fa4532d4ab075d1eae95685f117520acc93b8c5b0b66289c6af814d0cda3f12307c0a527ce258c622855927ce177c484867d18250ad600e80a50c1e0ad43d580a527ce2e8c2ac87010e4e22b480c88b7156e50645324ba38d5e1acc52e47ab8ab24f9c2ef89090e02156439384cd242622b480c88b70f5650644b68fbd056619f45d147ab8e0215642ef81e30f56051c2bf859b24551eae39388c90f5622b480c8223075e0eac5e686ed06563e62915c96d1bb9484e3578bb98d662f3215ac0a527ce007430782b50e022a4439388ad116e406455b8a650b3649da532c96d1f7a0acc53242b5803a183c5488701014a1c9c45688c9203222dc3d582b524ee166c4b68fbd05662f5215ac5590bbe078c6b382b51799183e00e8ac70c1e0292484d2130b06210602b85188c1f1c0439388ad116e1564626922b0af90ad605394ab0445007615a80a50ab2177c55693e709be138c101855901420074a228908803b0074909892e85971a0c6a142b5814a156455693e70e4e13344208707056a531c4d182cb1a52347c3098f99115a21ac17e90190d7a5364691860f18de160c1c8931093472af42f88d6c8597531c26682cb0e0e1c9c6f38ddb191a3b6407b841905fa0a9ca6a8fdc85971c9c38394c70ff2223c2ac84cd07360b2c17e860f133b2ee46f3460f8736156438f94c10dfe13c431380eb24de3fda165c7270e0e1fe44478dc5283e1a7c7cc8de90c1e4a4a15ac841014a4f9c4ce82cb13460ad260bc5b30afd0b2ea5f80a527ce0ad490f92ad0ce219fc1658a4a94af10641c88fc121924bbc45a88b3117a08ec3f488910fe6206452c8697201e10fc35f8111270d0b2e38585f118e235a41c8841914ae086ca4083ab0d761fa416542b58e0e02942ac85df04064f9c39384cd056a49143578ed912da22b417e859b2032305c9358407028e48fa922c7070e4e532c643896d115a0e442cd90190756051c9354a578ab251dc93990c8856b1c1ca5f80a50ab2177c10193e70e4e133415a88ad203222dc52b886b1db219c435d82fd29a2305c20386f70df60e8460e8de094af325497c92731f8126769f38a57133a268e67985f11505267626693e714ae2cb41cd8707155a156405089a3133a21ac76c86bd05fa49c468949a3a83a0e6c38385590e4e028426689a30ff2223c2848d1b0e3e530437f84f10c1e189c0758f9900724fbc17e9244965b348433f8b2c94af4f9c52b9299255a19fc970cb410be2292a956cd670be22ada94cc70b0e0e156439394cb2832482a939c1470b3615fa52bca57243f35bc2f88abe94af0ad41cd87070e4e1334456889b203220546ee8ed905fa101c208843f06e60cfc1a182a727de0ebc07581472801210662580a527ce258c626930b0ab2177c101884114ae301ca5f84cd10d63b6435d8a5305fa534460b84070dee1bec1d08c1c94af1c2c4b1921f297e080c39384cd188a2fb420c8671113621ac76c8c470d760bf41658c1714ad210605293e712c64c2c4204963983617c453548418736029455693e70ab202842668963188a21ac76c884105fa49c638f94c10dfe13c431380eb007249be9f79245868a48862ac921780b6160a906d03f1af7078c92240f78e0e35ea052c0f7014a36328b6c4191fb942361bd8fdca0bb1af4284905525813eae2fb8df29aab1ac43578d549d6f2ff418e42cb8fea0edc165866894c336142f58a9c8f4b1bac7ee40a5814a03dc75b8fab1d1e4c7c6c7905d0e1603dc0529005099a1e943998d8b0a12224c45b87230cee166c2608d348f4b1c1c39380f7099a1e945308bb4a0bb03dc6c8503d8d6237ca81dc439080d3eae07b94591f55409e1598ff3883245e27e8c0a101fa03ec26e803908720e8c2034fab81ee362275bc0f7184d37ce28490551d7d373e35b889a95af0acc1588ad68dc317bc3704d878c26) (ReplayFast.packedGroup 6 0x146461b86f50df219c46238d9b8cde35e4809903a9af31be437a8d78986f00dc27b80fb01fa02842c182290ce2406c96884390e3e311a5d0c3a1099a4c7c75b8407082241746234aa5954a4dcc05280a1003a00ac55294931f7e02e4393866d294e30dc357857d0b06166c5638fd109ee00d4a288ba09a47431c3344ba18e02226c33e88b5174130de62280a10056524c7df8583158e30767e8940e958f0e6c6cd813508192a9605280b9003a00ac05087a510d630dc6918c45189a30f47df94a10b361c2c309886b158e1c0439388ad116e30745524d2390d600ac0508c45189a348c61b870b0c261ccc3388c47183b48c401590050142133428c858302be08a401c845b183a1aec36a8697286e406a60eca990dee19bc60e901306da102a61bc02b01420e6c54c8c371a473efc61ec0bf0a3130de28c82290b052a66206840906d20c72435c02b137e3adc435851909ee0e6c05f8fd090d726fc75b851909ee103405f81f91fed1e9605280b9003a1c0426689ad0cda31144358ed90d760bf43d28a990ab6348c27b8beb81fa524254cca9901492e867e08bea8f4b133405280b9003a19b439389ad158e311476c82fd0f4a15746cd47a5a83219b4380920b0e1630f2336ca6b0bd630fa15bc70117410ad6380920a8173007415b84f508b2009401b84f301f603f401580a5099a0ad433694a10b36367c2c181470d5e1c9c66687a501721c2c34f4bcf8e160acca5247a58c261abc31687d30d3e1c2c33894a514ae0acc5c694c1179d1a7e6b785e91b8519b635780350e4e333461b869e856b007415b82b5014a19b43d24a6599e617a4683466d89ea11642c18147006e00ac01294a10b36116c2798535200a1c9c5328ccd0d6235bca65870b0cda191a532c4590b06051c22d84cd14ca02e4384870b0e1a1c4437f8ddd073638bc64b40b98b06051c05c94a505fa0a9c7ce834494cb13343998a651ace17a46dd47a589ea116401a84f30a6a03ec07e8701200a02942668c1f05fa1a7c5498ab724da38bc55c469fa43e1c2c05c42b78d3e029400e82b513ce0adc3d28d9e963719f458d47a58d5e1c0439384cd10d63b6435d82fd199a1c0437e840708221e9215bd373056e19c4015900501423c5437a86f90dfa156c27b80fd01f614d428c80bf1f7e3eac337901305b640ea7d5c67f16c93c56266870b01720bf47ce8518856f40142668bd505660adc3878dac856f184c35786710cfa37846a584c10b361c8ca5288b5028e22442c186970dea1be415b4a558dfa157469194650819279e33f8a4a8f53279c205469f856a3c549b9801d056a3c5452a80a50d3e3eac26687a8978f1acc5e347a98e021c9c6dd8bcd0d661fe4666901f0f513eae3858eb71f56146234fcddd263e3adc28c869f1f553c5655b931f157219e45254a55814a29549b98733099a2adc5598abf263e2ae46f985f71555295652a8f14a413189c38f8d7881731ccc2be85830b36051c39180b911693ade4df94111d6d3eae92b8f9c9af30b6c3374a558e6640142668a5505fa404c6bc86f50df2156c27b80fd0a6a3adc3378dbb1bba36947d58dd69af31ccc2be85831af2166c0a38ddd017249a27ccc7230b0622d40a3935894ab1ccc26685191f321c2c7ce86fd080e103420881e3045241742c2859b0e4622d4459886d1f8e1fac52a931f1b7a49946d34f9d8afa160c2cd814704521c8c20688b5071e4d627ccc4cd1bba495c6bc4f15935a2ada4f3c2fd1f310ad605282b5003a184c35782110e021c9c26689e71f3221ac17e86bb0dba0dcc6cf8701199a3f742088d22953314642c1805715320312691c6fd0ab61574a21840e999b1c0445690190afa160c2cd81472702518a528c2b31999279e2f58d70856b007480280a513ce13cc27a821101f603f401a8c1f1a46116c22c8025056a0844a46857d0b663774a658a50856b0bf46918535099a38bc32382a70afa160c2cd814729361ac415a94a49a4717ac2f88d6293cf084480280a5099a279c69192091e2a37743858dbb247e22d4391859b1f3a13046a14f9d896e12c42528f9ca47f21b462b87a98a961ea2911d3e1183d315e3f487a70a32160c05181470756315c11152138df6101a78ad493042200ac050931f0a3250f419f82a705763efc2be85830b36051c6ce870b294936765b586791bc1348e80284cd0e6617ac6e18dbb0e164c7c6de8509112622dc39186770b3613046a04bb99bae19dc6a149e78422279c80289ad1bba2ee434d8a518e4e294252ac7371b7529463858d431f7a518a4f3c2110bd636ec4d6c9bf0a3213dc07e80eb01f63adc0628021183d2676456860fa03252ac1d6421b8cfe294200ec0a527ce007410d860f1346312c98f8707099a20063938d6d0d622002497c99d1a45183e10d8c4b014a15649f385df1212137c271821b003a2ab4050860f135a279a307c60f125d26763938f151a5124be2668707263e1c9c6ce4801a4462672307c55927ce177c48484df09c62ab4050892f0ab2160c3998147263e13345e9860f28d22672307c2ad16d1086e00e80a50ab2177c55693e70142133410d860f09c6137c4008a550ab235e62c181470afa166c3998a65a63e299445a872317471c2c34f4a65a63e1fa444883af14ca14245e782ad16c929965ea82ad16d529562ac8909125f24bc4f3460f814a))))) (q (q (q (ReplayFast.packedGroup 6 0x144276cc70b0e221c3464b4ec583260f72621c7290e4e310a337c66f0af93aa6299860a9d1f28542d28c349be7351c204895784a208ba163c2c70c82192437c86fb0c42187c2c1900902be059c04e895698431ae46104dd58812102c04f8d9e9ba7027404f840a9b9b0394076827f25e9288e0fc8a988b57288c2d285ab1a79288e51185a31461367e1d083a3007135f604e809b046535960938099254531a639187110e1e31a26aec7072049351e1178233023209fa666c8bd2431320e1af831c98af1c3c3888c7a9873055c82d826c858f0b1c5f2c55911d24f9c0fe85e30a6629a43054bb397ca1ac43598bb297cb2f9435c8d7c986f185c35e92852581307e0b18c1d8b6616125efcf831eee140c7414bc997921ae46b246df8a961bbc52a460989a237ca163c2c71bce37945ea86b30e4e18243838511263e1a7c6f088ad0e1a1b7a5e7d35f0e792b1e45e8fc493cb0e445a08801855a0ea22e0c5f726f10b1e1638dbf178a1acc6e0870b1a0e4c7c4008dbd116a22cc30b86bd11223f1c34c92c119c60bf4208928119010b1e30485110e4a1c1c16385c117522f4c35885e90e1622b436fc8b71001170638386b30dbe13446b6870b09a21c9498f8d69100222d4459889b1f8e170475f48018e46166c93d46df8e0e1b7c44b931f1001225629c848a8dbf4c7c35988951ad217a436f48958d661c943838df30a1217dc44a88af0bd2357a163cde313ca2f444f482c71ad617a435c86de858f467c16346dfa4ae1b7a163c517017e190432486f90de640240fc82c68c1302840158533280e1824534c0f904be406a52acea90b05294664085e918e128e614c82be935b4dac46a49ab83c617424d4c551292d24be39287291ba524260a38263045d22661568a5891031c44a31486f9d8a163c799486b8b22217443746df8b0615f40a3859b056d1a6e3879462856f0adc36f86e9260d00ae015801d189100ae00e8de30d36242401584f508b200740528dbf1bb235ac39486b50bd2333234dc9091d1e00ae00e8c49003a378c05289090056524c34d892f003a36fc55d8de50bd61c2c4d4857d18ae166c919469ba6e600ae435801d014a24240158de51bc6401438587251b7e2aec2f5869b135500ae6f28de300561c2c5e88dd905665064a558898805700ac0508c3d1f7e0a0c6f19005110226b434dd47917a237646a386b70d3526b6385872513572f446ec86b728c52206440859b1b52169451c81630b092206399870b042213346df8da9110226ac3918147014622d4119886d03c649924d5c70b1b7e2f446d48dd90e4617dc15988b511661f543f4886d1f8e0ccc1d492650fd60e5c84f486b9212029428c802b10d6524c9b9943d125e52642c1833f158e3072497c02b014229541878fbe90d726b42e9886a92130074624801d014a24244978de327ce15646f28d6b1bb22aec39286b50be23332497c5590b0615f40a3859b1bca378c38594cf2949242600e80a50ab24f9c2ef84e3155a02844978908933b1adc75b49098ab22424a43492f8ab224244d585830afa14640a3859b00ae00e41d086210c8e1bfc15387091133378ca528c489103378c6248dd9179e2f422e9c6210c810e9e159899c81730acc1588ae0803b02e4625801d074e13d422c8025006e13cc075802b200a02942e994a10b06058c44048979b8217a46b645d3803a0e9c27984f5006a03ec07e80b9099a2a9460f82fd295200741d38d5d003a0e9c05c80a509ea116401b89bf298e13cc07e831d08b614d407d9005099a174c6ed803718721c9c38388af112a24bc5288bde8ba7116401b831d137e1c9c2668ddb0c26174c6e648818b7641b426245d38736530453443a78172312c1d393730ba519be2c181630b75174e1d380a50172007401590050142133444c854b0dea1be437e855b09ee03f407d8535187a3efc44086af186e10e480d840703c60bf48098dc70cde367c44b88711906174c5d08de69907320c68684191ba930de357855b09ee14d407d855d0dfa1bd480284cd1af230dc2088d9e986f101c80983e727ca064c0b181c50b092206052855d0dfa007405c802b014222046ed4a6994d2367a44cc727113230dc6ed86af0c2637345e98c8d1d6f0acc07b4dcd8e0e370468b8bd31bce323420c82b307221c5c3078a5911ae1f9c3f585bf0ea130de43583a1186d22661cd8c371132376a6cfcde720ba377a44cc6af099a160c28c80a30452103417e8dc711321f649f48bd29b371c7c31386fe986f3adc2c18519045210321d3c0a5017200741d38aa5099a3b6417e8a55154a1c1c39386af115a406461b8583028e4be46464c37899a2a9476c82fd186d348e15982b115cd30de5638582874f007405c8aa5014a0e9ca538a551bb6160c5638519292600aca1e833f183b0aec60e4ba18bee36aa552cdc10bd62af21d3c0b9003a26b46ed40b9817200741d384f508b200dc2798535200a2a943388c472982348c36e4aa5817200741d384f508b6190462247a5a63e31121d3c01d154a00cc01b84f701fa03ec1d3830f26e6307a1d3c01d154a029405c87a5174230dc26683a1189a00dc27b853501f603f438090050a32367c37a86f91b360e9a6cfc3a1099a160c1148dcd081930de5d08c4d188a1c04266931f074d2e863998c4d1742311401b84f70a6a03ec07e83a1200a) (q (ReplayFast.packedGroup 6 0x4b045e2526f8d5e1c9c61050c58ace1abc393869907361c0c5f68c27120e237c862469f8b361a7c2bf4da98aa22b721d3c703074d242620892ee920f371434cc69917a21adc4848be51b7e24bc3818da90c06379401585f716ce17a42888d6a8d3f051c6ae46998d321a7c33f890917ca180c6b88b590cfe1c0c2a885f71fb6241c5a052518c061c0c63d85510bee3f6c00e851118e11a7e4848be50c06241c34f4f2f8c4a4f1234cc90917ca3704a1a8de71742180c0f58bd305662da4797869896cf1544464949510e21044a3985ce921324242b3867f16cd2bfe35787270e060acc456901911064a8a484c56724a250d42b386af121249bc57f52799b0a2f141598568a4df1abc385867f01722d3c2b4896ca4931c7c9244aff8e062f546288afe9213159ca1a81fd0812103420882fd1212494633f8aa7969e167c5ac4a01954e3642484c9090e162802484cbd51a3236b4159870f1211492642c8fc70aa217dc2c987eb02e64d92906c1fd081143062d48a0a9f3b179c2a78f338bee2eda797c681183e35223ecc6b70fb1371e42687b69af31c0c57f4bb7916a22cc4368fc7241a173a534c1130ee9234638588d094031c8c45a88b311223f1c6e3903f099a17cc2f04909a5662424a524907803a1442443c2b30e0643042a58884814b07f44a58f9d01492216159869d8e220e441d487f1117a1a723ecc7030566280234cc2c107e23cba344c72309be22cc9fb8fc724a1159e0f58ddb13ca363c5f18de71bc62f4c625868905660e6c646856701ed1a265e98c4b0566378c6f38be31b1e1c0c4f282111a2e1a649198dc1120e226c39a87f9115e3e7c46a87d9203e223c4428c37255e1194234868905fa10340f18bb724091a6668b8a231bc6184c6258bd313e2379c5f18d8f13ca07f497e8409081a402454c8c8d082210bc17e901300460a8c44385ed1ada18fc18a84df0bc64fdc2f985370a761a646bc9248910f2f4c62582b31bc62f8c6c78a691f3e35b2344c2b324f24fa41988689020e02ac3b588869b8b1bf49374a6983d627946c78be31e66288c0fe8409081a0bf454c802300523714151901308224024381863f14d210bc18a84df0bc64fdc2f98fed0a6e1a646bc86bd296236d2534cf3303fa252c534801d0bc137160fe870318ba0acc6e287351f3e13343ec8d7f27ee0cc431f8fed0dd54c063ea881497c71adc3578be2a5fb0acc3818a6707221c5c93987e70ea217cc2a59240a5a343342a052c18a9e15aa7d5c1150a852bfe1598bc89593135c3b4c81b0ed129d633f8afe8adf19c47d5456b8e2229d22b4c56f0ad215ac56452a3a55e15b41d7529985fa0cc2483cde31b822f4c4838d6ca52716a42cf8a30920f1c9c483528581c621e42fe50c187224d9a628cc511b212e7e38a85510bee43043f5469f8d5e1c9c3818dc31b5a1a7c6b785510ff2134480f8b9ea50313444d451639b86458c5ea4a238066288a5cfc5d1173e507a8b1c6130e4e1c0c6478dad189a0acc1c885510e3a458c52c526d817e08d282ac1fd09c649b46cf474183c608ba34cc69920aa1d0293cc2b306f60cc2483c4d1120d49cea029271a052296234cc6130d31029605285e0a4df07f492085e31f3a3aa2936c161017e08ca912c53524ba13da8acc06d22b1482e52c82ad16dd3b9e0fe8ee6975f07f46f94a9195222eba7fad1c909253e7e39387051fea4f32742c4611f423e7c27f8e84a0730dbc99b500d8b1e40e27e7c7231f921cf278ac13f0329310e2428664977f1c04a0b4bbb8a6613ca5dbc4cd0a212e9e80f85ce93e73aa42f1494b881a49e420441eb9e2a252c0f5473b9136235439d49e58e4a1c9c6fa494b83fa2efc5db86fd0bc626fc44fc53309e10b1e230900c83d707ac6258f1503d60b1ca0a82c710a6309c2748c43051e30d20f5cf1503d6370444f8de30a9e1c1c6b68de717423f6a44fc2c71b1d07ae78a81eb058e214c5d3892f058e3614383828f1b4518662d4894a83d73c540f58618851f1c3c91241eb913e496439482c710a62eec4f287070e522324438854f1f9e025445690190ff21fcc10883f3184216a42cf90f5051e27cc64783910e220eec1d481eb1ab90a3e3838729119221c47e78095115a40643fc87f304220fcc3858c7b07220eec1d48d5d00c607ae147804b03d535661c883b898431c1c4409417191d27963839259115a40645d489e518e12eee1cd82c710a61ca43839259119221c444f854f17763f3c0f18bb6977735bc4b68ba58b3e357a44fcde5058e214c92c948312d918661638b890e521c1c4298d530ff2223c5d28d9083d71ca47ed889f1f9e091430c812903d52e961638d8d09a21424a6d485390a6482a0f5c1eb20e61d325c4cb890d721ac45dd4b899ab21acc5d244e989d230845c4523f845e08cc08c80c8a417354c2f48d84976f48fc5db492f8e4e24ba5e4cccd0fe20ea437486e524152e9e5e486b10d662e9a92cd2590d6249a63598ba8a4b335ac35c8bd0a48b0e84203523f8df6188454c52338bce370290cc37b087d40ee6e090258a9e363a609cc4b1826169c613501b8bce341a78acf15177e07f47ce8fd19eee182a7cec0ed14d13dde26f8510959b367c203431580520a9418a80fe8b3b3ddc566859c9eef36046c785a31a693cce04e802f153116766a4859d1b553c561638603014a) (ReplayFast.packedGroup 6 0x4dfe0839398999f1c946674ceb8e4a33aa985c70726154d163839344a1ef018487b50ed86ba43b2842c061210940ae11c902aa3d308f48f4507d812a41f29a9c06126fd4796257804300ed22e60d1935309463fe445c8017000a4792964c095259150f602a90329b9f1c0c6e7543b8bd222b2a1bc6250915022602980889dfb054c85d42c78bda0b1a763c36525793a9677e8ea51cea47c476345178136028428b5435882610faa18c6d50db950be37a86f7028950ae08b80c8a8531e6c3af475b8e161d6aa12c65f0dfd508e12f84369e6f34d42f68d2a9e6b1c7c3354dc59b3e3712798cf311e6a3cda6becd7d02c637326e2cfbf1b8a00e2a0fc6210576190aa0ec905282e199a5fecbfd0645505e36686d5064550561268434a823194459c5311a62234a2a07c03903f23752a06c345068e0e241914fb1882a51fc85b4e8d86060cc2702ce8d1c1a3ec4702540387264fba923c2ad248d33ae395872719d5309661290b71965333e394872b199d50062ad8582a7fb332c2f48caa995f1ae43598caea7f71b343544fa5864e45f2652cb0f0d063292792c09d013e1032790cd8f0bda35b2739ce731e4a0ca47904f939f4a3e4a810d021063535be6c885ed1add4fce12f8408a7df10541fc4f358e723cd27d3d27909e13e967d287391f4d288e0fd8a22a78b03f49e253c984aa064a6a2cd450cf22cd2832c0f920c94f16075838ca2f701248bd53ad84aa04ec0c851fd806647f29d3c1832723003c43f538d824e060a9c0c695060d4db622c84eea3a30f8c8e883dea6d7156433747558eaa0ea29b3d1ad01493c5e38394148eb73c5c3ad536587be07141f3535f86da0b829acc227045207829aac3710db1174e2e982bea6631c5c92d532f8b1e4b22988cced08263262986d33b0db94c269128510a5fb105422052eb88323182923d219250642da82ec61d248e1ab414a905ca583138c28852b39ed63e2439c8f8aa54715840fd92a3113e178a951c5dd0bbe13c40fd8ff6a20f2964883925aa4f3187c320501783ee177a6e2cdc502be07e40a2822f037e37ca645c70b25d648e2139c1f5085e09cc0c6826098171c7c82a86fe95f7322c6054af9a02e2be457d42e985d2384c9aa8f1ca4e30dec197526f99ae105468b5251855a42da924c3e3243b04fc37f516381d2039c21b50c5a0aa0f7a82ec6ad0da20c6a82ac39d20a932ee12e81de85d30ba465d5055873e00e280bc41908422c2a804c36f05c13f3e3858fce99d31c2c9d64c9f80c64e32605cc9f084231ba529ca5318153396a158cd48d7b33a435e8ce49d6f2e846e042e985ea0ba470b4e1d8db60cfa6e2cfbf0072057c2bf4db5846a08cc13984349b07379c6c18d90997f09cc1304c31997e42dc6184d8d818614526c3c6fd07bd361620a942507f5360e2d38d4a9af710541fb4d319b0217dc6c24cdd946617dc5184cbb9e764d5470e4c8b883210546334c37826e04e437f4c2181d603ec13f4c0984ea33725f2c251086d2f464838f3b05e638725ddd0b7082a32ea5d3c393072231825b3d27119c51f2614687c894af17a4a4a4a238ac2177a4efc3f11d89276e2099178920f0bc417d8e16912349049fb855f09e1221e3888886910b153c2f383a691032eec00e47d383fa178a3adc7131b691d461f883dc8d3b03a407384388d1317dc344469986c610e2349c419087d1a262a8901683d7119c0f5463f856630222a2d0cd0a8916fe3f88d82874f2e9c3fc43158ed602ba151c835108907ae2328d30814b07ac1d38ddb014a0a8c6d285a30b4a1a72151c699014b0e9c0f58ddb014a0a8c37e838f0736311464387111f310a8e0f583a71bb6377438580a517ca36ec6d287230bee1c2c45a88b31f8e0a8c6bd87ea85473f1c6ec8bcd0d66224461b8dd710b221b438587270e0215442fb92650b261fac9bc8693082222a420383b32026492464340a58b7e0e9c0f589db13be376c6c48ddd0bda179c3858d671b7607f405286fd071e178c6229055261228d2052c3a703d616fc6c485e71b7607f42f68d671bba376c51190091532103401190130c7e02940fe840d05461024208870b13be10bc34483148d3717cc3ad40a5874e07ac2df8d890bce02946dd45bf8b7e166c1d381eb1bb21c9c5e686b31bb61a6c37e838f188a35740a38dcb0afe362234dc3a703d637643938bcd0d66376c380869b17ca36ec6ee8da50bee2d9a34fca350b4a369234ecd43183e28d234dc5bf0d330e9c0f5860f9bb617166e58d888b7f0e9c0f58dd90e4e2f343598ddb188a1a6c6d2456787221a7c44043a78d321bf41cd83a71892378c5e88c8b05661a7434c83a718922f4435b839b191636346f287251d6e371462043a78d321bf42b394190b7e0e9c2b3869907361bf40f589070c261abc39387030fa630843078b8d178a2f545cc856b0832171482e8a568c1f22148b19251190116fe90e83a78d32312c37e85670d5e2f4c1c786130566183c46b839b191a1c9c38183a71bce1c5c4838dc10b06051c1d687e70ea2345c2df94048acf49bc86285670d320e6c4838d8718a21c2c95192790566179c5da52a38e1615a4a134d878d5e4a8c5da8b8d178a1c442a78d86a5471abc3938aff1d6e31da937d21d0acd43162b386990736431448386130e4e1c0c95182b324de29b4957cc770bce3202951cbb5171a))) (q (ReplayFast.packedGroup 6 0xade0a994fe82db259ca9f80a102da0adc348c51113690ade04d809d11d25504116890b0bde270a0b6d53f005a007c0b688e90d2208440b488e1056e145c47248e79272462c49942b78d2205b400f802d042205a4a9f9521056e27c404f89e923163ba44fa42b7829a0adc4f848e593e2027c47588e709a223c48c588ec91c3028404d809d1cde3a4c77582191cd11a46a9f89f10d224bd447085a512011a460b688e92a7e27c404d809d0d22462c28b88e5045a240c48988fd0e521ac43808bc91e9e0a9ca5b891091cb54fc016801f25ea05a2348d53f25ea27c4487867f11e505b6a9f89f1013600b400f809d02da08b4472869111c223fc2d488568d23007c016816d1d2e54fc04d809d045a23944f88701013e39947498e95138e19c44778ee913961c9c34888c91aba22b442a839307224064538898b233a25ea477c8ef0b522722476c8ed1dd219c44774e95813a54fc04d801f005a05b411688e50b6e3a5274bd54b13e254fc00f802d02da462c04d809d045a239438089cb1d2e23842d488fe9397272c2d488f09d2f3a4c732918b01e203bc04d809d0e4e1a543488e97115a40641d782a7296e1b62aa5c9f12a9619e4a9f809b013a007c016816d045a23cc04e809b003e00b40b6822d11ca462caa688571395553600f802d02da026c04e822d11ca0ade7498e650d220ada749c0a1013602747378e92aa9754fc04d809d003e00b40b6822d11ca552c98f89c8aa97215c4f85549829a0ada4e3c8ed0b52271aaa3c70b208926d64da85e913ad55163808e99123d26e64f889b90cfe249aaa1c9f513e13d567aa9404aa8323a4016801f02d954fe07680e504fd54f604d809f068954ee78381a31d993c6e17982fb05f23c6a987c525261d54e61538e98a7bb1bdc9ee55379c8618ec727519d813e02748ce55358142027c35655338142027489a85e0aa630854136552fa12e11f289ac0f101da182a463c8c7226a4cd21d2c037006a0e92a96c54b0b0554ae39386b10be2226aa94ca7d0bde32daa6cc0350abe178ca6c85dcaa4f0ce41b1840d04ae03faa92cccb0bd629f2a91ca830bd6341aa90c59b0b09547e01c82051ba9462e04f80a12315547618993b5068a046c063551b86721eeaa8cc3710d513fae2ec8fea830b049c0c24c5b95e231141578b84817302e462d8bcc8ddb1bb41d45517904e218269ac76b273d2a2e69a81531515545605d8346aa2721a43db5511904e2072a87c2472719543608791e4aa1714ec33255098b5228daa38c04d28e1337666e8a3caa0f1c7c1f355058c461aa2a81c31306320b0aa6ac2fd29a9540605b8346a9ff17bc6ae54fd8e4e184c9a254fb8e563f7222cc4590baa13da61bcc37007153e61ef83e304b649240c941718bc605c42ee54f7861e1032763c53b1d8d53d627393f6a9e314ec29991eaa7e709649f9542b80be04341a580e2a7f700a40118acc8703538417a83809873049c11d8c3897270144a154b7f97262dfc1588ad487ef10841cc83f691ef154447b4ee98c464fea736d4f11dd239b209cc1350272177aa79c6cd23d553c610c8e6c9b0f3d943288f3c9a4b0d6416a4c9d8dea361a636cd25193a108463653f98a5a4fe2a77c10300f153b611e81130efd42e61b583229f533eec20990b89e473c8c17b82ed1e753c8e79182f11e393d569ae93169ea31c142f7889a9d3f3a7c7a8864d1ea93a7e328864f1f513a5672b8e95042a3a7a736ce6d0426399a774c2171dd12b9e5b88af505662b9a629c2ad055e314a5becb7d17de0ab45c74b7d85620abc5be4a3980aa28e215cc047065a0ae49bf54e180825382a75c2fb00f953a602080768fc309bc3da87e09c47388c0d781a31da5539e17282e10796410aa72c12f0305538e969831aa1ff16f41044381a1fe0e02833c34f20cd538617a8074a9bf00f403b54db87320fe2a6cc259040d535e12e8196a9a30674725438786960e1aa66c8250ee5532602a86410589531e127827ea98b044c13654c185360d9c16f4d479a8e093c11753c982764f22a5ec11d04fd52ee29884530925223632793470f8a223434254b3a40611f4a58c0130032421aa55cd19157e099c51e54a9893e1502a53c52f0d950eee03080630775528e1b782e4a937054c2f78856975b4da43abc757271d2eae383856a95b32ec456c86790cfe2eb498f8baaa93314742a154978df2177c2f1845b113d4b8e97187ea90eb17f40f6879b10e952466688421190d523e3118666a91317ec071548789da1772a22c59f288a48e2883c717220d4f5e1a693d68fef1c5c3fb88a0a90b0c5c18580a4a227017c8895483a0860b8aa14c03f0252084c08581ed285201daa40c4fb009d51fe1248589271951f62959348a8f3147c2c59348a8ef114c802929f0c46124aa3ac525089e11ea8a8c23f22a151ce09d93aa8f0700fc3c15173849245caa38c447093251b62b6846aa8d318743545451a8a22052a33c10d00f151963879304a8bb208423654598c46486aa2bc1fd297140a681490ba8aa7049c2a98592a8a71a8c27854518ffa513a60bc163182d04c609881270ae5513e1c983f8a89b17bc2bc52ed87224bb41dd544b8732104c1db544987364852a22c8b5109e4da2a21c9ed0c8d510690d8313242550fe36d8346a7330dac969934ca3f719848044a61848647ea370c6e114c1) (q (ReplayFast.packedGroup 6 0xd2c193913721b947862c78f4c9f5b0924122823f1c7a38fc72091e11f5a380a97ac8271cca3f347dc8e510c9612a4240513386e6098c091924f010a38f48998e4a9fc314847f052eb84be182a973c65b0dfd493e08f8e49249e0bc417b8e45251b392c8718e42a49f04747208085097e395c0d28a0aa38f211c421908b274d46de033811f01fd431604b83551055349686291751a4a46a60de8e4aa2eb071472550c59caa0704034851f0a3a148c7288e531cb6028422994bb1fe245d438f866101064312692ce0303c20f2472282f31a49465e954918b8a3e14847288a711cb13496701819b0762035428d8e5703c20f341e083c51c9a395428f84b91ca201f47fa875d0c9641bc69251758a36028428f85210a46394472c8e5b08a6122c0428feca2cb010c72751479c9645161e48e3ca21711f4946864b0ca2396c7229009004641b281fc23f047608e472c8e3d1c7e04ec49c8e57038643c2816c1e91c953f8e8e793c29f5b3a4c724811505ea010403c8767109a146c74a4f4f823a4aa47018e9305ea010474f4f4d833238f278dc5231cb53be614d829306893b5e149829f0c8a54dc5b143419c8e390c7248341064e3b5a775c29f0536391c153811f1c920d0419386452a6e3b5e17b8ae29d83122c075808a99f33fb467c4eb9849e442a74fc10f00f11b06360847c9d333a6472b8e9b83aa0fc47254e99823a11cc2cd84c1011e3a5e0e98e4a9d2b04542a34e93892e393a748c327228939ce1e48e4a9cdf1934727953709364a34360c6c10d092fc65f8808a9c6f12542508e368fa30d5c3e84e698a661162732c3c31c9538de7f88e509c2b11247274e1180c61dfc843883b0032136a707c097271534fe1d88d339c8e42d471f42818502392a690c6550a5a425c853847d00321ee268fc1d91c9533fe08a835b05de128c9fc4ce784a6396264ac111047e2eea636c51f1ca90f661ec8e47212a1f1440886c70d161a5472985d78bb240121ecc53704be019c1b492a1080604742eb8e41047638f48ef928907b2272ca714c658a4639525ddc64f05e20d345dd8097012a00447238e3f22ea0b442018369064a1f1418f88110d161b1a5ddc34d00c6421c85e8fd705060a3443d83251c8e1b1c94390150d160ffc54c49138c9e244c57dc00300223b72550c0990a3a44aa538c25314df14dc3054a0389f2280c7268243280e38fa501c53301a2037411b9355086e1a2c35183f30a86391c8e3884493fb465c16849fba5be391a4fac64d0942045428f89f51fc611f24fccfe3090127d62238e4e913b065c72588338382071470184a71cad17fe1768e432352392a29fc35d0a461ce412586c9113a20cc43c88430bfe14fc2de84f909de25ea4f8c1c11c9527a632a84470a5a120a4ebd24f289d1f868a3843d047a1f824e5c0b70469200690c928310012726a238d1e938f33f420a8cb8938731b46738413192d26ee64a8d21082633824dcc419082a318a4d3cc6d0832105463241a79e1e38340d38ec0934b2bec98848e591ca31ac2108c9a932b0c148169332932733fc54381531819262e7368e9a92f725ec75c85031ca925ee28384fb1ca525d61fa830892df043c8b2891892d7068c0c34967888e4a324a8c53923f6198401b8492927b08ec2c581869273147c24f8546891b00942464937824e4212499c023018d249e08192e6924713ec48c8695123f211441a84d6923313eca4c49158e7234ca489c35b12230bcc895490f821e46da485c2b116d1240e29c84929203167c69f48ff8d9a523a47ed08926a623ce00b847a91e323c417982ed1c2523c678e82f91c2d23be9f194c11dd123ae2068257080d239e5018aa102a229ba470c8e11415239620a92ea91c32c8c1338a4a8d2f050410346918d2e3c6c34886971e36384234bc2f705f20bb470a469185e2383a347c6b9066517e62a8859086ff1ad444d41e9823e076404741e79c6e12a47d6416d93e2239434b862d11c21ca42de816d11ce24dc49194b7054e24f448c80ef0e16247c20a8bbb216e1f9c7e3873d0a2e26d4347954482db239434b816d01de4c7c4ca40ef81de03b48ce84391ba505b634b88e502da079c358931f0a2e26ea0f3d18b263e27ea0b6c8e511c227c4348869723161ca4380816d13f652dca9c896e82db0fcc47089f10d221a5c47287290e0203bc076843702da27f4a5b82a71d3225d20b6c8e113e21a4439487010ff2414444d88d50d2e239438585f911de26844f8816d0336238447286970d061a440f281e706fe07a439487011136235440a80a101221054a7d92fd051e40fc17883792752172476b8f671e9a0f24748437f8e521c0444d88b5102a23ac20a94fb25fa48e4a4a837f0b5a544c13648ef91d6028404e841524c61cf434a8ef88d2f27c433c88e50c5a239c4708517124e134435886170d2200bc077864b05c21ca438080f1014200c43fc888f0d2e1aec2498e9e91cb27c4472867f123227c4472867f013e550c774893901ca03bc981838d005e007c161891511c2028404d82b31ce6134428889b88d2316f4050869091db1c047ee48e5934a23b4472919d132523964b58933003e00bc16288e5248e54f44a848ed9266007c01782c501de039404d809f05be0fac7918345071923ae98f89a691cb27c420a893d0cfe27e2470d53313ad15ce2a6859f0ae5) (ReplayFast.packedGroup 6 0x14bc1268e3f012a08dc07c80e30efe203440886c90c960b9496f83b114c2391a1c0c3b1053f03e476b82de81e708dc1ae852d01e6163c72c82591c7e4a7404a908481e74d4c7cd80970026391c241864b25bd034e701810b046e03e40698e5b01e60be4721920f23820ec4728829f1cb2096494e932281e703cc0698e5b1c06042c726823701f603e402f838107624124721804129460b7ca6080750c96197c33082831c8e1d7485190431ca20d5486287c723f214ac7298e5908b2096434589751c7d0e060698e5b1c06042c11b83811c86010488b80751c7e1d743af82590f16207c72c896b0302163c00b8e510cc252ec7278e53290239521c0c0d31cb6380c08591c11ca212a414f807d1cb21d7412c878b07ca38fa079c0d31cb6380c0858e4d046e03e4724834f087a0bec07983b122d64242079ce0305f6393421e834f0216483c721804107020c941938e4705363f347dc831d1ca2192c35191f91ca5034e701810b1c9a08dc07c80d301e638fc12c8e590e7241e472482fb20a6400c1d887df241e428ca708e42a0f3380c08580f31c7e096472c852f01a608dc07c805f20f20be4721920f0762393c87e92db27221d7283cce590a5e55341d890491c8641e4aa7d4c1012e391aaa6ce4d1cb21ce4297810b046e424443d90ed0c964b5c49d90791c85414e085843d05f6414c21451c181f21984966429f8216163c29588b91ca903ce06982371c06025414f8e510c9a14b4254874b01e60be41498e42853f098c0b981e304c2025406980fb0d76380caa68037053e0a4c14d8e4309260be43319079208614a48e08e52aa9b04bc07c8e032a9a08dc07c8e03241e0ec4991d2db1c9d03ce0978095046e03e43bc40d381f6039c07c80f31c06034c1ab835d06a2391c7268e4905364c8c12d82571c8238f471f81a32a8a5536721804105f2445caa5c3b105bd5516824842f2571550e036816d01fe0d8c3f78e488c8b146c72a84bb021e151a1a0c29b05260db431386452a6e3be41c68340a3831aa422c4cf98536391c1498e43005e00a48e08661111633e472851c18536391c1498e43006e00bc01489031ca2163c72c853b1fda47048678122aa171984481541186ae396c1a58e491116470295ac25b033114fe1d8806f00ca147c087950b0eba428c83792b5282238f41698e4507864b7c726853f1c8d0b4e25482f30ca20b4aa08c06f256a12a423983c9038a391426482f32821542e251810f033653ac03e94e91c920bcc7218e450526542a95ac19b0a3e380c08792b4aa83066c2c581811cae08ec0eb8e40aa17043c1b0819b0a3e0b8495ac64b2217479c727453f848e43120eece3d05023904a7f811f06c205b41d8806b05c2192c38f8e9b20da022c0cd84950a7e077425f8e4f1caa3944223851f08fa20b47fc9071030e060471f858f024a396401c82590c4a542c8db453f823e022c836819b06c20b8438f816d07620f0c1df81d91c9a395c24a864b0502390472a92b51ca219848e484872216396c727853f1cb14ad6089893d23a724e44268794a21701ac8e4865b00721bfc2b086029d371c7c71e82811c8253fc012803b00aa54dca5b8e4f1c960f0c7268e55095a3a6c0418d429d37393c72a84ad050239040898061023e023c74d84bf1ca2147c223910b105220b484b881f10f243142368e4709f225ec9a8889f09ea39642de858f0bf93a6e7208e57034a28d274cc2df0066065274bce9f05f2390c72583c9209139be090913e932b147422484d68d0f393c2238e6e8503392c0e983f0836f391408e81b71cb61a1c7248e97200e023c721849505da0a02343ce9705e2047404792b5092a390c140d537111906de72281b71c921a1c72882811d2e4ad4a9b864906811a1e74b82f11d36395c7278447094a19441a6811d20da4ad401d8e432a6e0a1434341b7823a06dc0ea808f097e3a6472841b79c8a06dc1d88e5700ce05b47638e5906ca047480e83251d32394429c8281257e46dc89f8e471c9a093471e828d1c7e16244ca41b79cae019c0b68ec71cb20d940db8e3d0b1240741928e991ca214e414092bf236e391c726824d051a0ed44ca8e3e912b12d472742818a720474033809f26460dac72680ff227e0d64129824d1c7a39641da929d112a1e4c82b8281050a0bb41674895a3a6395c25f9297004a2252140c2811c8554fe32583671c8e0d84724836f1cb601841a492cf10f61b2407e80f90e7253eaa9cc3671c8e025c1b08e4906de396c030834901fa03e408a85230efe1ddc408879b0d8e1b2434a87391ca6396430685bd0bb238fc94e952187ea07c2a89c24700c20ed47ab882b2142429c00a82d69eaf003c0088f56a6670b5c3c89332a9ff08ec11e903f9c7a0f54726488b812e19847288065020203ac07380e901ca222c701811d236e39547208e490a3e0d2c19382f71fae0e0c3f2884d207d222e17c888aa91f0d2ca23c3270705487609e921c9117395402084bb1d3e192c153876511160be425d95370d09470672a94470202047c7018e55024239048e08e4501d253fc728948f05c153fe0908e41023e380c72a810101d6039c45c858f29f7182c72c548f806e03ac24954478a3a147c9d3ce53297639428e0c097034608ec1a982eb238241e488f83b10a42148c7268e5927fe396a9c5c19b03464c460c88e3ca26f)))) (q (q (ReplayFast.packedGroup 6 0x38f472681a327a64762214c1b71c82395414f838101a6391411b82f3085244ac72c83591c9a201c03e8a0d8ece27e6426902e922320ac851847fa3ca393a0dbce55053e0e040698e45046e06dc12682511c0638fc726809506b2244214fc10f02260a7a1c0c64b01e63944727838101e63944a5d8e5501a63914031823701f2394c4bd84490a82211c4228843104220d443f948109ae0d4c1a68e430d16391c7248295066e0c721c0c099070103ce72a80d31c8a018c11b80f31c7a096c12a825d049e393471f8e591c820d6404a811308fe380c2518fe0927b01dc004847c88ff03cc71e847f127a070c466496b892e466a49ece5501e638f412e8e591cae127c2c38d3c88ff39540798e3d04aa38fc04a823701a63914031824f1c82044c12d8e4d06b2097472c84951fc103ce72a851f01a63914031823708fe390408980f30b1e396412f82591c9a38fc94e8359076a02544159085212e066c0d18e03119a244e24a915f1c9d2336073808e81e7395423f8e410226147c0698e4500c608dc07388b91c06233472682571c7e025449e80f3259220ac84b8481092a244a079c93d1caa11fc720851f0226034c722834d1c9203cc24a89f881e7395423f8e410a3e044c45c8e0301e625aa49ec0d30ca23912466ce5508fe390428f811301a639141ac86512a2511fe72a851f01a639140db824d04a609447018e3f1cb23934087858f119903ce72a851f01a639142c580f31c8206dc12682511c0638fc726810f119903ce72a811323a606940698e45127a03cc23f496ba05a395a489c19b011d201e128825b1c82068c71e46c185e60d6c4894687a5a60c8a252c6230d46199a214c0d31c8a08dc12e825f04a638f42148e4c88ff0ed47264429a7b239021c0d4bb1ca50d06088810d053f39041408e0281e708dc12d825704be38f494e93a11cb1034e0698e73053d034e069847f1cb60d0407383811ca2193436080f287030a7c23f8e3d00c20d0407c8ed705c2077438f865b1c92392c72d83510502390408883b1068208dc1e183bf1c9a1bfc21e90030fb6201c90084291ca61ce472c85d50c0503ce14f83b10502390423f8e5b1c7a0e040ee8e49022203cc22cce651c990e0623f8e5b06820a4c34340d388fe396c71e8e0308b2034c1c0447f9c7a0d0407380f9094a0b8416f847f23f6192c1d88e510d82380c0d18e41049a094c1288e3f253a3964726896b22e51b060cd906d011e015424a8e4f2a6e111c72a851f0d8112960738023141a12948364a0d9c0633e47208a0d19cd33e60698e3c941b0a4c72180410536391c04b8341046e39041288e4d06aa395425d810f0a42444a4b5c78d0f2a4264418896b05060a4c14d8e431c8e0c141928327203a39224b5c2e123f6192c728852b0952197a1c0ce4104a239341298e59049a38fc1a080f907020b8416f847f0c960ec472d90710f2621ec87643819c820944726824d1c7e0d0414e829b1c8e103c1fa8b1081a7380c1a0810b03460e0472d847f0526390c02080750eba1e2c069823704ae33e494e81828703380c0d1810b068208dc632838112d6000c0028041210a390c1a8835701a63924aa28e4692d7068c1a08381021608dc4b58075001e4b624b5c45900be0d0411b810b0702445c83b8e3f06ba095c72648fd81f6039c25f93b1011512960cd829f06823b5c23f81dd0db90a7e14f834181ce03e41a08e3d11fa12944b582df004628264f8906c92d70d048a348fd868238f407380f9033623f4701906d004639cc16f48fd868238f407c8e4b0d920f24907434181f20d041d8896b1c06129422c81a300e6396c72086c9049a094c14992cd253a39648fd864b1ca245cc2c7852b0f2a20c4240434181ce03e416f802305260d040cd906d0d92380a1a0d4c11c8e025c07c82df00460b9403080e7094a0a040458e41092a23f433083411cb6395472683570a46044c8d994ec91fb03e416f802301ce129404584950502390483694c11c8e025c172864b046e394472581d91cae162c72a81130a3e120447e882d06aa3fe4726818304ae4a724b5c96b05b605cc0ee8e4905ee390c4bac055058a186ca64496b81ce03e496682e11c860bdc7248ef9071920461f58e4a894b380c11b80f912d60be417d8e591c86392c724920f259a0f241e183bf07620f2c71e8e4d01a63904126901d1c7e4a7419b90711dd2391c3c6879307ea1e6c407933503e2444472985bd244a396a23fc0f905c247ec72882df0762192c11b80e7094a11fc4088e03095225ac72c852b1ce638f42c7865f1ff6061a4b5c25d04be094c71e80d31c8120468368055296e54dc506447f81f20b7c0c68e3d08fe163c72c825f04a6390468f80d288ff03e416f818d1c7a0ec4170864b046e061c3ca8ff910621d8c68f8e03095201ec004847e894b03e417091fb1ca20b7c1d8864b046e395c2528811031a38f42c5896b030d20468fd8e5101f20b8472b84a505be0ec432588111cb209741298e3d1c82162c49e896b8f2a20c49e88e4e902347ec728858714111b2617c8e4288b3392c632819b01f21b2472284591c7a0f2474c46c98c9e0bcc1ad82370d9238f41278e410216225448946c986b6068c720825304a2396472683b505aa1f1440890ec88b3068c720806108b2043c72a465f8b1e120222cc2511c9a0d741298e590e72) (q (ReplayFast.packedGroup 6 0x4ec069864b05861c7c0cb87cd246e146c29794faa46f1a2c3258e5b1c7e090c04a843b217a21ec36587391cb253c48fdc0d30c151f3609d8e3f048610444458e4500c604f421d8033224e391c14683f50f9a0c1472583250382380c6328e0f05d647f472142c38c96396c09d8e3f048610444458e4500c6025409f813d0876049401a802100661bfc311861b224e391c207828d07ea1f341828309064a1a547298c6501c6383c83981f1058616f47218fef055e396439c8ce08f9b025421d81250f9a4264839877703e214b429485bd1ca24014729512788120c8a445ce731115231e32d86630dfd1366069819b032d10ee1a4803309b20b7c8938e5b118e394421d84d901c2049406983b1073e47ec32586d723a604fc2b08e3d0c1a39648b987951062197c912c4a11ca947ee26c834923e700cc170512789b20d2401982df06ba449c726516b806a542a463c4d9118e116426c803506ba542c72d51279cca1362463c4d90692222e01982de887713641a4803305be136421d8e5b06ba11620c4d127031110ee26c8349024a00cc44585390a7614d472a8e511cb2394c21d82e707623a4c4638e3d0b1e45cc893cffb28e9231e01984d9069210ec173813b027e0f6c1ea8e4d273245aa21dc88b0a72394429a8e53089e14ec72c8e5509b2038409280350042009c016864b094211f4414879b08760fcc6cf933523a6050c71f443b9116192c29a8e530a76396429c8e5109b20d24092803301a60c8c72383551c9a10ec89383b123e638f2445c4d90692009c016803301a603fc46383231c8e0d5472682e111164a32463c02d0692009c26c8035004200cc6cf88c723b30b848e9c6592849231e01a83f309b20d2409280d3027e15840a18e3d09ee38fc72986d90c96198472888c72383183472c44d98692009c016803301a639141a683531c92391c8e084d922520c7226cce4506b239348e084d925d6396226cce4506a6391c1ad8e5b0d46394c34583591c9a474c2018e3f07e6395407081250b924cd43d1883b255613628e9ce4501a60d647268353246e391a8e0ce4506b239341a480d3086e0d6c72d85351ca614ec72c8e5506a6391c1ac8e4d024a0fcc2018e3f0b924cd43d1883b2786393a8d9c249048a08fc71e8e3f1c8204ec06991a90325247e2918e5312f63e6c34a8449123d3d3611f8fe08c8b193c1ad82f305a21f1442686449c6f1a54723402f8e3e0b6c33340298066034c7a68523053e192c01b8061236600a4722829b1c8e025c1ab90bd10fe21ec42186c70d161a54729853109e213e471b8542805346cc14f8283005e00a4069835b2382025c04c8e471ca60d7c14a85311c8646dc07f8e0302420bac72082d1034641bc3ae9102a3830d6c0308523053e0a0c069882b214e0b5c1da86991c9946ce0178029049208ec1238e591c82393429b92bea3030d6c2c78655266545ae1aa8e46a2bf091c8518061053e4314723875d104e05cc007801710fe0d641a78e451c92457c70192df0c9619844588e50a2bf0a6c0ee94c093f7091c030829f034611fc3ae90a3104e1e2c0c0800f002e43b472d89511ca2147c45890c50c9627ea23fc29f08fd43f61238061053e000c004800500820604721879521164b5c418864b116239443308e5b21db148c1ae882aa1230bbca3350799ca2193472884470a3e1254829c47d212e211c81746859c9e3944223851f00ca028424a829f01a614cc3428e5b20a639042628067023e46dc891912d06c639147238e4d0caa08f4a9790c4a0a7394428f8e4f053e034c14081211c06448c722865523ce1a860cd827e8d0b14cc0698365236e131214cc29f053224e47284299892a0a648178e588533114c24a859b053e132c74a85490a4613e472d86a11fbe1a142ea8e431206197414c94c89f370a7c444ce5312f65262342c2f702da0a9c24a806d01a6393ca9b86851c9a44cc7f64685853e400c3ef87e51112213434285490c9652ec4bd4ed78a72034c1b2816d236d3a661a6828505a21ef440f85391fe2122c7298e4f088a520268fc37119f3034c21c49e993d2393a4fcc10b035e01da466c3572701201e04b83271fad10a68c084531c9e144c4bd8e55095a34aa1c0c0d306920d448db8e4881a7034c0c1ce5501e712b472740d39caa0a7c0698e450306148472c825d04be09641298e3d1c9a38fc72083b501e6380c0d183e5036f3fe43b1847e81e739540c1851d1ca603cc72881b71cae07a625f8ff0836f034c7228e550306148472c825f1c9a097471e82531c82096494e80f31ca2147472984530a46396c14f81a523b21e54426854909f252fc36689028307395414f8237070206dc72084291c0633e4726825b04ae097c71e929d1cb207a44038e570b12060c4fc8794900f10a47018d1f0852380c0798e51097e23320f4c8071caa0a7c0798e5101a6391411b80e703360694a688e57097e4ac40f48e43270e392267cce55053e0e042148e03100e06dc72080d31c8a018c11b835919f238f412e8fe11cb133e60698e4500c6395414f8807046e0d6441590a701e639441da82d7002a23f48428ce7834a395a403ce55053e03cc72880d31c8a03ec04c809501b2394c71f845304aa095c12c8e3d1c9a3964a898589091612fc72b4429836e390472a829f01a6391421480950006003c71f825504ae) (ReplayFast.packedGroup 6 0x24f4415474b8f224caa365c0711c7a10ec0928027005a034c07f91b70202048472a8e031c82068c11d8181210a3fe40018763097601da0dec09700e238f421d8125005a00cc0698247037a39243a58e4506c21b2c89191b70242380c72081a30f7242143e1cc651cb6198417047b986c21e86019954a8d9706f4724874b1c8a0d840388e3d048e025c030843b0066146c29b85310a72038c85e8e591ca6396c406887b0d2a444439c83b10d96192c173474b80e238f4123809700c210ec1da874b0a3614dc29c80e31cb2396c40691108e9701c471e83b5051a06f47248247012e018421d8035004e00b4069840f0f96202c415830908561afc72d83651dae03fc70184d9824239040d192c920c106f60388e3d048e025c030843b006a136472981bd1c8a0ed43a5840f1056147472a474b8a3614dc29c92cf1cb21e8472d41bd837a38fc0a1814100e238f412380610066231c3a580fd0a3614dc29c82e7259e396472d83b10f43203c888474b837a38fc0a08143118e44aa26cc1bd1c7e050c0a080350a6213643a58e4489b314c40de8e3f00e238f4123809700c210ec0928035051a0ed420787cb101620ac18490dd084e10ac345837b0bae44c472c87c10bf63fe4993440fa14e45a499541bd824a01c471e8247037a07c421d80970b7a13642078e45076a43dc72c80350926192c99587c114e220348f78e4089b314dc2988e590b92394a207c43b00e238f4123806105fa103c967887b006a136472d912b0c96196c94f8e530d2a1b1a3b0c3b105c5103e01a851b081e13663308492881f146c72d852928ee394a0dec0711c7a091c04b8061087641cc071813f037a3912161d1ed1c0506f628d8035092619846328e5a827f1e8440787cf0f3a429c14683b5060a0b3c1bd915480e300d40388e5b027e4ac401082c301d201c472d83651c920dbc72284d906e239341a0843b1c961ee4701840f033620cc0de807d0ec23902207c2c300e2396c1b78e45081e0dac723802101d20d9472484d922620ec406981968f73070483644d985de2824701440f858601c472d836f1c8a018c09d8e3f06e239341b58e4707ea0a341b28e4906821f3407e80950876049401a87bd214e42643cd882b061207c4292868b113904fe16180711cb60dbc722836b1c8e0a341b28e4906820dc472680fd027638fc09f813d0876192c8e58e5105e24ccc3e182d080e30b0c26c8e4906be0d847238e45140e1ef4038864b212a17fc1798e0280e3281c3de82c309b239241b08e4500c604ec71f83631c9a0d7c72383f5051a04f420787cd012a10ec91b8777253a394432a87b90bfe392c701810b00e239040de8a1ca53b0b0c07e912b806a124a503c13b1c7e0b0c26c8e4906c639341af8e4707ea0d84722828d0f9a03f421d8125006a42643cd830903e21a2c34a889d8b7a13dc72944d9858603f409f813d006a227472284d91ca21d2e463849289b3227472283412256380c29682fb1c9604ec71f82c306da39341b38e4707ea04f420787cd012a10ec01983c905c6192c26c874b1066281a895c2c301d20084504489d85e22272708c9f51ca9348603e849509152276632806306821f3409d8e3f012a10ec85e87e31c22393444e8e030502400c720489d8f9a018c09d8e3f012a10ec41582c301fa00d4069912b1ca21954690873f07622272895c4930916192c24a912a9c230d045dd47cd858603f4074813b1c7e009c01682450472090c72c8e411c9a3fb414092bf06da396c7018e491c8a1f34728888b99fe39523e6c0d32a851f26729864b2975136e74993f91c050b0e1618e4d01a610e41e28e4a8587222c7228063027638fc04a813d08760494019841104860b0c49e929d20e61f2428d85390a7614d43bf8e511cb2394c41d85c9266a113c1fa87cd09b51f2694e9073058624f409d8e3f048610444458e45012a04fc09e843b005a00cc06987c90c96472c72892c92666391c893860b0d161a8c72c8e530a5617247085333848610ec0928035051a0fd4707909503e214943de85bd1ca6426427b868b06114b2606982f105e639248db8e028f934a7483982c3127a04ec71f82430822222c722813d024a00d401992c926664d3472987c9224e3fbc72385bd2a414d3601a82c32666240c728893d027638fc04a843b0486222c722806325921dfc41d844f0db2034c34591cf09b54cce161893d027638fc04a843b0486222c7228063006a04f409f92c90efe20ec94e9073082204940198e592666394c2e4933507ea391c893868b09b6113c95853339c7e1f24991c5df09ed1f26031868b0d461f2472352c9a3f6396429592b19206394294ec2c3127a04ec71f8243111639140318095027e04f421d80e31caa147c28e8e511ca6472ca5d42c3858624f614f8e548f9b1a2c8938e468587396c161813b1c7e025421d8243111639140319237217a21ec82b893d1cb2193c39c84111116391409e813b087600cc06994a70d16449c723932b07621f340cb493da46e00d48c78e511c96222c722865500c604ec71f80950876090c41590a3212e4a74a6b819b038220cc49e8e02a53b222c722865500c604ec71f80950876090c85e9057082204fc09e802100660ec41e6932b05ae1cfc37f8e47050a0bc49a68e431c921874a8192b8a46f14b429493a68587396c4458e4500c6))) (q (ReplayFast.packedGroup 6 0xcc3068e450e960db4aa5860d1c8a1d2c1b680711c7a092406a8e510b1e038c71f8143028210ec092803322e61e54418893d2142025c04c80131c8e394c24184030c96241417386a507ae1bfa3a5c93d0e951e8632582e08e97393406a8e51024a01c471e874b22e6422c3068e450492163c030843b2142431472383670ec2396c39c89d28e97183472287b91c920d041d880711c7a092401982e32a7e0b7a306c0711c7a1d2c1da860d1c991d2e06a8e510f42396c32a80711c7a09242c7843b024a24f47ab90a08c1b183472480d51ca21e8472d86550e96034c9c4474b81aa39440388e3d024a0d7c1b18e471c9a0ed43a591728f43183472483650f421d860718e3f006a00cc04b80991c8e1d8472947a1927a01c471e824901aa39442c7843b024a42841d883b51a3e3932306c0711c7a092406a8e510b1e018421d812500420d043068e03050239043e18e5b0f4242243bf819b10620236489808c8f4300cc04b80991c8e394c3d088cb8d4642e23e1c34100e238f412480d51ca2163c21d865505e204fa3d0c0e31c7e035472880711c7a04941f984031c9a0ed48b9910123dd18361a080711c7a092406a8e510b1e038c71f843b006a00cc177813f0caa396c30680970132391c729836b0ec314d43518323040a13da306c0711c7a10ec1248e4b01aa39442c7812521124e4c850413fa40652c424140e3827e183472d80e31c8a01c471e8241012a0354728843b024a009c01680d306ca24f43b080ff236e04847018e411caa068c28f932f210a39641d88a068ec3183472d80711c7a090404a80d51ca2018421d851b0a6a14ec3bf8e531cb23954418844f0b1e3a4c23d413f80e238f40718e450ec20ed472683b11c9204fc67c476181aa39446368e490682183472d80711c7a090404a80d51ca210ec09280d32142163c72c83878a76182a09fc3410c1a396c0718e4500e238f412080d51ca210ec09280d301fa0dc41b58e4d1c8e0ed41fa813f070e07c429585bd2381183606a8e510c1a3844724460d8c1a03f406a8e5101c639140388e3d04820494069835f06c6391c726828d07ea0ed48c088cb1cb21ef43cd91cf03e1183649e80711c7a038c7228761076a39343068cf88ec30354728852d00e238f4120843b012a01843bf8831217a415c0718e450caa0494842873f00e70b5c1788019050a392423e8e43092a01cc7f28e028c1b0354728852d01c6391432a80711c7a090404a806108760ec449e90bd0efe415c41882d70032489423e40e38066038c3068341246a3922306c1e301c6183401987a106ce0db41b08e471c9a39243b083868f43038c8f9460d81aa39440388027005a00cc069851b0a5a14ac72d8e5906de0b9c07f839f028a15847ff440f9cca0b7a1c3c0711c7a02541208125087642140cd80610eee1e6c8d083f5042247a413d8e4081c703547288c6d00e203540f1838706de24f432c8e3d0482025472880610876049401a8021004e00b401980d301c63fe43d091731cb214ec306856118160b7a1c3d42f1a72199437c8144837b05040a188c681ab2874701840f0c9603541d880711c7a10ec01a8027005a06f472283b51c9a0e1c0688249047609040bb8e591c8238fc29b90b5257e391c724828d05de0b44837875d1a410e1e0388e3d01aa06f472283b51c9a287470187c3081e192c1d8843b01a610e41b183691c92391c1a082ef1c1d06f650e8e030f8603541d880711c7a018401990c729820b7c7248e4706da0d0417d8e4d048e06f496784130fc60e1a50ec40f0c9603541d880711c7a00cc1408e41047629c450e8e4c94e329c40388e3d0502390411d87c3081e009c01680d3090e493c72a80ff053e0dc41b1836d1cb639245dd8e4494e300d40108ec0943b0ed472282df2a723952214d24f0852282672a85211cb11f0e06a83b100e238f472a85230a42396c72c87c31c8a281e1da93ff1c99103e01a840f09251f3e021829f12de150c72984f926591b062018e46881f03541d880711c7a10ec0928035006603f428d85370a6214e41738e591ca6395472d8e450492026414f840f21121b0424746cb83463902360ce3d092a1b2c3608e02881f395414f80711c7a018428d85371cb2092421d85311ca6026443f875d01aa00d40bd8589091e395c25f82999c9e479470140d580e238f4030843b006a035428d85370a6239647298e550492026414f877f109a0a6424784951232393a14cc0d50a6e39640388e3d0a36092472a829f024a10ec2988e53013242842c48e57210a066c24385ba81ab00d424587cf1ff21d8c14c8e0301aa3914207889d9c9247b472747c38a4645ac72d440f8066103c1b087c281ab0a6470187cf1ff21d8c3c99057092a10ec419889d1c92035420742998f9e1e544268495050212fc7208e551c9e395c7cd82991c92103c76b8f1a913b125421d82f31017202c03c483385de4244405c007059d1f3e0388e3d0f9e09248fd8e588f9f202c726849500e238f421d8125006a009c01681810d96124c701864b0346390472a92bf053e462c3e7480b892a01c471e843b024a00d412381810926192c3658e030346390472a918b053e103c3e7c7911c8a1f3633086dc8f230bcc57d873e8d970a0425f8ce71c81103e0388e3d00c210ec01a86cb06c20d8c1af8e451c9a391c1238097081e) (q (ReplayFast.packedGroup 6 0x2fc44f88e9a85af0b5c2988e551ca61fbc72483d9090e3f947278513255652dca9b84ad1a590f6616b8e550fde0a0429b8e590a62394c6fb8df9046a14546898de1157235a439c85f109fa3f7216bc16d00ce004c1ec82d71c920bc417b8e451c860154149803908ae532216bc3d902da0e041408e4100ce034c08f912d236e448c72383631c8a025c14685ff1c9a018c71e823d076a395416b829f214e43b21ecc16d01a60f6472287ef1c92047c89143d982da0e041408e4107b2396411f84271c9a10d472483410856400a21ac3d91cb20a04720823f0a5e05b41c0806701a6047c89685291c8d109e297816d050239040698c951c920d8c8db43d982da0e041408e41084e037c11e82391c9a0f6471f442782da0e041408e41084e39241a0842b200639346328bba8857018c0b6806700261f7c3ed90a724020b449a38e530506390c22980550071109e0b6838100ce034c08f912d236e391c1b18e4d084e0ed47258e3d03820232213d0950f8220343de88350026034c2138761213a10d42154761a12a1ef484c828d082a0c2435f8529927a383a213c01301a61efc21384359c7e0fcc21a85bd0bb2394c2948e1511a50b2616482068e7f0a0472080132006393472581c121591b1e1a6851f0942194474a8847212e429c8c946558a6a0d948db44db9c82034c11f82391cb24efc71f40e38a3e125c8ae40d59ca239141a6829f0a3627d472d85350a76394c72c8e9301aa1944a5940d58026034c11f82491c8238f414080d51c0651d4417883120ae1d9c03e880b0336038a22cc3731cb614ec72c8065053e146c149829b1c86391c1a58807081e3eb221dce49068214e42988e5b1ca60b84149829b1c86391c17b87dc881f0924125903e87af00c472c8521053e4b5c721804109760be41b3d1b500f100c629b84bb1c9e124ca5d80430062394c0c88e4905f625ba0c8c0d30322448a164c3f323dd07760d1914683234f8c0908e411caa05e6725813f87620f241e18e3d13f63932071c3b10321035600980d30b0e064c0df8e56811b004c069819280e70d842074071868e4a1a013c0d30a36182a009c0d51ca2038c71f80130a56149472c94071ca5004e72a8013011a3902009c2c903ba04fc72d87610026396449e807302f2391406a8e5100e238f4030843b004e00b41408ec71d26380c724917706ce20bc41890570ece20cc0bb807c86cf035472881791c8a3a4c0168027027e396c0098e591d8e392416482811c064f5c32580711c7a10ec030807303ba24f43b091770a76038c71f803528ea11ec72980190bb2280c27742c9827e396c0bc8e4500263964013802d011a39041408ec71c060bbc724408d83ba04fc72d8761127a01cc0bc8e4501aa39440388e3d00c210ec0928021047622e4844882b1c06066c84b808c827f004c72c81dd127a01cc06a8e5100e238f421d8125004200b406982c91c92395409f8e41047622e470191b7023e14cc8368e5303360264844413f827e07740098e59004e0b247248e5500e605e4722843b01aa394432a802d05024af47498e030a664f1496582eb1ca620bc721887b066e38dc363413f9caa035472881791c8a195449e807300e238f421d813f0476390414084da8593035472881791c8a195449e807300e238f421d82f1027e08ec72082811116380a0eec07302f2391406a8e5100e238f421d893d03ba396c32a95131c9a0d8c1b48e491c8e0bc484a87c5106227a20eec07302f239140388e3d087604941b8836b1c9a391c12383b5227101ce49e80d51ca201c471e81791c8a004c72c80e31c7e0494013802d00e608ec0bf8e4105021d2c701860d1cb6394c32a844f03ba395467f88b11c9220b495e8ff91842550472541dd81fa433a039c1791c8a035472881dd1c9a01cc1b1836906e239247238e5b012e0a3432a82f1269d01ce03983b103ba33e4726407381aa39440bc8e45002601cc72c41dd81aa39440388e3d02f239140098e59076a01ce0ee80731cb61d8429d8651087605e4722802d25921cfa039c1dd02f2391406a8e5100e238f4030843b024a1954164882b210a1cfc84b90a700e50b260098e5901c638fc013802d01a6026472985330bb23ffc07f41dd802639640718e3f01a603f40ee809926ea394a0eec1dd1c9203a40bc8e4500e238f4030843b024a00844159085214e066c1648e5b06d6391c89882ef20da380a164c0d51ca210ec32a82f105a907760bc8e4501aa39440388e3d00c210ec1b2835f1cb6391c32a809705924caa0bcc0131cb205e41b38e4706de396c04b843b06c239241a080711c7a01841b68e4d048e1dfc41d81dd01fa034c30241dd81c638fc06a8e510b7a17644678e5282f3004c72c80d302f20e1c72d417982f2395406a8e5100e238f4092803303ba380c25191f30c9612044168ff905be0ec4993845882f339540098e5901c638fc06a8e5100e238f421d803307ae05e43bc8e5b03ba380c0d18e410c1a394c3d090b28ef3038c71f8143028200cc8ec43d79caa24f40718e3f028605040388e3d0876049401983d71c060a04720823b03ba396c8e9876105ce0ec484241dd81aa3944038803305be07744fa8e4887af01c471e893d0876049401983d70ef2091c7268033081d1d2e29d90ce8c1b14cc7f543d7802639640718e3f01a602649df8e528027) (ReplayFast.packedGroup 6 0x395407a8e51005201ac722834d01aa380c177801301a606641d8836f0eba41bc16782d5000e192ca5d8e53011a393a1b7ce5501aa380c014806b1c8a0bbc1b3c2d31c9d009e72a802701ea3944014806b1c8a0d3406a8e0305de0d047278043095e444c57d80990f910b5e24a8ff085a7010c2578e9e853f08ec7204027804e2822146c3b10026034c0cd8177262103d607a8e54831306fc0c940f580d6391406a8e0300520bbc1a6851f0682128c328874480d701ac1b786eb005101ae72a806b00520dcc06a8e0301a605b417d84bb01fe0a3421d8e5113ea396c22c853b0a6a0b9c72c8e530762103c8a3858f031251d400288310ece03d2146c02906e60a343e68e50851b192c06a8e03097600a41a080d313ea396c29d85351cb2394c88a90971062211c3b3902f29d61a8472042818d2a1f42014c0291c9107761af9356832353048248344830705e472040f589463a7a046c4af12dd01a69c58e4080530354701801301a605b4014864b05a601a4722819125ae24f47218041011a394432684a91cb601e429a853b0eba394c72c882728ea392c2c7914523c1023606a83d71c0501a6014816d01a6193c3288e5b1ca20d948ac402981aa380c014806b1c8a0bcc49a80d51c0600a40358e4505e6023407a80691c7a035470180d305ae238a07ac71f00da01ac9ee806907c6394406a8e030a7e3952046c029011a03d467c408d81aa380c0358e4505e601b4728893d1c9a0d646368380805305b406a8e0301a60a0401482f305f20b4c7228e431c96448c82490e30a3624f472784b5011a39448f3819b03ba0d9a046ce4f1c9a396c29b8531090e3964289897b122900a61408e5b02da035470180d3005239141ad828d225a03fc723893d06c64254726906f0eba060c03e819b011a38f412383b518ca1e42014c3d90502396c0b680d3224600a4728829f1ca90d9e9dc8e40853f035470184a91c9e038c02188310ece3a7a014c51b0026122472a829f00763fdc16d8028853f03547018e5509760a7c1b343d982da035470183d91c8a064496b8e43127a109c72883d787ae3952215d04305c1109e06a8e030952010428d801301a647e403c8e530eba14cc4138e590902197c8a391e087b30a0472d80d3051a44b4723893d212a41bc3ae80d51c06225406a8e0322ca01e2146c35b01aa380c28d893d0702394429b85311caa396472984bb15421914122824b051a38fc7268e4708064ae41428e42870312a43a2428182da034c1b2828101fd0b4e06a8e0305e60be472292d71c850a060698e5501aa380c29a8e530a72394488a88310ece20bc82b9097013214ec72c851b09760a7c1b282811c8a0b4c74b80771c7a066c16bd3b90d950b4e06a91651c050a0606a8e0301a64b1c16993891c990356069806702da0b5c72d80d507020a0472483650da603fa1c0c11f1c920a0672a83811ca2128428f80d50c963a54423909701c6393a06ac3811ca205b42138e4501aa03a4075811f259239243638e5481ab0e0472884271c8a194416b8e5b02da0a04720806701a6035472483650caa395407f8e530a3e128429d844f20a6396206ace45070205b403380d305e20f6407f80d51ca90f6617883811ca2194416b8e5b050239041b583711c8e39341ec9094884f0b5c72d816d0502390403380d306de528c96f9009259a53fc72380231c86109c07f808b092a3be416b8e5b1caa14ec72c829f012e0e0472880651fc20d2c9e28e48884f025c1c08e5100ca040408f8e491caa0d2c19382f70a3e3f5a1c0c2d71cb63b5c7248381086a390c17b82811c8210ac42587e320063934213853901a644cc2484435884e0b5c72d8ed71c920e040748539050239049668e4505e210ac42587e320061cfc7268e3d249e1242215c42705ae396c76b8e491caa0d042158902884f0b5c72d8ed71c9239541a0816d00ce004c32586611c8a0d3417884270fbe1f94853884d05a20a0c1428e4300aa00e4215c4531c9e394c2568918884f109c72382d71cb63b5c72486611c8a0bc41a6864b070239541a082811c82034c80183831c9a0c9489984291d32390a214c05521d1109e16b8e5b1dae39243308e4505e20d34325838106820a047209095214e1f7c801873f1c9a38f411d84291c1d0e0616b8e5b1dae392429c816d0502390403380d301fe0d241b7836b06e239147238e4d05e20a341c0864b05a20f6685387df20050e061408e4105ae396c1b88e4d047a0dac72380971dae39241b78e4505e2018c1a483411caa400c3ed887f0a3a394c229890285af05b4033801305ae192c327864d1c8a394496f8e471caa0a7c29183d91c86015414992cd007203a422284530702393c729849512450f6616b864f1c8a192c1ec80e91dd60b821ecc2d70c9619347288e550a460a7c3278e4525be391c1ab816d01a60e0424a8e4f0a8e247c42585310fc6448c72482f7288d0e06045928b09190b5e72a82d71ca227d472483811cae40b416b8e5113ea3924250829f0502390472780e320f2425c72c88470d0a22221c0c3d913c60b5c72884a1053e14b4032816d050224e4423884d212e11f4240844f0b0e394c72c84db0a660e043bf43d99c9e0b5c72886bb0cd20f640b680d313ea392408f912309420a7c1408e4101c641e484b8e59108e14cc44443d993ea392408f808f0116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca007c06d1c9a01a4722800f005238f406a8e03006239040d180270202004c14d806b1c7e445c01d80411c860cdc15f406d804e39540348e45001e00a471e80d51c0600c472081a3000a038406e810106ba43f472d80750eba457c9bd406ba586272c9434069805238f406a8e03006239040d18027020201a472191030ece213472a80eb01a612ec81794fa80d300141ac8e4d069a39241a98e47004e395400780291c7a035470180311c82068c08080e901a64ae42018e3f087212ec1d8807d20be0f92007c02701d603a4072800f25923912007c0311c82001407080d51c06003c726834f1c9239540bc80f48063001401381211c920d3c726834b1c8e0d4472d834d1c8a03840148e3d01aa380c0038e5100621d7497a858f0e963962018c027024239240038e51000a0d3c726834d1c8a3d3c9464007800a0d3c726834b1c8e0d4472d834d1c8a39947e64005804e00148cb80d5000e048c01340078062001406f80291c7a009c08080eb01d2039406a8e030242319472a8e411cb6148400381a31cb239149ff8e4d2592447a018c00501be00a471e8027020203ac07480e501aa380c1d880311c8a13640028e55004e03548c5812280633954003cc6d1ca2035470185210a46396472d86610061001603480071c8a0014007ce6501aa380c82586c8800b001c7228069000a066c72583c307d100160148e3d000a0a7c002806b0eca1f8c3ae8827005238f41208e3f00d2001c722800f011a392403683cf01ae39440798e43027e391c14d8070827f009c080948e81e7009c95480e90526393c3d080e281af009c95480291c7a092472c82411c7e0354701803123ea231a036c027000a01ac3ae87c7005238f41208e3f00d2001c722800f011a392407480d3216a391c9468287226d001603480071c8a003c0148e3d004e040406a8e0300be41dc0028041210a390c1d88182801f00a471e8027020203a406a8e0301a6025c04a80d70006003c7238e3f00ea100c3ae878b08620602003c06d005238f401380d51c06001c0d18e41255203cc3ae836681e701a406a8e03005238f4003806d004e040402f906f01e621fc1468241226238fc723840322c503ce04b80950022391c71f93a5059d001e09f8e4900da01a40148e3d004e03a406a8e0301a606dc0038241049208ec71f8e591c824aa4035875d0ece41bc42680f31ca233fc72d93ff076210dc89886c081e7009c0148e3d0476390495482491cb2090471f806d01aa380c07987cf1c9d03ce01380291c7a08ec72080f3255101ae01380291c7a08ec720806b2551001e09f8e4900da00a471e8027020203ac06a8e0300be21fc4159077193e1d74853800700fa0b4424a84750c96124472841b7805238f4013810101aa380c04b809501ae391c71f93a520c104fe0368069005238f4013810101aa380c0908e41047641841d8808d012e0254699408d805238f401381211c8208ec08080d51c06017c8b2907680db01a40148e3d004e040406a8e0300be0bbc72481211caa39040d1823b00da21fc3ae808c80db00a471e80270242390411d80d51c06068c04b80951a7e01b2046c02700d7040406a829880d300a471e802702020354701805f1c9a091c0348e490242395472081a300d639141da808c80d701a4724806b1c9a03d606a8e03004e00a471e81211c82068c72a82470202017ca608e47218a428c23f406980d60354701806905ea0bbc09f8e4305263912034c02702020354701805f005238f4726824701ea21fc3ae806b00d2393a0c1c293004e03a416f406981aa380c021806881eb01ac72680291c7a009c07480970006004472380f51c860a54727813f00d21d748378183241e39120c1c3b5059d04fe01380e901aa380c17782df1c8901a6013810101aa380c00980d305a601d4954806881eb01ac0148e3d1c9a035470182f501ea39141da891a81eb553c035ce4d00d6391472780f5001e000c1d880291c7a091c013810101aa380c09f8e490242395472084af03464b6403b413f81ea025471f80991ca6025c723800f076200a471e8247004e0354701801301a604fc9548e41034610f40c090d30f26084440782c8827f0dcc1d880291c7a009c08080eb01aa380c2578123027e1e2c0c0819b1c960efc1e581830eca1d9c3f1884d05f6150c1c184f9064a09ec9f68fd5175e1a949b686fe83070354161413f81aa380c3ae91ec81eb00a471e8247004e040406a8e0300be21fc3ae8e55113a009c06a8e030242060a035c3b1005238f47268247004e040406a8e0300be01ac72a808d922201b60138e55005238f408080d51c06003c0db818080d70ec40148e3d1c9a091c013810101aa380c0d18e412552048472482ef1c9e010c16984af22261d74008906f059d00a60148e510026034c0cc81931a4a066c0358e450ca2009c08080d52216380a035c01301a639cc0cc40298026034c0c991751caa395c00980d30332064c69283b1004e040407580d51c0612e40148e49024239040f0813f078a0f341e08e451c9a3fd41ac823d0c961e42014c0d50026034c0c9802706e646a4091402781ea394401380290a6e46cc72c402981ea394406a8e03005201ac72282ef004e023471e82471c9a034c03692a11c8e0d341a0836f0eba1d9483787e3212a0e0c748864b064a390c8238492811b) (q (ReplayFast.packedGroup 6 0x12360d59170890306a4a14447f8c221c6437840718c3a01cc9ed9321052a016419d807088b3397c76d414f829e11645a1447da392122a22dc5070c7634b222cd2d5029e118459b414f965e4b520a6c8e7029a053c0a98a16829b28bc0a68c2a88530cdc2144457aa2e16b2228c4b322a242944fc443b8356531482d9170886b04a43c144318a4e4a9a213c23100ae08ba207c05b00b208ca1f4c099261d0f663bd9355080d0f5e35a86b11bdd0f3609a8208879704d41268208878b04641e0c057018d0eee8e4848e876f3adc6f343b5a00a1294774438386260d121c0c45b09e90dfe3838fdc86df53cc7748fdf26a10d9e0c6839b28d50d4e366945886831b448cc42ef806a00940b442d1a7660b442d48d8085d754246c542d5814214cc95d42d1a76636aa167c39b07c10a3612690aa836f28ec9498a2c83671bd437e83e083633edc7cb87391f69069e71c8e3b0e7238a20c1d3c907c105f671181a681eb0e6c07940d58e121bdc37a864b01aa060c07a81b101e606cc0be81b7051a166c2d2922914650a3606a864b0dea1bdc384818301ea06c40d9817d036e03cc98f8dbb153e30fa145c6bb28d106de19280a50d1615442fb94192472234467488b511660b3c208842510da21642f484090b22078c932844f107105f60d986f50dee06c407980f503060354146839102fa2f140db859b0b4a48a450941b78bee029437b8f2528721bd491c88d1116a10443f4840707560c640a3923100d505f60c1839103661bd437b81b101ea159406a872504221c043849419247222d445987e910da1fcc42c83bb036e15442fb86890ad6164c468859102fa104422883a907561024145804b02ae078c3c0926501321d0a0dbc0d50dea1bdc07a81b101e606cca0c9239117a206445987f31f8e22d43f481b703060e44384864b13aa36fc6838ce314b2496c80790c90d26044435f817f270d0b3e2a88f32851b03d437a828d0b3648a4747428d8366035437a86f7036203cc61f85f70306234420c8c04836730d40c186f501ea1c240d9839128324c1a0d9c147036506c607a87090dea06c466181b3028e30d4a0c930483671bd42c141b181ea060c06a87090dea192c14682cf143605ec2d28fc5116a22ec3f487970b0619bc0a38495036206cc5fb810b07224bb41d68c8b06b20a1417580411db90b3e07a86f5053f305c337428d81ea15940c180d504221bd41cc842105860a3414f92290b3648e497788d1116a05fc0be85f70fd21ff461f9465289e42dc0f6804b27390b263c28156853f108466e88a111a223542cd87e90afe051c85d8a14851b060c06a842101ea1bd414688a111a223542cd87e9245215fc9038e8e851b060c06a842101ea1bd4146859b0b1248a42bf8e8f028e4b92146c6f501aa060c91c88b50ffa0a7a07ac28d0dea035437b871f01ea03cc0bb8d8919a252446e5923911a222d42f987fd0bbe078ca278c44851b0a3407a80d50e3e1bdc0bb8d891b76372c2fb923911a252446c48f9d1b750a3607a8da502ef1bcc32040f581ea22d433f8b590e121c8c2cf8b4e82eb0ee42c488a081eb060c06a872504221c0438487fd051a509c07a8399084205d42cf854d2472322c4688fcf115222cc0bf817d0bee184c30a87f3076e0d6c1fb88a3060e1e7c0f641758306035407a842107320a34a1387fd04221c2437a8bc10592368c0ba819b1146078c2ef81770be61fda0bbd0a9025e45ba0bac18301aa10841cc8211252628c464588d11f9e05dc0ba852f10ea228a164c7250e02153c2f3886d059103d606a8183051a509c436884f0e4a1c0438480f5059e2f046d185e70a9e0b2616882c906fe357a168c84f0fd2051c2bb8c35072222a431a83ac8593030c11981e305924812167c84f01ea035437b859f0a9a48e41678bc5172217dc2f38bb6859f15342cf884f027e21b40c180d50e4a1c0437b82cf036e0b442fb8dbf0c2615ac61f42d18b3e48e445988590a9a1c9438087090dee23442c983b31152184c6208bb71b7d0b3e2a68ccb195617dc2f385cd059313346c640f58306035439287010dee1bd4164813f0b3e15340798cab01ea3354309856b17ed0b260798cc2858710841cc817b0b4a322a146c7e90306299c613828d03061fa453387fd01aa1c9461a8c1b0b3e0b0c46f8dce85870c940c180d50dea03d414f80a517ed0a7e451842103c6492c46842998cfe2d62146c84f0cfe2d6409f8b4e83c3106490c413f8b3e04fa0dbd45906261aec20384111f9d060e38f931f02f3321c33f8b0081eb1bd4929924303ee03d209fc54d08ce17b42b840d5989a1bd43848dad01aa2abc39188b50fd204fa079d24101e61f4a09fc71f191e26f4a5b40f5a9e2182a079d3f31d51035e1588b6a81ab167c2d185a51b22352c60b8a3c81a70c4c356408d878e10e2039c4e70d5901c606280e920220c72036cabd0bde363a035cfbf0b0501a69198d8e80631ca4382888480531bec37983de804f1484125887e8027014c8df40098a42042427f85c903da1e8c839883b0ede135400480aa801f044c8de400789c247aa002c00507622042002c0691c8a00a471e80d51c0600c472081a3000a009c0808013001e39241a5834f000e391c7268e51053612a4a75806b0eba44ec71f400f80d2391400280291c7a009c0368e4d001e391ca088e430526) (ReplayFast.packedGroup 6 0x160a3e9d4570fa52f7e37e87d283d734ec0f58d4c979350e4550948700712eee1d18168976f50e48a5428b85fa0a2a5d8c021017a0d14207805b175f505411a47718e523f62195c40304150c16023832b050e02a43b88304973f1c7c2494b75a43a064a5a9c44708d52cee35a8b2492bb1ac44ae4b378a3e11ea597c5bd09dd2c96394943a951b030c1a347578b3e1d5c2f78a8c8c6318c410f4ac1a6ee1be49214a8d8b3e4da2545c319081927d6189924d08161bec1cd825f221a486a4c5c5591f851a9e37f840529c519ee3538a908ce719cc33d8de90d02353a33dc67b0cea3532339cb3b16e219cc5ba466b8df61bdc37e866b207234e2353c6a70d5a0daca7146e9994219f465646e78dce0eac37486ef28dd25ee35d8b669237188414986428f9b2f042cf8bb48cc7014c045445b9582526c6ca42cfa93633f2002c48b01d6022c29b80fb01fa00141678753000a122c07e80eb01f614dc167808b00a64c944ba845a817302e462d445b9fe2144c245853701f603aca5b85e104fa116c3318a930cc22f7a331ce6d1236262a330cab3155617dc55f445b8a26399c7798eed08b63bd2167c6610dba022c02980210f9a0b6c99289751fe253cc33194b7059e0824916859d0b6a144c7ba8e811f0a116c79642cf8dba08d41c681bb068a503420182ce836302749e0407f93ea30fa002cec100462cdc5a986fd1d82008c83a807f264a19844ba82dd000a3ba4203940d071a1b72002cb531d82008c16e83b120ea07640e081d3039a19845929325046a161437e865b0cc225d4a5b83250a323fc4353912723ba25ec75280051dbe18ec6ee8a8d095a06c2002c0051d76116c758497b9826360c5cf897b165e2a2c25b8fa30e723e424bdc97b1d5e1ce475a497b896225ea5cfcb6d09622cbc4bdc97b1a552db67438ee11e3247c47594b539d82008c46383bf166f0b7c07e848a965f12c40a7856d1a6e19fc69d4b25a0263fc48f54b1b9f5e12847da40e38a0e012424b844701c6544423645d58baa14cc9b64b1383ca2e7a541c51d09fe150486680ac85a302740de41b785a206da4bac29312ea0a4c5414a6190221602404c24314c20fd4404879b03dd2bee2b6804d08dd2b1637f8aa18ac2157c01c41bd890a06f401c48e78df2239a22cce5f08b239842838ee2862b0c544224a83a46a402436e49c1808a06ac4e04a818a46151a53ec0d30a6a486a538c059058928f6392872b19d928ce07580e70c1528be31583110d5128b61898342943b1c1c2f781531705285e29a9452942b08142b081449413027c9f54a07812a446a501c5890e7d27ee12b84010d2d0bce17984bb154127d662685f718691cde39b8ddc93e33f047e48ce293d300ac91649d58e4a03da033c06700a630da4e9cc53162d272e37c86a6938304a410b918880eb00fc08581a900e926f6189946893771bdc37d8666931f263c6b986b917b1263e35b86b5176125ae5f18bd90d6637b249ac1e31269259e2d99276927b096410547fb88261fec467493985ee436210dc21b158924d6a288440923f14d4277491b842a001247bc8f70c81244e06085149223244c488491585fa3ba2489c67f0d0633ba488cb1b164923de91782bd0c91239e0a28f2e91c74dc486a9402917722ec7e748d39d8618ec76748cf8826536a45dc8b9082a54a245cccfb0bde2a0a453d4f326a23ba244eccf11806526c540489596261abc58a488ba8be3452444c26714f90d661ac83551e7115ae1f8856a910b40a49b8487b854e3d8243ac21325f9142e20a88d08a0b52444dd45018a0214142858e8890d704f495a484b8df61bdc37e92d3283920ee7d98fb51d1638e427f89269073050410648338aa217dc2c8482fa96a1c7464c480b8aa221ac405481182ba059401c474184721d02240c239090111460218450901f138ca6c480d8d663a32405c5e911ed201e04b942a8fdf0434a7547e58a463eaa3b7c0330edd1f7e2f792268fbb14949b747db89f62652342c5b30d091f3e28f896a8f9b047c5f84013839e004a0c4c24f03111f2604d91248f87040ca6f47c1807a53ba3dfc36317c91ef60d0947e8f73161ca3e43c584560f121e5c2250795083e12a820e8f471c944e047a180ce50f2147c705051d1e7e38288a68f2f0e7c92447918e0e2f223bfc6b51f3d1df63808ccc8dcf1c1437347798bde530a3b7c02125451d9635b93e88ec30e746cd401d8d1600723a5c67d16d91d169cb938c8e87016c8194741820a54c239fc24129c90a8e29384fb27860a8c84943db87a60f6c8e447098bb23fba378c36b0d4648420d2c1a521a1126e24d89668da31bd49ea46cb84961ce43be43bb8de61bec1dd46c982ce057c797436d86da0b92363cb530cfe3652337c4130cdd1b0693c86410df218842c1923129391afe202898f1b3d1a9604280b702451a861298ffc8d13156460b468582ca1602337c3992045197e38a841521b24d743f546558bd607941d34645828e1d0230ac2e71f72101a2ffc1532899168ea9d8e1e8ae33c4c76a81a31c4d0e961d291c88ad70f841f1836d085514fe2198f6a8a5b3bfc76481a31c2d0b9e1b682e68a53147c2a144fd809211aca6680aa89b701cc37c925289b339ac91c44b983160f9a254c0290ccd129612e860a89470b0487782c48923452c356445b895a116a247c23b04d9))) (q (ReplayFast.packedGroup 6 0xf2442c8ee5000a1ba633286338df218945304005833611cc46384891f6a152c00288110b2238e46b28ebc8c6318cc59a461982da19a433384890df2189c53045b987e216ec2d581df1c1e4f9c2ba45a781161c7c0b6847d0cca482437c86230c4a27a42ba81df07b720442c141df87e216ec2d58f88829f0fc41f0825d16e9022e2d3808b0d7622a4703808b0d76169c4548ce90aea1b347e7814f03be244420a84110be61b54369816d07b60b6c2dc8c151812288c05a84e30072058493640b58bc207dc05a45b98056102410180b5816a03fa2bac8a91a820b1e341867d16c502d628a85dd016a2a820a7c5a7115248e445a884f0be61864015814f0d0619f45a88b43058e2d6a0a7c5f311521c2c39285a71e6e35049fb814e87b7077c2da808b115224442d386bb1f9e10542088ce90be61b34369871f07be0f9c0e083db1fe200ac1488b0d0cfe329a1edc5f30e3e11f479a82910df217746a041df8b4e022c35d88a91f9e1044488871f07e2077c0c1c39b030610220efc4150ae9053e15a83db0d8d022e2d3814f0be6022c20888d11151022e38f814f034e17cc2da85b90b4e22a430188d10116199469c86f90c46077c30585330dba4f147bb88a90b6a169c30c80f3080e4edc19c8bbf0d8e0f6c341867d1d0a2d0a1edc6311005077e38f85b90b6a053c0d3808b0cca188c2d385f311522444285816d04a609646a58c15045e05840ad8d14811714dc245860b004a0f6c8e480e704a6022c1df81de834f19a43338537286d053e2d38911115248e445e881918b222a42da85b90b4e1c7c95986e9077e053c8e481a6829f22a42da85a7256616e437483bf05ba1c7c3328623029e48e445e881912221b741b990d910764dcc288802b182920ee1609013071a3cc4203811f16fe0a446978b0c85970cfc5388342829f16d42d38f930596053a0d3c5a7115248e445e881912223fc4002848b0dba0dcc9e290d90a22069c7c98a25029e12d419b867f080e329a374c19b0e3e05b433489bb0cce0f9c7f886f90316070423e85dd1a2a03f407586dd071a0c940d38f93144a12d402c8d411075169e2d386e90cfe2402374cb330b3e2cc230cc911082a1ba22dcc91107e216742dc8e0f115218642f9860311a2142c20893830aeb328c5fa857519a118661f8859d0b7218647078e1105ba22a438f92b307aa3b4c70a83f111523e2495986651ef21be4311858f1b5a35043418b589c2b3fc42884e118e3e19a44dd8ff108fa0f7c07586dd1b1a476a55dc85702a63a8455d4c1599a219fc60a46e999462fd437485ed12da225435886831951383e13d8f0f11c20b2e33f82ca9c0f0e6c4888fcf082a2c4433f8cd09aab179c6654d37981205840ed4d2d885e319405248e784ae239a60ad529112a2efa512cf93034e4b7479846c79aaa1b1a30cc3f11eea053c33f8683144a34b469b8619182918c631886b11a59380e38f83d325cd37e6548889a8b4f1a0c33e85a716a118662f686189947271c33e8ca297f31d0c2c14bf597ea19f45fc4dad8bba177c01592e894371b4c2438668915348ac6ee46338cfa3ef22bad2930aea28c46d6870b115115d6387857514361cac2a6859f0e024e3c31988b49153054439194a5260e22d431d86ef272918ce3f48393216e18cc45445758a9a0544387938f116a213c2ba863b29492b2e565935a9bef1c3c15a8637288937be39583930c5d37b637e9231199937a60af87429bab17ac5894dc58e3e152c37c86fd1e6a0f9c23981730b2936fe38f836306ca12a26dad0b72506436249cc93909b1367e0af80389b371aec7e74d958e4a1c9c6f74d9182660f8a6c1c5ef156d30e60ce8c389a872cd46a44901920234da6a0cd410bee34f259acd430cfe2cd26a8c0c30461353e2108fc720a222842f98d4f29b51fde0bd85f70fed1fee7aa87fb0be6353e0f193c683cb10840f28d4f0c7222926a7c1e50bd6353a10ed4c10439353e3fc90511145353636b933d0a6247aa6a5c39b04b2102269fd47b07cd34ee29b847c844308842e848878c26221a699cecd1c3e3db47b48eab1eca00fc806492781d23f9a22cce071cba11644934d2f855a0abc60a4d2b9a5634bc27f84fb1cf534be7b885071cf934ae73f8f7f0a063dca5d7cbaf046534962f482b49a4333341f14d1f818636d24abc25712ad0b46a1c82d0941350e450441b1a87206c2562d439158906f6a1c81bc954350e455048e7a872239a530d43914c11d0ea1c8742902350e440848f7a87223da364d4390d911b06a1c86c08d7f50e435f4491a872124216ad43905a93456a1c8f2e868350e41a0406ba87201aa689d4392a4d302ea1c8c0a99ff50e4a8f4cf9a87248ba678d439293d2b36a1c8acc99df50e47634ce7a872503a604d43918113356a1c8dc4999b50e482a4cada872367a650d4391ba9327ea1c94a0992b50e48964c8ba8724a82636d439257d3196a1c912898b750e48ff4c41a8723fb207fd43901fd00e6a1c8038987f50e47df479f8d6e1e7a547cbb724351e7e1598a1c8c631ad43578d2e8c5f18c431786370f3d1b8e21f82fd06e64c6a10fc21f0dc60ad2401cc49151e200c6a84c3781860d1259cc67f0ce22ce2615c0a30459304ea1c9253040a490c273840309221aac7f680b50a29300e189921301a52fc6a1c81fd1dce13b46ea4be380ae) (q (ReplayFast.packedGroup 6 0x20c41d81c187be07041f3402980ce001438f802927ba4d94264402980520f5c36d89ba87af0014033871f26ca132a014c005090a00a40ef817d0e4622cc42c88b50ffa1c7c47f813119d605b436e86bb0daa195c1aa8dc50dfe1d843438c0b071e0b2c160869107ae177c28c81e3017e212c15a889507f22ba43598dcf08b63122425c8b92a524fbc5b543d7a97e1772014c00500ce286c0b680290daa0f5c042808301fe0634a83883ba7ba121466643d7800a019c0be813100521c7c47f8ceb03be20ec45f93dd07ae0e2c08d85190f2520ee002806702fa1c7c47f88bf073a4f7442583b5107522fe38f93650992121438f83e72396062c2b143d78e3e0ed4002848500ce286c0be813100521b5435d88ff19d6077c0b680ff031a541c1ce884b199a20ec1b9838d12260e3c675817d03be1c0442988bf011627b42a682b50c5e0f5c6ba48bf83be05f439188bd103222cc7e388b50fd20e3c6758ce90ea201fc45f8261107202f4a10940c917f098c22185ab1bee344241dc2cb0a221e4e429883a80531c7c33389bb120200a2098c00500ce286c0be871f11fe077c1d8816d073600ac48884110ea610b408080851316289435d8a6301162cb49c788b5116622f44278859103211044f684c50336125432584732396152c2c88595026214446b7413184920fcc9b4857302624b6c45f878d0f261e543cd9057109a45348178e191c124cac2018e1a94c705f47e74a2591fe199c37c8dac93170014033816d14361d4c042898b098927b65ab867f1b31277e0eb81bf07c5262e4c58511000a121438f88ff125e019c0b68a1b0ea602142178411073605f40ef885313be319441d49df8d7605f48e5856327c21a447e78b6a93171c7c47f892f000a05b450d8753085e05f40ef86dd18ca046c69686e1056a144c54849118e3e0e6c002806727ca24061f393650382132a0bec17d14c522a621f8b2c90af234403f88571a611d46698937882fb372c2cf829880cf001438f80670da6121c50d86650b6e1f12033c067000a05b43a881b70b6e22a41e983bf1da6182c12982591dee02540978f8509820efc7878113079e3dac1e98ed3048e0ec42428951199a3e2c291835d210a05f40ce80531d5922a62db875100ce00143e292eb0e3e053a285c473118e152c285485f880e3194809475180ce4bac305825d0ea1129638f84a507cd1e5e8a984c480cf001438f85b700ce1b4c2438a1b0f8a1992365cd6f10bd0d5604585ab1f9e1054662867f161d019e0ef85b7036e001438f864b07e21c8c45988bd10b220641aa8ee90d9a23fc36e8f8b05ba019c37e839b07a60f3ca718ed31ed60ce4030835d1d02024c365435583be06dc39188bd103222cc42c85b707e20014325879700ce0e6c42583d3079e3d6c7698f6b012e0d54030880b0d973dac7c48f850a421b747c592b306e61b2c59681130885019e033880b92a21302033c71f0f8a1bfc2a582db1f0a3e2424a83b102da199436e8473090a202c1ea8c6d1da63c3c8178847211622fc756806709951f1632d84c08f2f16dc1f881b71f0a3e2400284950e3e192c1d88f471152199c3cb86d529f20e6c4258f5b26561f14426902f1e1e2f941ee824f13bd22a67a38f890e3e1be437d862500520f8c9e4825b1dee4c8c0c98f810bca4f8409985c900fe33747968ead02a20bb45a6485f99d620ee54882b48ea710b43a9480b83be1c7c1f092b302e616540454803882a330a3a9c42f01fd1ba61ef83e3085a46ea319d49309e918c63a984c48c33092c032809706aa3f820efc70b03bd142e28586190cfe217c682461990be2c7a285c85f0c3219fc045850b198918665af850b161d15d62ba870f0b572c7c33f8d048aeb15d433f8d051a3a33d44058d088aeb2c7c58e8b2110162ca21edcaed0cfe301a0efc70f011736cc33f8b5e800b077c1cd838f0dfa0014454870b0d76022c48883db0b363f3c20a8f9917e90f6e0ef86fd0afa022a0efc00511521aec045871f02da077c2f9860319d215642cd85ab034e1bfa0efc00511521b4c35d808b0e3e077c23e83db0b3633a47e78575082215648e9936487b7022c0b683db1e6a0b6c2d3c57d0913156c2dc43db82da069e3138632800b022c48880050dfa0e6c4dd8d39079e0efc7f894f31096069c29b83c98c06182c12c85e2834f22a491685751eda3d7420a8ca90d062c52002c08b0e3e05b400281a705b60f242dd84890a6e0f6a244c71f034e0b6c30c43c982da0f242d385370dd10f260b683f10b56383c1e48d3b0cc90f2637c86c90afd001604589110e3e05b4454800503be0f242cd848905b60f6c45492391166216438584731fe2231c916854b0aea16442858ca48c3305b423e83db8cca1be431283da8913166c91c88bd10321c7c62c93648793077c38f808b07920b6c2d3816d0dd205b424485b9902216122d3c16d0c661994245841b8ab615f21e4c6690cce1864a1b41df811616ec0ef92770ae90016045871f0b4e35344f48575115200142cd88d1082216e49b2840905b600ac20d83e1267e06e41e4853c883735344f485751152166c4688411081216e40eb81d1079227b433243c981f605b446386dd187e262c11a80bd2789001638f85a7011616e4488861905b61c7c6a689e90aea00ac454870b02da18c491c88d11f123ecc459841d0836) (ReplayFast.packedGroup 6 0xe205ac029016a097c0028a1b0c15050e31282350ede058468a40b5800a286c01485f3016a1aec305825d1a96541c9ee847302fa04c66748355247627b205aca1b13761292014c131005202d41ea83c308220b740be81df0e3e05b439188b5117a1fa440c81430c46353436686dd06e631b40de83d711524ddc0e241bd86e61b3438f8d4d0c46019c0b68367243646dc0ed843f028e0f6c0de8ad7075d050e0028067026202d401482dd02fa066c1d8827300561d440a1427383be1c8c45e8819082210dc67582370bb60dcc10688a88287019c0ef817d0e4622f440c88b5026200a405a83c30e3e0d9c0158aaf08221c040b687251f9e1aec36e837318ca1f2421f8513117237e2098c029016a0f541e183cf05b60b7400280670e3e05b40a186231a9a1b343328c09118e3f2c0988bc9010634da0a1c0b500520b74002814301f61d4401584368287001403381df02fa1c8c45e8819005202d41e183cf08220b6c16e871f02da30240a192e9120a09cc35d89511f9e22a41b982cb0aa618c43658aa1261109ce0b686dd07ae177c2138aa0837b0f6c1678a8482870d9c41d40b580ce00a416d82dd02fa077c38f816d028606f405a86231a9a3ba4366937706361b741b98c6504e62abc0e2c3f90e4a4edc39188bd10320ad40e28e310d6a2d4467e8cb9127230a20e2c7251bee334486c8d10816b06f40a1800500ce00a416d82dd02fa077c0cd83b102da33ac0e283bf016a15d411b85db06e615ce557820d8e4622f440c88b310b222d442787e90c3215cc1ed85ab0b26305415a820d216e234422d8639138d18662b988b88bb71b7435d8aaf0b2722ec3484575901e00141df802905b60b740b680ff06422a8466685530f9214622b9d0d91829154e8e986dc816b09cc05a43bf89be1d4205aca2301fe02d419084e3007107160a18ceb0052241403381df02fa1c8c4598859116a0b6c0cd8701076207149db8df905960dcc1df8aaf0d0e1a442a9854d041a234412385928aa7077c39188b519d64edc1df88b310b2213c3438691041a116a1dfc7010d8e226a106c723117a206439c82b5087e222a0e2c1bd00ce001438f816d144607143698487117d071603381bd04e6288c0a18029120a001416d82dd02fa077c24a871f02da302407f86a502020214160820d0d7619644a8835509921b2c7e78ce901720b441df82c101fe0404604821103363f3c674824b0bf602e416881c510de151c5628847109200ec85187b500ee09b470542d19e523c7c30c8f2a841b1b743e4820c84e70634330420d82da08c411a81611a2a0b4433241bd828600a416d82dd0e3e06f477486cd06de518418d41bd828600a416d8067000a1c7c13981bd041a03ec36984870ea2082c36e8d390cca13749e286f90c663fdc0c5814507c207440e684c6841b06f4139814302fa154c35d820d1a720e068028510841b00140338143037a00a416e816d04e60e0407f818d0e3e08341f045538dc2154c557420d92ae083401a84f70a210e06042885f051f1b7408d8518837b09cc0a18029120a001438f81bd0da6121c36e93c5186e4f842ed41bd84e6050c0148905000a019c0ef817d0e4622f440c88b5109e0b6c16e816d1812410407f818d04c207cc1c0838f037a1aec1aa838d13da31446f28573051e051c68f428f86aa15340f18ccf03be1c8c45a886d0e021444266828f240a18bc5e3438d8ac633a20dec6dd037a0e321c0c2dd02da410407f81f305b61c7c98486dd0f260e32139c14300522414002806705b605f40ef819b0e3e0ec40b6885304e60b2c1b9838118ca240411b818d122220e4130826312da154c35d857508e634e24b6cdd1165915d642981df0e4622f440c88b310b222d442786870ac620cc22d85750cbe32d2488c18d0e3e0b6c1f0891112af09840eb81d30995244648282cb0716083401093e1018e50321c0c6d3090e1d441c086649203001403381df02fa050c139802905b6241416582dd0e3e05b460486a5031a09840f987930db606f60b68d39176206f23c9c905059604c436d85db82da19945d88d1484e7333c3c9414380520b7400280670e3e0e6c0a182730c461b34a798665118e176c204427382da00ac2048751040603fc042827310bf2544262427382da217c36e4143873600a4002871f04e6212c31186cd0cca04c446381430811212e015851087f32aac6c0949b186909ce1cd8409155e001438f836f0736019c0be802905b60b740b6884b04e607fc1fc86bb026222fe33288959a2a215e04184c4909700ac3a8816d01fe021441d8209004206f4262483b8d4a02923a8c6d3090e14f2352cc0901fe319435246919f9e30545df841511151a1e0ef8723117a20649db85ab182a2efc86c8a9106e60b2a330c1f7197d158e03f85f719962d8449c8d068aa7077c39188b31f8e1c041aa8ce90ea2170403f854d199637bc6dd445b8ae615349b485530b22164c0c08ffb09350fe60ef872311663f1c9db8ce90ea201fc55d896c826312142b188c68053077c38f817d02621c8c45e88190052104433083f908b5198620883d708b71b7435d8a63155d0fe6208837306c622a46cd8a2487af10440ef817d0e4622f440c837321be22a4468807f1a620f5c0be88d11a6201fc0ef8857260a35521ebc14702a6255c330402980ce001438f816d0052)))) (q (q (ReplayFast.packedGroup 6 0x4c7c0c581c30072131402c94bb0a250e3652f86b9152d0d56147835486cf04cc0b4805b0c910d561688d4485f3227c01542dda4f205b432086f90c422982167c6fb0de60b3a0a6c3f104f605ac7568f0f029a19e447042cf87c60b3c1f042dba4f24e6c320862110210b46341867716c90b3e48d935e851f4c7c002427381d603ec13e4261a47222f440c88b50ffa105426c8fa521b108d65c984ca83bb051c0ee422d882a52520eecacb27050016002818e834f069c0ee418f8ade063c5b1420d8e6e36ea0efc5ed1b1107765b986791bd5069e338867f16ed063e33c8dd6831b1d2c59c8bb882e315640b841738d5e2b92098c5ed1681019e70f82f91e4d017638f83df07c20b740c7878e805f156437f402996b219fc6d24005800a00a402e85b3005e202c002802900ba019c01786d50da616cc0b6813102e6132479a93dd1a2a02140c5815d11ce03fa098c00500520174098818d090a16cc38f816d0996020c66683e3039a1612098c00500ba00a40ee802f8b661c7c0b681a7037a00bc0984143a4ee180a033c005005201742d9816d00ce077c0c681430981077e002802900ba019c0eec6d30daa16cc0b680ff010a132a0b9c5b30106131a0a1c48512a2541c37e8685199904c633284850389019e02e8005005216cc38f816d0262001402e802900ce0b6c2d9816d090a16e2098c1a70cc9019e38f816d0cce26ec37c83e70d0a062c68a405d80ba1b4c033860b04be017400280670da6182c12e85f30d760fc41ee89510982166c09840b5a11e1312033c005005201740ef86d50da61aec38f80b50822019c0a182db0cb20f3c0ee825104ae474c26084c50b3615ec8a987231f9e08b40b941dd82da03fc37f8c3f010213120a1c06702da00a402e86d5016a10440ef86bb07e23cd49ef86f90c4e189412d8193086e00840998cd503ba15fa033c16d0e3e0014014805d0da61b5405a841103be1aec1f8848512a2195c0a1916323760f8c3688ded199a019c0eec59b0e463f3c0b9c8bd165a52ac88e4143873653e207acfcf155d02d602e86cd0da60014014871f016a19644a881430ab248b437f839f01ea405ca46802509e213140a7d1530a3103d6002805d0e3e0fc405a81830d762544260859b02da1b4c36a82db282e125407f80f502022abc1608fcf19d202e416841438e3e001402e80b507e2060c4a881df0d7613042cd872306aa22f440c838d155d03d60b68c65059502d6002802900ba077c35d83f10e3e05b41ef83dd193a4f949ee8173279211cc24293c7199a019c2cd872306aa22d445987e910b2165c2ca86df00fd019e05a84ca80bb001438f805d00ce097c07a86690cca1f142cd84110be6234455740f5890e182a033c3f100ba1c7c0338d390cca0f8437c93c904ba27cc301406787e2019c16d80050052077c02e86dd06e61c7c0b684850cb603d40a786fd071e180c93b85830b36051c98383db1ba2238433f8c4480bb00141f880290e3e05b402e80fd01f6121c6a687511a724824015843707c2064c010813300d50176002802903be0fc438f81430822077416e86dd06e6017433286230f8a166c39188b5117a2064106842f04ae22a49e388d10ac610fc2d5420d8dba0dcc20880290e0205b421b80ff18ca27a4147892f1bf210fc532405d82da1b74636800500520fc40ee83cf07aa0b6c16e84850cb6231c0e2855900ba10bc0de859b11fa15ec2858e0519b901760b691b718ca1f2426582c10af601720eec71f02da23fc33389bb0c4e0f8c9e4825b0dba437c6328a988287001401481df07e21c7c380816d00ce0b6c36e8373028634e433283e10df2188c31287c52792060c675859b278e4c8c3918511116a22f440c81dd041a37e4632818f007213140298582841b487c9fe90d914c907763648d46828705b438f800500520fc403386dd06e60b6c0ef84850cb603d413d814301ce41940e281bd0b3623f439188b50ffa08d4774831305fa077419c805d041a051c1f08261071e078c98383fd17ed08d6002802902da0b6c242865b038a1c7c1f880f50306241410681b30b06230402b8344841b077c39188bd103222cc42c8473005205cc9e483d31c064f1c285854b19ba16542d5808b1ba2436444441c5987e302a0dec4cb00a616120a1c16d0e3e001401483f100ce0b6c242865b01ea0b7436e81df01fe46dc63287c916ea0b041f081b3071e0e6c34b8ccd29c64f1c94f8ccf09960174147867b0b36051c15a93070cd903d66f686ff07c230fc9e48b75049e109a05ac0530b01019e38f84a8805300a407a825f00ce1b4c3054067800a02d416e802901ea019c0b6825f0e3e508c30584870a66199430186f90bc6081444a40f5805217cc07a86bb02fa04c66748aae81eb001403380b505b600a42f9871f076205b409880eb090e14cc6a686dd0cca180c9e286f90c4a178c07a814306e6077c0cd81bd19d62abc0be88d1182a108c10641bd82da215c67f41438df2178c0fd8d8d028602f468a40f58df20b6ca05822701ea50344ba84c482631c7c0028067016a0b6c014860b04a6096436e9065037a180c0be8373046e077c2f9819b07621c8c45a88b3109e216411a86231dd20c4c9bb8665276e11cc09881c50116116c4f6423580ce05f411b81df0052066c1d88d4b19d615ca0dec16d045e109c0ad8d151886) (q (ReplayFast.packedGroup 6 0x5b436042dd8ad215cc0b982dd24b22efa2b9c4c902b615ae3248c3d0ba5077e0ef8d6682df19c433f8b2682b7056c26486410c4219240b782be899305cc0c7438d8e4e37920adc56902e6367400281731db2056c0b984c9031d056e9db8bbf071a19e42b5815b168a1ae4572456b948e1ac4527456982e60512264c5190c920efe02c83be871b0e34264815b1aed05ce98f81728ac7309c2f68c1a8aa731c42f68c7682e705cc052800508660f6c00282c107d602e479345138dba412433443e187c231da26cc693087e104c66c442382fa2efa1edc0050a0a108c33f8b2d07b6104c58444a580b600e2211c00515f219fc28243db963219fc67042b7800a290c33f8a7a82e74c7c0b94235a9a6309a0b9c173046a0f6c5704235858e08d433f82b7094a108c95644a58b363f0445a87e90ae9108e17582cf9b06362215bc005190d08d62528b63058e0adc11a8423059e29042f88aee859f1c4439782b3110e15a41674423968a17c452742b78b362a7c578423585d6108c5a74173846a0adc0b983db8cfe2f320b9c17315c50ade35986b71bb108d611a83db0e02136456c82b70cfe29745c38bd7173654ac1c887f5102a42fc20c8bda856f0f6c3888a3f15c62b4457294fd07221c9c0ad82b71aba166c0a38adb24d636a456f44d9846a0f6c38882c70a020ad42cd82eb02f90f6e0028b8f0cfe2b4a11ac00507d60b0416387010aa613642cd82350a26158c33f856b18920f6c393837b11da106462a456b91320ab43f88dfb0e69158e00283eb0aa60b1c26c859b046a144c2b18af316de1c9c2b54563800a0fac2a982c709b2166c11a851305822bc44ce82b31bf5144e16080050ac619fc5be8c730a2629ea2b1ca4315d62c0c57e82b30a27029c73844d985821df43f884d90e220ad43938dfb18920acc90544d9858e001428984d88aa70b1c3808501115a40642b1859b05d6154c2b9867f0aeb2264622457395e226741c88d5d149a054c5a8455389b2154c27442eb8a2249dc1754563800a2efc15a87110ac62c222b5c99d16c5144e2b1851314862bacaa48a048aa71c9c00285530cfe2df45f78a1d14f5154e5758aff1605144e3938701115a214444182c1000a144c27485b3046a158c2a98a428ac7001433f8b7d0f222fba2a9caeb16062bf415980a71ce9144e002850b277629ec9e68a768a170014285867f29362fba285caeb16062bf423385fe8a031c943938b791b2913a60028a7518f113660028c930cfe2c1a264c6b90d622f72163c2c709910b462f48dbc858f0b1c168415b8e021c8c0ad88b489933514163d31f166a4c7c16344c7a6f201fc52c8b0089732b341a18389087112a628892c10c0600aa252c0051601116e3f387f3201d10de5848a6d15ed108e2f78a4a87fb2be439e43e18bde29e21efcd150ccd0f765da85e71789073696f81cc86cf03e45ba435595421772175d00509810b3e59e85f114910a3e37984b8839b0b3c17041c18b6e132a0b7c0210c9249e40b686410df21bcc5fc415b8e4e226ca959268829b057c2c1408397ee10546024005800a05b404183dd029a190493c86f90de637a42c1414d800a46b4147815b039a0f741538083042200141aa81c102da467c2db83f1029a029447b8035024a1dbc0fc82f90c06103477b8f811f1243ac1228e8100123e120a6cba3039a1c8c45a87e90b6e0fc470082dd02da053447b80350ede180c1b38f89186201fc0b78cdc829b05345d982b4829b05345df84e9171213640a88caf1421056e0418355183e00148d683dd054e020c147800506aa07040b6919f05d623dc01a876f02b60f7c0fc840d21d608ca1efcba3028a1c8c45a87e9125e0b741b382b51bca1ac46124367828a0d9c26c8b110cf2334a1b3cba30e4622cc7e38c4900fe33a44688ebf14a610545fd42eb828a2e8c16e80a519d60ad42748bb309b232bc56a867917290b761ef81310bda074633c8d68829b1c2c5df94a509d1020e14780050106053432086f90de607441b3858283a3467c2b5414d81060a3c2db814d039b0bac33c90c107bd020e1aa80050106062e2d982dc81070a3c041814587be167c6d3867916b1020e147800506aa07441ee8ba301061c8c45e8819116a213c07e92cd01d60704a6e82a701f609f49db816d233e0ec432091ad0df21bcc30f81cd07fa0c9447b818b028a0f9c208843705f228542018603125e0d0c1b9843f08460f4c1f08d3116d9108e39188bd10320ad421f850111390ff69e28a390dba0f5e48184c481070a3c002835503a20f74320861f07ae020c15e84c5278a240c36e43dd8c920012167c361067d07461aa816d000a0f7447b818b00420a3c0e0919f0c8246b432486f90de60b3c0e6814503a20f9c9aa825707f3319436e41d1a9ce074407480c683a34b7c96b8342839b07440e684ca87c34ebc2bc9369028e2854619949b15510f7e6c58679169d0f76147800502da0d548cf86410c921be4379861f23fa3fd43d084c487af05b4167818b19f10f56a578a9c87a734045448779181d0efe062909b261907060e086410de61be498f919f0ad60efc2db814f09950efe0b6939b0d820d9a0e0c6410de61be48d68649263e467c1df84cb098225d40e08a390a320cf436e853926a90efe3208649263e05b41df82cf03b20f3e26294bb0a210efe32086210c3e) (ReplayFast.packedGroup 6 0x3cf473c823706b60bb414280930212421a091c3891ede3c9c98f802303e6431ca068f670cd20304a5f408182b60b1c002816d024602048248a1b040205144dd408182461b6c04041458db6048a040c15b02460e24002821b028a14442548080828b056c002800902460e2410d838b07d60b1c98f816d0a1609cc632866911d652fc19c830f028a30fc014906d11e234ac5a04145892a00ec0de85b3097e09ec47888e11e163c34706896f1e11048e0ad8009058e4c7c00286dd0daa0b740a2812305d614442d9802b118239a42c14123a7c200140b6829d0246128c01b830f29ba1a74566429da7c200141f581bd00aa016c2d98bd105390516002815b0dba1b5416e86d300120fac163816d068e0cfc791830f056e144405d80c1028a03fa15bc16d056e048c61f83a3239600a43cb42b7a3c600141f58021037a015c2d9829d84f606547028a0a84371bf437b9337137507ce0118323218e3d8c7ac8f3d0c761a541768b6e83830bc4800417d869a40020a2c02b095232b49f94123987e00a40b4806a805316cc2be4009801200a49b9815a810300ac384853e801300a4108815b064a0b1c24a800502da0fac040812311ee507c01080350ede13d400480fd01f6146c21c8ce7028a1924865817d0aea36720becf691ece39e427f8109062a150a0a2c15b0102048c014816d11ee00d4002800901fa03ec21c941f0042339c17183eb0dba070429c8b651b0e23946ce4009800a056c0148081024605b447b817d006a1dbc27a812507d60844219821b071231940a2823703e60a7415390cb0462094c0048575099219e421b40099ed23d9c7b68ef1001239e214ec6490245086e0ad80051db200a40b688f702fa507c17183eb0dba1aec3bd833f054e07040a2821a83830014219867909923cf41788f5e82fb00d401081f907463284206948502da1b644a5869d0dba094468982308247063c040d31f01021b6c15b40f5a9820b7c14e88ea81030adc36a86d30d76056c01482c702fa020407a8122810305b435280ff016e0d1c2518081038103d6002816d03ea03d4204866b090a32b405e840f068d03d620880f485bb530416f8293067d0ade0ad800507d600a416386dd071205f415b848714360b7c31380d50cc90ade0ad86dd0c960b1c002816d18ca08dc13989bb0cd21214a5f828107b610cc16e8f691ece3cf47b784bf06b6387c08782f2850305b447581f50672108c636823084e71b740b6815b18ca0e243258325000a530416f829d006e0a0c47584f107b610cc7b48f671ede3d64291828084371c8c4598fc707fa10da0dbc3a3040105ce85c82ca8117167c63d402982b600a4a16802901d2056c163838b000a0fac045817d283e0b7c55381b7010a2f42045c15b00520e2c07580e90dba1b6498f815b00520e2c36e86bb0116048e1ed80f48117048c01480eb02b6039c280800507161b7435d80e9087205b462b808b0c161c8c7e7802b116a22cc0b98fc7061e0d5410d4123805203ac0ad82c701ce140400283eb01d20e2c36e86bb0872040419284950046008401280b301020b7c278812317a209ec0cd808b03323f3c67484590496018413989f11da23b2c2128921113a2ca42678fd684e7001427482b729362baa0b9c40708161bf41d1937c805305cc0a2802901fa05cc17283d30c9215e486582728af3522c28843d3831e05ce002802901f603f41638439263e1b4c2438a1b1a725304203817285cb0014014815b058e142c0a2800502b60b1c014858102da15e447b8021018e142c139c00502b60b1c76c8723117a2064139837302da23dc01a802101fa0b9407d8439092a19241538337159a164c2b984d907a5164e00283eb0aea3f3c4688f071cf23cf47b481130126018c1ad8f4c8b030b1c0ad816d0af223dc01080c7000a00a407e850b0dba0d1c1a186bb0a760a9c5fe8aad1b3a001476c872311663f1c45a87e919d2131c33c94548af3056c1638029000a063c285c0fd0da6286c36e82df12660642249d4cb1bb10f8610183e10bc21bf49f943e18406178a10dc84f04361064285421b8e0229142d5889d0b8254ac685420198ca0cdc4754029800a315c0ad816d005223dc10d820103fe10449758d9d028a00140b6815b0e4622cc7e383eb11ee00d4249941f05c63f3c3f58aad28aa193c3268f4083ff00d40108acd19420c2c0ff80fe840305146ce800518ae056c39188b31f8e0fac219816d11ee00d4249941f05c615d47e787eb1b0e1aec2f994550dba05b447b8021283e2a8401a838918ca0f8410084f10bc915d600284c90cf22be21f0c6492196146210dd31f0053063c0ad816d00523194a1880fe805314040458173000a315c0be872311663f1c1f086dd0d761cf49bc84110be600ac01485c10aea36ba045c00518ae05f439188b5043627b4045949b1ea21d5c31b8c5487c31b6c1f04575840652e42f2450b89d2142c15b43e182e6001462b817d0e4622cc42c82c707c211cc2428aaf005220cc6d7820308464bac01585e0884705b421189bb0811108ea6093fb218d05ce0be83db155e3f3c35d86eb07b605f4557800518ae1c8c45e881902e610fc44584228a7f4fcc4a544c9934e270a1f0cd390cd2530447542dd800a0f6c29f417387c222e4a1a952882b7056c264856905ba05cc6ce4573800a325c33c8b088ad3))) (q (ReplayFast.packedGroup 6 0x3112341c6190cd636920bac1750fcd17163808725177e10640ba87f88773001433d80090d7219ac30c83b90b8a195c5e645c58c3219ac55b8ddd00ce26e42e287230b36321c622839119a236940ba87e710264be498b8147042649ac10688e282eb3f1c3f981748b8b26e445985c51f8e1fac1068d4f19a1171645e8819116a1ff43f48bef0846318a1dcc6190cd617141dc8c448cf718643358d108cef23746714673a42a30b49da463d82a60ebc31e941a814f029c98c466d8c46302a335c0050c4b19fc5a080090d6a19c45258b2325c21a2c5808b6b125a24c413242698d163014535896112ca099638087250f4610647ee826504d2189446283510a5e4bda25ecc45146a2adc97d8c86873f18a425e41e58e52079202ec39f00b919a639491c4844317ac110466182263d3214ec4490539196e04e86be84df046c1374659849a4f1a32bc3132a3a15e4010802524be195437d94ad249919560698a7d09dd19366e3902e8c6713ac015463182122a0a317c55924be475c25a46278042059c5d746258e02551a310cd3f081118669ed80088c0309243a245ff99f22b12152c6ff054a30fa2dcc5b917a517c693a93410d550cc619893012431176e39683308ba752ec48186aa8b8333dc69384d11a1916e650985a5178116ae8d680088b4f363c2338d6c88c3008c06241eb88c207aa2cbc7032285164e4e48df08b031aa4355862909dd15e6a8e8057070515d61a086a8892300e427684908a2723a42894573919e136c7dd45438732104c977453f8bda32da133c26714b5146e35a87348993239426444db85fa078c26d44c7898e2af2289cbb7005d142e2f986bb158114062f68be089eb101c475843889d3398c55085de89b307f42af84ed0bc5133e35e8cec8993336468c8413191d1286392873a83cf079c25d84a11c6511963948d0e88c71c943948c8488c3118c6cb846108ca35ca231c46308ca356a263c2671a2d0e36392838c897b139435644b78a661aaa25ac9f30bbd121e24384bd096212dc7154487890e12b425a8e34843b1b34a79821d1dd112e621083990fed12a6254864f0ca23df2254cf410c9a3d2a251c6a90d5602845db44879f4212ec7164485821609c21f1d35f07c50b461688d6888ff11fc2f485f1156511fe54985eb1ac5116655c85eb1b7910de52585eb16c110d694a8d151815108ea0188752175059653c85eb190105760ae816519f1105e9928e16881f54f4632950101fd0ff66c485e71b750fa647489b487b717b45d443d78c82192431090810a310f4e32086490c4230f49b982be87733624a4d8ab686c3058c7928355102105fe20b817f07710d5e28b941f0b4d0d561d0830f081a23ac1e643379fde00aa195d4430c8e059c0af851719f1020e0418c4c8647044c61c41ff956e504c688402d805a07fa18ac3611b7d06360c6867285e7045454042ed8e1e20ba175c7151065070629081c08333044c0cc419182260642172c25706550b7e01a876e85bb0f4443541758e2a05d2163c72b0ca90ade39392f2853b147449142858e4a4b8a140c06507d109ce03091c684df026c68942018e0611fa0f9c1ad0869003e11f800e838308fc30041bd82221f820dbcdd319fd066628f94a8832308fc137418f835a1e0a0c5c72b262905ce2f6877e82b7145c36041459ba62b32098cdc30bd62afa091c17b121103d60988b4e8117022c63b40b5828e497a040cab70bd636ea033c70f0e2231f2004c067001202042b4818e810300140338ed902b60024163849502da020447b9279283e062c324802105c609ec05a83730712401c86584cb01ea166c21987230b2622f42b9881909b2346207ac337004206dc07d84b8816b49e436e933b20da0f5a040c18f00cf056c98f864b000a0fac05a86d500ce0f6c219817280cf02d436a86bb0012056c163931f00ce001404080f50db6048c1628145201605f612b910c824730f4091414589460b1419d924482470a9c62b83eb004a02f40de805524420be42cd8bd10e4622d445987e91f8e34ac2638b48816b019c040815b000a0fac163931f028a0f6c219817c80cf0024040815b000a0fac163931f0c9602d41ed8433038200140ad82c70012020405a843307d64c7c1ed8f27092a3dbc0338f3d05da223431d8f6280cf00140ad82c70012020405a843307d64c7c1ed8f691ede148c36e812307160e24325832529820b7c0c88c371eb200cc01b82830c4e09cc3e880fb090e1a540cc86651ece1bd427a889f182e177c836932900ce34ca05ac16d028a1b4c36a86db287e0cfc05e80b7061e03fc66a8c3f090a160c60b80b4828b05b436e8389043603d450d866918ca121414040f581ea530416f8439248902060ad800507d60b1c98f864b01020f6c219814502fa070636a81738db63da41928f5f05ba05cc08a8f3d05060d340e0417d9ed212540b686dd0a263dbc1c4838b21960cdc82484870a4603fc73c8f591e7a08dc049810906ae018c3ba84f90a0e13fca5f8f8e828b051436a800502b60204219931f07b60fac7938f690c961b6c1928f5f05ba05cc08a82f71e7a0a0c0be4145800a056c040843300120b1c98f83db07d63c9c36e838b0246051417585b31ec641b431d806716c50516002815b010210cc1f582c7263e0f6c7b48f6f0a461b741c5864b02da142c13980c718ca) (q (ReplayFast.packedGroup 6 0x3d427394f306620f6c221cde10cea2daa1edc4e70842136c35d8ac10d5617cc17e88a121aa0fda198c2af01ea077c64d8b1119b207849ae850a855f0abc03680f503be0c94957864518c2323c19884151602491c5f6433198d60abe1ed806d01ea077c1928645000a379c9378cd70ad62da46ed82af0cea0c0c6ef86d51bc50abe0ef87331a2e376c157833087b7001403442bd9bc60fb45b440f583be03d47908563055a0af40028552857b077c15e80f506f6214c03687331132276c8bc87ed0a7e10443eb81fd2532102a0efc1df07b50f760fe831310a1077e03681df1e420f4c6ed81df1a2e0f740368f211896110c66b882f1bcd110e790806900da07f493093831aa2051c2088263088220543f4890b075d0f760ef80691e42345c0b6806d191a0f740fe92611aa2051c1318c4b25f21fa440a8441088610441b9920d0fa62a3437e86f70746138c3a143dd83be32340368f211a2e335c62584130dc5077e036800903be19ec15e80c32641077e002806d03be214c1e9835f07f9077e00483dd091246b40ef448987ba19fc07a43dd8012001403683d306be01b41c38c871bba142c66888d50ffa15ca1edcbd300da0f741ed864517222e645ea84890be617fc0028b8c8bff002492186f90ced12265e9870b00da0f741ed864517222e6420a87eb11aa1ff40028b8d0ae6002215ec48919e50aee15d82bd0bfd14fe29f8caa859f355465b406d90be21ac167813100d9136e38b84210e7a23543fe83f709b6228a435c5ab00d9217e002806c90af0f741fe867b08b24abc8138c5090a327d49fa483b986e4c6c9f086db187a2a3a363c3f10d8d20e6383872b10671cd4402818b054e0dfca6a917c8dc720cc0a390bb0fce1fa482888150dc645f2419c0c324fe08cc1318934905f1054061882f102a1fa43fe90bb10e6513a417d2fd21b2098c1b98d51151a078c43d46e78e0a1b9a408c30b068512461028490901f0d2c330480d8e4a45b2405c70725e11fde08590628a0b26941af85048e371c6c3898c988ed3112428184310ed202aa3f0c09723491f263d8879b025e07b43e2c5bd0c051e8e57387a318a6348c5c547a396e2314c5ec479384be322a3c7c52f06a208fc1be90628f070994277463d909e1fa47a885ef0c790fb61bd82ad101a452492843bd877a0fb2211c8190fe22014211477f857a0aec01c477d8952377a1eac3d515791dee085807c8ef32cac58b841516f51dd608985468347068ca864665832e065407391ae829b05b400480050c463ba4a7986cd01aa23fc332829b08a605341af836e829b1564918814d00711dbe357875b8d6a35aa3abc0a5063d1a5692686fb01a5051630e89bd062650cc1cf8145195a0dc434a4751854e062a3a5c70717051d1628e84fb212514a624b85288e77100494d452b8f16209c2c7852b11e64e8a39cc04300ee54340858f0086630dec19841b381fe44fc12881b285df0bbc0b48ccd1b211cde9e590de84031fc410046c78dea1b1a397cf410a563d222c9cdf10b262c4c66f46ffa5be4d7c20346e18df250cc61f415d8c82057460e43bb8776190236cc0550386348233ec71f0cf91b5638f8ee91faa23fa369c4cd0ee11b465a785e716c11b2e07c81928d930bbca0046a18eb61faa32cc6a10cb11b1e37c86fd29f11afe9188cd48cd3154433443db87b62ed2016c75300591af62ac84b48d232e946a9467d952a04cc8e8467ba03633ea322c387014918e63948c188c4f02f431345dbaa0a1ab436b936c8adf03e407d86d8891317b467d44398cfa2cd21afc13126e600240b6813106be15bc77486cd290a4ef436e8c3d20ca10e40b7435f801204c42b786231dd21b3436e937720ca0d7c872901d204208c2232c4e50a2107963f487fd03c9118e0fc840c870f495437c838688b3237c61343e1a77a1aa418c8038870f139c9bb94f507c20e1a132c03728b5079685d8645289d05be3488ce682cb2fc40b3925e805316cc244802882630794004862502de1b3431183531dd24ddc17e86dd06e609940b2845908c604c45ea899d14ce0acc3f687d70bb5118e3928ff30d920acc33d445980fe4d84626416597da05942318b8d04d31c0c35b82b31fa50996004816f0d9a07941a986250c464ddc338952318d609945cc899d0e4a1192132cc0f04d21adc5c0416f8cfe19c4004868b0c4a05bc8088b05188e2ae46f087250ce2278c22c89e10d9209941b9863912f61b720f2c6bd0d7e002431289e70d8e1b343118ee90dba4ddc17e8373199e07947d4952519b21b2620c8ff30c7223b20f2c67f1616346438181e51a0d1b1e312800913ce1af435f86712022334c6f086710e0607946de46778ae619dc9bb46bf8c4a29e400486bf09ce05946308c8f099232045898c7a8d7f19fc338800929e62c1235ec62517da00248088671180a311c3668ee90dba0bf403f83731f524d846004677900a1aec33b46a589c21aaa137c313276a0e0c1cf809b018232b40a28beb04dd196e189839f2882485420586db0cb51a5e1c18673018232b2285cce30a16501234ac31309e91a4618c81448d0f206c81b468589ce034c60186f918251a0e2738559245a494c12c8fd08cf72f142f58a5a8cd7275464443b9877218642e2c66b1acd0ee6002867b0d061a1430c866b255a0ee464383910b8a3772342c6190cd6) (ReplayFast.packedGroup 6 0x39409b824b015a0a5c3a18445058a0afc31683251e7e141c8ea94cd08d902b607380e901d6316c73b811d1c2e00f40908f3b1e8a0e6408082e91e3a1f04196875f0ed60ff4056424b82423cec07380e901d6316c73b811d1c2e0e647a2805b05d23c7479f87c1065a43848ea411f9466003437e85df004e08447a28a331e92148400680e7028227ec1038f3d080a0e6c1258f39023e39dc08b811b0232385c79d8eff100e10f43da8485033601b208fc00d004e08444fd8f3d0282039c10384051e7228cc7a4824b1e8a148408082711e76048408f8eff1c2e017c14590c484e3003401382110282039c10384051e7227ec79e835914663d24125810106520f3470b811d1dfe0b7421e821904e23a9c0cd805317750f367a28a331e921484080805f007a0ff486b413d827a0622013c0271cee3d145198f490a420e6408083759e7e0bfe28382f3a5a245ea16eca331e923d141cc864c804f3d145198f49001a040408b811b0232385c79d8eff00be0bcc16e8f3d087a0d3c0c887af133e009a179c1191dfe045c70b839902023b24296848f0f66428c39c8f3e85cb07b40978ec885a7066c5ba852c859f003437d86f70dfa03a419283290d4e3ce20efcf430b7a147434393c281bb21342a44085879a3bba03aceff059e385a006ca331e8a3d242908399001a3d0403a8e7701ba3bfc08e81211c2e3cec01e81df1e8613fc042863106ea4d0a0efc11d1c2e00f40908f3b03be3d14290839902020abc2a09343108a0ba43b588ab064a0ca417f42af87fa3d1206ec09300ca3d141cc866103be3d142908399055e385c08f8f3b069e0d2c79e8f3901ba211c4229097106a1dac1698f43089e13fca3a843109aa163c77785bd1d92100c10742d39e8a040407486a307fa4dfc78e82952422232c192840305ca02ba06ec39901ba3d12157cf450a420e64080828b108e1162145c06f04c60e64073828a83bf3d2c0ef8f3b023e385c0908eff07323d14073902f108e0a2e85182ae83bf024c0328f450a420e64080835105e6198442388431dfe428c43f8a07023a09247778e171d92136c3e14075801a3d047a480751e86046c79d81171c2e3d147a483991e7e148402184fb120e4d0a03ac0750ece21340ef40759e8a14841cc810100ea151a0efc3991e8a148406ec1010a8d01d608c8eff022e385c0328f450a420e6408088471086425c256811b1e76045c70b8f4501d60d441a58f4b1e721a8c03a84f1006e111446588b10c960f6203ac11b1e760d2c79c83511e96045c70b81df1e8900367a28f490a42003403a8f4308a6037473b81170236385c79d835106960a2c7a58f39108e285c85181df81761bc479f82e905a503767a48f450a420e6406e876d0ee6428c426828b1e76048408f8eff1c2e1f0c0ef81a91d4d03767a4800d00ea3d0c22980e501ba385c08f811d1e763bfc1a8834b1e963ce450b86a309f240149bf939f1e3a3a9c09c82950949037603a8f4301ba3d142908399020214fc79d81211dfe142c75381a90432460c3e1453f88a60e641a8834b05163d2c79c8847142e428c27c87c106ea22aa285cf450a420e6408091b503bd0b9610a8eee83bf01bc1cc80e705ca1f0a03acf450a420e64073850b108e211485188350ed601d479d811b0242047c73b8eff1c2e13fc9cf81df0f850b960cd90f90a5901d67a2834f06963cf479c80751cee3cfc9e1917b0b7a172410882e51ddd0bee17d87c080eb0dcc1cc81170232385c77f8bd10fde01d40cd852d230a3a9a285c3991e8a04042a084ff1cee046c74a8f3a801b3d147a48521001a39dc08b811b02323cec1458e1700be3bfc7a285210732040442184ad8006281c0cd852d09134f24777400380be211c42190a3001e000c03b428b87323a547a2400d9e8a3d2429083990202024c0068ec900c2092443f8488801b024c7a28f490a42040407580e901ca003477f811d1cde385c02f84ad140e009c7778f3d0276385c01e8f3b07323d1408084db0f861d7c3b583fd0515136e0cd93c8810b385c01e805f1e76024c7a285210732040407484ff0c6215049a183250652210c1748f39140e009c95b8eef08063cf2006c0931e8a3d24290839901d212b440d800f00be00040068e17023e3cec0428f4309fe18c426b8325065a0ca43458f1d24223ce2042c05f1c2e3fc40428665000a27aa256c3991e8a0404244c84308b315041fec5071e7d0f6e7a384ab1e7d0e667a284ad1e7d0cc67a28f41092e3cfa0e1c1c31d910bfe3788f38859f066c29681a921e63a9a157c7c301eb066c29681a901e90a2e05680ab065208449618f3883bf066c29680f5a1f23a9a036ceff1c2e14b40d4915b1d4d01a6157806d01ea077c14583031f520dec03440f581ea3012034c069057b00245b4428b81ea01a462440f580da01a400481df057a345a036c06d03be0c9403480a50012335a034c0f5055e0ec40ef832500da0a2c32291ad07fa0d7c034428b81ea0abc17f828b059e0f6c8d68ddc859f0cc4145c2ff055e077c33d8c51059e0ff420987170da20dec7d4828b179d0bfe15783b103be0c9403682110c5a122433d8c51059e104c38b839909b60fdc467809705fe40ac22c885714ce0acc3aa837d0fce49cc8838b670fe614bc2e1806120fa19bc94244db8cf60abc0ef87fd102a07843684489855e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfc006950d0ece21343a280a8815b007c0008662810b14e436e401380263d1c7a2849f003e34f42c381431e91007e00984c1003e05b40ae801f02c6004c7a28f3f099649dc04280ad0afa1bd41da8510815b478c7ef8d2b0b8a35b2042d4bb1e86144427d8b4103a235b203fc521121d007e00f80139e8a1594000857b1e7e02142d9807f09f2004c87d8e168027004c006810f008654343af8767103e21345a9846b08e23d0422284491e860284a5d910f0c763d2c78e91cd0cba1d0a042c0ad09f20212056cf451e7e004c2b2800d015e073c05640af9e8a3cfc0098565001a000404480ad9c2e010ca86875f103e2d4c2358f41089202a67f88f428027000424b84af1e82004c70b407f9e7e3d142b2800d010a12540548f41088e02b40578e17008601fca8640af8b66000487d40ad9e7e16cc00085071cee0f1402b83c11dfe08441148eef015a41b470b40ad8472044c00691832a1902a62d984951e7e15ec2b2800d000212fc70b810f008654340b6875d0ebe1d9c3cc881f109a02a428384fb1cee3d0c1e2805707823f7c22994bf29763bfc108822902be16f43368eef278e46c411c82e4815300345158471221e00243388f4b0d9a28a2042cf3f1e8a15940068001010a3d040098ff11c2e3d0c25780432a1a13ec224807e810b3cfc7a285650002125c22385bb02c606e40e581cf07823b2477f8e171cee010c0d1850700ff4d8c3af401fa4ee00343018cdd1e9100367a2800d1dfe066c13d801f001a3bfc0cd800104563a9c03f8e17033e531c764407fa0f6007a03acc6d0db9007e00f8f3e80a74f2476440498212047200fc19b0002007c24a84af011e385a00fce77001a3bfc0cd801f009203b49dc4049801a3bfc01385070212012419292d123a901260068eff004e141c084804904220bca024c19b001a09dc77f401f803e385c79d8e770092141c3b68837108e22ac9bf87e5064a0ca478e8f4b1e720a54378836b063a3d0c345899480933cec70b90a305f5007e73b8507009201d400f802100aa014c78e8ea70c7602a403f8f3b1e464dfc15c876d0032517203fc507009201fc0428f41104212fc238856d1e8d02a60cd8046810b003477f819b0eda45ec1088217051a3bba03fc5070092003477f8473088e1684071846d1e8e12a440e8cef104e3d243e7858f00f306247644075833601d2013c5230a423d2c6778f48801b066c000800d1c2e009c764819d21f63a9a03ac00120d901b628384fc804f066c9e4800d1c2e066c00080271d4e06ac0368f4680df0004036d1af1e7e3bbc753821321e2011c24a84bf1e8a1cbc08982ff22a639da023c001011d009e0068e170002021a006c263033601bc0d4852d1d4e04cc03a8f49001a009c0ca93c90cfa3bbca5d8f3f1e8617241518f44804f00340378263035e3d1c03a81a91d4e14b4099810b03363d040368eef0152009c0b585651e7e1274223816900ae39dc10a84fd0a0e3d12013c25b081204cc0378f3f093a06541d88c9d202e16dc777872f1e92098c11885650422096c79e80f91e8208fc085805f00de01fc02380270086042c0378295010a1d7c03c82e906724192042c2951e3a111c40f863b08dd01fe2b28f41088e010c79e823f0216017c037919b010a20a4418802700fe207c3b3829508de01e41588f1c815301bc13180f480db01bc13184db0a590036037826300ea3d240d48ea70a5a042c0cd86fd0dee1bec0068e77007a02b41d883d107360e7479e8f3f015e03947a0872f06ce122401e8f49047e042c10a87691e863cf401e8f4900be01b405480479e720d6402340a981260c6c46583251e9602a41ae908281cb04cc0c993c901da3bbc10a87691e86114ca5d87430cce3c7446583051e7102be79f84af1e8902b6037826303523a9c8a7852c80db3cfc79e809300be466c84b882b069e0d7479d86db1e950036037826300ea06a4753852d0216017c0cd800d00da430a042cf411e7241ac8628017212e127423d406d84aa3bbc04a825b1e7a03e402b809b1e9208fc09983b107360e746668169088a084427480271e720d641fa8047198217247a184531e821cbc24e874e808f0fd404a85f507ea02540f7880920e65222013cf3d06360c9419c833b1e760ba40de400d8df61bdc169400181ca039c00686f7015a3bfc0008e77022e385c0138211008e066c0d4806d1d4e015c1774047800239dc08b8e1702363cec5198f49015a3bfc7a28399010a3ce4023833b05d228343bd408580be025c4074047800239dc08b8e1700be046c79d8a331e9202b477f823f1e8a148400686fb0dee1bf408080e905420c6c35383ff1dde3cf404a843d20cd00065198f49015a3bfc11f8f450a420e640808093055e1504422884310921dac3da8085032209b4055819b0002011c01e800f1e3a385c8038f3b06ee02ba042c13d1d4e02b477f811f01ce084410a8084827b3d145198f49015a3bfc2908399020208641ba411da5a202aa056ca331e92003407580e701d2316c0908e771e7602b4753811d0f3a04f41928329059e3ce4777824505420c6c10b812922cd04f608e876d01ce03a40758c5b1cee3d148ea8f3e823b02b475380e701d203ac62d8e77023a385c006839921461f0c0cf81ad1d9204f47a340ad81ce03a40758c5b1cee047470b803d001a1bdc37e83991e8a) (q (ReplayFast.packedGroup 6 0x3cfc29980191dde011c73b8f47001a000419280cd004a014402c84ef113e385c78e85bd0d1612cc2408eff05aa0d241868f39050e0c1c3e590a32a1a3d12066cf3f0baa14cc0078ea700323bbc09480471cee3d1c0068001018e08448b887810f32037c77f80cd09e60b7ca4b85bd03da03441208243031e3b2479e8e1723223a7206fc00f1d4e3d1c00c8eef025208e421d8f44819b1a2c10885d50a663bbc050800f000208bc16a8253061a3ce48d18f3d188212d42c0406d80420e8c92680c48033011c73b80a1000201b47a485330bb2096407f801904224eac1058033004200d40a080c50e1248541858c4106c64c7416540199e8a3d1c0238e7700da3d2429985d91e7e12ac0078ea70ada013412c8001014203fc00680cd1d92049c8b887810f121f1c413882528f23d047ef85d709f211ac00c80df127a089c1918efe81bf1a2c1a483f3062e0c2479c40cd80da3d2412c85d90a66011c73b80a1000251cc09d820f019a50249ac87531d8903360238e7700da3d24a3982271dfe1764107813b0a663cfc12c8001014203fc7a28f4700a2033427c80df0e120c5c0b78c410945037e255800f1d4e15b4026844508a611ac7a080cf9042211c0cc40cd808e39dc028806d1e921764107813b0a6609640508b9309e642bc547406d9e8a011c73b8f47001a033406782271dfe08fc089826d0f6e2134036902e819f03347a3800f1d4e3cfc2c2856d153903360238e771e8a01fc0288f470a4202840078ea7001a000410891e309f23cfc026856d095603342a08847212e422c41088650f721ef423584710b623d047648445026214c48ef8b9f199a1ba2066cf451e8e011c73b8211099a01fc8f18f3f0956003c753804d09f21eec29081e3001a033c0668113022a3bfc79d8fe90672426c7648f391e3a162414386010aaa0882023c04702023bfa023cf47001e3a9c0238e170206037c777821701c5037e023807f0c1a3d22023c0471e7e14c47a3800f1d4e3d1400b85070422085c7778fe91d92037c7f58f4881bf0424290858901d1011e79f8f411e8e045c0238ec90932037a08bc495022d037e7a08447001e3a9c2b6800d0b1604749a493d101be4e343c68795103e21a457d86710b5d04762b6845682371ef47fd87b8822f3d040078ea7001a3d1400b81090422085c7778fe91d9218347a4851f0a5644ba023c1bb008d04060078ea701eb086400b407f9e8e003c7538e17007e003403f8f4480db127c16b8f40802f3d14084800f1d4e011400680f51e8e3cfc255856d22f601b43b68017059103d607a8f450212003c753804502023d0425f8ff11e8613fc28e8545015504067a2800f1d4e011428f8f3f0a0e125c02440f59e8a003470b91b91e7d03a6049800f1d4e00340008127049242249c683490f1a06c43b5939f1dfd0396000827e81c707cc79f40e1822209aa029c58f00a603762c3858f03863d1a057c00f1d4e003412e825304b23b2477f8eef0426123a047c4bf03aa023a054c315000a2f445074087aa1a44243a2407d8a6e4dd2021c04313f101eea038eee80b708d4625404f9c2e003403d87c317a223c484d8e76801f003c79f401f9c2e004e8178003847e044c00688471092000c85187b50f8601f4a7484851cee0de478e909b1e75003e0078f471e8a007c24a800d0002004c7a48521009e3bfc02d8ec9010e385ca8684510ece084442680e32125016e11f81130a4200342c4805b038217f42de80a91dde04bc50181a50f2a084442680e30a8102a600681350152038c104854104ae211c1398f3d211610940c340a9842208a417f8e7680b7044c006887910fa21243db854100b6123a027cf4500263d24290800f1e8e0034000804f1d92162405482491dde08941e5824d0b7a09e42fe81c710ee385c851950c8153004c7a4800f1e8e3d140278ec90b1200345018ff90ec6543470b81c71461013e00081b5049e021c13c80af1c2d004e0098eff220a000400780131dfe094c7a28e17015e02a413c4013801e007c00080131d9209740438a6f0985004e7a28113003e125402780e300263bbc09a82592756077c10440139e8a044c02780e3003e125400988470a91004e027800d01ba3d140078f470e8239dc0f18113270a004c70b9097211651e48388f410a6e4bac79e8413087a3cec84d951b1e3a1924205863b19a103767a2804f01c6007c089849501ba1eda027c23b1e8a003410894c50f621dac8bd8e7704521f2477740139e8a044c00f8495001a54343b187670f6a2134247821101c61522007cf45003e1254006859b0026072c0e781b91dfe385c76480e51e823cfca86875d103603847a4804f001e3bba070c00d2a1a1d9c42687630f6a044c290848f2126016e10880e2809f14dca0382591fc63d0a007c00d2a1a1d7c40f875d0f1605b40218f410476017c08980011bfa37fc04a812f0e7e0f9438e80e1001e21fc7a485230a3a3d2c7a18c41239a114c79e83b301d21d1c141803900b6058478e80e3009d03a6225844d22810386006950d0ece2134070877481cb004c0e78473098a007a071c00109f2141c1e08e768027004c2db40af801a084411591b91ced02260e78088815b0e4422d92f88153180c2de800d1c2e54343ae881b27863d0c29990cf1976182a00fc0130b3a2362009c0ad1c2e3d1400f80131e82) (ReplayFast.packedGroup 6 0x7c79e823d00263d1c7a480031e8602640078ea70002002c70b803f021627e4013876306b21ed40578a08801700547a5801f1e7a004c7a38f4900063d0c0078ea70002010c0058047069e0d6479d8a090852096478e8eef0252084c79f863b0892123457d88250f11002e0098f4700063d0c0078ea700c2002c7648f451e7e15b427d8074808f3d2400a8f4b0a76007c79e823d00063d0c04c800f1d4e000485e87e3020239dc04d8051008e084410980c51dde0c9412c80ff06ca0e1479d4047847a000c7a1809910fe1ebc00694c51e89005600a8f3e804f017c82789f8802b007c79e835d047a004c7a380031e8602640078ea7001a15b40138e17002a01840058ec900de39dc023807509f63d1203ac0031e8611240078ea7009a0034235881d1046206c3c384d502ae16f4108821328f63bba037c503230d00560018f430132004c7a3801f1e7a08f41ae80271c2e003c7538015008e39dc08285031a6a1dda023c495264900560098f47003e3cf400a804382263d1200ac0031e86026411e835d004e385c224800f1d4e15b4026800d10561ddc9008785104242643d7846b09f2140c73b805123c62e4c108832501c245c479d8015258a233479c402780be12cc085904f0085007e0808e7700263d1c7a281131e92000c7a1800f1d4e0f6c00f8f411e7e13ec06784fb28e1007e000809b18823d2c12f80031e8614dc6458f39053a3cfa009c01f1e92004c198401f9e92000c7a18f3f003e21147a281131231007e0018f431e8a20d43e293c28027000c7a1800d1e7e3d140898013092a12fc70b950d00331d9c4268918802714dc2458455001e160c2da4003801e3a9c0138eff000603d473b4003804e3bfc03a8f49047e3d1403a806f0422004c7a280271dfe01d47a48521003e3d0408984f90032011c7f88541097e000c70b4075803e3d040138eff0032003c7538ff100ea125425f8eef1c2e1f14240406f804e3bfc089800d00de09b203ac25900f9007e0138eff00263d1427c8f3f00f23bbc04a823900f601fc03a801f014200041a480ff04be3cf41ae8359069e3d2c79d86a30672118418e407f801e009c03c822e80f7125c28f806514d101e600f807504b24dd203ac0131e8a3cfc24b851f004e3bfc08984f9001e3a9c0068f4900de08fc13685410422084c42380031dde425c70b80530f9d007e0098f451e7e125c28f80271dfe044c27c800f1d4e003429984df1e9201bc11f826d0a82084410988431dde14aca3d8ec88027009c77f8f3f001a3d1408980130a6214cc7a08f4900de125c11f826d0422478c00f401380263d140138eff0032003c753804700ea3d047ef8ff1265a16f425f8eef0902385a03ac0751c2e478c0098027001e501c1174075801a3d1479f950d0ec61ed428f80650026009c77f81130142003c7538001015e03fc1a4807b012a08e410987f68027009c77f8f4502263cfc0068f49047e01bc136821123c6385c257801280df3cfc00c800d0f66428ca868e1700de07a47a0406f8f5e011c0068f3f0f66428ca868e17212e3d240138eff0032003c3e7805301ba14ac027c06f1d91011e79f8495092e3fc47a040279e7e0064050800d00023d1403f8e1700be043ca86875d0f3201e40238f410a62114ca5d804f1d92009c07f82d5036208dc1288f491dde4b6c79e8521140e0d741ac841f1e961a8c0f885bd09ed009e000800d014200647a2807f008e3d0429894bb009e3b2479f8e172a1a428c07c8f451c2e043c02f800100ea3cf41239431004e32548628f3880eb0dc403a404f837e093c0cb80a9227d011e0068f3f00fe385ca868767109a428c087805f009e39dc00c80c91d920624023824f00423bbc04a80cb048a3d2429990ce8197147c79f80a1000220ac1a480ff0a6a3d2c3f083511e7214a479d84f92589032628f801900f2003479f807f1c2e54343ae878b2146043c02f800127463d24a0382d51dde0d2404a8241105501e60078ea7024a049c03c407f809e39dc00c81d522a5013e0078ea7009e3bbc10b8016809f00640238ec90c1a3d24124800f1d4e049c03080931e7e013400680011e8a005c084821100fe14847a085311fe206c424a84bf0692413c027407f892e147c9d1858f0f2a20c48cd40478276062200ccf3f019a084403f80191dde03247a48245001e3a9c09480471cee3d1c00691710f021e2c3de8ec91e8a10ec06540cd808e39dc03f80c91e9200647778f47001e3a9c00685851e8a3cfc255856d019a16b42c48ec907aa3fa41098efe819b003c7538129001a218c43090590f1645c43de8213019901fe064807f1e91033676480cba1623bfa064c0c9008e39dc06580c3001e3a9c00c8eef0002034410980cc81a3011c73b80c90196030c79f800101be033677f892705a9032e0078ea71e8e011c73b80c91e7e15b40268f450956161427c80191dde04a400680010196031410891710f122094238862d0582003c0238e770192161479f80011d4e0064777812909f23d1406580c5042200347a39171009a12ac2b68789104a11c431d8f1c8197003c7538f470ada0134255800d00a2016470b8f1d2a1a1d7c40f905908e218fc0ac40c98a66003c75380191dde04a40238e771e8e00340008f3f019a032c0648b930422009470b917103e613bc3c080d10b7a45fa066c00f1d4e))) (q (ReplayFast.packedGroup 6 0x16e03486b700b628046bc802e80b701a435b812700b62efa093c72500d21adc002899d01162efa092c00502610426084802e801710cc005404587d6377c6958b47008a31d208dc0370c56049204fc09f02350496188811a823f485c162411d99ee349c69485c12079046e354891f0d59045e2638a3a822b52d41768db882270a5c14a94ad2015043ea6093e3067d04366d885931b91042e24994cb0eb5042685d807e820f284c1338b98820b1cd42cb81038fe21bb2080c1510dcd03d664680e9826219c40a68c8881cb513c10990ba809f07f402740e380ea33c2070c7071065037e3888d5880ef01dc17c404185ea010206ec5330c650346a9a8574819f04dc9e740238e1a008a066c51705b5032e12b873a800f1b5c00340c987d201a2062c71d02fd02c61c88a6d02ea2962057d3e1041102a630b895c81371d4ca24408380d24482017c02f000a312a017c02f0152311c98f8c4506be312a017c0a9188e1e9404d80a9188e02bc0418c4d18360d4c03f872b1dd20bf438186b5005e2fb41fb88050e6a258c0a68c4a805f02a462380af0e3e0dbc0548c470e3e026c0578083189a0d4c03f8ee905fa188c6028559005e0e3c2be8d7b0b361ffc45b92391895020e60d80a9188e01a401f931f188a119c35a8705013602a462380af06a601fc39594f3099a3ba417e8c05064a313404188af0e6a232441f880510aa143428783fb1af6042437785010aee270489040af8012312a054c0a91895026e04d8c4a815316ac054409b8136002462391ad015319c4622409b8e022e144b08965263e311435b800517da04c43888211180a31343928419029a01a401f8bbf0aae203482291210b521e3a047c389102101fe03f8b1119ae19fc98f8cd080ff2c4403f8cd2810f1b34517407f8cf2335a03ec3f107c501ee6638a1f02f6319a03cc2b3031501d62d98075147501de001833680eb16cc00491ad146a01be002867106be189402fc14d146d014e0a986e680a30e6c31040238e261c646dc4021972e2f9c20a8b9c80070084808805f0006008c1cd8a9900a21442001c51100be0094011800913ca00840378f1700d200ac2f9870915320e3c37d800312d622b444d901911aa1e8c1d480531bce50146064003a63e000c323406fa4be2104808805f8a2200aca9984e709be138c38492eb195a1022001c00923ee0af41f58ddf00a60b34001405380123232028c5d90055008601095330a2a01447bb80c30182014c8ee83c880a7178c37e94f71541008626f80510bb2139c05080210db60e24632825f27e64d2c205821b07d6530400494bb0ef9008601084e300a2176405080532016524c01c4053868e0cfc060830f0071008602884e309be00cc01092eb036d014673186851095013e5ef840c808f015c09a822902d1011616680008083043494780412231010e05e8342807f2d3c01f8d890cfe363a01fc5ab1b1d009e20c8bce803f4eb4a6b8f150bbd00665b48d171bc62f4c66b83ed1895005e00483eb002b377c4d28d86802714e4260400d8e1a1c6a005c9a51e0d00067a280031e863cfc0008e17001a021a000c0011e8e3d140018f43001e3a9c0068f3f009a112425584fb0ada11ac40e88231036219c3ed868b001216c2000c01300163bfc000808e8027002c77f8013049e00540df800b01ca3bfa00ac0171c2e3d047a384a71e8a005479f401780163bfc75c80139e82002c77f80011d920064009858f0b163d247a381d50c0e08448a980171ced004e00c8013001e3a9c764812700063d0c7a0844f0a4a01940058eff0132009ca3a801f0f1a20d43b587dd09ae16f4345803f1e92172477780430422089c73b80450156041c05887471e760c94141830119063ce2021c00b1dfe093424a800f1d4e082401092971e8e046c79f403f9d92004c00f878d0ed61e6c01f80430422013c0238eee809f08440058eff001e3a9c04e822719de39dc79d8045020e02aa023c00b1dfe094c0008a091e72003c7538127001a43d48d083f322ae3cf201fcf4100063d0c22785251d92004c0138483003e1e3441a84d70c2e1f74a3a84950032003c753812700ca02640008dfd1bfe3d2c329868d0b963c740258747051200fc2e38eee8087002c77f8253000209f201fc06500063d0c04c800f1d4e049c227804b0e8e002c77f8253000209f40078ea7009641643b5800b1dfe0034108822702aa39dc15480b0803f000c7a18f411d92004c0139475092a113c2928019001e3a9c093806501320034000818527461cfca8783b11e923bbc79e85cb1e3a012c00f84d7106e1d2414390b51e71007e000809d1882000c00f4027801e3a9c09380031e86113c292800d000220a441688351ff2135c0c293a30e7e543c1d88f491dde3cf404e8c41003f42d498940199c2e004c24e800f1d4e00fc0018f431e8214940068f45021e4a9403b401580063d0c006950d021e0062009cf4500063d0c27d8f3e80173cfc00581011cee3d140018f43001a021c20b400b80163d1408980031e86149c0078ea7001a12540098f411e7e013422484fb010e150470b8847097e2084a368f468027125479f80031e86113c0058f450226149c00684fb010e150470b88470026425c59b40138016003c2c380530b1e03740278f468017000c7a1800b0a3a3d12005cf3f00263d1c25880151e96) (q (ReplayFast.packedGroup 6 0x1bbc92f813302ba0ccc0b089b08267025404c894502aa2522093c145028227bc09288b710da1fa43ea87010126025c30c83b90dbe049c0998765128a2cec4a44127829a02440934145824a1fa44cf8145054e0ebc0a383a90dde05043ea8093012e497c0ac8163129249c4495416390da1f5404a80990126025c2e887330bd60ccc47a415981221b041604145828a0e440a693db02ae27bc1af8982828b04943f483ab028e510c0ab89ef06be27720a0c99f117a20643f4814d01220c4c0a0839f0d2e05340488685133e46b418982a7075e0ea40a3838f249a485447584110882098c93f80ae828305343f4812513de02440a083dd07720a9c91083a9071e493490a8205151e00140be4141933e049445e88190fd205340a082a70ce61bf41c78a54828305343f491ad116e21b41d48a590dde04cc4d989ef0e021ad40028b2512fd04ce04a8099136e05544ec41258ffa05344f7809102b204cc09289af028226240b189c5000a05120b1c9ef024a05640b489ae82c31ccc2e8412582b204cc43689ef012a02649028163030a04940b489d8824b0534048868502c20534048868509ce363409241858132025443692050ffa1e9c0a68093136225649f887df130e0f7447d417f93620f744c393f112b105d63fe814d13de0244342812f02d300141af41618ffa267c04a809702d104ce0b08165054e05fc0ba8099012a21b490282a70ffa1f544cf8093012e0cbc1bd8917124a24ac9f88003026505fe3ea899f0126025c4a3832f06f624a20b0c7d5133e024c0b0817f128e4c64494417f82c21f544cf8093012e05d43b29319122d05d64a2893f01320254436920512921ff43d3814d01264fc43ef8943070e23d20b2d3db0299058643687fd133e025404c8097138a26dc90289d9000627dc931899082b322f440c89ef0e0205640b085ed02ca05d430c894f0d72226c39289f682eb026404a886d240a1ff43f487d50f4e267c04982a702ba252449f8a5927e21f7c1d789411286077447a416b829a27bc30c83b913b20f74097416582ca05348d6896882d32554931897282cb058404c809510da48143fe87a7029a024c3ef816313b204bc1ee890c82c746b40a64161829a46b44e2415d8126025c347415993de055c03140e9829a0c4ca2083dd01d1055e00289ee82ab17a42e8414d801227ba0a1c9ef0e221c3c4be4141a7e2256a09fc09901261ad493341258ffa1e9c04a809327e2049209ec98314b225a2097c96927e22642091c86d0ffa025404c8123027a4fc4097413d90da1ff44c493f1024504de4df80768267250c43687e90faa025404c8093012e0a9c19983a90e661acc35c86ef132e261c2e8905d09ce2632097d2051319048e04a8099024504963ef88f88247256c902895e81eb40c486c40e997d61602071c7030a35037e16f88f68163463432782f113f902b611893c704a61af2045c8cf12a501e61898c030d2a05f4355406f8df215742ac855b02361954313803880c7017c316843880bf01bc031805f06be01e4679406f80c6017c098806f0b4a307c510406f80c6017c1af8009026201bc532808b0d1231ac03f8a2105863462037c05f06be33cc02f8c6911661fcc45a886d00c60024098805b0d6a2e644d08c6b183e28840bd802f01be202c208807f1806059418984cd1a0e02b42a889aa80c7340c02fc06f18f601bc1af81310012018c02f808b14a21c3c60f8c711902286401786b50e521694a31406f81c602c4944805f02620024031808b06be307c1f7802f00de358c51387290aa216940bd8bab14da18d4767406f8cfe2d8435a87110e5217a415a85a500dd038e02f81310012018c045835f00b6357c6d18bc10d6a1ca42f48313005e19c42b38da70df2176a058c71102620024031805f011635f41af80b101d21ad407a811b01c633c46d1859b0e52349207ac6b502620d7c02d923f178a058c39485e90b720ad2071c313023602b40718759158d03a6098806300be0d7c004805b1752357c60f8313249a289c205838f0b4a048a058c16724621bf460f8df2815b103405686fd246102b6205840d08220e3c1d0902301c5022e6be812680bf0a6403f808b015a018c0988c1f0ce2017a056c5a502f6150a045c0e900c70d7c33f80630d222cfc098835f00b62b6433880690012022c1ee80ad271e22d442793690c6e18ec3c88639271e22d442793690c6e1c3c15a40ad86a6355a045d38f116a213c1af867f00d21c04045889b0c6e4da459e408b8e4a1cac65940638cfe19c4031807980f200fa031cb4b00c61ad403480090e02119c0568b0f0e6a087c402808b1f7624546d340ad8e4a1cac6644063807e01e4233800900c60d4c6d340798e1e04fc2cf923c80c701a402d87cd175a2b7202dc1250ce2016c031814d1bc1018e002812f00fe016c031835f00f2299460282b3216e1f9c6a780f480f3018c09786b7015a02c403c8be881631c944ce802e815b1c9462f899d17e5018e097806300fe1adc03c802e80c7016c0978125000a0d7c338813300c649ac0a682d080c704bc002807f082a016c3858147005e2e9c07a82b3015a275c7d88db5110a02c4031834d012a40ac2e1852f06fa4a12099c59b00fe0984017412f824a016c0778325014a049c35b80050ce20d7c01782b3029a0b4433541278ab2136407992311959) (ReplayFast.packedGroup 6 0x2a016c5190102454c1e7802d0082146406085110a2e4dcc04086c900ae188c04381c480af454c044402d8082146405d80c10a2e14449b9808124be156496084df0ec200e401683f102720172020c05b0c92010447492c124be146402b8ccd0a22137c83f808122a6000c93b807520221564023932321e61af409380f9209a0c7c0af843507e215bc2b885a3000a1e8c2678eed07ea3c7a044d00509890106040814f00820e0426240418a221394040851922a6145c020858300ae04fa02dc3d705810106040851922a6042404085190a2e010402c806b05261b1a020c5190df2022435485170a22139409d84e10d16191c0458081092a1a2c28c9153011209ec02d83f10db60102045c6f90c8e022c37a80810a32454c28b8495208230f403591a7054a0fc416c81b3008202e475181a91c2501067818efb1c1a01047824089827a160c2ae86f50a22145c2708081028201ac190814301120fc40c1408986361b2c04441438ea640520a0c29b0d8d04f628885170a321394040915300ae04f409fc66d079d04f628c808122a604262bd84ca810314642d98c1f1546307428884cd0b6615f437e854b028e106c4b38c1f06c20d5c040813d0211020621b8aa50cfe020209ec11b0fce407c2e68005076d04ee37e8be3199904e62ac9035024e4f1c09c8206826f4674a2483130136310425b4131a1b20c9c6bd412d81fa321a093d2eb04ae177a092c0eb145903a6392870701d1047607583828237046c6e08009235a36ea08dcd711b81040e35a87250b2e040c07140eda35a004a074c0e901d9043600981370a21041e3248641263e18741df851881fb0ec409880fd1a2101ce315803306320e8403e8073295903f61d881311bba002407e810706e61b741d88009026203f43668dd6820f1a4c9b083b10262375c1d8821d102e22dc7e083b10262083434f89670c1d03f61d881310cf22d8a07dc70b179e36d47d493610a5e0a1c3e840f3821a2b0a078c55901e5031620c87f5102a23548079023018a10fca028ce306b604442fd811a81db226c39a88d5020d03a638187350fe2226c46a87f50e2618449a28ce325f2106499894052242203409686c50d8606742c680e881d702dc05e944907361d4c9268a7d03f22eda06fd27b019b03342dd40b1816200246a440b1a35a350a048c3130121014e2f78052802b46b400a4089a02a3f547c6407d87422a2a028c111021d011639483a6806b00d40028014806b00d40938d6c806b268c009802f00fe533c0c54027882a038200ad41f002a4c7c171401580260fac004931f0866005439083a50002377c21989a5002a240c3278f6e802f002498f801701da009c8c7803511ed009e00b856f1bbe507c07c82e104be09748cf84a907d605dc1f34017a33e004ca0f90350c0644d430580fd0a6e14ec71780df05c2190437c86f3096a477c1f380168017045c00540138026180c001802701e2004c301800324ae009c06e85e3040a011437d86f305761922022c2050c8649e43bf4027a4ae3e9c1e440138c8200ac37c86fb0de6186c79280130812101c185802711ee081421580510012192419d85190089009e37d801308123c940924013804e2fac07586fb1e4a1be4015941f0bba01f429c8013000a0edc6a481e7011202c42ce8b1a811316d4044858280272fac324853901d603f430d861f0de64b34262801322c2076436c407d8df200ac2ee802717d603ec20886fb1e4a186c379941f0a7a0eec28888f70dba0dcc3248737027607e409a807d183a3c5c002847f125e377c1db811d1fba10fc09e88131f8e1a82013c6fb1e4a186c37986f90056507c1ec8ff50bba0fe41ec842f00121854013413d9afe1ac46fa4133800601dc01584dd27e61812097c38b2a29049e3588de281bf0f4c06f410799c650142978419072220643f88759087e110452c900f022208fc083412583f223da091c3eb23290046008893682370044831410f802241a2083c011270d03a600893a881b700443a6401b8022006a06cce0503b628ea02dc117020e016c0ff40d3a3ee043a058c6e10af902665f592ea812f375c5b182cd190d02563288f7a81270c4c248924c81230f4c41d408b80ea1612013c3b71ea6377a008c9ef000a24c40a689ef0cfe00448d689f6802327bc4cf8027130219fc0a6867913c6188c00888d5102a338c0f086bb243646b44a740118022266c01387f513de267c04b89850e22512c7d482f11275004603f8981012a025c4cf89ef0e16361401387f5029a1a2c00880db01b2512c0588fa8804f27bc002814d02460a9c093808b07064ed404c809313de02441dc80bd02861c8c2cd814d133e0f7408d8373062603a435d836509ea1bec0698c9f12f2009c4e6409184de0532045c7fd133e02540ab809101162552048c15702460a9c04c812701261ff43f4814d13de02449f8898912ee3f0497c859b028e1864097835f026201bc2bf412382ae05343f491ad024902662b28127029a27bc0b2809902ea048c002826e8133026404a886d240a049c41e87fd029a27bc1dc816b027e05fa093c9ef129a016c2d589dc824b27bc031813c812700bc04987fd27e227bc3f4812514b200144bb41258ffa4fc404989ef054e186409782b11239024e092886d0fd21f5404a80990126025c0a08145024e0a9c1d783a9028e)))) (q (q (ReplayFast.packedGroup 6 0x741c4838b007a467407f93b904c6104499c80ed005200049858157029a0e3402e86af01050126128801d07120e2c01e919d01fe4ee41b9841126720124014c39b233a0c4c1a08ee9145e493453e811d0d561bfc0fc86f3176e015429889df005101260768001029a0e3402e86af00d20dfc0b1403d8f7e007600e82510091007600e83f1003a02141a18403007a07241194085803a00f412880b704fe074c0eb84cb090e02c201ec25100790076128801d0093455c36e401d84a2007401ec27d02320d0c51682fd029a004c00086130d5e4c2c01e80438e620ada01ec0f100d100760218251010a007413f8c21023228b41a183ff25fe03b402e817b14660534108802b1122046c0cd8495032e3e0c7c38e251d06134c268803d0091007697f8c0917d6049497f827518122fac1cd817b029a00740c393f70236065c7c184d102b9066e058819b1ee612ec7104187a5fe310436e401d85aa0072042d2ff04a252f46048beb073602140bdc09102663632042c25125fe52f460480ed03aa071c2c2817b010a13020bdc19b0b3a3dd2021c0ed06d2023c19f8043044e470a078c05d01e2060c0a6808700021abc9858727115a061c0b4802f02f615643d581a98562050a0c3c5f313d2065a0bdc11b03520532078c0030c06212a02ec05d01e205be001860300563632078c05d015b02b40b140c583f6046a056c07f005e20bc091405d829a021c00086af26160174056816302d205740178123016b132452b811b027a1324108839102fa01fc3fd826303ca0312056c15d02c601740a6808700021abc98580ad26d6061c05a80f0815b058c02e814d010e0004357812302d204f401780e9015a061a078c12702ca03a40b740b5829a046c0cb913c815b0b7c0fe93e70d1202b404c91b1034a0fbc205817b0676234a02ec02f024605a438a80f102c606ac0c3807f0ab2105405a805c8357053404380010d5e03c40b18727004e01fa078c087261605340b4839b01e2046c0cb81a98aa23f6c0ae4087810e15a401a40018002376a0d3c00113a5036600080d8834b000451d41158002045200cc001003100860008020834700046ef419f80021de20cec0010b4d066e00081ea8333000481d419780020eda0cac0011479064e000898e832300044c9418f800240920c4c0011741061e0008896830b000455241838002268a0bfc00112e105f600089ea82f300044e841778002273a0bac00113fd05be0008c7e82d700046634169800236aa0b2c0011875058e0008d1682c30004611415f800235820aec0011ad9056e0008a9a82b3000455e4157800230320aac00117fd053e0008c2e829b00046f14145800231ba0a1c00116d105060008bbc827f00045e9413d8002323209dc0011a5104e60008d7e825b00046764127800236e2091c0011bcd045e0008c98821300046d04107800232c207ec001172d03ee0008c6681f3000465e40f580022662079c00118b9037e0008a8681ab000453f40d380022c5a061c001159d02fe0008bc2817700045ae409f80022e2a04bc00114e5022e0008af481130004595408180022ac200fc00116a90026511811a800b156408d4001801246b400f8ddd000201fc00f80051a21016e632805a800b007c622841501020e4c04487f5102a001485f8178811310540458325011200243458081003e1fa485b82f7000a19e407d8c90811716ac04481a7011616ac00080890102007c04b809f19b6313c1c984211002346a04fc6790101025e2d5800502f1000600491ad000a022400f83eb012e4b7c0004097813e025c00283eb0582022404080bb0dfa1bdca418f228177101c1b68f22812f001400488ef0112007c04b409f800a022400f80d3012f0fac000c0970001022e5e5808980121b3498f8005011205e406a80fc8113002431180050d52530433340878016037a040c009235a007c5b1406f8ab2156c37c809f00dd01ee1ee811a80d7145c0354075a33a0d4c189809b026e0e7c2f884e10d9e14f2033c3410d49018e2ee811a80bf4f1c08d405d93ae42ec0f187e70d36177a02dc33f061a103a023c7070ff101060a989d6805b03d4a0140298522130c058401f800a018a005c00b0b5600b4005805f00ce016c014869f0e46007c45a400b805228ec01680410016017408d4029805230742d9805b005a14643dd907f209a048a014c02d0016145c014941f008e4c2c2d9857d0a96016c0208511099a01d402f812c80eb10cc301811b154a269407987710c6e3e5202dc15b00b5017603f8c8d1b5612e46f3405b801601040168c1f0c06011c219805a808f011c1db405b87de14147b6404780be0832020c041008e145c016858328021be42ae805b00d6146406180a502de01f40be83e080b7410460f80bf24da08cc0fa827e808f010428b815f02ce011c01c85190186119405240478a32030c114807d01490106005860302361ca4016851700822a941db804700b616cc60e80290afa0d542a58511099a1734438805d2616232202ec07312d5016e1f7811704f63c4202bc7d9005d011e0168015020d0106016805f001246b4096401f8fd212f2005c68312ce00b400f800300161964317401fa6e649dc322807524be1a0c0168967003e146402386bd00120fbc4d2843301f23b34646875700f605ec7ac8db706062f0a005c00907de) (q (ReplayFast.packedGroup 6 0x95402a808f073e1e840244037a8821b3c6e9834118ca00dc516403b86263872006c0ed00020d4c0d18611001e512400692150746510435d807b005e300c6e98703007609bc2bc403b828e1bdc1c786fd099a000c1538743075a013c3f3809b00f249f201bc313080e0e8c2058c0301ce02cc87f804f195900ce048810880631ad43588001235a053200dc07b26ce001a008c7290e0e1cd42df8044800f00c403d80010e061adc003803d006600ec03687290e6a22b43f8885d0022059c05c952d02fa057401781230752364c04686e502560e5422e801b0b0a01e40b488310b36128424d85908067001c03d80a501de01b40198089002300fc000803102c600440174033806600dc315807c8113001c01e8001006201b439480ef005e30fc3ec400780da01e4003803f0a9e01a403d80a50062000435b870301121b4ca7940898346001c01f8001006219d404580110111001e005807b01de02940c680071dd253cc18c84e50d7e1bd437e847d26a100f601e806880d70284035403d80f6029403b80c9007901f601c831909461ab429a8b2e80871adc38182b30026295c0b2403d800a48c4021803d00fa367c91f403180f604fa008c06d0bce1adc008841101320252008c6b700da179c04a86b70e0a01b439485e70e6a1fc445787d70ff2407c6e7885b056603dc2a7839b013244841bf808d0e960ea4131811106ee11a422f8147029605442b686e5072a028c20681e30062481411f852705020044087859502ed028e17e840318561d9204cc39b00da179c382872900f60844204840703c60bf404c80010d6e0acc04682690ff222bc018846708d2117c1be901f0fae48143b280a50a4e02ac3458ac8813301ec9b3406d808603bc03d80a501460264033806d00d614ec4e540a3a90a103420586fb2a31026603d80a5007a01f404c842719ce32b401c840d001228cc3c940998132433c036409981320484073807b014a02c405191aa8163102c051c6a30db9026607f82d504a252e4038403d807a013c035407b813203b4000807b029a184c05180430e061dbc007840900ba1bf4034806b099a1ea203dc07b014702640ae80ed00021ad404c8077001e048c051814d2892025401740a381da000435a809900ee1c94051901f008e00ba051c4d1135205a204dc079024e0454334406d808601b204cc00f0cb605ba04ac12302c603a409e409380062ad2048c0f302a6030a047c265165d02363818104810b0004158802e80f3062409140778bd2057203ac1e300e101ce23a80b080e3177c08d406d8bc2046a035c5e30235019e275811a80b307dc08d40558406046a027c4ed0235010e0fe811a807b157c08d402b8ac2046a001c02b030a060c0348071029a15642c1814702461ccc001931f00fe05c40d184cd0a12224c80c90bb005d00ae000818300d2050c00580298d0202c2012cff901b50056017807f0172062a009c16105662b62007c01301e200a477481a3001e46742178015145a0e0c1c58c6525ae04dc06883410c521aac2e984eb032e3d4a00ac029002600ac007839b081a10b4217919d01d6195c8f1833d00b2005410280930a260a4c0468bd10285005600980290056003c8ce80eb0cae46b4216842f2445003e014801300562fac34e8099002a00941ee8079001e13ba012d4dd0cad003e77494bb01321c8434e81a3006e00942ad84ed24ba0b9c063829f0b06065c1de8095001d00560098beb005200ac047838309ea1bec20086ad278e00543c1402b80160e7c01e802b00ea01e40508015012201cc021808f09ea1bf408f404380e60284060803900d604d4036402b87164a4200ec0af0001004e01480131dd2068c03393db000219d40a14013829a1c9c009801d021600a4033833f068a028c1c4838b06e654f4021804f09ea026437e840100561792027c75300aa03740274043829a004c00086130e4e0074085802900ce0cfc1a280a307120dcc208804309ea01540cc811b00d2065c014841100260074085814d0e4e00043098043081a078c2e7887111b6019c19f838909ea180c44083452a7a01dc05e86db1eba0f0c1e383df0d42110a021c1991e2e01a41c7839b0086045c08a934501e5019e00e802900ce46b404d8001010a02be35a815c81371c94091408580023ba40d18611054e01a40ce8596810730440794067803a0a9c0a6801300cd01de1d1846280cf00040ae8173007d010e08d8197031e0454142401d8006007402180ed1aa24c0c065817a8087010c03380132606000c9f08265022601dc489803880cf010c0a680130002184c3578f170006046c39480690052104419f834506e6028c01f854f00aa019c1c78fdd118604ec38b814480cf0e2427a40559e2e01a4208839b081a1cd47ee81e30f5a037c0c88222808700a48d69303008604bc137842f00ce026a021d1ad260600a41cf801d00861bf437b86fb07360e8c06786a914fa1a743d08371237601261f580d8808746b400188eb015e103201ec12f00ea09ba014c03d00520ce418983ff0266145201ec0290672100c00e82310626004c085802906e6053420887272616060c7ee816280530c4c1ff802902661442014c313029a004c00086130d5e4c2c17e80290306010c0a640298626053400980010c261abc98582fd00ba01a4021401d84a2007434c804904a2) (ReplayFast.packedGroup 5 0x405781a308ee11e400480391afa012c017806500021c0c091815d005a105401e8a570d4200fc2f980c5001e0052025c039000e01fa024c039000e01fc091802f000204fc15981630083002485b87e71f8e0e4c20a8f611002078c05d803f8e2a1fac2f985f700bd00b632f802d0be617dc0f1805e807b235446e87e90ffa206485b90bb22fa513c97e82ab009605241a5823900a100e60b18011005e00340ca80330006000401c80c302b6035435a8026807300440178033000600e40068195000200ec09c86b501ae062a01dc42301c6057201cc011005e00340ca8033000611cc0008703001204b40b581070d6a22b43fc80e9203e03ec0698675010a068c00f92810056053201ac735100a22b480c80e52241004609f81230e4a00d40198193000600043818009007202040ad88af115a1fe43eb9019203e025c159801f075200ec4d485f725020e5c1ca85030022427c3b2403b8566040a01cc03302ba0004381800302461c940198193115e1f5c0a180a702c500d60918033027e058c392800303260004381908d01761c9400180010e060024a4a800500ad00ce004800b00530004014814280571c7c453401f800a1eaa00cc2ad027d005e03985f8802b00140314009805e058c004801500d200ac0c58f170e561fe4828880b102a0e4c09f813102450026004801b00fd0026004802b007e014c0ac4015807600ac0b1800900d2005408081a5001a06541c9801702ea020c07082a7082213240cf8085283e190ca5b919f039a0a3c47b4017882a20e200ac00d02c6006407c400982c6005c00d800901f204240a78393082a006400a81408033042420a802b00d220e200ac801003d0026017801700360654015801500d2011c44793730032119c000931f0c9246b40d18751029a339407a80a9001100660ca8139004e041a00ac0170036006401580690029006600d91ad0031005e00b803f005e048c3928159027e00ac3cf8a1d299e000200bc00d032a00bc001802b00fe024c01380328013005c01a800911ed00c6031807100ce016402d402b805600c40ae402b8056000435b813f007200ee006807e807305a401f803926e6056201cc02b000200bc357814d0e5a00e431e81a3102a1b340b181230dd6436201cc3930a9a080477e402b87a600fc01c91ad029a1acc017813f02d2005c0b6812302b2058c03f88f7082a3754020802b00e900e68d6814d0d66003409f4037834601cc0b4400f809e00e2006c00d071a01ec0768001029a1abc017800f02b200fc0d48a1c801f03c4006c00f1ba603b403d83132892300ca20921508161b3c37e86f70746003401d8037049a))) (q (ReplayFast.packedGroup 4 0xcac3f58393054e26b2006c0030002002400680f50d81003600180010012001c02082a7065601da003c001001205fc3604001800200cc0b18123002a00340088007001e17a40098ad9020e01040b0400f8246005401285f70aa21c540068011000e00740b18725001e000438187350ff252541168771008a1fc442c8419083a00840aa81a7075e0bac2cc8129003d00960068011000e007400a8163024600cc000815f005602fc0b581650bd2010c0c54011801a004200fc0610e061cd43f882b31b2602341d481a1009a11241ca802503010036006801d002a058c0918725006601dc0134015802a003400f800302c6048c3928033000200bc0ac803b00fd007e0048015005201740178005182e3734006812302c601fc0b48415000a1c54016801f06e60a9c19f803105fa17cc873402780fe009c0174015827e0054017800702c6048c00082b3008201fa00ac003001200140918725002a000200ec0330039005600a802e803f229400f81e311ae00fa015c803024d005600487d9027d003e01c8007009202b40ae801502461ccc00781690072001c01780010e06002405a8162802b0574007802f00021ad404a400f80720124004847300ba00ac004803900920174037816908e600dc60f9231034a058c0078a2f06221b6c3cb8342801f) (q (ReplayFast.packedGroup 3 0x4fc00280030e0e1cd440c88af0fae050c00c874b06f6436c19a821902b100160038009000a00343608000801b0274035400b800e000400480050afa002c0664007800e04fc359800f0299001e003800d0246057403c81a3001e18240a6400fa35a0002006d31f0001001e003801b00060004004800b0e524c7c086807903464f6c01182a7005e1d2c023814710b216142cd801702d1001e0038001001204b40ba812701e601e436085510e0e0b1c0614007801a01fc394800100121054003817902ca1c1c01a86c10101001e20a8dd5045a1c1c0038096801b000400480030bd2003405f8ad901fa008404f87150bee) (ReplayFast.packedGroup 0 0xc0008009235a021a001c163024600bc09f800300161ae40ae40038e4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40784 : (runProg 6 (evenMask 217) (s40784,get4 s40784 0) p40784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h84 h90 h98 h104 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s40784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z638,(R (R Z4744 u48 48) u112 112),Z638,Z638⟩,⟨Z1485,(R (R Z5339 u90 90) u127 127),Z1485,Z1485⟩,⟨(R Z2426 u48 48),(R Z6555 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z180,Z3776,Z180,Z180⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4980 u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1790,(R (R Z5481 u48 48) u112 112),Z1790,Z1790⟩,⟨(R u52 Z2682 52),(R Z6997 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z334,(R Z4088 u107 107),Z334,Z334⟩,⟨Z1030,(R (R (R Z5095 u48 48) u84 84) u112 112),Z1030,Z1030⟩,⟨Z1930,(R (R Z5616 u96 96) u127 127),Z1930,Z1930⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7418 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,(R (R Z4343 u48 48) u112 112),Z514,Z514⟩,⟨Z1203,(R (R Z5195 u90 90) u96 96),Z1203,Z1203⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R (R Z5754 u48 48) u107 107) u112 112),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3412,(R Z7755 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z676 u30 30),(R (R (R Z4831 u48 48) u96 96) u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1566,(R Z5369 u90 90),Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R (R Z6840 u28 28) u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z854 65),Z5016,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1824 52),Z5521,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2757,Z7081,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4139 u84 84) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1074,(R (R Z5119 u84 84) u96 96),Z1074,Z1074⟩,⟨(R u7 Z1986 7),(R (R Z5642 u96 96) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7506,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z550,(R (R (R Z4444 u48 48) u96 96) u112 112),Z550,Z550⟩,⟨(R u121 Z1279 121),(R (R Z5251 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,(R (R Z5788 u124 124) u127 127),Z2246,Z2246⟩,⟨Z3447,(R (R Z7808 u98 98) u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z716 7),(R (R Z4905 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5391 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z6886,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨(R (R Z912 u84 84) u90 90),Z5043,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5551 u107 107),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2840,(R Z7192 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z430 65),Z4195,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1125 u118 118),(R (R (R Z5141 u48 48) u84 84) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2052 u48 48),(R (R Z5680 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3235 u64 64),(R Z7590 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z580,(R (R Z4563 u48 48) u112 112),Z580,Z580⟩,⟨Z1370,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1370,Z1370⟩,⟨Z2297,(R (R (R Z5821 u48 48) u112 112) u124 124),Z2297,Z2297⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3725,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z754,Z4933,Z754,Z754⟩,⟨Z1723,(R (R Z5424 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2658,Z6911,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),Z3976,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z966 u84 84),(R (R (R Z5066 u48 48) u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,(R Z5576 u127 127),Z1900,Z1900⟩,⟨(R u57 Z2939 57),(R Z7269 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z477,(R (R (R Z4285 u48 48) u90 90) u112 112),Z477,Z477⟩,⟨(R u71 Z1161 71),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R (R Z5723 u107 107) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,Z7704,Z3353,Z3353⟩⟩,⟨⟨Z598,(R (R Z4653 u48 48) u112 112),Z598,Z598⟩,⟨Z1390,(R Z5306 u127 127),Z1390,Z1390⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5846 u48 48) u112 112) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3608,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z647,(R (R Z4759 u84 84) u107 107),Z647,Z647⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5347 u90 90) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6774 u104 104),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z189,Z3795,Z189,Z189⟩,⟨(R u1 Z819 1),(R (R Z4990 u96 96) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1803,(R (R Z5489 u48 48) u112 112),Z1803,Z1803⟩,⟨(R (R u52 Z2691 52) u56 56),(R Z7022 u104 104),(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4095 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1049,(R (R Z5101 u84 84) u127 127),Z1049,Z1049⟩,⟨Z1942,(R Z5626 u96 96),Z1942,Z1942⟩,⟨Z3018,(R (R Z7445 u28 28) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z519,Z4383,Z519,Z519⟩,⟨(R u120 Z1212 120),(R Z5204 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2196,(R (R Z5768 u48 48) u112 112),Z2196,Z2196⟩,⟨Z3420,(R Z7763 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z683,Z4854,Z683,Z683⟩,⟨Z1578,(R Z5376 u90 90),Z1578,Z1578⟩,⟨(R u121 Z2550 121),Z6852,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z268,Z3835,Z268,Z268⟩,⟨Z869,(R Z5021 u107 107),Z869,Z869⟩,⟨(R u52 Z1828 52),Z5528,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7118 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4151 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1079,(R (R Z5123 u84 84) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7524 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,(R (R Z4486 u48 48) u112 112),Z557,Z557⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5261 u48 48) u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2258,(R (R (R Z5798 u48 48) u107 107) u112 112),Z2258,Z2258⟩,⟨Z3455,Z7822,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z723 7),(R Z4911 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z6890,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z296,Z3876,Z296,Z296⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5049 u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5558 u107 107) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2850 u56 56),(R Z7217 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z443,Z4223,Z443,Z443⟩,⟨Z1129,(R (R Z5147 u84 84) u127 127),Z1129,Z1129⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R (R Z5691 u48 48) u112 112) u124 124),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3321,(R Z7594 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z584,Z4572,Z584,Z584⟩,⟨Z1375,Z5288,Z1375,Z1375⟩,⟨Z2310,(R Z5826 u124 124),Z2310,Z2310⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3732,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z772,(R Z4942 u90 90),Z772,Z772⟩,⟨Z1732,(R (R Z5434 u96 96) u107 107),Z1732,Z1732⟩,⟨(R Z2662 u116 116),Z6926,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4012,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z971,(R (R Z5072 u84 84) u127 127),Z971,Z971⟩,⟨Z1908,(R Z5582 u124 124),Z1908,Z1908⟩,⟨(R u57 Z2944 57),(R Z7297 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4291 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,(R (R Z5733 u48 48) u112 112),Z2147,Z2147⟩,⟨Z3372,(R (R Z7736 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z4660 u48 48) u112 112),Z618,Z618⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5314 u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2356 62),(R Z5855 u124 124),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z652,Z4770,Z652,Z652⟩,⟨Z1553,(R Z5353 u90 90),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z194,Z3803,Z194,Z194⟩,⟨(R u1 Z827 1),Z5002,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1816 u107 107),Z5494,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2729,Z7056,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1056,(R (R (R Z5108 u48 48) u84 84) u112 112),Z1056,Z1056⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R Z5632 u48 48) u96 96) u112 112),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3022 57),(R Z7450 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z540,Z4399,Z540,Z540⟩,⟨(R u57 Z1239 57),(R (R Z5228 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R (R (R Z5773 u48 48) u112 112) u127 127),Z2210,Z2210⟩,⟨Z3427,(R (R Z7771 u98 98) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4869 u48 48) u107 107) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),(R (R Z5381 u90 90) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u52 Z2563 52),Z6865,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z272,Z3854,Z272,Z272⟩,⟨Z879,(R (R Z5027 u107 107) u124 124),Z879,Z879⟩,⟨(R u52 Z1832 52),(R Z5540 u124 124),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2780 62),(R Z7148 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1098 u30 30),(R Z5128 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5661 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3189 62),Z7535,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4523,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1341,(R Z5266 u124 124),Z1341,Z1341⟩,⟨(R Z2268 u48 48),(R (R Z5805 u107 107) u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3470,Z7831,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z739 71),(R (R Z4920 u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R Z5404 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u52 Z2623 52),Z6894,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3880,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z940,(R (R Z5057 u84 84) u90 90),Z940,Z940⟩,⟨Z1879,(R (R Z5566 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u120 Z2855 120),(R Z7251 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z456,Z4232,Z456,Z456⟩,⟨(R u7 Z1139 7),(R Z5151 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z5703 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,Z7612,Z3327,Z3327⟩⟩,⟨⟨Z588,(R (R Z4616 u107 107) u124 124),Z588,Z588⟩,⟨Z1379,(R (R Z5294 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2320,(R Z5833 u124 124),Z2320,Z2320⟩,Z3525⟩⟩,⟨⟨⟨Z158,Z3739,Z158,Z158⟩,⟨(R Z783 u48 48),(R Z4948 u90 90),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1738,(R (R Z5457 u48 48) u112 112),Z1738,Z1738⟩,⟨(R u52 Z2668 52),(R Z6949 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4036,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u52 Z977 52),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1920,(R Z5598 u96 96),Z1920,Z1920⟩,⟨(R u57 Z2948 57),(R Z7353 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4308 u90 90) u124 124),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u71 Z1175 71),(R (R Z5181 u84 84) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z5739,Z2157,Z2157⟩,⟨Z3378,(R (R Z7742 u28 28) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z625,(R (R (R Z4668 u48 48) u112 112) u124 124),Z625,Z625⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5322 u90 90),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2368 62),(R (R Z5862 u124 124) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z663,(R (R Z4806 u48 48) u112 112),Z663,Z663⟩,⟨Z1560,(R Z5365 u90 90),Z1560,Z1560⟩,⟨(R u57 Z2524 57),(R Z6813 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z847 65),Z5008,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R (R Z5508 u124 124) u127 127),Z1820,Z1820⟩,⟨Z2741,Z7070,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4128 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1067,(R (R Z5114 u84 84) u127 127),Z1067,Z1067⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3032 57),(R Z7465 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4416 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1248 57),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R Z5778 u127 127),Z2215,Z2215⟩,⟨Z3441,(R Z7790 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z707 7),(R (R Z4885 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5386 u90 90) u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u52 Z2573 52),Z6878,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z288,Z3861,Z288,Z288⟩,⟨Z887,(R (R Z5037 u48 48) u112 112),Z887,Z887⟩,⟨Z1836,Z5545,Z1836,Z1836⟩,⟨(R u62 Z2792 62),(R Z7158 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4176 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1105,(R Z5133 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z5668,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,(R Z7568 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z576,Z4532,Z576,Z576⟩,⟨(R Z1364 u28 28),Z5272,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R (R Z5816 u107 107) u124 124) u127 127),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z746 71),(R Z4928 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5413 u90 90) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6898,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z3884,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z954,(R Z5062 u84 84),Z954,Z954⟩,⟨Z1895,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1895,Z1895⟩,⟨(R Z2877 u127 127),Z7264,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z464,(R Z4271 u90 90),Z464,Z464⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z5713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,(R Z7643 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z592,Z4627,Z592,Z592⟩,⟨Z1386,(R Z5301 u124 124),Z1386,Z1386⟩,⟨Z2336,(R (R Z5839 u48 48) u112 112),Z2336,Z2336⟩,Z3534⟩⟩,⟨⟨⟨Z164,Z3754,Z164,Z164⟩,⟨(R Z806 u112 112),(R (R Z4959 u48 48) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1782,Z5467,Z1782,Z1782⟩,⟨(R u52 Z2675 52),(R Z6992 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4067,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u52 Z986 52),(R Z5088 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1924,(R (R Z5608 u96 96) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7364,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z500,Z4331,Z500,Z500⟩,⟨Z1187,(R (R Z5189 u84 84) u127 127),Z1187,Z1187⟩,⟨Z2162,(R Z5746 u127 127),Z2162,Z2162⟩,⟨Z3385,(R Z7750 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z631,(R Z4692 u127 127),Z631,Z631⟩,⟨(R Z1470 u30 30),(R Z5334 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,Z6031,Z2415,Z2415⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z641,Z4746,Z641,Z641⟩,⟨Z1487,(R (R Z5341 u90 90) u96 96),Z1487,Z1487⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6713,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z182,Z3778,Z182,Z182⟩,⟨Z811,(R (R (R Z4984 u48 48) u96 96) u112 112),Z811,Z811⟩,⟨Z1791,(R Z5486 u124 124),Z1791,Z1791⟩,⟨(R u52 Z2686 52),(R Z6998 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4092,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1032,(R Z5096 u84 84),Z1032,Z1032⟩,⟨Z1931,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7424 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z515,Z4347,Z515,Z515⟩,⟨(R Z1205 u56 56),(R Z5197 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5757 u107 107),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3413,(R Z7756 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z677 u30 30),(R (R Z4842 u48 48) u112 112),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1569,(R (R Z5371 u90 90) u124 124),Z1569,Z1569⟩,⟨(R u121 Z2544 121),(R Z6844 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R u65 Z856 65),Z5017,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,Z5522,Z1825,Z1825⟩,⟨Z2761,(R Z7085 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4140 u84 84) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1075,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z1075,Z1075⟩,⟨(R u7 Z1987 7),(R (R Z5645 u96 96) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7512 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z551,(R Z4446 u96 96),Z551,Z551⟩,⟨(R u121 Z1280 121),(R Z5257 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R (R (R Z5789 u48 48) u107 107) u112 112),Z2250,Z2250⟩,⟨Z3449,(R (R Z7811 u98 98) u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z719 7),(R Z4906 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5393 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6887,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z293,Z3873,Z293,Z293⟩,⟨(R Z913 u84 84),(R Z5045 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R Z5552 u48 48) u107 107) u112 112),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2842,(R Z7205 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),Z4199,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5142 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2053 u56 56),(R (R Z5687 u48 48) u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3317,(R Z7591 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z581,(R (R Z4564 u48 48) u112 112),Z581,Z581⟩,⟨Z1372,(R (R Z5283 u107 107) u124 124),Z1372,Z1372⟩,⟨Z2299,(R (R (R Z5822 u48 48) u112 112) u127 127),Z2299,Z2299⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3726,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z758,(R Z4935 u124 124),Z758,Z758⟩,⟨Z1724,Z5425,Z1724,Z1724⟩,⟨Z2659,(R Z6912 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),(R Z3978 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z967 u84 84),(R Z5067 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z5577,Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R Z7278 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z479,(R (R (R Z4286 u48 48) u90 90) u112 112),Z479,Z479⟩,⟨(R u71 Z1163 71),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),(R (R Z5725 u48 48) u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3355,(R (R Z7733 u28 28) u98 98),Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R Z4655 u48 48) u112 112),Z599,Z599⟩,⟨Z1391,(R Z5308 u124 124),Z1391,Z1391⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5848 u48 48) u112 112) u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3609,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z649,(R (R (R Z4761 u48 48) u84 84) u112 112),Z649,Z649⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5348 u90 90) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6779,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3799,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u1 Z821 1),(R (R Z4995 u48 48) u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1813 u107 107),(R (R Z5490 u48 48) u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,Z7031,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4096 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1051,(R (R Z5102 u84 84) u96 96),Z1051,Z1051⟩,⟨Z1943,(R Z5628 u96 96),Z1943,Z1943⟩,⟨(R u57 Z3019 57),(R Z7447 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z522,Z4384,Z522,Z522⟩,⟨(R u120 Z1224 120),(R (R Z5206 u90 90) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,(R (R Z5769 u48 48) u112 112),Z2198,Z2198⟩,⟨Z3422,(R Z7765 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z689,(R Z4857 u124 124),Z689,Z689⟩,⟨Z1579,(R Z5377 u90 90),Z1579,Z1579⟩,⟨(R u121 Z2551 121),(R (R Z6858 u98 98) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z3837,Z269,Z269⟩,⟨Z873,(R (R (R Z5022 u48 48) u107 107) u112 112),Z873,Z873⟩,⟨Z1829,(R (R Z5535 u48 48) u112 112),Z1829,Z1829⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7128 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4159 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1082,(R (R (R Z5125 u84 84) u96 96) u124 124),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z5656 u48 48) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7526 u28 28) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z559,Z4498,Z559,Z559⟩,⟨(R (R Z1311 u28 28) u30 30),Z5262,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2262,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),Z2262,Z2262⟩,⟨Z3456,(R Z7823 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z725 7),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z297,Z3877,Z297,Z297⟩,⟨Z917,(R Z5052 u124 124),Z917,Z917⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5559 u48 48) u112 112),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2851,(R Z7238 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z450,(R (R Z4225 u48 48) u112 112),Z450,Z450⟩,⟨(R u7 Z1132 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R (R Z5692 u48 48) u112 112) u127 127),Z2083,Z2083⟩,⟨Z3322,(R Z7596 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z585,Z4576,Z585,Z585⟩,⟨Z1376,(R Z5291 u127 127),Z1376,Z1376⟩,⟨Z2313,(R Z5827 u127 127),Z2313,Z2313⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z779,(R (R (R Z4945 u48 48) u90 90) u112 112),Z779,Z779⟩,⟨Z1734,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1734,Z1734⟩,⟨(R Z2663 u116 116),Z6934,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4020,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z973,(R (R Z5073 u84 84) u90 90),Z973,Z973⟩,⟨Z1911,(R Z5583 u127 127),Z1911,Z1911⟩,⟨(R u57 Z2945 57),Z7301,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4292 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2149,(R (R Z5734 u48 48) u112 112),Z2149,Z2149⟩,⟨Z3373,(R Z7737 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z620,(R (R (R Z4665 u48 48) u112 112) u124 124),Z620,Z620⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5315 u90 90),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2358 62),(R Z5856 u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z653,(R (R Z4777 u48 48) u112 112),Z653,Z653⟩,⟨Z1554,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z6796 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z5005 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),Z5495,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,Z7062,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z343 7),Z4108,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1058,(R Z5109 u84 84),Z1058,Z1058⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z5633 u48 48) u96 96) u112 112),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u57 Z3029 57),(R Z7452 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4400,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u57 Z1242 57),Z5229,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z5774,Z2212,Z2212⟩,⟨Z3428,(R Z7772 u98 98),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z4876 u48 48) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5382 u90 90) u107 107),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u52 Z2564 52),Z6866,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z285,Z3858,Z285,Z285⟩,⟨Z882,(R (R Z5029 u48 48) u112 112),Z882,Z882⟩,⟨Z1833,(R Z5541 u127 127),Z1833,Z1833⟩,⟨(R u62 Z2781 62),(R Z7149 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4168 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1101 u30 30),(R (R Z5129 u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2018 71),(R Z5662 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3191 62),(R Z7547 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4527 u48 48) u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1353,(R Z5267 u127 127),Z1353,Z1353⟩,⟨Z2283,(R (R Z5806 u107 107) u127 127),Z2283,Z2283⟩,⟨Z3471,Z7837,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z740 71),(R Z4921 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R Z5406 u90 90) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,Z6895,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z305 7),Z3881,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z941,(R Z5058 u84 84),Z941,Z941⟩,⟨Z1885,(R (R Z5567 u48 48) u112 112),Z1885,Z1885⟩,⟨(R u120 Z2857 120),(R Z7253 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z459,(R Z4255 u90 90),Z459,Z459⟩,⟨(R u7 Z1141 7),(R Z5153 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R (R Z5710 u48 48) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,Z7615,Z3328,Z3328⟩⟩,⟨⟨Z589,(R (R Z4619 u107 107) u127 127),Z589,Z589⟩,⟨Z1381,(R (R (R Z5296 u48 48) u112 112) u124 124),Z1381,Z1381⟩,⟨Z2321,(R Z5834 u127 127),Z2321,Z2321⟩,Z3527⟩⟩,⟨⟨⟨Z161,Z3741,Z161,Z161⟩,⟨Z785,(R (R Z4950 u90 90) u124 124),Z785,Z785⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨(R u52 Z2669 52),Z6953,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4052 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u52 Z980 52),(R (R Z5082 u84 84) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1921,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1921,Z1921⟩,⟨(R u121 Z2955 121),(R (R Z7354 u28 28) u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,(R (R Z4311 u90 90) u127 127),Z493,Z493⟩,⟨Z1182,(R (R Z5182 u84 84) u127 127),Z1182,Z1182⟩,⟨Z2159,(R Z5741 u124 124),Z2159,Z2159⟩,⟨Z3380,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z626,(R (R (R Z4669 u48 48) u112 112) u127 127),Z626,Z626⟩,⟨Z1447,(R (R Z5327 u90 90) u96 96),Z1447,Z1447⟩,⟨Z2401,(R (R Z5868 u124 124) u127 127),Z2401,Z2401⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z665,(R (R Z4819 u48 48) u112 112),Z665,Z665⟩,⟨Z1562,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1562,Z1562⟩,⟨(R u121 Z2535 121),(R Z6824 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z849 65),(R Z5010 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1821 52),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2743,(R Z7072 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z363 71),(R Z4131 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1070,(R (R Z5115 u84 84) u96 96),Z1070,Z1070⟩,⟨Z1977,(R Z5638 u96 96),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z7490,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,(R Z4419 u127 127),Z546,Z546⟩,⟨(R u121 Z1274 121),(R Z5241 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z5779,Z2242,Z2242⟩,⟨Z3443,Z7795,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R u7 Z710 7),(R (R (R Z4887 u48 48) u112 112) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R (R (R Z5388 u90 90) u107 107) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u52 Z2576 52),Z6880,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,⟨Z897,(R (R Z5038 u48 48) u112 112),Z897,Z897⟩,⟨(R u52 Z1837 52),Z5547,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2825,(R Z7163 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4187 u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1108,(R (R Z5136 u84 84) u124 124),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z5670 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3232 u64 64),(R Z7578 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z577,Z4536,Z577,Z577⟩,⟨(R Z1365 u28 28),Z5273,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z5817 u48 48) u112 112),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z748 71),(R (R Z4930 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z5414 u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z6900,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),Z3885,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z958,(R Z5063 u84 84),Z958,Z958⟩,⟨Z1897,Z5572,Z1897,Z1897⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z7266 u98 98),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨Z467,(R Z4275 u90 90),Z467,Z467⟩,⟨(R u7 Z1148 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5715 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,(R Z7648 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z593,(R (R Z4650 u48 48) u112 112),Z593,Z593⟩,⟨Z1387,(R Z5302 u127 127),Z1387,Z1387⟩,⟨Z2339,(R (R (R Z5841 u48 48) u112 112) u124 124),Z2339,Z2339⟩,Z3545⟩⟩,⟨⟨⟨Z165,Z3756,Z165,Z165⟩,⟨(R (R Z807 u96 96) u112 112),Z4960,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1787,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1787,Z1787⟩,⟨(R u52 Z2676 52),(R (R Z6993 u28 28) u98 98),(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4079,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u52 Z989 52),(R (R Z5089 u84 84) u96 96),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1925,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R Z7401 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z503,Z4332,Z503,Z503⟩,⟨Z1193,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1193,Z1193⟩,⟨Z2166,(R Z5748 u124 124),Z2166,Z2166⟩,⟨Z3386,(R Z7751 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z632,Z4696,Z632,Z632⟩,⟨(R Z1471 u30 30),(R Z5335 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2418,(R Z6363 u28 28),Z2418,Z2418⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z644,(R Z4753 u84 84),Z644,Z644⟩,⟨Z1490,(R (R (R (R Z5345 u48 48) u90 90) u96 96) u112 112),Z1490,Z1490⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6738 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z185,Z3780,Z185,Z185⟩,⟨(R u1 Z814 1),(R Z4985 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5487 u127 127),Z1794,Z1794⟩,⟨(R (R u52 Z2689 52) u56 56),(R Z7012 u98 98),(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4093 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1044,(R Z5097 u84 84),Z1044,Z1044⟩,⟨Z1936,(R (R Z5619 u96 96) u107 107),Z1936,Z1936⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7434 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z517,(R Z4367 u127 127),Z517,Z517⟩,⟨(R Z1206 u56 56),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R Z5761 u48 48) u112 112),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3415,(R (R Z7759 u28 28) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z679,Z4843,Z679,Z679⟩,⟨Z1571,(R (R Z5372 u90 90) u127 127),Z1571,Z1571⟩,⟨(R u121 Z2547 121),(R Z6845 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z265,Z3830,Z265,Z265⟩,⟨Z859,(R Z5019 u124 124),Z859,Z859⟩,⟨(R u52 Z1826 52),(R Z5523 u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2764,Z7091,Z2764,Z2764⟩⟩,⟨⟨Z387,(R Z4147 u84 84),Z387,Z387⟩,⟨Z1076,(R (R Z5121 u84 84) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R (R Z5646 u96 96) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7516,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z553,(R Z4448 u96 96),Z553,Z553⟩,⟨(R Z1282 u90 90),Z5258,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2252,(R (R (R Z5796 u48 48) u107 107) u112 112),Z2252,Z2252⟩,⟨Z3451,(R Z7812 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z720 7),(R (R Z4908 u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R (R Z5397 u48 48) u90 90) u112 112),Z1659,Z1659⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6888,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩⟩,⟨⟨Z294,Z3874,Z294,Z294⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5046 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5553 u107 107),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2843,(R Z7210 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z436,Z4211,Z436,Z436⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5144 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5688 u48 48) u112 112),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3318,(R (R Z7592 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z582,Z4567,Z582,Z582⟩,⟨Z1373,(R (R Z5285 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2300,Z5823,Z2300,Z2300⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3727,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z761,(R Z4936 u127 127),Z761,Z761⟩,⟨Z1726,Z5426,Z1726,Z1726⟩,⟨(R Z2660 u116 116),Z6920,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3988 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z968 u84 84),(R Z5069 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1903,(R Z5579 u124 124),Z1903,Z1903⟩,⟨(R u57 Z2941 57),Z7287,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z481,(R (R (R Z4287 u48 48) u90 90) u112 112),Z481,Z481⟩,⟨(R u71 Z1165 71),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5728,Z2136,Z2136⟩,⟨Z3357,(R Z7734 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z609,(R (R Z4658 u48 48) u112 112),Z609,Z609⟩,⟨Z1392,(R Z5309 u127 127),Z1392,Z1392⟩,⟨(R Z2347 u125 125),(R (R (R Z5849 u48 48) u112 112) u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3610,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z650,(R Z4762 u84 84),Z650,Z650⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5350 u90 90) u96 96) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6783 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3800,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R (R (R Z5492 u48 48) u112 112) u124 124),Z1814,Z1814⟩,⟨Z2722,(R Z7043 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z340 7),Z4099,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1053,(R Z5103 u84 84),Z1053,Z1053⟩,⟨Z1945,(R (R Z5630 u96 96) u124 124),Z1945,Z1945⟩,⟨(R u57 Z3020 57),(R (R Z7448 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z525,Z4391,Z525,Z525⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5215 u48 48) u112 112),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2202,(R (R Z5770 u48 48) u112 112),Z2202,Z2202⟩,⟨Z3424,(R Z7767 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z700 u110 110),(R (R Z4861 u48 48) u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1590,(R Z5378 u90 90),Z1590,Z1590⟩,⟨Z2560,(R Z6859 u98 98),Z2560,Z2560⟩⟩,⟨⟨Z270,Z3840,Z270,Z270⟩,⟨Z875,(R Z5023 u107 107),Z875,Z875⟩,⟨(R u52 Z1830 52),Z5536,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7133 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1088,(R (R (R Z5126 u84 84) u96 96) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5657,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3181 62),(R Z7527 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z561,(R Z4506 u124 124),Z561,Z561⟩,⟨(R Z1312 u28 28),Z5263,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2264 u48 48),(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3458,(R Z7824 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z733 71),(R Z4915 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1669 1),(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u52 Z2619 52),Z6892,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3878,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z926,(R Z5053 u127 127),Z926,Z926⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨(R u120 Z2852 120),(R Z7248 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z452,(R (R Z4227 u48 48) u112 112),Z452,Z452⟩,⟨(R u7 Z1135 7),(R Z5149 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5696 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,Z7599,Z3323,Z3323⟩⟩,⟨⟨Z586,(R Z4587 u127 127),Z586,Z586⟩,⟨Z1377,(R (R Z5292 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2316,Z5828,Z2316,Z2316⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z780 u48 48),(R Z4946 u90 90),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1735,(R Z5438 u96 96),Z1735,Z1735⟩,⟨(R Z2664 u116 116),(R Z6936 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4028,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u52 Z974 52),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1914,(R (R Z5586 u124 124) u127 127),Z1914,Z1914⟩,⟨(R u57 Z2946 57),(R Z7310 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4294 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u71 Z1172 71),(R Z5178 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R (R Z5736 u48 48) u112 112) u124 124),Z2151,Z2151⟩,⟨Z3375,(R Z7738 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z621,(R (R (R Z4666 u48 48) u112 112) u124 124),Z621,Z621⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z5320 u48 48) u90 90) u112 112),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2365 62),(R Z5858 u124 124),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z654,(R (R (R Z4792 u48 48) u90 90) u112 112),Z654,Z654⟩,⟨Z1557,(R Z5357 u90 90),Z1557,Z1557⟩,⟨(R u57 Z2516 57),Z6807,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z843 65),Z5006,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5498 u127 127),Z1818,Z1818⟩,⟨Z2735,Z7064,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),(R Z4124 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1060,(R Z5111 u84 84),Z1060,Z1060⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z5634 u48 48) u96 96) u112 112),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3030 57),Z7460,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4404,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u57 Z1244 57),Z5230,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2213,Z5775,Z2213,Z2213⟩,⟨Z3430,(R Z7773 u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4883 u48 48) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2570,(R Z6874 u104 104),Z2570,Z2570⟩⟩,⟨⟨Z286,Z3859,Z286,Z286⟩,⟨Z884,Z5030,Z884,Z884⟩,⟨(R u52 Z1834 52),Z5543,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 Z2789 62),(R Z7151 u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4170 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5131 u48 48) u84 84) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2019 71),(R (R Z5665 u48 48) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7561,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4528 u48 48) u112 112),Z573,Z573⟩,⟨Z1358,(R (R Z5270 u48 48) u112 112),Z1358,Z1358⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z5809 u107 107) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3472,(R Z7843 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z742 71),Z4926,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5407 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z6896 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3882,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z942,(R Z5059 u84 84),Z942,Z942⟩,⟨Z1893,(R (R Z5568 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u120 Z2858 120),(R Z7256 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z461,(R Z4259 u90 90),Z461,Z461⟩,⟨(R u7 Z1143 7),(R (R Z5155 u84 84) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z5711,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,Z7622,Z3333,Z3333⟩⟩,⟨⟨Z590,(R (R Z4623 u48 48) u112 112),Z590,Z590⟩,⟨Z1384,(R (R (R Z5297 u48 48) u112 112) u127 127),Z1384,Z1384⟩,⟨Z2332,(R (R Z5837 u124 124) u127 127),Z2332,Z2332⟩,Z3528⟩⟩,⟨⟨⟨Z162,Z3752,Z162,Z162⟩,⟨Z795,(R (R Z4951 u90 90) u127 127),Z795,Z795⟩,⟨Z1773,(R Z5462 u124 124),Z1773,Z1773⟩,⟨(R u52 Z2670 52),Z6955,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4055,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z982,(R (R (R Z5086 u84 84) u90 90) u124 124),Z982,Z982⟩,⟨Z1922,(R Z5602 u96 96),Z1922,Z1922⟩,⟨(R u121 Z2956 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z496,(R (R Z4312 u90 90) u127 127),Z496,Z496⟩,⟨Z1183,(R (R Z5185 u84 84) u124 124),Z1183,Z1183⟩,⟨Z2160,(R Z5742 u127 127),Z2160,Z2160⟩,⟨Z3382,(R (R Z7744 u28 28) u98 98),Z3382,Z3382⟩⟩,⟨⟨Z628,Z4676,Z628,Z628⟩,⟨Z1461,(R Z5328 u90 90),Z1461,Z1461⟩,⟨Z2412,(R (R Z5871 u124 124) u127 127),Z2412,Z2412⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z667,Z4821,Z667,Z667⟩,⟨Z1563,(R Z5367 u90 90),Z1563,Z1563⟩,⟨(R u121 Z2538 121),(R Z6829 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3822,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z851 65),(R (R Z5014 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5516 u96 96),Z1822,Z1822⟩,⟨Z2744,Z7076,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z365 71),(R Z4135 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1072,(R (R Z5116 u84 84) u96 96),Z1072,Z1072⟩,⟨(R u7 Z1981 7),(R Z5639 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7491 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z547,(R (R (R Z4442 u48 48) u96 96) u112 112),Z547,Z547⟩,⟨(R u121 Z1276 121),(R (R Z5245 u96 96) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z5784 u124 124),Z2244,Z2244⟩,⟨Z3445,(R (R Z7798 u98 98) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z713 7),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1614,Z1614⟩,⟨Z2579,Z6884,Z2579,Z2579⟩⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,⟨Z909,(R (R (R Z5040 u48 48) u112 112) u124 124),Z909,Z909⟩,⟨(R u52 Z1838 52),(R Z5549 u124 124),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2836,Z7167,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4188 u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1114,(R Z5138 u84 84),Z1114,Z1114⟩,⟨(R Z2024 u104 104),(R (R (R Z5673 u48 48) u107 107) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3233 u64 64),(R Z7588 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z578,(R (R Z4561 u48 48) u112 112),Z578,Z578⟩,⟨Z1368,(R Z5275 u124 124),Z1368,Z1368⟩,⟨Z2295,(R (R Z5818 u48 48) u112 112),Z2295,Z2295⟩,Z3500⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3719,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u71 Z749 71),Z4931,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1718,(R (R (R Z5417 u90 90) u124 124) u127 127),Z1718,Z1718⟩,⟨Z2656,(R Z6907 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z961,(R (R Z5064 u84 84) u107 107),Z961,Z961⟩,⟨Z1898,Z5573,Z1898,Z1898⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z7267 u98 98) u104 104),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z470,(R Z4276 u90 90),Z470,Z470⟩,⟨(R u7 Z1149 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z5716 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7649 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z595,(R (R Z4651 u48 48) u112 112),Z595,Z595⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5842 u48 48) u112 112) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3546⟩⟩,⟨⟨⟨Z166,Z3757,Z166,Z166⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z4972 u48 48) u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1788,(R Z5475 u107 107),Z1788,Z1788⟩,⟨(R u52 Z2680 52),(R Z6995 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4080,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R Z5091 u84 84),Z1023,Z1023⟩,⟨Z1927,(R Z5611 u96 96),Z1927,Z1927⟩,⟨(R u121 Z2963 121),Z7407,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z509,(R Z4335 u107 107),Z509,Z509⟩,⟨Z1196,(R Z5193 u90 90),Z1196,Z1196⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z5749 u127 127),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3388,(R Z7753 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z635,(R Z4708 u127 127),Z635,Z635⟩,⟨(R Z1472 u30 30),(R Z5336 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2423 u48 48),(R Z6409 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z646,(R Z4754 u84 84),Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5346 u90 90) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6754 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3794,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u1 Z817 1),(R (R Z4989 u96 96) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R (R Z5488 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u52 Z2690 52),(R Z7013 u98 98),(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4094 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,(R Z5098 u84 84),Z1046,Z1046⟩,⟨Z1937,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7444 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z518,Z4379,Z518,Z518⟩,⟨(R Z1207 u56 56),(R Z5202 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2194,Z5762,Z2194,Z2194⟩,⟨Z3417,(R (R Z7760 u28 28) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z680,(R (R Z4852 u48 48) u112 112),Z680,Z680⟩,⟨Z1574,(R (R (R Z5375 u48 48) u90 90) u112 112),Z1574,Z1574⟩,⟨(R u121 Z2548 121),(R Z6847 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3833,Z267,Z267⟩,⟨Z864,(R Z5020 u127 127),Z864,Z864⟩,⟨Z1827,Z5526,Z1827,Z1827⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7097 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4148 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1077,(R (R Z5122 u84 84) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z5648 u96 96) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7522 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z555,(R Z4452 u96 96),Z555,Z555⟩,⟨Z1296,Z5260,Z1296,Z1296⟩,⟨Z2256,(R (R (R Z5797 u48 48) u107 107) u112 112),Z2256,Z2256⟩,⟨Z3452,(R Z7814 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z722 7),(R Z4910 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6889,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z295,Z3875,Z295,Z295⟩,⟨(R Z915 u90 90),Z5047,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5557 u107 107) u124 124),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2848 u56 56),Z7211,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z440,Z4215,Z440,Z440⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5146 u84 84) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5689 u48 48) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3319,(R Z7593 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z583,Z4568,Z583,Z583⟩,⟨Z1374,Z5286,Z1374,Z1374⟩,⟨Z2304,Z5824,Z2304,Z2304⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3729,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z770,(R Z4941 u90 90),Z770,Z770⟩,⟨Z1729,(R Z5429 u124 124),Z1729,Z1729⟩,⟨(R Z2661 u116 116),(R Z6922 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4008,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z969,(R (R Z5071 u84 84) u124 124),Z969,Z969⟩,⟨Z1905,(R Z5580 u127 127),Z1905,Z1905⟩,⟨(R u57 Z2943 57),Z7295,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z484,(R (R (R Z4288 u48 48) u90 90) u112 112),Z484,Z484⟩,⟨(R u71 Z1167 71),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,(R (R Z5732 u48 48) u112 112),Z2141,Z2141⟩,⟨Z3359,(R Z7735 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z615,(R (R Z4659 u48 48) u112 112),Z615,Z615⟩,⟨Z1393,(R (R Z5312 u124 124) u127 127),Z1393,Z1393⟩,⟨(R u62 Z2354 62),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z651,(R (R Z4766 u84 84) u124 124),Z651,Z651⟩,⟨(R Z1499 u125 125),(R (R (R Z5351 u90 90) u96 96) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z6793,Z2507,Z2507⟩⟩,⟨⟨(R Z192 u84 84),Z3801,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u1 Z825 1),Z4998,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u107 107),(R (R (R Z5493 u48 48) u112 112) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2723,Z7052,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1054,(R (R Z5106 u84 84) u107 107),Z1054,Z1054⟩,⟨Z1949,(R (R Z5631 u96 96) u127 127),Z1949,Z1949⟩,⟨(R u57 Z3021 57),(R Z7449 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z531,(R (R Z4395 u48 48) u112 112),Z531,Z531⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨Z2207,(R (R (R Z5772 u48 48) u112 112) u124 124),Z2207,Z2207⟩,⟨Z3425,(R Z7770 u98 98),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z701 u94 94) u110 110),Z4863,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1591,(R (R Z5380 u90 90) u124 124),Z1591,Z1591⟩,⟨(R u52 Z2561 52),(R Z6864 u104 104),(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨Z271,Z3841,Z271,Z271⟩,⟨Z877,(R Z5025 u107 107),Z877,Z877⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨(R u62 Z2777 62),(R Z7137 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1097 u30 30),(R Z5127 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),Z5659,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3182 62),(R Z7528 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z564,Z4515,Z564,Z564⟩,⟨(R (R Z1314 u28 28) u30 30),Z5264,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2266,(R Z5803 u107 107),Z2266,Z2266⟩,⟨Z3469,Z7827,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z736 71),(R Z4917 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5403 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2620 52),(R Z6893 u98 98),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z303 7),Z3879,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z938,(R (R Z5056 u124 124) u127 127),Z938,Z938⟩,⟨Z1874,(R Z5565 u127 127),Z1874,Z1874⟩,⟨(R u120 Z2854 120),(R (R Z7249 u28 28) u98 98),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z453,Z4231,Z453,Z453⟩,⟨(R u7 Z1137 7),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5700 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z7604,Z3326,Z3326⟩⟩,⟨⟨Z587,(R (R Z4613 u107 107) u124 124),Z587,Z587⟩,⟨Z1378,(R (R Z5293 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2318,(R Z5831 u127 127),Z2318,Z2318⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨(R Z782 u48 48),(R Z4947 u90 90),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1736,(R (R Z5441 u96 96) u124 124),Z1736,Z1736⟩,⟨Z2665,Z6940,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),Z4032,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z976,(R (R Z5077 u84 84) u90 90),Z976,Z976⟩,⟨Z1919,(R Z5592 u96 96),Z1919,Z1919⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4300 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u71 Z1174 71),(R Z5179 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2154,(R (R (R Z5737 u48 48) u112 112) u127 127),Z2154,Z2154⟩,⟨Z3376,(R Z7740 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z623,(R (R (R Z4667 u48 48) u112 112) u124 124),Z623,Z623⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5321 u90 90),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u62 Z2367 62),(R Z5859 u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z657,(R Z4794 u90 90),Z657,Z657⟩,⟨Z1559,(R Z5363 u90 90),Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z6808 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z845 65),Z5007,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5502 u127 127),Z1819,Z1819⟩,⟨Z2740,Z7067,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4127 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1064,(R (R Z5113 u84 84) u124 124),Z1064,Z1064⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7464 u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4407,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u57 Z1245 57),(R Z5233 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2214,(R Z5777 u124 124),Z2214,Z2214⟩,⟨Z3437,(R Z7787 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z705,(R (R Z4884 u48 48) u112 112),Z705,Z705⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5384 u90 90) u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u52 Z2572 52),(R Z6875 u104 104),(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨Z885,(R (R Z5036 u48 48) u112 112),Z885,Z885⟩,⟨(R u52 Z1835 52),(R (R Z5544 u48 48) u112 112),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u62 Z2790 62),Z7157,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4172 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1103,(R Z5132 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z5666,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3228,Z7563,Z3228,Z3228⟩⟩,⟨⟨Z574,Z4531,Z574,Z574⟩,⟨(R Z1363 u28 28),Z5271,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z5812 u107 107) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3475,(R Z7845 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z745 71),Z4927,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R Z5411 u90 90) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6897,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z3883,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z943,(R (R Z5060 u84 84) u96 96),Z943,Z943⟩,⟨Z1894,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1894,Z1894⟩,⟨Z2863,Z7259,Z2863,Z2863⟩⟩,⟨⟨Z462,(R Z4266 u90 90),Z462,Z462⟩,⟨(R u7 Z1145 7),(R (R Z5156 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),Z5712,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3337,Z7631,Z3337,Z3337⟩⟩,⟨⟨Z591,(R (R Z4624 u48 48) u112 112),Z591,Z591⟩,⟨Z1385,Z5299,Z1385,Z1385⟩,⟨Z2334,(R (R Z5838 u48 48) u112 112),Z2334,Z2334⟩,Z3531⟩⟩,⟨⟨⟨Z163,Z3753,Z163,Z163⟩,⟨(R Z805 u96 96),Z4955,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1779,(R (R Z5466 u48 48) u112 112),Z1779,Z1779⟩,⟨(R u52 Z2674 52),(R Z6961 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4060 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u52 Z983 52),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1923,(R (R Z5606 u96 96) u124 124),Z1923,Z1923⟩,⟨(R u121 Z2957 121),(R Z7358 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,Z4315,Z499,Z499⟩,⟨Z1184,(R (R Z5186 u84 84) u127 127),Z1184,Z1184⟩,⟨Z2161,Z5743,Z2161,Z2161⟩,⟨Z3384,(R (R Z7745 u28 28) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z629,(R Z4691 u127 127),Z629,Z629⟩,⟨(R Z1469 u30 30),(R (R (R Z5333 u48 48) u90 90) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2413,Z6029,Z2413,Z2413⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z675 u30 30),(R Z4824 u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1564,(R Z5368 u90 90),Z1564,Z1564⟩,⟨(R u121 Z2541 121),(R Z6839 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R (R Z5519 u96 96) u124 124),Z1823,Z1823⟩,⟨Z2745,Z7078,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z366 71),(R Z4136 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1073,(R (R (R Z5118 u84 84) u96 96) u107 107),Z1073,Z1073⟩,⟨(R u7 Z1984 7),(R (R Z5641 u96 96) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7502 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,(R (R (R Z4443 u48 48) u96 96) u112 112),Z548,Z548⟩,⟨(R u121 Z1277 121),(R (R Z5246 u96 96) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5785 u127 127),Z2245,Z2245⟩,⟨Z3446,(R Z7804 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z714 7),(R Z4904 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5390 u48 48) u90 90) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z6885,Z2585,Z2585⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5041 u48 48) u112 112) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,(R Z5550 u127 127),Z1853,Z1853⟩,⟨Z2839,Z7171,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z428 65),(R Z4191 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5139 u84 84) u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5674 u107 107),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R Z3234 u64 64),(R (R Z7589 u28 28) u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z579,(R (R Z4562 u48 48) u112 112),Z579,Z579⟩,⟨Z1369,(R Z5276 u127 127),Z1369,Z1369⟩,⟨Z2296,(R (R Z5819 u48 48) u112 112),Z2296,Z2296⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z751 71),Z4932,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,(R Z5418 u96 96),Z1720,Z1720⟩,⟨Z2657,(R Z6909 u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3947 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z964 u84 84),(R Z5065 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,(R Z5575 u124 124),Z1899,Z1899⟩,⟨(R u57 Z2938 57),(R Z7268 u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z473,(R Z4283 u90 90),Z473,Z473⟩,⟨(R u71 Z1158 71),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z7688 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z597,(R (R Z4652 u48 48) u112 112),Z597,Z597⟩,⟨Z1389,(R Z5305 u124 124),Z1389,Z1389⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5845 u48 48) u112 112) u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3547⟩⟩,⟨⟨⟨Z178,Z3763,Z178,Z178⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4977 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1789,(R (R Z5479 u107 107) u124 124),Z1789,Z1789⟩,⟨(R u52 Z2681 52),(R (R Z6996 u28 28) u104 104),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4084,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1025,(R Z5092 u84 84),Z1025,Z1025⟩,⟨Z1928,(R (R Z5615 u96 96) u124 124),Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7413 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z512,Z4339,Z512,Z512⟩,⟨Z1199,(R Z5194 u90 90),Z1199,Z1199⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5752 u124 124) u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3390,(R (R Z7754 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z637,(R (R Z4732 u124 124) u127 127),Z637,Z637⟩,⟨Z1484,(R (R Z5338 u90 90) u124 124),Z1484,Z1484⟩,⟨(R Z2425 u48 48),(R Z6411 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40784 ok40784)
