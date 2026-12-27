import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25421 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105562445381696) (lf 7305793455477668479024) (lf 155653)) (node (lf 90068884532267569981440010) (lf 8633995046589074866204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 8265060184905422045248) (lf 14027448519) (lf 14027448519)) (node (lf 1827007) (lf 1044957168468213768) (lf 1827007) (lf 1827007))) (node (node (lf 80999653353768227677749252) (lf 131950724382822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 112155958018088) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510272537) (lf 8855392030659290234956) (lf 6510272537) (lf 6510272537)) (node (lf 3309887) (lf 5903633724897170210836) (lf 3309887) (lf 3309887))) (node (node (lf 84022336846697872777953286) (lf 102262634922008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047702576) (lf 8855337969871575646252) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025212113) (lf 1080989262411497558) (lf 123710025212113) (lf 123710025212113)) (node (lf 3441021) (lf 7305703369191469744150) (lf 3441021) (lf 3441021))) (node (node (lf 14966579351) (lf 918820090991149084) (lf 14966579351) (lf 14966579351)) (node (lf 4899512329) (lf 125351037157430) (lf 4899512329) (lf 4899512329)) (node (lf 7315693645) (lf 6051162634893771505672) (lf 7315693645) (lf 7315693645)) (node (lf 9328836648) (lf 1044943975939096608) (lf 9328836648) (lf 9328836648)))) (node (node (node (lf 1597587) (lf 112159514869836) (lf 130857454469230) (lf 1597587)) (node (lf 26941055131661) (lf 85769960734748) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 1008911877701107776) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293449) (lf 7305586270103599759372) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 85767678558232) (lf 1302667) (lf 1302667)) (node (lf 3691405331) (lf 125351037157416) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825608357357961290) (lf 1008918474770874444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391835) (lf 7010483405318030360596) (lf 3391835) (lf 3391835))) (node (node (lf 85231410240267290920763402) (lf 1053952271081603096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 954857687056285740) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 8855464099248444571744) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9060139032) (lf 6272613645666841002010) (lf 9060139032) (lf 9060139032))) (node (node (lf 123708011454609) (lf 8633850931400998748188) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829040083011) (lf 8043645209526441345082) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929839) (lf 6124994647185017716744) (lf 62129856929839) (lf 62129856929839)) (node (lf 918828891312324652) (lf 127555698196516) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 11074183301) (lf 116557293224020) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 837764092583575592) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 8634031099575349706824) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293463) (lf 7453205258689818394636) (lf 3293463) (lf 3293463))) (node (node (lf 5436219409) (lf 125351036780568) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 900814488306368556) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869853) (lf 116556286312532) (lf 6241869853) (lf 6241869853)) (node (lf 3424615) (lf 6125012669280108625942) (lf 3424615) (lf 3424615))) (node (node (lf 33537319477275) (lf 1053958868151468056) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747322053) (lf 8855491092258906521644) (lf 117111747322053) (lf 117111747322053)) (node (lf 1612349146650951718) (lf 720658411603361814) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 128652189450264) (lf 7453232287984164061210) (lf 128652189450264) (lf 128652189450264))) (node (node (lf 55528357404707) (lf 837755298369716252) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921869) (lf 8265096210403906191418) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 1044923083607244808) (lf 132507192107185) (lf 132507192107185)) (node (lf 109960223064118) (lf 1044931881713664038) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 109960357789828) (lf 1053962168901124186) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702695) (lf 102260353220648) (lf 11879702695) (lf 11879702695)) (node (lf 14765695172) (lf 8855446071655795523656) (lf 14765695172) (lf 14765695172)) (node (lf 3309867) (lf 828759097855049740) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 94566053412888) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8855274919476792344620) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 8855491114249139077204) (lf 14832738461) (lf 14832738461)) (node (lf 3391859) (lf 6493992586751244533782) (lf 3391859) (lf 3391859))) (node (node (lf 990879889489035404) (lf 1053965465221333016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 1053952271081603126) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245291) (lf 855775196920397862) (lf 131407546245291) (lf 131407546245291)) (node (lf 1008892087498440732) (lf 1044925284241145888) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 88858040197222780681601030) (lf 8855301932278463594524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 8855419042361449857082) (lf 121510062301325) (lf 121510062301325)) (node (lf 958565) (lf 7674638242969750470664) (lf 958565) (lf 958565)) (node (lf 1008908580172857402) (lf 7231916403891613597738) (lf 1008908580172857402) (lf 1008908580172857402))))) (node (node (node (node (lf 1106053) (lf 981894675969933319) (lf 1044949474571059248) (lf 1106053)) (node (lf 129205167038635) (lf 8043735265026314502172) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 8043735284817523802176) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139))) (node (node (lf 112711552966797) (lf 128651921129578) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 1053954470104891432) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510256201) (lf 112157031841868) (lf 6510256201) (lf 6510256201)) (node (lf 3440961) (lf 828744804740546580) (lf 3440961) (lf 3440961))) (node (node (lf 86871553228934) (lf 105558888153112) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389105) (lf 8265060173910305767468) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095056) (lf 128650914381910) (lf 123709958095056) (lf 123709958095056)) (node (lf 3383707) (lf 999900282413105174) (lf 3383707) (lf 3383707))) (node (node (lf 35736342732825) (lf 85768752398364) (lf 35736342732825) (lf 35736342732825)) (node (lf 128106595147913) (lf 119854821228598) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726117) (lf 7305541231908302716936) (lf 15906726117) (lf 15906726117)) (node (lf 123154631229480) (lf 1044926384021225508) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 1409359877) (lf 1026932874555457612) (lf 7453376426261984362564) (lf 1409359877)) (node (lf 59926403964941) (lf 8855419025868775440412) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595529) (lf 1080969471739166784) (lf 132505178595529) (lf 132505178595529)) (node (lf 3260685) (lf 6051225687487578062860) (lf 3260685) (lf 3260685))) (node (node (lf 1433735) (lf 85768752300056) (lf 1433735) (lf 1433735)) (node (lf 1507492) (lf 8053768232) (lf 1507492) (lf 1507492)) (node (lf 122610379350171) (lf 1053954470105104460) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 6272640663966070390804) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 112155958018072) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734143692867) (lf 1053936877918928940) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474179749) (lf 1053965466160939104) (lf 128108474179749) (lf 128108474179749)) (node (lf 109960223064088) (lf 7305631313796454940698) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 8265006124671624773776) (lf 864776894657511452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410282221763) (lf 900822185827434554) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090799) (lf 7305586267904576503816) (lf 132507192090799) (lf 132507192090799)) (node (lf 981879286095626284) (lf 1044949473765752868) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 73735) (lf 125353386082390) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 94563771711528) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8855446076609772716176) (lf 1026930672914841672) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3440925) (lf 1044925282898968588) (lf 3440925) (lf 3440925))) (node (node (lf 14026940557) (lf 94561624227864) (lf 14026940557) (lf 14026940557)) (node (lf 94905178115550791936065562) (lf 1080958476085542956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820749) (lf 8634058127770183745620) (lf 6241820749) (lf 6241820749)) (node (lf 3391851) (lf 7010456384819777716246) (lf 3391851) (lf 3391851))) (node (node (lf 85837127663781805736280084) (lf 123151745466392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111478853765) (lf 954865381221548086) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957033566408) (lf 765696606900404250) (lf 131957033566408) (lf 131957033566408)) (node (lf 9329115160) (lf 828755800259641370) (lf 9329115160) (lf 9329115160))) (node (node (lf 55528357404677) (lf 837755299443458076) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535388872717) (lf 8855392020763685584954) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856689) (lf 7305649318299359805448) (lf 132507057856689) (lf 132507057856689)) (node (lf 119856096297014) (lf 936849888703545382) (lf 119856096297014) (lf 119856096297014)))) (node (node (node (lf 352267) (lf 1026943869671735392) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 1080966172666970152) (lf 12819226795) (lf 12819226795)) (node (lf 120960574849172) (lf 8855464086054305038408) (lf 120960574849172) (lf 120960574849172)) (node (lf 3522861) (lf 882806691430170636) (lf 3522861) (lf 3522861))) (node (node (lf 83418980732527781374738436) (lf 5771804696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576148511) (lf 864785692227010604) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195727) (lf 1026940568519524438) (lf 123710025195727) (lf 123710025195727)) (node (lf 3252619) (lf 6272640665065582018582) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 1053967664244621336) (lf 6375612447) (lf 6375612447)) (node (lf 109964519030918) (lf 981896874993221686) (lf 109964519030918) (lf 109964519030918)) (node (lf 130857723322538) (lf 127554489901094) (lf 130857723322538) (lf 130857723322538)) (node (lf 1053928084040663068) (lf 1044926383752790048) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 95668720124038) (lf 8043681221830785957916) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854109071898132676) (lf 1008908579166224442) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007707) (lf 936849886690279432) (lf 1007707) (lf 1007707)) (node (lf 1053944576715079738) (lf 936849888971980842) (lf 1053944576715079738) (lf 1053944576715079738))))) (node (node (node (node (lf 1597573) (lf 1026930675263766600) (lf 127556503666756) (lf 1597573)) (node (lf 6862972516324592599178) (lf 8634031075386093895708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 1008911876090413120) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 5682272791614206427148) (lf 3350935) (lf 3350935))) (node (node (lf 7527046286980976582794) (lf 85764591550488) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 981901273039798312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704851481) (lf 981896875798642764) (lf 5704851481) (lf 5704851481)) (node (lf 3211591) (lf 5903651739295679725588) (lf 3211591) (lf 3211591))) (node (node (lf 18143619768329) (lf 1053947873035026456) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624272048) (lf 8855355984270085161004) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709823778976) (lf 8634085152666482901082) (lf 123709823778976) (lf 123709823778976)) (node (lf 9328574471) (lf 7453367393773962166294) (lf 9328574471) (lf 9328574471))) (node (node (lf 87045020344130017658339344) (lf 7379472334386467536924) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 936859236700815496) (lf 1053967664244621366) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177933) (lf 6124985639985762959368) (lf 16175177933) (lf 16175177933)) (node (lf 128652189450280) (lf 7453250307880231714852) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 4630618117) (lf 112159515148364) (lf 8781541999571487998020) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 8634085118581622439964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724066449) (lf 8412634141893413404744) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211535) (lf 828747003226963980) (lf 3211535) (lf 3211535))) (node (node (lf 1695919) (lf 102258474024984) (lf 1695919) (lf 1695919)) (node (lf 34638307680279) (lf 1053965465221333032) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060556427418) (lf 1053954471044661324) (lf 122060556427418) (lf 122060556427418)) (node (lf 3375461) (lf 7010528441314304147476) (lf 3375461) (lf 3375461))) (node (node (lf 6862900449933387776138) (lf 1053954470104891416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042054213) (lf 1008900881376870444) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558718357668) (lf 1053967665184194660) (lf 127558718357668) (lf 127558718357668)) (node (lf 9060401176) (lf 828752501724708890) (lf 9060401176) (lf 9060401176))) (node (node (lf 2885984291) (lf 85767678771228) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 8855337977568157040698) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943791) (lf 5903651732698609958920) (lf 16040943791) (lf 16040943791)) (node (lf 1026915282369413164) (lf 7010528451209908797478) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1122439) (lf 128652189450326) (lf 1122439) (lf 1122439)) (node (lf 1062946280693858444) (lf 112155286749224) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151123) (lf 8265123239698251857992) (lf 5839151123) (lf 5839151123)) (node (lf 3244321) (lf 7305658327697637818380) (lf 3244321) (lf 3244321))) (node (node (lf 11879587985) (lf 918828887084204056) (lf 11879587985) (lf 11879587985)) (node (lf 104466155389082) (lf 7527109346167288709164) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853205) (lf 1008922871609426004) (lf 14832853205) (lf 14832853205)) (node (lf 3539307) (lf 1044919786011836438) (lf 3539307) (lf 3539307))) (node (node (lf 88521223397525) (lf 131948912230424) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 105558888153142) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 792721503602212896) (lf 1925227) (lf 1925227)) (node (lf 85771235541020) (lf 1044928582373425178) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 125905692565667) (lf 7379562406379015110684) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323595) (lf 1026922976333447226) (lf 130306155323595) (lf 130306155323595)) (node (lf 1085498367919587504) (lf 7305658325498614562824) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 128652189450294) (lf 7674737338654227218470) (lf 128652189450294) (lf 128652189450294)))) (node (node (node (lf 1400971) (lf 1080987064931844192) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 105561169854504) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 1053952272021405768) (lf 47834326425623) (lf 47834326425623)) (node (lf 3424567) (lf 7453340366678639755276) (lf 3424567) (lf 3424567))) (node (node (lf 10537312389) (lf 128649974431768) (lf 10537312389) (lf 10537312389)) (node (lf 12953575611) (lf 864785694508711980) (lf 12953575611) (lf 12953575611)) (node (lf 15101321375) (lf 119854821228630) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 7453232285785140805654) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 8053899288) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 112158239719478) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 101166881923120) (lf 1941613) (lf 1941613)) (node (lf 9328574504) (lf 7305703374689027883040) (lf 9328574504) (lf 9328574504))) (node (node (lf 26940786647049) (lf 8855337961075482624028) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 1080966173204283450) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007677) (lf 8191237149027105013768) (lf 1007677) (lf 1007677)) (node (lf 918839886160166976) (lf 7674737340853250474026) (lf 918839886160166976) (lf 918839886160166976))))) (node (node (node (node (lf 1204363) (lf 109960223457352) (lf 936859785516154954) (lf 1204363)) (node (lf 8633913991695749628042) (lf 1008892084881113116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 8265123235300205346880) (lf 62128917192781) (lf 62128917192781)) (node (lf 3383707) (lf 6272568601973985820684) (lf 3383707) (lf 3383707))) (node (node (lf 1187975) (lf 864776894657298456) (lf 1187975) (lf 1187975)) (node (lf 1080969475564880016) (lf 1080980466318344232) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120967193) (lf 8412724216084984234060) (lf 8120967193) (lf 8120967193)) (node (lf 3424597) (lf 7010456383720266088468) (lf 3424597) (lf 3424597))) (node (node (lf 1677893641) (lf 109956934729752) (lf 1677893641) (lf 1677893641)) (node (lf 4765294659) (lf 8265096202707324796972) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1053962166686498906) (lf 1876069) (lf 1876069)) (node (lf 9060024344) (lf 8191246163922941165590) (lf 9060024344) (lf 9060024344))) (node (node (lf 123708011454623) (lf 8043555121041219354652) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044949476249731208) (lf 131949449314358) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906480301) (lf 7674512142180183867400) (lf 15906480301) (lf 15906480301)) (node (lf 94567328563244) (lf 7010555471708161441828) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 13221568645) (lf 1008922873824018516) (lf 1044946177512521798) (lf 13221568645)) (node (lf 97318390292621) (lf 1053928081826037788) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 954873077937373256) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227925) (lf 6272613637970259607564) (lf 3227925) (lf 3227925))) (node (node (lf 2214731789) (lf 116553870016536) (lf 2214731789) (lf 2214731789)) (node (lf 1396146124410372118) (lf 125352379449384) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1810525) (lf 1026937269984608340) (lf 1810525) (lf 1810525)) (node (lf 3506533) (lf 8191246162823429537812) (lf 3506533) (lf 3506533))) (node (node (lf 8043618172539877081226) (lf 981901273039798296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907571876035) (lf 8855464070661142249516) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 1080992561483350122) (lf 61029808136231) (lf 61029808136231)) (node (lf 123154631229464) (lf 6272640667264605274138) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 11476983971) (lf 7084387479601361141788) (lf 11476983971) (lf 11476983971)) (node (lf 8634058123378647646346) (lf 8855355991966666555450) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657386792662171728) (lf 7010456377123196321800) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 94567060668460) (lf 8781415882289246978086) (lf 94567060668460) (lf 94567060668460)))) (node (node (node (lf 79790579942186610048679940) (lf 9329115222) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243495) (lf 8053506088) (lf 4228243495) (lf 4228243495)) (node (lf 6241820741) (lf 8855419050058031251528) (lf 6241820741) (lf 6241820741)) (node (lf 3457321) (lf 828755799320117260) (lf 3457321) (lf 3457321))) (node (node (lf 1812127763) (lf 1008900880973791256) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 8264979109117012951084) (lf 4094124061) (lf 4094124061)) (node (lf 15101305037) (lf 8855464092651374805076) (lf 15101305037) (lf 15101305037)) (node (lf 3457393) (lf 7453205264187376533526) (lf 3457393) (lf 3457393))) (node (node (lf 720662262378037388) (lf 1053962166686400536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670170696942895236) (lf 981894675969933366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133265261609002) (lf 1071944680499691552) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 954848892238331932) (lf 7305793443383040573466) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 15369281669) (lf 8043645193033766928412) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871693) (lf 102262635151418) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007667) (lf 7674611221371986198536) (lf 1007667) (lf 1007667)) (node (lf 918836587893719098) (lf 1044957170481479718) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 42334217707533) (lf 1080989264223535204) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672361) (lf 109958008471592) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120885333) (lf 8265096220299510841420) (lf 8120885333) (lf 8120885333)) (node (lf 3440955) (lf 8191246158425383026700) (lf 3440955) (lf 3440955))) (node (node (lf 30238247673875) (lf 102260353220632) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819325087) (lf 8043681230626878980140) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 1080987063388209238) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 828755799991205910) (lf 3219847) (lf 3219847))) (node (node (lf 10671579287) (lf 774704900767809564) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 1026937269984591926) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 15570763899) (lf 7315742765) (lf 7315742765)) (node (lf 112159246352424) (lf 1044939577892519968) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 32438613270563) (lf 8043699236229295472668) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 8633977051981774651456) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 8191246156226359771144) (lf 1941725) (lf 1941725)) (node (lf 105562176798784) (lf 909828291610361904) (lf 105562176798784) (lf 105562176798784)))))) (node (node (node (node (node (lf 286725) (lf 918844284206678088) (lf 7674737344151785357360) (lf 286725)) (node (lf 96218878664867) (lf 8855355975473992138780) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966989007) (lf 8855355995265201438784) (lf 14966989007) (lf 14966989007)) (node (lf 16040845503) (lf 5534689831825006821388) (lf 16040845503) (lf 16040845503))) (node (node (lf 81000833945388945089052676) (lf 9060679782) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 981896874993221672) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885321) (lf 954875279242330188) (lf 8120885321) (lf 8120885321)) (node (lf 3350935) (lf 6124994653782087483412) (lf 3350935) (lf 3350935))) (node (node (lf 84023517438318590189256710) (lf 900825483422728216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187619047702560) (lf 900814491527741484) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123710025212065) (lf 125352379449430) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473789) (lf 1044931880639922198) (lf 3473789) (lf 3473789))) (node (node (lf 14966841503) (lf 954848888546983964) (lf 14966841503) (lf 14966841503)) (node (lf 5436416009) (lf 128649974693942) (lf 5436416009) (lf 5436416009)) (node (lf 7315693613) (lf 6272523563778688778248) (lf 7315693613) (lf 7315693613)) (node (lf 119855827861544) (lf 6272640672762163413028) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 1597603) (lf 981896878281670732) (lf 7305793463174249873470) (lf 1597603)) (node (lf 33538124898341) (lf 8265123215508996046876) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858317001) (lf 1026926276210622528) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178765) (lf 7453160222693544607756) (lf 3178765) (lf 3178765))) (node (node (lf 1433739) (lf 981870486713761816) (lf 1433739) (lf 1433739)) (node (lf 3959840803) (lf 6845808680) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357961242) (lf 8634103159368411021388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440987) (lf 7305631310497920057364) (lf 3440987) (lf 3440987))) (node (node (lf 85232590957989897410068490) (lf 1080973869248479256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 111063963566275) (lf 981879282807259180) (lf 111063963566275) (lf 111063963566275)) (node (lf 13134604257418382180388) (lf 1026943868396666976) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 9328574488) (lf 6493974574551758274586) (lf 9328574488) (lf 9328574488))) (node (node (lf 864779649745649808) (lf 8855211860285916020764) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829979623499) (lf 8412580091001303466042) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 6272568599774962565128) (lf 62129856897103) (lf 62129856897103)) (node (lf 954857688331354156) (lf 7305766427282834440228) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 13221666949) (lf 116557561659476) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 900814488306286632) (lf 130304007577765) (lf 130304007577765)) (node (lf 8855378520966094717072) (lf 954873080219074632) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162395) (lf 6272631652368769122316) (lf 3162395) (lf 3162395))) (node (node (lf 9731940489) (lf 6845431832) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 918828887084285996) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 8265123246295321624660) (lf 6510321749) (lf 6510321749)) (node (lf 3457383) (lf 6272586621870053474326) (lf 3457383) (lf 3457383))) (node (node (lf 15944730714125) (lf 1080980466318344216) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 1053936878858616876) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388489) (lf 101165137092630) (lf 132506789388489) (lf 132506789388489)) (node (lf 131950455947288) (lf 7674593216869081333786) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 24741763391493) (lf 8043618171436002656284) (lf 24741763391493) (lf 24741763391493)) (node (lf 42336231399437) (lf 8412670162993851039802) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074417) (lf 6272631650169745866760) (lf 132507192074417) (lf 132507192074417)) (node (lf 112159514787894) (lf 882806693175001126) (lf 112159514787894) (lf 112159514787894)))) (node (node (node (lf 1138699) (lf 1080983766665396314) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 1008908577555300392) (lf 12819243183) (lf 12819243183)) (node (lf 14765695124) (lf 1008916275747618888) (lf 14765695124) (lf 14765695124)) (node (lf 3375405) (lf 7010555458514021908492) (lf 3375405) (lf 3375405))) (node (node (lf 46731190509587) (lf 105557411676184) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356244535) (lf 837764096744439852) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 1053958869091172436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424627) (lf 828752501456273430) (lf 3424627) (lf 3424627))) (node (node (lf 2214846491) (lf 1080987063388209176) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 109959216431158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307900137643) (lf 891803993939427366) (lf 130307900137643) (lf 130307900137643)) (node (lf 1008892087766876188) (lf 6272640670563140157472) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 95668720124038) (lf 864776898415689756) (lf 95668720124038) (lf 95668720124038)) (node (lf 130306155323533) (lf 981886981401952314) (lf 130306155323533) (lf 130306155323533)) (node (lf 958549) (lf 1044931879700398088) (lf 958549) (lf 958549)) (node (lf 1008908580441292858) (lf 7305703380186586021930) (lf 1008908580441292858) (lf 1008908580441292858))))) (node (node (node (node (lf 1138821) (lf 981894675969933323) (lf 891817192172601406) (lf 1138821)) (node (lf 129204361715875) (lf 8265096193911231774748) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 8265096213702441074752) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 6346382602072256233604) (lf 128652189565034) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 1080976068271767592) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967253) (lf 1080976068271849548) (lf 8120967253) (lf 8120967253)) (node (lf 3522881) (lf 7010438369321756573716) (lf 3522881) (lf 3522881))) (node (node (lf 18143619768341) (lf 981890277923356696) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389089) (lf 8412634126500250615852) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958095008) (lf 131949449314390) (lf 123709958095008) (lf 123709958095008)) (node (lf 85771235328007) (lf 127555698081814) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 53328528777241) (lf 85769960357916) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035269) (lf 1053965465221333046) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726093) (lf 7674476113383164837896) (lf 15906726093) (lf 15906726093)) (node (lf 125353654517800) (lf 6494019616045590200356) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 2483101701) (lf 112159515000908) (lf 7674737355146901635140) (lf 2483101701)) (node (lf 33538393350181) (lf 981870488727535644) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353743) (lf 918844280918343752) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 1695879) (lf 1053928081825431576) (lf 1695879) (lf 1695879)) (node (lf 1507476) (lf 1008926169741606952) (lf 1507476) (lf 1507476)) (node (lf 121510733373595) (lf 1080976068271980620) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440993) (lf 7305658332095684329492) (lf 3440993) (lf 3440993))) (node (node (lf 120409073885339) (lf 981896874993221656) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505150531) (lf 94566053756972) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307497435301) (lf 1080987063925211232) (lf 130307497435301) (lf 130307497435301)) (node (lf 112159246352408) (lf 6125057707475405668378) (lf 112159246352408) (lf 112159246352408))) (node (node (lf 1008911880453079184) (lf 900805692213346332) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314784459) (lf 8043681238323460374586) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 7674521149379438624776) (lf 16175194319) (lf 16175194319)) (node (lf 1008900883591462956) (lf 1044957170347261988) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 188423) (lf 125353654517846) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 1008900880973791272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 1053952271081717832) (lf 5839167571) (lf 5839167571)) (node (lf 3490077) (lf 6272640659568023879692) (lf 3490077) (lf 3490077))) (node (node (lf 10805715081) (lf 837764092583575576) (lf 10805715081) (lf 10805715081)) (node (lf 105015911211163) (lf 94566053494828) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 8855419056655101018196) (lf 6241820701) (lf 6241820701)) (node (lf 3441003) (lf 7305604289999667413014) (lf 3441003) (lf 3441003))) (node (node (lf 85837127663781805736280076) (lf 125351037157400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571875973) (lf 102260353220662) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638233288) (lf 101165405528090) (lf 15638233288) (lf 15638233288)) (node (lf 85770966990876) (lf 7010528444612839030810) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 88255274378863047984037892) (lf 8633913981795782049820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939107644646129676) (lf 954865383637680186) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057660081) (lf 1044925282630533128) (lf 132507057660081) (lf 132507057660081)) (node (lf 123154362794038) (lf 127555698212902) (lf 123154362794038) (lf 123154362794038)))) (node (node (node (lf 614411) (lf 123154362843232) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 102262634922024) (lf 16040452267) (lf 16040452267)) (node (lf 6376054855) (lf 1026930674257133640) (lf 6376054855) (lf 6376054855)) (node (lf 3309873) (lf 909828289194442764) (lf 3309873) (lf 3309873))) (node (node (lf 10182981044251920580612) (lf 119852807667736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 96111964126363120197550110) (lf 8412580083304722071596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 119853613269078) (lf 15101321435) (lf 15101321435)) (node (lf 3375481) (lf 6494001593950499291158) (lf 3375481) (lf 3375481))) (node (node (lf 2080595991) (lf 1080989262411497496) (lf 2080595991) (lf 2080595991)) (node (lf 113263121064070) (lf 1008918473160097846) (lf 113263121064070) (lf 113263121064070)) (node (lf 1071986469458493610) (lf 1071947979034574886) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 1080949681804935196) (lf 6494019613846566944800) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 26940786663461) (lf 8265042150715703230492) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 1026922977675739194) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007675) (lf 127555697967112) (lf 1007675) (lf 1007675)) (node (lf 1080966174479351866) (lf 127555698245674) (lf 1080966174479351866) (lf 1080966174479351866))))) (node (node (node (node (lf 1204359) (lf 109960223309896) (lf 936857586492899398) (lf 1204359)) (node (lf 8633859947400709554314) (lf 8855392004271011168284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 1026926274868330560) (lf 62128917192783) (lf 62128917192783)) (node (lf 3449251) (lf 5903633720499123699724) (lf 3449251) (lf 3449251))) (node (node (lf 7527046286980775231620) (lf 774704900767711256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 1008922871206674472) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120868889) (lf 8634058123372137234508) (lf 8120868889) (lf 8120868889)) (node (lf 3490125) (lf 6125012668180596998164) (lf 3490125) (lf 3490125))) (node (node (lf 2214797335) (lf 105561169854488) (lf 2214797335) (lf 2214797335)) (node (lf 106115624272032) (lf 918828890037256236) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913040483) (lf 1008926171352268890) (lf 6913040483) (lf 6913040483)) (node (lf 123154362793995) (lf 7674728322658879438870) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 87046200935750735069642768) (lf 7527046286976412385308) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8560226109437932765320) (lf 125352379449398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177901) (lf 828743704423596040) (lf 16175177901) (lf 16175177901)) (node (lf 131950724382760) (lf 1044928583044513828) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 9463472261) (lf 116557292945492) (lf 7674755369545411149892) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 8855446047466539712540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353741) (lf 8633995070778330677320) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244303) (lf 7010456379322219577356) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574581133446) (lf 105557411561496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 1080987063388209192) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 1080976068808933452) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391845) (lf 7305703368091958116372) (lf 3391845) (lf 3391845))) (node (node (lf 8043492070650799079562) (lf 1080976068271767576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042086981) (lf 8855446056262632734764) (lf 55531042086981) (lf 55531042086981)) (node (lf 129757741613220) (lf 1080989262948466788) (lf 129757741613220) (lf 129757741613220)) (node (lf 119855827861528) (lf 7010501423015074758682) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 2886000675) (lf 981870486713974812) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 900822188109135930) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317913600174) (lf 6051225685288554807304) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 1053936879865249836) (lf 7453250308979743342630) (lf 1053936879865249836) (lf 1053936879865249836)))) (node (node (node (lf 1237127) (lf 131950455947350) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 116553870131240) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 8412697192288196706376) (lf 6107586579) (lf 6107586579)) (node (lf 3277089) (lf 7453232280287582666764) (lf 3277089) (lf 3277089))) (node (node (lf 14027071633) (lf 954857684640038936) (lf 14027071633) (lf 14027071633)) (node (lf 12550750362) (lf 7822257251347178405932) (lf 12550750362) (lf 12550750362)) (node (lf 14832853197) (lf 8634085149367948017748) (lf 14832853197) (lf 14832853197)) (node (lf 3285391) (lf 6272613643467817746454) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 8053768216) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 105561169854518) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076801099) (lf 936836691678330912) (lf 61030076801099) (lf 61030076801099)) (node (lf 837755301926486044) (lf 8781415875692177211418) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 15369281699) (lf 7527136358968959959068) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 102261427191866) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085498367919390896) (lf 1044926382142177288) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 131950724382774) (lf 1044943976341749798) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 1663115) (lf 123154362990688) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 954873077803057192) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1080973869785677896) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522871) (lf 1044939576550342668) (lf 3522871) (lf 3522871))) (node (node (lf 14295474325) (lf 8053506072) (lf 14295474325) (lf 14295474325)) (node (lf 12953575599) (lf 7527172396562072010796) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 1026943867054456918) (lf 14967070927) (lf 14967070927)) (node (lf 3473785) (lf 8191102048734865047574) (lf 3473785) (lf 3473785))) (node (node (lf 10805829783) (lf 1080992560946429976) (lf 10805829783) (lf 10805829783)) (node (lf 4899528773) (lf 116554004594742) (lf 4899528773) (lf 4899528773)) (node (lf 7584194667) (lf 127555160940592) (lf 7584194667) (lf 7584194667)) (node (lf 102263909990440) (lf 891813892027105312) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 1333091880732508196) (lf 900805695434719260) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8707854109071898083468) (lf 900825484362317888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 892989) (lf 1044942874816839688) (lf 892989) (lf 892989)) (node (lf 954868683179196480) (lf 855785096081817648) (lf 954868683179196480) (lf 954868683179196480))))) (node (node (node (node (lf 1335435) (lf 109960491892808) (lf 127556906319946) (lf 1335435)) (node (lf 1417261) (lf 1026906483659030556) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 981890279936835648) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 6493929530858903093260) (lf 3178761) (lf 3178761))) (node (node (lf 1302673) (lf 900805692213133336) (lf 1302673) (lf 1302673)) (node (lf 1080969475564863632) (lf 116556286296104) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8120770585) (lf 1008918473562914892) (lf 8120770585) (lf 8120770585)) (node (lf 3473749) (lf 7305604288900155785236) (lf 3473749) (lf 3473749))) (node (node (lf 2214797321) (lf 981894675969933336) (lf 2214797321) (lf 2214797321)) (node (lf 5570601027) (lf 8412670155297269645356) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426180) (lf 119854821326938) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 9328459800) (lf 1044943975268007958) (lf 9328459800) (lf 9328459800))) (node (node (lf 106113677893777) (lf 8264916049926136627228) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 7379562422871689527354) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 8191020976244990836744) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 837764098019508268) (lf 7305703376888051138596) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 10000375941) (lf 1008922874092453972) (lf 8191291226307494019142) (lf 10000375941)) (node (lf 130304007577771) (lf 85769960865820) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178546321) (lf 8043735289215570313288) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162391) (lf 828750301761896460) (lf 3162391) (lf 3162391))) (node (node (lf 5435957261) (lf 5771690008) (lf 5435957261) (lf 5435957261)) (node (lf 1396149973036613654) (lf 8053899304) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 6510321755) (lf 116555078352980) (lf 6510321755) (lf 6510321755)) (node (lf 3539301) (lf 1044943975133790228) (lf 3539301) (lf 3539301))) (node (node (lf 1286173) (lf 1008922871206674456) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 1026915281094344748) (lf 117111747289283) (lf 117111747289283)) (node (lf 1612349146651181126) (lf 720652914045222924) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 125353386082328) (lf 828753601236353050) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 93469629776035) (lf 7379535384781250838556) (lf 93469629776035) (lf 93469629776035)) (node (lf 8634058124478159274122) (lf 918836586618650682) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171696) (lf 6272613635771236352008) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 94567329103916) (lf 828759099599880230) (lf 94567329103916) (lf 94567329103916)))) (node (node (node (lf 79791760533807327459983364) (lf 1008926172358901850) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 864793387331960872) (lf 7449468967) (lf 7449468967)) (node (lf 5704818709) (lf 981894677983346760) (lf 5704818709) (lf 5704818709)) (node (lf 3162411) (lf 7010528436916257636364) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 1026915279751708696) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 8412553061706957799468) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1026937271326900308) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1044923084546768918) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 119854821228568) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172895966150788) (lf 1008916274136809526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261412394) (lf 101166076616740) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 85770967367708) (lf 7674737332057157451802) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 1026915284114751620) (lf 8265006121918684200988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301381) (lf 8265123232001670463546) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 828759097586614280) (lf 811059) (lf 811059)) (node (lf 954865384912748602) (lf 1071984265803972646) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 24740957888517) (lf 125353386246244) (lf 24740957888517) (lf 24740957888517)) (node (lf 62126769446957) (lf 1053952271081603112) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167513) (lf 8412670172889455689804) (lf 5839167513) (lf 5839167513)) (node (lf 3473723) (lf 1044943974596919308) (lf 3473723) (lf 3473723))) (node (node (lf 30238650343447) (lf 981886979388424216) (lf 30238650343447) (lf 30238650343447)) (node (lf 864796144299262110) (lf 8412616112101741101100) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332689952801) (lf 123153356161110) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375485) (lf 7453250300183650320406) (lf 3375485) (lf 3375485))) (node (node (lf 12819095707) (lf 85765531172892) (lf 12819095707) (lf 12819095707)) (node (lf 4899528713) (lf 1080980466318344246) (lf 4899528713) (lf 4899528713)) (node (lf 7584194661) (lf 127556637384774) (lf 7584194661) (lf 7584194661)) (node (lf 112159514787880) (lf 7305793446681575456800) (lf 112159514787880) (lf 112159514787880))) (node (node (lf 58827831877675) (lf 8265060165114212745244) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 900825486644019264) (lf 7449731147) (lf 7449731147)) (node (lf 1933532) (lf 1044943974328483848) (lf 1933532) (lf 1933532)) (node (lf 1053947874981527616) (lf 936849889374634032) (lf 1053947874981527616) (lf 1053947874981527616)))))) (node (node (node (node (node (lf 286739) (lf 954873081225707592) (lf 8191246178216592326704) (lf 286739)) (node (lf 102816082665643) (lf 918820093944234012) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 918839885153534016) (lf 16040730831) (lf 16040730831)) (node (lf 15973728446) (lf 5682263784414951669772) (lf 15973728446) (lf 15973728446))) (node (node (lf 81000834017446539126980612) (lf 9329115238) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 1026932871938015272) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839069209) (lf 1008918473160179788) (lf 5839069209) (lf 5839069209)) (node (lf 3375425) (lf 6272568606372032331796) (lf 3375425) (lf 3375425))) (node (node (lf 10134634630) (lf 918839882200645656) (lf 10134634630) (lf 10134634630)) (node (lf 11806208975238779502624) (lf 7822338316140471222316) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025113761) (lf 131948912361558) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506557) (lf 891813891356016662) (lf 3506557) (lf 3506557))) (node (node (lf 1318945) (lf 85767678656540) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 8053768246) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 6493884492663606050824) (lf 7315497005) (lf 7315497005)) (node (lf 119856096297000) (lf 828753601907441700) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 7158066364012550996100) (lf 1008918475777507404) (lf 7674737351848366751806) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 8412697168098940895260) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 105561170165824) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195149) (lf 7674521151578461880332) (lf 3195149) (lf 3195149))) (node (node (lf 1695883) (lf 1008892084880637976) (lf 1695883) (lf 1695883)) (node (lf 3959840787) (lf 128649974693928) (lf 3959840787) (lf 3959840787)) (node (lf 104576584816600607743361050) (lf 8855464088253328293964) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3473755) (lf 7453205263087864905748) (lf 3473755) (lf 3473755))) (node (node (lf 102815008792731) (lf 109959216431128) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 1008900880974135340) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 1080987063388258400) (lf 130307766132933) (lf 130307766132933)) (node (lf 102263641554968) (lf 828750302701420570) (lf 102263641554968) (lf 102263641554968))) (node (node (lf 1008894837821505680) (lf 774704905868115996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979607107) (lf 864793391090106426) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194347) (lf 828744803935240200) (lf 16175194347) (lf 16175194347)) (node (lf 94567060389932) (lf 1044939578160955428) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 13221798021) (lf 119856096297046) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 918828887084204072) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855446076609906966672) (lf 981894675970048072) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3277083) (lf 6493992581253686394892) (lf 3277083) (lf 3277083))) (node (node (lf 10805715085) (lf 128649974317080) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 954857684640120876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321741) (lf 8412697198885266473044) (lf 6510321741) (lf 6510321741)) (node (lf 3539303) (lf 6493947550754970746902) (lf 3539303) (lf 3539303))) (node (node (lf 18143888187405) (lf 116556286296088) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342661) (lf 1080958476622889004) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957033566408) (lf 882787998591647766) (lf 131957033566408) (lf 131957033566408)) (node (lf 131950724382744) (lf 1044926383350136858) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 55528357437477) (lf 8264979100320919928860) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140421) (lf 954865382429720634) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507191877809) (lf 6493992579054663139336) (lf 132507191877809) (lf 132507191877809)) (node (lf 116557561364534) (lf 891813892429758502) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 106507) (lf 119856096542810) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 102261426962472) (lf 16040468655) (lf 16040468655)) (node (lf 14295793812) (lf 1026930673049174088) (lf 14295793812) (lf 14295793812)) (node (lf 3391789) (lf 7305703363693911605260) (lf 3391789) (lf 3391789))) (node (node (lf 46731190542357) (lf 109955995058200) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211743) (lf 7379562415175108132908) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 1080980466855444564) (lf 1826911) (lf 1826911)) (node (lf 3473779) (lf 7305649325995941199894) (lf 3473779) (lf 3473779))) (node (node (lf 2214846487) (lf 123153356161048) (lf 2214846487) (lf 2214846487)) (node (lf 113812943986883) (lf 954875276826345526) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407411765419) (lf 936839989810561062) (lf 131407411765419) (lf 131407411765419)) (node (lf 1026906486276390940) (lf 828753601639006240) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 11208507526) (lf 7527172387765978988572) (lf 11208507526) (lf 11208507526)) (node (lf 121509793800333) (lf 1008908577958264890) (lf 121509793800333) (lf 121509793800333)) (node (lf 25233924212) (lf 882806691161735176) (lf 25233924212) (lf 25233924212)) (node (lf 1026922978950807610) (lf 1044931881982099498) (lf 1026922978950807610) (lf 1026922978950807610))))) (node (node (node (node (lf 1204357) (lf 981894679258415176) (lf 909834889216999492) (lf 1204357)) (node (lf 129205167055019) (lf 8412670146501176623132) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 954868682172563520) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675))) (node (node (lf 7526974222789667537028) (lf 131950456012912) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 112158239719464) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510256153) (lf 112158239801420) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 7305586274501646270484) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 1008911876090232856) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691323553) (lf 918828888829296684) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 8412724223781565628506) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 85770966892555) (lf 1071957876451164182) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 53330676293661) (lf 6862963500321660567580) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035209) (lf 1080987063388209206) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 5534689829625983565832) (lf 15906726061) (lf 15906726061)) (node (lf 9328967720) (lf 7010528450110397169700) (lf 9328967720) (lf 9328967720)))) (node (node (node (lf 4630585349) (lf 1053954472319729740) (lf 8191246189211708604484) (lf 4630585349)) (node (lf 26941055082509) (lf 8412724189696705167388) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 8043699260418551283784) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326221) (lf 6272586616372495335436) (lf 3326221) (lf 3326221))) (node (node (lf 1433759) (lf 85769960259608) (lf 1433759) (lf 1433759)) (node (lf 1343636) (lf 119854821228584) (lf 1343636) (lf 1343636)) (node (lf 122610245001371) (lf 112158239932492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490145) (lf 6494019607249497178132) (lf 3490145) (lf 3490145))) (node (node (lf 120409073901723) (lf 1008918473160097816) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 8265123224305089069100) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757943210180) (lf 125352379465828) (lf 129757943210180) (lf 129757943210180)) (node (lf 116557292929048) (lf 6272631660065350516762) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 1008911880453062800) (lf 918820090991263772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410416439491) (lf 8265042167208377647162) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194287) (lf 8191029983444245594120) (lf 16175194287) (lf 16175194287)) (node (lf 1008900883859898412) (lf 6494019617145101828134) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 319495) (lf 9060532310) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 1080958476085461032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1080973869248593992) (lf 6107603027) (lf 6107603027)) (node (lf 3522845) (lf 6494001588452941152268) (lf 3522845) (lf 3522845))) (node (node (lf 11879456905) (lf 864785690750451736) (lf 11879456905) (lf 11879456905)) (node (lf 12752216234) (lf 7084387488397454164012) (lf 12752216234) (lf 12752216234)) (node (lf 6241755165) (lf 981901275053113428) (lf 6241755165) (lf 6241755165)) (node (lf 3457387) (lf 7453178242589612261398) (lf 3457387) (lf 3457387))) (node (node (lf 85837127663780156267462668) (lf 6845808664) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377247941) (lf 1008908577555300406) (lf 125908377247941) (lf 125908377247941)) (node (lf 16108036296) (lf 747685507328426016) (lf 16108036296) (lf 16108036296)) (node (lf 85771235426332) (lf 7453250302382673575962) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 10773348921001831055364) (lf 8855274910680699322396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 981886979388653626) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789224625) (lf 6272640657369000624136) (lf 132506789224625) (lf 132506789224625)) (node (lf 123154631229494) (lf 1044939578295173158) (lf 123154631229494) (lf 123154631229494)))) (node (node (node (lf 1155211) (lf 1053965467167572064) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 105558888153128) (lf 12819226791) (lf 12819226791)) (node (lf 6376054807) (lf 109959216676936) (lf 6376054807) (lf 6376054807)) (node (lf 3359031) (lf 936849886958714892) (lf 3359031) (lf 3359031))) (node (node (lf 10537312403) (lf 123151745204248) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405487) (lf 864785693300752428) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 1053962166686400598) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408249) (lf 828753600967917590) (lf 3408249) (lf 3408249))) (node (node (lf 4228112407) (lf 125352379449368) (lf 4228112407) (lf 4228112407)) (node (lf 113263053914246) (lf 1026932871938015286) (lf 113263053914246) (lf 113263053914246)) (node (lf 129758144315562) (lf 101166479269930) (lf 129758144315562) (lf 129758144315562)) (node (lf 85771236081692) (lf 7305676353091263610912) (lf 85771236081692) (lf 85771236081692))) (node (node (lf 22542605918217) (lf 8412616103305648078876) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 102262635282490) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007725) (lf 7305793433487435923464) (lf 1007725) (lf 1007725)) (node (lf 102263910498362) (lf 7453340383171314171946) (lf 102263910498362) (lf 102263910498362))))) (node (node (node (node (lf 1335431) (lf 1053952273028038728) (lf 999907981276201030) (lf 1335431)) (node (lf 8633913991695816810634) (lf 954848890963263516) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750395977) (lf 1053947873035206720) (lf 53331750395977) (lf 53331750395977)) (node (lf 3482023) (lf 6051207673089068548108) (lf 3482023) (lf 3482023))) (node (node (lf 81605370723245044590002182) (lf 85765531074584) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 116555078336552) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8120967241) (lf 8855419052257054507084) (lf 8120967241) (lf 8120967241)) (node (lf 3342673) (lf 6272586620770541846548) (lf 3342673) (lf 3342673))) (node (node (lf 1677910025) (lf 918844280247222296) (lf 1677910025) (lf 1677910025)) (node (lf 106115624206496) (lf 954857684774584364) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 8855464095949909688410) (lf 7181475939) (lf 7181475939)) (node (lf 85770966892568) (lf 7453376400973216923670) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 106113677910173) (lf 7822194192156302082076) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044945627757707400) (lf 8053899318) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 7231790284410349322248) (lf 15906676941) (lf 15906676941)) (node (lf 9060679720) (lf 8781415881189735350308) (lf 9060679720) (lf 9060679720)))) (node (node (node (lf 10000343173) (lf 116557561380948) (lf 1044949475913236548) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 1008892086491807772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085556881) (lf 8855355999663247949896) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223))) (node (node (lf 1187857) (lf 109955994943512) (lf 1187857) (lf 1187857)) (node (lf 1396149973036711974) (lf 123153356161064) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 120960977551514) (lf 981901273039814740) (lf 120960977551514) (lf 120960977551514)) (node (lf 3424613) (lf 7305793440084505690132) (lf 3424613) (lf 3424613))) (node (node (lf 8043618172539944263818) (lf 112158239719448) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926090784102505085681668) (lf 1008900882584829996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070777794724) (lf 128650914381926) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 119856096296984) (lf 7305649328194964455450) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 11208532131) (lf 1008892084880850972) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 8043699252721969889338) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 6125012661583527231496) (lf 1974385) (lf 1974385)) (node (lf 1053936880133685292) (lf 7674611237864660615206) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1368199) (lf 8053768199) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 5771804712) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 981894676775387208) (lf 1744981) (lf 1744981)) (node (lf 3195173) (lf 1044926382410612748) (lf 3195173) (lf 3195173))) (node (node (lf 14027202705) (lf 94563771711512) (lf 14027202705) (lf 14027202705)) (node (lf 4362575931) (lf 837764094462738476) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 8855446078252865290324) (lf 14832853149) (lf 14832853149)) (node (lf 3408241) (lf 828750302432985110) (lf 3408241) (lf 3408241))) (node (node (lf 88521223348365) (lf 1008926169741606936) (lf 88521223348365) (lf 88521223348365)) (node (lf 7822338331541218279556) (lf 918844280247222326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 127554087198752) (lf 61030076604459) (lf 61030076604459)) (node (lf 918820095219302428) (lf 828759098794573850) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 11611185285) (lf 7822284264148849655836) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849541) (lf 1053944574500323386) (lf 121509793849541) (lf 121509793849541)) (node (lf 1085497268139327664) (lf 6494019600652427411464) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 9060679734) (lf 1044946175365038118) (lf 9060679734) (lf 9060679734)))) (node (node (node (lf 1155085) (lf 123154631426144) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 981894675969933352) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 954875276960628812) (lf 6510272597) (lf 6510272597)) (node (lf 3359035) (lf 7305793435686459179020) (lf 3359035) (lf 3359035))) (node (node (lf 14295408773) (lf 900822184887795736) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 7822320301741961707564) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 123152148201558) (lf 14967070879) (lf 14967070879)) (node (lf 3539321) (lf 1044926383081701398) (lf 3539321) (lf 3539321))) (node (node (lf 12819112095) (lf 128650914381848) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 981901273039798326) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 127555160989744) (lf 7315742821) (lf 7315742821)) (node (lf 105562176487464) (lf 127555698163744) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 1333088032240467976) (lf 7822338307344378200092) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 8043681241621995257920) (lf 5436465227) (lf 5436465227)) (node (lf 761917) (lf 7453376393276635529224) (lf 761917) (lf 761917)) (node (lf 1008911878707740736) (lf 882806693846089776) (lf 1008911878707740736) (lf 1008911878707740736))))) (node (node (node (node (lf 1597579) (lf 954875280517398604) (lf 127557308973136) (lf 1597579)) (node (lf 26941055131685) (lf 85768752775196) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192721) (lf 8412724209487914467392) (lf 62128917192721) (lf 62128917192721)) (node (lf 3211529) (lf 828744804203675660) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 918820090991050776) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 119852807929896) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 8634085144969901506636) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490133) (lf 6272613642368306118676) (lf 3490133) (lf 3490133))) (node (node (lf 1269787) (lf 1008916274136809496) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 8634031084182186917932) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426148) (lf 1053962167626055770) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 94567060045848) (lf 7674755344256643710998) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 123705863938193) (lf 8412490002516081475612) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829174317131) (lf 7822284280641524072506) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 1044916486537379848) (lf 1957999) (lf 1957999)) (node (lf 864785695515344940) (lf 1044931881579446308) (lf 864785695515344940) (lf 864785695515344940)))) (node (node (node (lf 11074117765) (lf 1053958870366240852) (lf 1044949476047454278) (lf 11074117765)) (node (lf 95119232770189) (lf 1053928082765594652) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 8265096218100487585864) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227927) (lf 7010483400919983849484) (lf 3227927) (lf 3227927))) (node (node (lf 2214731785) (lf 119852807553048) (lf 2214731785) (lf 2214731785)) (node (lf 1573049) (lf 128650914381864) (lf 1573049) (lf 1573049)) (node (lf 6241869909) (lf 1053958868151484500) (lf 6241869909) (lf 6241869909)) (node (lf 3359079) (lf 5903651740395191353366) (lf 3359079) (lf 3359079))) (node (node (lf 18143888236565) (lf 1026937269984591896) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 1080958476085936172) (lf 125907840311491) (lf 125907840311491)) (node (lf 1612349146651181094) (lf 720652914447876108) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 9060532248) (lf 7231871359099246788634) (lf 9060532248) (lf 9060532248))) (node (node (lf 1351717) (lf 7527109337371195686940) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 954865381355978810) (lf 1679437) (lf 1679437)) (node (lf 1657386792527724592) (lf 828750301493461000) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 102263909990454) (lf 7305703377987562766374) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 79174032212100) (lf 1008926172627337306) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 918836583665713192) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 8412724213885960978504) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3244331) (lf 7231889365801174908940) (lf 3244331) (lf 3244331))) (node (node (lf 10403094675) (lf 1053936877918584856) (lf 10403094675) (lf 10403094675)) (node (lf 4362575901) (lf 837764095536480300) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1080980466318491732) (lf 14832804045) (lf 14832804045)) (node (lf 3539313) (lf 6125057705276382412822) (lf 3539313) (lf 3539313))) (node (node (lf 990879889489084556) (lf 1026943867054456856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167501956) (lf 1026930672914726966) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288167125515646877738) (lf 792724801734443046) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 85771235803164) (lf 6272631663363885400096) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 30239321546787) (lf 8412580074508629049372) (lf 30239321546787) (lf 30239321546787)) (node (lf 130306155323589) (lf 8412697184591615311930) (lf 130306155323589) (lf 130306155323589)) (node (lf 13651140117477859147826) (lf 7231916385199915925512) (lf 13651140117477859147826) (lf 13651140117477859147826)) (node (lf 102263641784378) (lf 828759099868315690) (lf 102263641784378) (lf 102263641784378)))) (node (node (node (lf 42334217674757) (lf 125353654681700) (lf 42334217674757) (lf 42334217674757)) (node (lf 35737416572945) (lf 109959216431144) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510272585) (lf 954875278034370636) (lf 6510272585) (lf 6510272585)) (node (lf 3506491) (lf 1044946173620207628) (lf 3506491) (lf 3506491))) (node (node (lf 47830836387863) (lf 1008908577555300376) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581121) (lf 900814490319781932) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 125351171489878) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391869) (lf 1044928582104989718) (lf 3391869) (lf 3391869))) (node (node (lf 14966579355) (lf 837755296490520604) (lf 14966579355) (lf 14966579355)) (node (lf 5436416069) (lf 116556286296118) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 130857453969518) (lf 7584194637) (lf 7584194637)) (node (lf 116557561364520) (lf 7453367399271520305184) (lf 116557561364520) (lf 116557561364520))) (node (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 918839882871832640) (lf 7449731143) (lf 7449731143)) (node (lf 1958111) (lf 8191291192222633558024) (lf 1958111) (lf 1958111)) (node (lf 1080969472745799744) (lf 127555698294832) (lf 1080969472745799744) (lf 1080969472745799744)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109960223178824) (lf 1044943977012838448) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 954848888681562140) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 954868679890862144) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 95118293082253) (lf 1080992562758418538) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 112157031759912) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120885273) (lf 1026932871938097228) (lf 8120885273) (lf 8120885273)) (node (lf 3408193) (lf 6493929535256949604372) (lf 3408193) (lf 3408193))) (node (node (lf 10604437638) (lf 954868679756480536) (lf 10604437638) (lf 10604437638)) (node (lf 1441187618913386528) (lf 8043699245025388494892) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709890896033) (lf 8053899350) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539325) (lf 936849887629803542) (lf 3539325) (lf 3539325))) (node (node (lf 35736342749213) (lf 1008892084880736284) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107132035271) (lf 1008926169741606966) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177963) (lf 7231754255613330292744) (lf 16175177963) (lf 16175177963)) (node (lf 123154362794024) (lf 7305658340891777351716) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 872488965) (lf 1008918476045942860) (lf 1044943977952362558) (lf 872488965)) (node (lf 33538124898317) (lf 981870487519576092) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573321) (lf 1053947873974894656) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244301) (lf 1044917586317459468) (lf 3244301) (lf 3244301))) (node (node (lf 1302663) (lf 1026906483658555416) (lf 1302663) (lf 1302663)) (node (lf 12416491669) (lf 131948912230440) (lf 12416491669) (lf 12416491669)) (node (lf 122610379350219) (lf 1026932873280389196) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490139) (lf 1044923084412551188) (lf 3490139) (lf 3490139))) (node (node (lf 102814874558611) (lf 954875276826345496) (lf 102814874558611) (lf 102814874558611)) (node (lf 42336097181763) (lf 1026915279752052780) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307766132901) (lf 123153356210272) (lf 130307766132901) (lf 130307766132901)) (node (lf 102263909990424) (lf 7010483408616565243930) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 1008911880453079196) (lf 837755296490635292) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 113813212455107) (lf 7822320309438543102010) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090831) (lf 7231799291609604079624) (lf 132507192090831) (lf 132507192090831)) (node (lf 94567328825388) (lf 7674737337554715590692) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1105927) (lf 123154362794070) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 954857684640038952) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906933904) (lf 1008916274136924232) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3375389) (lf 7010501415318493364236) (lf 3375389) (lf 3375389))) (node (node (lf 11879456909) (lf 8053391384) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 1008900880973873196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 981901273845153876) (lf 6510321693) (lf 6510321693)) (node (lf 3359083) (lf 828747003898052630) (lf 3359083) (lf 3359083))) (node (node (lf 51129505521677) (lf 119852807929880) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377215173) (lf 864793387331960886) (lf 125908377215173) (lf 125908377215173)) (node (lf 16108036324) (lf 909809595953266710) (lf 16108036324) (lf 16108036324)) (node (lf 9060679704) (lf 6494019610548032061466) (lf 9060679704) (lf 9060679704))) (node (node (lf 55528088969221) (lf 8412553052910864777244) (lf 55528088969221) (lf 55528088969221)) (node (lf 59928820162629) (lf 8634031091878768312378) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057856721) (lf 828752500516749320) (lf 132507057856721) (lf 132507057856721)) (node (lf 9060401206) (lf 909828290939273254) (lf 9060401206) (lf 9060401206)))) (node (node (node (lf 221195) (lf 1026943869403299936) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1053944574500093992) (lf 11745452199) (lf 11745452199)) (node (lf 120960574849172) (lf 8634103157169387765832) (lf 120960574849172) (lf 120960574849172)) (node (lf 3457325) (lf 1044931879968833548) (lf 3457325) (lf 3457325))) (node (node (lf 46731190509573) (lf 116553870131224) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576148527) (lf 7527136367765052981292) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 1008926169741606998) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539315) (lf 1044925283570057238) (lf 3539315) (lf 3539315))) (node (node (lf 4228128799) (lf 125351171489816) (lf 4228128799) (lf 4228128799)) (node (lf 927851487757353094) (lf 112155958018102) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857723322570) (lf 936839990213214246) (lf 130857723322570) (lf 130857723322570)) (node (lf 85771235934236) (lf 7305658338692754096160) (lf 85771235934236) (lf 85771235934236))) (node (node (lf 11678310534) (lf 900805693153017884) (lf 11678310534) (lf 11678310534)) (node (lf 130305886822541) (lf 8634085135074296856634) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007723) (lf 891813890416492552) (lf 1007723) (lf 1007723)) (node (lf 102263910350906) (lf 909828291207708714) (lf 102263910350906) (lf 102263910350906))))) (node (node (node (node (lf 1335429) (lf 1008916276754251848) (lf 936856486981271620) (lf 1335429)) (node (lf 129205167022243) (lf 954848889755303964) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 981890277923536960) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 7527046280383705464964) (lf 131950724448368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 116554004594728) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120868937) (lf 8412697194487219961932) (lf 8120868937) (lf 8120868937)) (node (lf 3178821) (lf 1044917586854330388) (lf 3178821) (lf 3178821))) (node (node (lf 1677910037) (lf 1026926274868150296) (lf 1677910037) (lf 1677910037)) (node (lf 106115288670369) (lf 8633995055385167888428) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709957996704) (lf 1008926170144309338) (lf 123709957996704) (lf 123709957996704)) (node (lf 9328459783) (lf 7305793441184017317910) (lf 9328459783) (lf 9328459783))) (node (node (lf 53330676293657) (lf 7084324429206577840156) (lf 53330676293657) (lf 53330676293657)) (node (lf 1044949476249747652) (lf 123153356161078) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175177957) (lf 5903624711100845686792) (lf 16175177957) (lf 16175177957)) (node (lf 128651921014824) (lf 7305676355290286866468) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 2483134469) (lf 1080976070084001868) (lf 1044943978355015748) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 1008892085283848220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178579145) (lf 8265060189303468556360) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162383) (lf 6493947545257412608012) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 94560953106456) (lf 1695903) (lf 1695903)) (node (lf 12349374612) (lf 123152148201512) (lf 12349374612) (lf 12349374612)) (node (lf 122060556427466) (lf 8855491109851092566092) (lf 122060556427466) (lf 122060556427466)) (node (lf 3514795) (lf 828755799856988180) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 1026932871938015256) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 981879284820557868) (lf 55530505183301) (lf 55530505183301)) (node (lf 129757943210148) (lf 8855491123045232099428) (lf 129757943210148) (lf 129757943210148)) (node (lf 116557561364504) (lf 6493992588950267789338) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 2617548835) (lf 954848888547098652) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 8412616119798322495546) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1044917586049024008) (lf 16040943823) (lf 16040943823)) (node (lf 1026915282100977708) (lf 828755801064947750) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 581639) (lf 128651921014870) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 94566053412904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 109959216545864) (lf 6107619411) (lf 6107619411)) (node (lf 3178785) (lf 828753600296828940) (lf 3178785) (lf 3178785))) (node (node (lf 14026940553) (lf 900814488306286616) (lf 14026940553) (lf 14026940553)) (node (lf 12752216218) (lf 7379535393577343860780) (lf 12752216218) (lf 12752216218)) (node (lf 15101305051) (lf 8412724220483030745172) (lf 15101305051) (lf 15101305051)) (node (lf 3506539) (lf 7674539171474529533974) (lf 3506539) (lf 3506539))) (node (node (lf 85837127663781805736230924) (lf 128649974693912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747289221) (lf 102262634922038) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957033566408) (lf 792721503199559712) (lf 131957033566408) (lf 131957033566408)) (node (lf 774704907143184412) (lf 7674611231267590848538) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 11611185315) (lf 837755300651417628) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301387) (lf 1008908577555529786) (lf 121510062301387) (lf 121510062301387)) (node (lf 1085498367919587536) (lf 828753600028393480) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 125353654517814) (lf 7305793449980110340134) (lf 125353654517814) (lf 125353654517814)))) (node (node (node (lf 1269899) (lf 1053965467436007520) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1008911876090232872) (lf 16040452263) (lf 16040452263)) (node (lf 5839052823) (lf 8855491107652069310536) (lf 5839052823) (lf 5839052823)) (node (lf 3408183) (lf 127555697999884) (lf 3408183) (lf 3408183))) (node (node (lf 14295408787) (lf 125351036895256) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405471) (lf 8855301941074556616748) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 1080983764853276758) (lf 15101321423) (lf 15101321423)) (node (lf 3424633) (lf 7305658333195195957270) (lf 3424633) (lf 3424633))) (node (node (lf 6375596055) (lf 128649974824984) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 1080976068271767606) (lf 1646665) (lf 1646665)) (node (lf 130857655943338) (lf 101166881873968) (lf 130857655943338) (lf 130857655943338)) (node (lf 94567060045864) (lf 828759099197227040) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 26940786663433) (lf 8633977032190565351452) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 1053944575440011322) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007709) (lf 7674728314962298044424) (lf 1007709) (lf 1007709)) (node (lf 900825487650652224) (lf 7305793452179133595690) (lf 900825487650652224) (lf 900825487650652224))))) (node (node (node (node (lf 1597575) (lf 1080973870792310856) (lf 127556637884486) (lf 1597575)) (node (lf 8633913990596238000266) (lf 981870486714236956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 105561170034752) (lf 62127843418185) (lf 62127843418185)) (node (lf 3547567) (lf 6124994649384040972300) (lf 3547567) (lf 3547567))) (node (node (lf 1187979) (lf 837755296490422296) (lf 1187979) (lf 1187979)) (node (lf 8855301943827497320592) (lf 1053958868151468072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510157849) (lf 981896877006602316) (lf 6510157849) (lf 6510157849)) (node (lf 3375445) (lf 828747003763834900) (lf 3375445) (lf 3375445))) (node (node (lf 18143619751945) (lf 954873077803057176) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115221553312) (lf 8043735273822407524396) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 1026940569861783642) (lf 7181492323) (lf 7181492323)) (node (lf 85771235328024) (lf 7674737329858134196246) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 123705863954589) (lf 774704903586414620) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044949476249747592) (lf 128650914381878) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676909) (lf 7305577260705321746440) (lf 15906676909) (lf 15906676909)) (node (lf 9329115176) (lf 828759099465662500) (lf 9329115176) (lf 9329115176)))) (node (node (node (lf 11074084997) (lf 981901276328181844) (lf 7674755370644922777670) (lf 11074084997)) (node (lf 97318390292645) (lf 1026906485001322524) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353737) (lf 918844283200045128) (lf 132506252353737) (lf 132506252353737)) (node (lf 3195157) (lf 7453178237092054122508) (lf 3195157) (lf 3195157))) (node (node (lf 1140957193) (lf 112155286634520) (lf 1140957193) (lf 1140957193)) (node (lf 1396149973036711958) (lf 125351171489832) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 122060489179290) (lf 1008922871206690900) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457381) (lf 7674737328758622568468) (lf 3457381) (lf 3457381))) (node (node (lf 8043618171440365453450) (lf 116554004594712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111478853827) (lf 8634103141776224976940) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808365639) (lf 131949449314406) (lf 61029808365639) (lf 61029808365639)) (node (lf 123154362794008) (lf 1044925283838492698) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 11476967587) (lf 85769960472604) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478226456714) (lf 8265060181606887161914) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 6272586614173472079880) (lf 62129856716849) (lf 62129856716849)) (node (lf 1080958477897957420) (lf 1044928583178731558) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1630343) (lf 9060679766) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 119852807667752) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 8634058121173113978952) (lf 51132995625029) (lf 51132995625029)) (node (lf 3309863) (lf 6494019602851450667020) (lf 3309863) (lf 3309863))) (node (node (lf 1543675923) (lf 981879282806915096) (lf 1543675923) (lf 1543675923)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 1008922872817385556) (lf 15101305045) (lf 15101305045)) (node (lf 3441009) (lf 7305631311597431685142) (lf 3441009) (lf 3441009))) (node (node (lf 121506840682637) (lf 1026940568519524376) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 109956934729782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133265261609034) (lf 127554087247904) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 954848891969896476) (lf 7674701303260138422298) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 15369347237) (lf 864776896133988380) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871749) (lf 1080966172667199546) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007715) (lf 7010528434717234380808) (lf 1007715) (lf 1007715)) (node (lf 9329115190) (lf 1044949473899970598) (lf 9329115190) (lf 9329115190)))) (node (node (node (lf 24740957921293) (lf 1053967666459263076) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416605737) (lf 1026930672914726952) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167561) (lf 8043735291414593568844) (lf 5839167561) (lf 5839167561)) (node (lf 3391803) (lf 7674737324360576057356) (lf 3391803) (lf 3391803))) (node (node (lf 954848892909928580) (lf 954865381221548056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325103) (lf 900814489246040108) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926708908190) (lf 1053965465221333078) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3187075) (lf 6494019608349008805910) (lf 3187075) (lf 3187075))) (node (node (lf 14966595743) (lf 131949449314328) (lf 14966595743) (lf 14966595743)) (node (lf 5436416071) (lf 1008922871206674486) (lf 5436416071) (lf 5436416071)) (node (lf 7315742797) (lf 15570763893) (lf 7315742797) (lf 7315742797)) (node (lf 109960223064104) (lf 7305766425083811184672) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 1400875) (lf 918820091662532636) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 8265042170506912530496) (lf 5436465223) (lf 5436465223)) (node (lf 14020074998952721350716) (lf 7674737322161552801800) (lf 14020074998952721350716) (lf 14020074998952721350716)) (node (lf 1026926277217255488) (lf 891813893100847152) (lf 1026926277217255488) (lf 1026926277217255488))))) (node (node (node (node (lf 1335443) (lf 112159246434380) (lf 127558248497246) (lf 1335443)) (node (lf 33538393350187) (lf 1053928081825906716) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553310987325458780586000) (lf 1008911876493148224) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 7231799293808627335180) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 954848888546885656) (lf 1695889) (lf 1695889)) (node (lf 3691405347) (lf 123151745466408) (lf 3691405347) (lf 3691405347)) (node (lf 50033349713947) (lf 8855446073854818779212) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359067) (lf 828750302298767380) (lf 3359067) (lf 3359067))) (node (node (lf 50031738724379) (lf 1026930672914726936) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 8855392013067104190508) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 1080983765390327898) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 94567328481304) (lf 6125039693076896153626) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 123708011454621) (lf 774704904660156444) (lf 123708011454621) (lf 123708011454621)) (node (lf 50032947060803) (lf 864793388808405050) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929895) (lf 5682272789415183171592) (lf 62129856929895) (lf 62129856929895)) (node (lf 900814492534374444) (lf 882806693040783396) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 13221601413) (lf 1080980468130512980) (lf 1044957172628963398) (lf 13221601413)) (node (lf 130303739125925) (lf 1080949680529866780) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906966728) (lf 8412670170690432434248) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3277079) (lf 7305631306099873546252) (lf 3277079) (lf 3277079))) (node (node (lf 3288473609) (lf 123151745089560) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 131949449314344) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 1080980466318360660) (lf 6241869901) (lf 6241869901)) (node (lf 3408231) (lf 6051225692985136201750) (lf 3408231) (lf 3408231))) (node (node (lf 18143888236557) (lf 116555078336536) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 94566053888044) (lf 125908377182403) (lf 125908377182403)) (node (lf 1612345298024710182) (lf 747674512212148236) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 128651921014808) (lf 7305658335394219212826) (lf 128651921014808) (lf 128651921014808))) (node (node (lf 55528088969251) (lf 7822257242551085383708) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388921925) (lf 8043735281518988918842) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107241) (lf 7305631303900850290696) (lf 132507192107241) (lf 132507192107241)) (node (lf 105562176487478) (lf 7453277330577507614758) (lf 105562176487478) (lf 105562176487478)))) (node (node (node (lf 900799099506311300) (lf 1026940571136852058) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 954865381221548072) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 8634085142770878251080) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260715) (lf 1044928581433901068) (lf 3260715) (lf 3260715))) (node (node (lf 10403111059) (lf 1080958476085461016) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 8633913990591875072044) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 116556286443604) (lf 14832803997) (lf 14832803997)) (node (lf 3359091) (lf 6272631657866327261206) (lf 3359091) (lf 3359091))) (node (node (lf 990878240020267148) (lf 123152148201496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 109958008471606) (lf 1630279) (lf 1630279)) (node (lf 131407546245323) (lf 792724802137096230) (lf 131407546245323) (lf 131407546245323)) (node (lf 981870490002604060) (lf 7305649331493499338784) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 56628540153895) (lf 864776897207730204) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 8634058113476532584506) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 7305703361494888349704) (lf 991349) (lf 991349)) (node (lf 981886982677020730) (lf 7010555475006696325162) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 42334217805837) (lf 128652189450342) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446953) (lf 954875276826345512) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 8634031101774372962380) (lf 8120967255) (lf 8120967255)) (node (lf 3522875) (lf 5682272796012252938260) (lf 3522875) (lf 3522875))) (node (node (lf 47832447000599) (lf 1026922976333217816) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356162593) (lf 8633977040986658373676) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 1053967664244621398) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3416479) (lf 828759098526138390) (lf 3416479) (lf 3416479))) (node (node (lf 12819095703) (lf 864776894657396764) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 123151745466422) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194605) (lf 5682227753418909384712) (lf 7584194605) (lf 7584194605)) (node (lf 9060401192) (lf 7674737335355692335136) (lf 9060401192) (lf 9060401192))) (node (node (lf 90068884478223274941366282) (lf 918820092736274460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 8043699256020504772672) (lf 14027448523) (lf 14027448523)) (node (lf 1958079) (lf 1044949471886704648) (lf 1958079) (lf 1958079)) (node (lf 105562176946240) (lf 7305766433879904206896) (lf 105562176946240) (lf 105562176946240)))))))
set_option maxRecDepth 524288 in
private def p25421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0e06981a48dff17dc34583028dfb13640d440cb81961be601a83f28def034c22046f1888e43ac22146e980ca42e2371c4e1210d1b6e0b290e68abb0594859400382ca000a2acc06521b101661c190828093012402c405b8092016a2abc5e70ab914862f385588a3f179c2ab44a18bd212821b1c5e10a3d04862f0852080cf019c090408580ca02120ffc06903fd02060328080809f013c1b141038096040a080c04b0201020e032808288bb178c22e45e58bbe1792162c5eb058912962f484a4894717a425142c98bd60b22163c5eb058d1b4e82390448d9b0b6c82145238bc2148a28dc5e10a3514762f0851c8d831bc437146b58de21b02338c6f10ce11abe37886b48d1b1bfc37e46658dfe1992305c6e90c1518e637486388c5f1bdc317468b8d1a1a2a33fc68d0cfd19a634686688c9b1a3432646ad8d5e1ab2353c6af0d4d1a76357869c8d271abc349464b8d5e192a363c6db0d991b0e36d86c28d6f1b6c35b460d8e12183235ec7090d8d1a5638486bc8d071a0c34a46538da6194a304c6f90c11195637c86548bef1c1c2fb47018e0a17da37ec6fd0bed1bee37d85f68dcf1c0c2fb46e58e0217da2eec6e70bb91b7e37285dc8c1b1b7c2ee40078c1a001a305c60b000d18263048006a1a317a4868460780e2181a1d9c0730765024e0368092811f01b404743b580e60ed21dcc0730771079602a81e483c701540f141e780aa079a10cc071043108460388210842701c4109421580e2085210bc071042d041e02981068213014c084408d80da0232045c06d011502460368090820b014c082405f80a2017a099c06f026504c60378130826f01bc09b436980ae0da21b5c05706d50d9e02b8366a0f70c8483d41b980aa06e2876c3df088509c62d88270a17f02fc85f50eb87c6419a874c1db0b2a17ea752cea5027e04f47074ea59c82050c75250758a0a41d2322c03301860fca1b6c52906ad048e03381228403015c1b641238246191410046a98b1a093232fc5a50c09191632f86448d031aa43405089806e4222321c6f70c85439e06b810b02014396010835aa1c700dc83850bb878202ec85d50e181aa437e20180b2a17342e404250dd8dba1a343458306a1b701c412f80b2876f01cc1db466b81a2069204ac0950cd6040a1ddc073077500061598000a1b3009c04250cd8c3e197231ac635012942ce024811102051b8608890cc8c5f18bc04a46578dfe1b842ee41e18b9a0a62002c04903da00ac02c4003822202f40f782530003012400086a90cae078400280032165000602486210c82000286bc21b052142de0038095216e1822330c6a90cc143562e1906aa17342e404a46318c620252869c61f0c4d434625d844f09ce128a350c0550d4107f603481fca19f0b6c13b83068cef1bfc33b50cd809202f40b28191020218f4328465f8da6197a865c2a7049d18b634a86830c5942f603680c7048242f2864c6ef0d1118463088694a15717942fb86ed0dfe1bf232cc6db0cb1017604d80a700b91a8613090aa8d0b1bfc35046758cea1c2434246ef8de21bba30cc3010c3219d2863c19f0629431618b90af818a42ba32dc6f70cb5430e328861f8dd2187a85fc04d03de42fa860c7090ce942fe01480588c4b1be431250578bba17dc82b86dea163177485886b0a17b00f404550bb82c604fc04a8083217318bc37b86228c23025430886348c6718cc04a400180b20004080405d806a017231ec6e90c7919ae31e86e90c65183e307866aa15f01b40aa90ae8c771bdc31d50b78df218c209ac06f026942d604d8290a167040402c863b0dee186a31bc6f90c6d42c638486dea0f301cc83c46c98dfe1b2209cc06f01be04e2857c03b011501860288060a15b015413690ab836a078a36cc5bb0c2b185436c50a991aa120c46750a780de04e2852c3410ce7137423046178c2e19ca342c6850605428e08f81488c271bbc30986890601186630c8684a1431a14336c7090cd9427e26985faa13b03fc15b46e38dc6177234cc6f10d311a7e34f87090c8d426e06983168cfb1a9c357867ca1331c2434f50978946177435186f10dc51a3e14782870165181e1348210866b0cd4003868f0dee181a224c58b09a60eac1f4443f887e027c22450958a5a17e42305093801a00841aa5091836e0b4a847c2cf05a6423603881b704d2084a845c2f1059d422602880cd00b9421e26c81a7034a05d41885069864241a2842c09f015e0692841c3771bf518fe369863ea10302940558024a0ff1784291907d8bee1ad43788700a0f7015c2038366a0f310241dd507789b20fba83ac40320e705dc27b507181960fce028805c835b13641f941a7835a026c0d3438d80a20e3402f506f8b3217ea836c0ad035141ae068830f053141a603984070765419e28385faa0cb14042fd506382ee069428185faa0c301cc18f83cd07fe0eca82fc5f706021bf437f8686a0bb07640e98024a0b7166482cc4e10bf5415e38486fa8ab717a42bb83a30ab541562ef85e50a3a414e37686b38dfe1aca828c22f0ccf17dc33386db0e05413e2cc904d89b217ea825c5e9097e0e8c2525049884e10e40594cd5a092335423c8cf8a09311fc2458cbea08f0b7416f8aeea08b278416d89a284cf15fc13d85bc83d317ac14e82e305aa0b120dcc1b904ce07a2821c27b0afe08ba820c1df03e5) (q (ReplayFast.packedGroup 6 0x39fe7938e0306163a2a701ce7f1c0604fc7404f279d0a0b0c73f4859a37a1fb442c8f270eda047c4328f57099e13447954f578fda46f442c8f270eda047c4328f4380e601bc25a4f2f8032002c07b4efb83f60e8c77d8fec9e4f3c9c26f84db1e57210c43a848d0e913bee77d82b31f653c9e036806f02ba057c0cf874910ea03cc791c48d10853b3e28a81fb0746155a6d9c06d00e201bc7148f2d04423cba42cc8590eda1f5c05280a3012e01b4038801b00de078c6d987bb1d923c7c2fc84e109b646ac126883110ea223c222830908323d5c7a182b31d9d3c7e036806f054e057a764c06d00e201bc124824f061e3afe2fc815c9b671e5c04b800b1b660fcc7644db39d7e01bc7608db29d7f086c039806d001601c400d806f054e076c0af911109c21354445883110ca36d60fd83a31e9936ce10d807300da002c038801b00de36cc15381db02b24444185888b03f63d2a42cc073001601c400d806f1b6a086c42c8ebf054e076c888888b03f63d2c18591b09d7f21646da80a30036078c6d9c797012e01b4005807100de1d241f98ec91c523ccc75f8f2d1b660884184830b02223c8a764c07300e201bc0e2887d2222222c0fd8ec59b6e07b479c48599b6a1f5c051809700e6002c038801b00de21640f187971d82071443e911107e6222c6cf81fb1e7136d616c87d7053a1eec6da8ec89d833cac1598ebe9b6b1eec3eb80a3012e01b40058071003601bc3a4885904920c3c1f981e30f2e367c78f8db502223b026cfc2b31b3e07b475f48598146006c0f187d700da01bc1538859061e3a4e74982b31cfe3af40a28e1090b31e5c04b800b07e61d24037885901fe3b046cf81ef1d893b2604b806d001601c403782c70cf21abc3a48db9049a09242b885970b1a06f443e8e99111536e6184830f1d920fcc79381111b7146f6050801902113a4e036806f1e3e3a4c0a28e2a9a9317ac038806f0592352484351bb8b2609328dcc57903f60b2429091b78d8e19ea36cc6d90dcd46d637386b70a3546ce0ef8f44a36301b4038806f1c5a3c840a28e94a35f075c12751ad8dda17928d5c5f900da01c4145824ca33f17ac16b919ea35320b48888828a1fb047c4304ea180e601c487e47b78f6e221c2bf87b48f6f15cc2bc87b69d33145428e4e3d8bd6467a705c06d00de3a647058ea1028638f28d3c6770cdd3a6674c8f26a34b185c37a51a380e601c42bc85830fa244443e751a1907a122c4374e999d3205147194e0b827a04fc705519f8af207ec37d90c10589467606a8444a33703441878290812b036404a406b80d60fe43174f3d9e820f0c79e4e71877e0f24738519982f60b2c098519789b20f5c2fd519581a205dc0595193881e0daa8c8c25f046e463e0db8210a31b15ec8b7518b8a46462682985e4a30f14540905185a2f202cc8c1c06f05a5460616d827b20bd44ce8998520a2ff16ec8bec6150de52e462898517172145ee2b7858b076538de1d18e3684c7098c17d50f784c60a420d4c0b7004e06a42828441027643da8bcc07104d202ca8bbc6090c3902560258094a19b43340fe5175836607f206fc17901be04228b9c17b059609a417d51718596181a14dc245018e023a149c29b013a0a4a5cec4e1011205824dfc9bf05ba2e728b7c5130a3945b634a86b0a2d7135c2fd516989ae11828b3c0dd026145961a08468a2c7161c2fd435d8d5e1b2a1a9c35300220d728b0c6e722bf18542de515d8192023a8adc31f06a94566268846280d315d403451578a8614b28aac34708d1454e21b8510a2a31b9c3638556a29f134c1d584aea29b13548a4514b8c961c028a4c12b0961451e26785faa28b13643215129897a44a22d6c5ad016543268648302832f06740cb80b2a28703cc15651418ae217ea89fc28b062944f68608646a27708242b451398516174a89bc26b226b06dc109406980d601a489551338dde1b2a898c601059d44be0c6814aa25b100c21e80b2a25714542ab5129889a1292893c4d30969449629e86c30dbd448e01f808c835b0edc1dd831f035906a606981a88d23189434850df82ee034c86f512189b605827bec37b07024002720ce4107923df288fc2630612078288ec2650b8a10142d9511b80de13bc27580b3002604ca88cc17901be04c288bc59907e14456254850109ed04060b682b30201444e06e817102a204c2018c0bb00620f2404251118b1215b2887c4af0269443614a80b10885442e26f85fa82af0f840ab808ca2131b0435184a083c303540f05107881a0802882c58b0ad9440e2c59058a20315b43b440cd819a1be287fc00b07e543f62d2856aa1f709942e18294a1f30f842fd50f7877a020a87ac5cb0bf543ce06884410886172c83350f1a0ce11020d4c505035143be26e85faa1d716442fd42ef85de02ca870c26303064382873c59120b1013e18c804ea06f036c0845033a066410c81b50c3a186064a081c61f0c7218f4081805aa1b316d42a450b98792020a31fc40106cd001e31f80068de342cc06286f0a167171c2fd4247848e17ea843d0c10df5420e0118356a08f19fc2ee5045863a0802821c31d06cd1c2620082008e0f1a2c2fb4705886e1752329c42f0ba9190e2c585fa8c53165482c46238a520d620c8d0990941019e06c81630c4618a4321865300ce064415f82fd05f5040e07484770205) (ReplayFast.packedGroup 6 0x28404b84d1099e3cbc0d28db49c0b028c00d81e3012e002c038806f1e5a3c9c7c9875121f635fc8388e429057086c00d800b03b6028c0f182d70bd6028404b80710e9a1dc43c5829d0b0620ac16282c905c2047c7938785099e134c0d28e38905712e42ef9086874301e42fc91bd10b23d5c051801b03c6086c04b807300da002c03881fb07420c248cd882b222215ac0ed90fb1c0a0b0c73982251f49381610d801b0016076c05181e300da01bc70287710f9e071479b4e059b6608947608f329b67384471582b31c6520ae25c82d70bd6177c3e887690e161edc0708f2f09ba20b42c2807f0bee19340a647b780da01bc7498e0a874307ec03c88591eae006c16b821b00e6002c03883a1062a0b843db8e2f1b66076c88887d1053a470c16347b79eae07ec2fc807300e215b4385d0fd09a2133c8d043a183f617e40508097074246a487e84cf03490e862fc80a1012e01b40378e2f1b660a9c8d487690e82069426b84d9107a20b4072807f1c0901e68de88591eae0b5c2f5821b00e6002c038801b00f20c3c18590710e161e040fd8e2f074236ca3c0c0a30036078c038806f1d863ce47a38f4b1b6e0acc415470b801641c4185830f1eae028c00d81e300e21c2c3db8e430f0239146e681f11f591e063a6871b023e1e14740878108f61df2722c1ed03d63752721c0a30036078c0388f831f163c9c6e1882b83de1dc23dbc70b0bf6002c838830b061e028c00d81e3043601b403882a703b643a4293858f0f6e20ac72f806d00e201bc0a1807f1cfe3aa415987c29b6301b40388e5702863ab2415c0710e9a1dac13c8fe48f6f01b40388eb11fbe3ec472d8dd7028607bc3a6470b86160c3c16b85eb043601cc036800b00e2006c0fd82c30e16391c1d0c1db22220e843b4470b844a087473143a18bf615c4039800b00e2006c0ed90e9222220b41cec4cd1d3901e68de88591eae20ac6d88e9100f20a9c6da871709321d8a03ccdb11d220b5c2f5821b1c8a3d3c03c87b7073a36d408f8f2f1d0221742638e9c873b0b5c2f580710e9a1d8c3b582790bca3a747b586f309fa457a03ec0711f1635fc3a682790ed501e67a78db11c8a3a44051801b03c601cc036806300e217ec2c8858f1d2a3c8471c8f8b1afe3e447218f831eba3b7c12987510e161d343aa839d074201e403e816501b2077485b4f4f9b623a44051801b03c6086c04b807106120a542fd858f0b223c8471c8f439e4e35fc3a84e3980da01c40e2874d0f121c6c3bd818b00fe38e2790c0a30036078c3e78765238e36d2722c21b0146025c7224e918436028c04b81fb1d223c84722d163052a3912790c1fb1d2939167a1916300e601c48888e450c863af63aa811f104539162c291cb1c8a217a74ac07300de12d487e4e9180e6002c038801b03b644443a0849910dd36c610d809700e6002c038801b00de3a540fd8f211c5e36cc0ed82a722220fcc3a0876910de062c75e8e91021a36c2790c21b0146025c036800b003601bc14a85fb0b22161c2c7882d0ed21e440ed91c910ed3a56051801b03c6086c04b807300da01c40378e2d1d863ce47a68e951e5a08b47a38309052a43d42fd8f4b0b223d3c15983c10f853a56038806f1e420a9c6da8e9502161c5a717c06d00de089410e8e2e9c8f391c1108f98a36307ec6a44e2980e601b421983ee905746f442c8f5705ae17ac2fd8571105638a48d5c4c11d3b177c8554e298ae2028c00d81e30ea238a43b4858b23961d52714c29d05ae07ec71482e1238938a610d80a3012e01cc03883151df60a542c88754905746f442c8f570bf620ac7148e070ebe21840fd8db49c5321647ab85fb0ae2086c051809700e6002c038801b2222161c2c581db052a381c42f8e451045381e039806f09d612ca6dac071236236d409f81431d3936d68d8806d00e2381c09e8e389aff01b40388e43027e3d72415cf2f1d02025c37c801b054e028c0f1806d00de20ac3a887710f92047c6da87c300fe35fc7144db58ee2028c00d81e30436025c2ca858b0b221f3c14a91aa905715c47978e81012e1be4153829d237e471c4158db50b0e39143aa877b1046047c0e28db29c8b01b48e5875f10c61e1403f8279038a39128e5c2d70bd6177c8d9c4bf215536d6039807100de46ac3a687850ef61e4408f8db49057471c10d82a7012e1be47978e81053a46fc051806f06120a542e4858723961d543bd88231056047c8d951cb80e601c48e581fb1df63c9c0e28784a39701b403787690f2243f48e4c07f038a38a28e3c21b054e025c37c8f2f1d020a748df80a300e601c48e38309052a163c2c3882910be3bec43b51c7853a46fc039806d00e201bc18a82e1238e44442c388290eca1e2c42f887900fe047c13c8e2ea38f01b403791c703f61da43c8882d21fa01fc6d98d7f9c5607b46bf51c7853a0b5c8e2c2c5238719e48e0c6ef0bc946fe10d85df0146025c2ca858b0b220a5418a82e1238246ac3b2885f237e21da8e0c5df0e9a1e143c891bf8982467a8d5c071038a36cc87e81fb1f16370c0f78f82a1fb43f43b44f5780da01bc7ab8fed89b6067c0ae4f579fda137c7ab51a980e601c42b64fed80da01bc0af80f31eaf1cbc245873989261ce2397c72f093220ea795c07300e215e42c191a89e4f3e3476f82b31f053a2e1d184a09d0301cc03784d10969))) (q (ReplayFast.packedGroup 6 0x122c2ef84c705ae17ac04a85830bee19fc14e82e7058e047c74086ac85cf3a04173811f0d590b9e74082e70d5b11fc42242e785c246f403c807d09160b9c26382d70bbe17ac04a85830df64264051807300da01c400d806f21a215b40f1858b1b6601fc41042e78bbe131c16b85eb012a160c37d9099053a04ec27c82e71d021ab443090fd21a22142356c2d70bd6160c37d86bd053a029405081fb0a2a467c29082e10b3a0ba627b860485cf0b5c2f585830bee19a4039806f107a07ec8cf8d4905c2047c41b9127103a0b06188807f04e608c204ac4c705ae177c2f5807300da018c038806f05821c04356849908fe0254428911110950b0e03f8e30812b0a7426381fb233e3d2477c8e591fce0ba41738077027e02541fa83f909fd0b06039806d00e215c42c2857f0af23cac1609111107a13741a683f0858321e47508876828307ec7f5407d80fa050212dce9f1d2e04fc704414185861e8a03ec79900f246f474087a900fa137c26b874f023e050203ece810f5201bc38f807d0e9e047c76380ff0f4d05063a7871f0142025c03787ad034a062c792407d80da01bc1d04079a37a216403c814100fa0b043a7825b05b217ac8a082c30f463a048d587a8878b1644714439d87e20fbc216835884b71d3c16c85eb0bbe12e416187a309ba1e84855807300e2096a161c4930e3d0b061c686330f5a122c3d1425b8b0215dc3d891110f6901f6036807104b60e74160870f0bd61f3c2bd807d0ea20b6474e84cb09821f1474087c88583096c1ce80a30036078c187830904e61c9c03e85eb0bbe1d142b885990b1a0b0416c82c31e5e3a0485584cd0982208a160c5eb00e601b403787650eaa1da42f285150dda1bcc35986150a3616f41e283c91ce23a741608db28e8b01cc0368071049e06f415385e50dda1acc16187650af63a64880472780da01c4387c597235d0e76051801b03c60c3c184871b00da01c43e9870f073a165c865439d8e360c24187870f00da01c443c82a7073a093a387c06d00de05643b582c39b6a382c16187b6873b1c6c3c9830f061217ac04b807300da002c03785710bf216642c6824302ba20bc443876b0a2a0b6426683f30e8a0e7435b851b064a0ccc41f8e8110c6047c6d98f3d1b3e36e21cec5df0dcd096e0368071049a09242b885f90b3216342cb81bd1e3e17ac2f286ed0d660e7474c882904b61d921cec5eb0ed220b412dc2d90739050642c91ad00f21e6c0a091bd10b21ef403e8753014601b4038801b00de1acc0f187730bca1bcc32c861504b606f4387824d04e60c2418781f31c161edc1598e03027a050c709471b80da01c414591ba8e1f15c42c685970fd23a643f2425b80fa1d4c039806d00e20924127827306120c3c14585710b1a36d43db87eb0fd23a942aa85ba828346f442c87bd00f21e6c03e8753014601cc0368071003601bc7978e810fbe17a426081e304b61f8c26b85fb0ae216642c685970b261f643f487e5054e1fac1d185150492179474e827306120c3c37686f30d66185428d85bd064a39041e481411b65096e24c872680fb3b24153806d00e201bc0ac815f061e17e4126407990b201e403e838d0fc6096c319c06d00de154e26f83a181e6057a1c6c06d00de3fb203ec1c10bbe1d4c16f807d0fc6131c2f286ed0d1a17a43ef8e8104b7122c3ed41c180e601c42bc85830fd244443f2407d8ea6070479787db00fa1f7c0e1c4cf1c0d01f603e85fb09b21f6403f807300da46a439387e901ca0e8c70741c19d02135c3ef85fb00fb13042f482df0ae23a7203cc859237a01b4038806f1eae01e41d081c100fa1d340e18db51e5e3a0426e87850ef6047c03f8e2c83871d34005830f061641c43c0811f0f0a1344267877d09161e2203ec07300e24444051801b03c6028404b806d00fa0a9c1c681c3061e0c2c0d28781099e13643858ebd04b601fc6d88d8303de392a12dc07300e21d4477d875e838701c46da87510e2e1d7407f8e851b46045c769407d8386028c00d81e30436025c005807100de3cb47c1825b1f1607bc6e18f9320e2017c2a1807c84b701bc0388f2d0146006c0f1830923363d0a0e1c0a30036078c10d809700e601b403180710386096c1c685531dd237347d98e4b009607c47db8fad21f60c248cd82950b9a3ee47d88f631f6a0fec12e90ba8aa7028c036807103da39146d18d830612466c6eb8dbb056604fc3a8438d812e43fa12dc21b0146025c036800b00e201bc7168f39045a07b47a38f511b6e0a542a1805e83830e8403c91bd10b23d5c051801b03c6086c04b800b00e201bc0ed876703821e2c3b287cf0aa60fcc717885f023e3b120e0c07100e617e42b5821b0036002c0ed80a303c601b4031806f071a1d343b8870f0f22154c0e481c10e3638bc3c2811f1c5a3b0c79c8f4d00ee03ec07c83a50c163d4c12d83fb0c65154e038806f1e5a35fc1858f26871b160c03880730bf215ac051801b03c60b5c04b800b00de07147968f911f063e4c7ca870b0aa6147435d8669045e09cc0f78dc320e20e342e9807c8ecf0e8403c91bd10b23d5c4158e050436006c00581db0146078c16b807100de38cc0e28f2d1f1a3e0c1858d7f0ea2077c3b34e338f9e0a748e24e058436006c00581db0146078c04b807100de0b8470281c50eca1f3c1f98e2f10be047c6cf8f389c5f) (q (ReplayFast.packedGroup 6 0x294051807300e200647f5901b028216cc43f8555204105060398071024716342b640198146006c0f180070e3601e4052807300e201f400c85b32222048c2bd87ce8033028c00d81e300fa00648104123803201cc0368071222216343e7824d049e09cc0de85bb231a036635786d6803301cc038859d0b3e00643e8407d83be3f2a00cc58d0ad5001e00387ed003201e43de91bd02820b842f2807d0bbe1e6c0e0807100de1bb4375866d044e1a342f485d90bce35b46a18d4b056a09540d9816b01b2048a113c7eb0f36028c04b806d00e21dcc14a82791cc2089c7ee4141800e00643f580790f7a1e6c8de80a3012e006c114877280fb05043f1838d0ea61304265807c845309e40f182951dfe3eec1598ff2803301e400387ed0bbe1e6c0e0801904521f8c2f281410dda0a8c346806d00e23fac1138e6e8547179c16187e88453001c00c80790f3601b41c682c10ea61f6403f8e6e8283130c25d807d8fb63a043ef406389ca13fa00ecfeb1cde08847fe401980f2001c3de80a30036078c3b9801903be1f9a00cc79b00e601b4005807100363ebc7278fc7044208947dd8f850b9217340ed852907da3f247e183bf0fb1001e00e838d0032001c03c87bb0eda018c26c807d1c0e219203ec7bb0582223c2bf82d7071a1db414e811f098245148d8888a80c701b4037883100fe070c03e8864803b001c03c8019053a00740318e8110ca1eec036806f0282154c3b64141906201b4037807f00fb047c718406390ea137403186431115018e740886509761eec2bc81fb09ba3a0443282d700da01bc6a4811f07421db200ec0070f760b5c43a8019053a17ac42185e309860074031807d111e15fc0a0888b110a07e628b9056828301cc038910480fb001c421801d10ea130c3dd801900e601b42c8807d07de134c27088650eda047c39c81f880fb210c21784891035018e039806f089a449c432401d800e01e4052809700c60504222801d0a8608a200ec0070f7600640a080a5012e1114161888b03f60b9c41888751086130c2f182d7053a17ac03c801d00fa0a8c1399050854717442c7831110fa0b841998515058a0484357867880fb07ec16b85eb00f216742e282a3046601fc3b6831105c2180c162807d0cf62194363855a803b001c00e81f98586222a00ec0071062210c3dd807900da0074005807103f607e42c785cb10fa0d6c1998fe1045a39720fcc1bd0a5e08a20a0c079000e1eec031887500e601c40fc888f045244442a1814111150a8e26185e30ccd08a63cb883110861eec00e800b003621f41ad81db066607147cf41f99062210c039801d001601c420c81f91116444443e835b0666403a0fcc1fb1fd1018e418884310ea029404b801d0016018c40d40e7838a148a071c5771d9d025628985e120ad01f6039806f09aa12ca03dc07b1c4a0efc70f407b87820f0c7894077852a0c5a031c44106aa1054196900e80331f5c003c079237a01f404a872300321d443e68229000e070c3e440078f8a132c8d1871105ae177c2f5806d00c601c4037811f089a17dc37d864d21321af489484a300ee1f0c03f839f1c5a38440a6814b03f2039c07180070db501de1fc811f0f8a132c8d1871105ae01b4031807100de0b0426c87d3073a1f440fd83a51c5a3b0c6a4807700f605bc2ed82a50546148430485a10c610b0626c83c484533a0426b87c9023e01b4038806f1e9238c40fd807f0fa2190c3e14019a37a01e403e80950e46006474082c10e1608a48b5885c8453177c051806d00e2006c03784c1023e0a7416b85eb1e9238c476382290bee19fc16382b303c63cea385c07d012a46f403c872300320b0414e82d70bbe17ac036806f0ae21c2c260811f0bee35247188ec70cfe088411282c71eaa3cc415986a11e751c2e00c8e810e6a3a04243884485833a043b1875f22d61c3c16b85df0bd601e416091b30ea90b0638782d70bbe17ac039807100de162c3b481fb0bca3d247f386ed093a1a3200cc07d012a01e439182c10e161c7c00c883b0e5e13043a0472f83f615e414e82d70e9a352200cc1fb0af20a7416b806d0032002c03884cb1a9239640a180f71d5d1c7e03e809500f21c8c160870b0e3e21bc3978643104d1cbe41d807300e221bc888886900da007400583bd00fe1cba38fc07d012a01e439182c10e1601b4037871f107a0e7440e807f1c621d3608f87419c0e20da38fc71f09261d023a2c42d0a211c7e03e80950e461c2c26582d70bbe17ac8d4857121550e760398071222201b400e800b07391c2e3858758873b162c1ce470b88f21d72161c5871d410b0603c807d012a1c8c03980710e16133c26c82c303f60b043af871f0ea90b0614e85df03f615e425c82d70bd6467c2fb8d4905c219a41608ebc858701f404a80790e461c2c26c84cf0bf20b0c039807122010b0e036806f235220b487e82c28e1712e42fc807300e21d8c38584d310ba047c39c856d10dd1ce614e82d70af246c2385c0790ec6209c03f883b00e601b400e800b00e201bc72c8e3103f61c2c88888690e5f0d6c1998e688e4718cc1c6873910751c7e1d18fe68d5b163c2fd4095812a1c7c356470f80e601c4387471f8c66126438b470f8af2160c3b491110ec91ab627c848b0e5d0b9e2c28f2a812b025424c8722812b122c04a847f106902568de807900fa) (ReplayFast.packedGroup 6 0xf9c7e7402b800603041fa83c50f020dbc055809900ae014c02386e91d1a3c041c080bf03de094c7878f1b004e42cc153906708863b9476b83cd0056046c0b48f15009201ac30d46e981820fd41b780570dd20f9c7be46e987ea07bc3018002878b0fd4060805700060154029837b1e0a3f141e2860388da1dfa1fac00301820dbc1fa83e70f590fd6859836f015602a404c805700a6014400480150886180c6ef8da908da17ec2cc858b07c61e9410983f51b11180e04c836f0156110c028846b06e60f9c6ee80510152002400a85fb0b32162c1f187a50426361c1fad0e90f410a5e23687308183000c1b780ab0132015c029805101820a5c1fa8de71b4a0dcc87a8de5088e009c833877a87eb015c029837b1e0a11b438d429780ae1e6409fc37b0706404a060c0c1000503f61c0902e818313941b780c10a161e02060c5fb015602a40538099061e06ac28490f321ea166414b400381820dec09f80c100ae014c00187350706404c78b82a7022a1d747d3400381820e043c0813f01fa14041b78057000640bc1f3c5fb004f02ac04c83dd0ea6110a001c0c10f0204fc07e8501216603041c08781027e03f4282850106de02ac054809900ae110c1f38f7b00063df483782948007015c0298f0f02ca02f402a8fcf00060acc811805700aa3f3c12980990156110c1de80a9008e005430190310bf61e342cc858b07c640a41098e7507f63fbc013879287cf02641b780ab08861e0409f80c101fa14041ee85fa874309cc0f7874081fb0dbc055809900ae0e041c1902d207e40ec3cd879681831e0409f836f00ae01443b7879907421cd46fb8dfb06fa37b40288057054e37243d880531b5237dc0548047002e002428885fb0ea6149483583571bbe0ef48cb83e70b3203041298df51b120fd4017822d0dd21c7407e87a487431e64028836f00a60ddc1b98dab1bfe37bc23787b100a202a400b8009002a14442fd87530a4a41ac1ab8de107ce16642c587a50742362a3d8c0170012117c3d3c4d906a91e6602b80511bce0ddc6f4476f827e1e043cc805700a60144282876f1bce36943bdc77b1b791dbe3c0813f0f321dbc04c836f0156110c3d3836f013202ac221875320c91e9e3d387ad80ae01443d4cdfb06e637ca3d3c50121651e8e004915d0f0b164c2fd476f8f0204fc3cc87a3054e10cc280878520ca014402b8dc900aa37440548099002a16642c583e3052a084c6c48ddf0f4207ac3b7478586de01441b98df30f0a17ea3d1c13f07ba1e0483287988f4308841168dc28f330dbc02b80511bf20ddc1b98dfd1be21e643cdc01700120f6c22f83548f33014402b8df906e637c470083771bfa0dbc05580990f2f42cc2fd83dd08851e4e11086e88f2302a404c82988f1b02ac04c85c707a2110a3c5c01700120d642ca83548f13110c3c2c5950a9d1e063aa87808ee70acc812473580ae015439a8fd08ed30e0c7d34159870640f209fc77300ae01446cb813f07063ada09fc05100ae1dcc6cb8eb900a63a341b780ab01321da43c585010a0a04541c08eb50e6211dc39691590f121e1402b8e9b1d46056409f8e0c8f171d543b9876900a2015c6cb80551d560dbc0558099088e17343c58eb28ee70dec3b9478b83de1e1a3c4c0ab014e0264009813322421e1685990ec827f04fc38a47818e6e126c439477380a2366c1b7872700a2014c6c687730ef6363a3bec60d0dd51dee089877788de1cc23b9c50506ee36623b8c5150aea147234fc69f1ba51db685984468ed7144c28d476980ae3aea3b3c37b202d1d968088375202d188e00b80090c451d8e3b18f29028638fa3b1c145027a38d23afc05700a63b5c0868ea28ea3134c3a8475d83da1c623acc3ab0acd1d5624a84970e8d1d4e00b80090b22163c1ab4751814e004c82c81328e9f13442fd40fb8b22161c1da405ba2ee016a073c58301cd03e607d80f9216d1d362cb85fa8e83015c02a80511ba21ce67c381f11f791cd602b805500a20ddc1c18dd08e5f015402980510e5e368408c8e828e5f01540288115021e3642393c7270e5e211c24b88068e5f1204242880e8e4f1cdc394847d0e611c8e3e5886b03be1e1a2d0c7190b421c8238fc4dd0c851c6e08a87308e23044c6d2470f82163692385c70b0222045c744470b9d3e043476a470981560264223859108811b8e04c80ab088e11042e686e321651a7e0f58de28c13044408b8e8e8b970acc7bc45a183be1cf22b5c4d50bf5156e02a80511bfe3f5c0f68fa88aab01540288dcf1f7607c47c2455383de07b47cb44ff83ae0aa21fcc1ed1bfd0f1602b80511bce07bc7fb43a5890611fc3bb84370f0d095e850830283ff0c7c1d941b1805e095c0d882250c1619740ff43a1843608841098dd8873f010c1cb8356873b034c285434b82ba448406e90a6865b1b1c35242e78dda1acc28d42c5898217a414e811f212d0b0e34f814a85830e543848398854b00d403042a3866208a628a851a844f136c28641e38a0a12c48899158838317e40ae815b0076023a0b5c3ab07e10506297852d008a456a091c0ef055902962cf85170a3d01ce19c834b0049006e00690e48033001c38d80190e4e151a00cc0a30036078c003871b00f200643e9879300fa220200cc0070e3601e403980710032048c3c680a501461e442d9859f20410066003871b00f2)))) (q (q (ReplayFast.packedGroup 6 0x2dc878406b8092035c08680bf01c20dbc05580a70132015c02a8047010a056473d81571fa640e412990bf0c36187431d86250202409c18581a900d640fa0abc01700120f34830915906a9021602480d7021a02fc033802906de015c0ab873503de42fc30d861d0c76189431b865501d61da404283831ced02160d780170012021411683bd039614641ab41578156026400b8009017a110c1ab852907421dfc1d28794817b009c055809907b6419c3b6408580ae0054041808502860f9c10d8221017a3cd48b88f8e80d705bc03540eb8c4611540754049817e00a402b836f00aa014c00480151dde07bc1c181191e2e012478d861d0c42189430781171c42055c1de8085043608b41e28ee482af014c02b80551dde094c0558099002e002422183570b6a14a4140822d1dc9045e05580990012055c37840bd80ae014c7728fa301ae0402040c37d00ae03f4000837d00ae02f4040410384f60b6c18340bd86de0fd41b780ab014e02642fd9067088213840d2406780ce02a438e80b6817340bc1bf903c816f0dbc02b8159004e03f2033c05701c20dbc0558067016e43cc0ac40b7861e02a486a81e106de02ac02b801700121cd4040832506aa0d5c8ac852907661da42b381ed0f1e1de43c183a3070640ca040c383070240aa033c30f0bf6029c04c84e10df900160ac83df01f900061be800300ae01540338f731ece02e47b88001000a091404082411ebe07b404c8009011a015c1b780ab0bf61de426d84410f0e10547bf4081800a091402b85fb07c20f9405e400580ae02a404c80090116023c2708f810bf6172414a400180ae03843af80291c7e02dc00080050c4e020410d805700a63b5c02a8f670152026414883090e420acc7bb40058002015c71f80b700a63b5c06b80551ece03843af802906de187c31c863d000a03a40808f5f08aa3ddc7c08623223e02f67bd837f1efd000602b8e3f016e014c76b80d700aa3d9c070875f005202a40538099002604ec3b18131057e040c7bb816d04b20acc08080010c8207b43408f5f05d60bf4148821b046e02f47b641038026029c09882bf0152026402b830923323db486b80bd80aa015c7b381b304aa02dc032836f008e005c00481fd0cba198430f860b0c5600142ac8f5f077a0c9c7c0836d1ef502e6001837d00ce015c07080551ece07bc3af871880cf0df402b805300ce02e408180bd02ca0e0c78b40bd86fa000c08b80bd0052015c02a805302d23f4478b900301ae42fc0f7861b084218ec27c87270ab905a61be8003022e02f4014836f00ae0154029837f0eaa064c328861f0c7201241d081dd217e3bbc7e781691fa5077602b80532002401c78081698c46035c0b1c45501d1040e08181630172019c1be800300ae015402990131fa23c5c06b816905fa0c243b986e082d3038402b836f0152026400b800902b21e442e48381052217ec8158b9d09be0d520b1c0b906fa000c08b87148173019c1be8003022e02f4053809900ae01540298013001204ec0a2813d02063f4478b8e771eb60594045813104360afc05c90bd04723e9c7f88005035e095486640b98026029c09882bf00a6015c78b80551fa2400c05c90bf03de000430d90250cb646648ba8ff082070e0c1be40b980ae004c129825904aa3ffc8cc8fe280cf019c0b2805300ae05a478c81631d960df4001811701c20dbc05c90650a021d4c37481610e2902e6029805706de02ac04c84410e12111c78d87512165019e1be8003022e02f4014836f0156029c04c805700260f4c2208447077a040c3ae877b09ba138426983db02661d8c386875700ce0ca40ee8627017239ec2e68e6503de1d2a0eec117017a00a402b8053008e187c02490bf03ba3c6c2e68f0083bb18f406b86db03ba182a033c0a9014e015c0298e751e1e3d6405c80d700ce189c811863d02011dee1de8057216643d408b80291cf6401c05c90d3217d1d76055809906de1c2487c8440820702ac04c836f088e11041be8057000601540818e5107c242cc7e9410380a6015c02a8eef01ae02ac04c8441077a045c05e8029028a02e4081862687430e8402b87410c2307b47cd43d386fa000c3ae86510ef60f4c30f8117017a00a402b805500a6184477780d7020518461e9811701c20dbc0558099217e1c543c484db0c211e26054809900ae2e7421983df052a3df23bdc37d0006045c07091210ea61c523aec4f906fa000c08b80bd03261d4e02b800306fa0f4c0a2811706de1d4c01383811ce91d4e02980571c42419414b8e7887a704f409d80a70132004c004808d07be1d4c0998099001202341f183d309b24194257475380ae0e047ac437d80060df43a940b9828a02e4041475380a2015c0298da9021e1cc21bec00300a2015c1b787270ea637dc1be8ded0eba1dbe00b800909ae1e9a3aec0e10bf6118c3c547538006014402b80531b521c9c3a98dbf0216120c3a3475380a2015c0298da90a0a11b46fc472788fa120c439471d8b9241aa374c0ab01320f8c308c7a30885108608890c300910fd605580990b8e1e221f3c22d01090f1629481da81831844210402b83f607a2001c00306de005c004878109b2136c26b83550026002407b805700a200ac6cb83811d6900ae1bd83731b29000e001802b09ca0dbc284872680570fd41bd83f506de015c02a802b0702) (q (ReplayFast.packedGroup 6 0x4264358483d8bc2183a41dc12b211e0aa484582bc906f123423a8952906b02bc220482f88f23212416c2f1059a084c415c0b104d60ba2414c48d19c5209e2408c8c9047123449a4821a2fa16f240ec409076d206e84c84a28fc742643f1481981e20764156481588120ed2403c58f22ad20162d584290b9d1fbe0db87b08fd7163c29a47e9831e0c1a3f3c27b060d1f960ad815f018a023a3f1c44d20951f6e89985e48fb309e48b047d784f208ba3e9c4c3097a344a394c0010e510e063eb82e707021f4a3ebc7db0fb21f5a3efc4bb19991f6e65b8cd7090630f23ecc479091e311a3ebcc6308ee33ea3e9ccc108fa310a3e6c4df0f991f4628b859f0a411f3e12f80c705291f3607984688f9323842408b2a85a301bc03882d08f8b256c2408cf0892b126423f849512311f0e3e184870936311a3e1c91d090625220d5c1ab02b91ef6058809f05291eee17883128f6f17a42f38d1c8f6b09fc5a947b184be084a3d6c6fb2132412a3d3c31f07691e463c885770af215cc58844158832105462c47998f3215e42b98b448f471e8c2bb857916251e8e5a185851961066e0cd83148f43103c1b3418383060b3a3cdc68d0d0e0c1a3cccd390afe2d0a3cbc4c3097633223c8c791195e16145a04793898e131450047918afa15fc58743c5878a1c223c7c78f0afe15ec59b478f9a5e160c5a0478d84ee3dba3c5c47f092a312a3c4c58300091e0e07f8e128f031e0425f84bb19411e0668984c5192d1b463688d13098228d2368c4bb098e28aa367c2d3059e09a410946938b2243ba326c9d90976276a0a6c6d10d9e193434982df02991dee268846122b20c7c021835687971314517414d80fe0f2c0a6832501c2119a3bcc779140a131451a4779899a131c65047738ee6131426389fc8eef1ddc60084cd13b51dde26284c713a51dce64c84cd14591dbe26880450082119a3b6ccc7097e31f23b4c5770aea31ea3b1cb1709762c623afc59322711d763ae84bb0982282a3aeccc3098e2822309c6130bc91d5e2ba918904511d562c1868c8ea7136c09982d28ea311343a5c44b19e11c9e26587268e7312f42648c8e8cbb19741db4735897a130c6884727897a130c511471d8d5e1a22386c1c520a91b8626c86e08e130bc416647078896183237ec12d09611bc634a86ea8dd3144c82a46e388661432370c4330a111b6e17082cc8d971784855469d807a024a330c5750cc11976058809f0cb91a0634085830b022c3a340cb370b0a328a330c5790aee2c2a32ec2910c55196e333823286ab14cc297854306a9195632a865b13ea1314505465b898e133463c46558992130c26589fa8ca728542668c828ca3063437f464187fe142231ec1eb060118ee2bb8575193118e62bb8575194d18de064808c8c570ffc20585d28c4f04bc258462387fe0ed2310c3330c3f1604002461d8642101c1da4039871e00e41cb461b88f22862308c44d07b5183e2f385150aea182e83e851c8c07120c48f455d831a06244ae4329865227722acc4950932247a280d1130a1512260008818888f00043f74421800220521fac67d05910f9e21880b287c315d489543db8bce145c32b91ac87a7117434e86b88433102c135821900460eea1e2c2f105f90e968a5814e8707144c2bd91b4870311fc24a8c3886fb063451e43058e0e0c121bdc517208d0dde36086cb0aad0dce217854306860e4a1b6c17101650d661ae851c869715cc69943298316243a193c00110090a8e2f082a285fb05bc30242eb831a30a2173c489091611d462742bf88fe24da151c5e70aea14548a842979a7215ec69841b189b60d2a032c06503610a0616b91b884c305f488a425982fa446a05cc411017103a616c80e88103163404040fd86f603f212ac575054505ae269816a83c7135c0f14253817642e2120c5910ca5089e2ba9186814b15cc052421b8b12159a0fec19f044d0786333823083bb0c948b441cd8daa16ea0e5c1c50b0645ba0dac26103cd06ce0da81e4835f162429741a9a2f615a20b7c40b04d615942d9416d937e0b5416c89d482d30b5416c89d682c712f40b1416582ca05a42be857b194505a60b28d2f0b0232ba0b2c5730aee15d46524163899613244fc415989ae118a0abc9390982227a09fc0d501a2143a05cc3790171016609f80591bfd04fe1bd8158822f337c1998cac820306dc0ed40eb82fa459a074c4c12145035e18e863e817f1ce40f78610817b03440d181ab05220a6405bc4db0f0902160428c0b08f23082042c47508fe3032040c209049500fe01f808a80d711ec240848719ad009e2c0851a800b144c17385e48007160482a40018002000c1bd805300a20dbc1bb83731b56369c01380050f01019e0f781f11db9012626e8466805316548264003800600040878776800b1dbc2fd400186fa000c0298057000a3c14086800106de04fc3b386e30a0a0a5c80a400580020df4001836f0156026402b8053002e00240338081000a3c041c19003200e02f422083570a0a14a480283a10c0500161b780810002000c1be802900ae005c00480bf0092043406b806b000a045c39a81ef04a642fc30e86210c6e195430780eb0ed206bc04283590a320732042c0850132002422a834d01d204ec045821b21b20a02042c099002e002404683550276058a002c05706de02ac04c800502b2) (ReplayFast.packedGroup 6 0x17ec2538566856321c4054809900ae015402982950f5609e47de8eeb1abe14dc23882b10cad368e39187cb10d602ac05380551fb614f42a385db0a2e0ad443682e1043616241748605094e17ea6cfc58d227532663918871013202a414c80550fea09fc02b8fbd00a63bac237884684c3100c1304af581122bd23a2c4d90e89218e2ba8c988ebb15d443147278e4e1d7210cc565043108a62ba822882d7162c0b541d18b2e07421f6c4d108c103e602580f883f3179c0fc43eb87da17e41f547558bc21d52144c289050602ca6cdc4bf0dc935fe2678d7e9b33010c84980f69b2f00d402f4821904217926cac27f20bd364688e86049b1f06846c44d8da19217926c5cb83172e121c47845ad8b5616b26c4c2f505e602ca6c3c1a1062935fe275850c9adb35b469c857d196135b62b985771965352e6888294835701bc03681aa8187030c0474d49833e44820e8c1d10a5d350e0b890a6824f009409382ce98f3126463c47c98b5234442e9422f83f608ba387c7c916691c2e3858dbd0e1e364a697c33f08cd0d562c783548357025c05081aa94bb29742648a5e842b097c10a4cc78162331a688c25f04ca15a2679c25f042120d604d883499df02b485a4cc7813e0a42623c17b214d29ce6788c471a110c7e1dc831f0a650d56007802306a909461458250825313540948a73102a12d2539c4d514e612c41da812921011d2e445874b1999330e31583b68f87417407682aa8aa71af429044918922371c2a98f84892b12543e14611853a177c3084cb58ada16a41084c4181da00921edc5df07b5124662081f103d6373a115c491045532be6f58ffd03de3f2a621c1d704a131067dd85531bb52bd6270911694e7135425748878f0e1f2c03e886a8837099414c42ef8836105461642ed85da0bba115c22b181912464438479110e124c4844197892211e42498946824b002400b805100ae0d6c1c840bb81760a8c26d819f0a1604941c682f1062a0b3412f819693ab10341cb419d833a11e4249894e926f121c4a14887980e121c48344919272121c65a4477988611dc248847b189d06b60d69076874f33944bb847b1a1508ae60b847b122502ee87380ba835b06b41d3907881771e3c05d822a8d33123c34c483b907611e424988d490772c5424388d2833b32f4243894081770a8c26d80bb01e60ab423481bd064a462a05dc2a3033a20ec05d8887091e11e457b4887962a120c57a40bb866202ec1f1c3e3091e11e462543e39882120c65e40bb8bce13e409d83e3091e11e425e8c4d01762fca1f1c3e309061a6624d893687c71c1c53943318662123c23c8c44866332d42418c3a833b27e415184db085a142428884ef033a275416786cf195e0b4a115c2a309b617ec41d88870c5a1e3c2f0822b0a22142c1f184e502ba058408e80e104aa330c3db888b188612f425186a30d4e1a64380845d06620b6c5fd4c43998225142428c4284570614443862d04aa08ac6718975092231c223bc92508ee254a443c2a3085a18b426d8511030a09541158ce30fcf342423d897484ab2c84595847b11c108ae316878f1076330c2f385e104aa3034672827b045616ec2cf8cde84ab12f412a847b1226221c4bb42559a16305c12a87e699873334678847b12b500e61cb803907e51e7e000879e884b07dc2124caf802a45e2600c0cb072120fe41f904a884b0e6c2ab41979802136c21285090a2213bc0cb4ca3863a0da2215c42b087a461264cc5150a3d324e21b8396988f0e8c6464c3d889a112c6774c01802a084a5cec44b15392d0625e84c916d120de25e84c919251b6e66584bf190102ee16d80bb04f607dc36d8836966f11342258c0e824b04940c1481b90361bea58bc2a3161f136c2fd4a23944612f425f8c82944733342648c9693f742c48c649f985f2049416749d582a222024dfd18d184925262778604911711342278cc0843f167c10f4425886a1094059487f89b613ac8a4487989be118a43bc95d090e33ca196c32d2095217e23f849912951eb62f384bf0f5920b609582ce8fc701141ab802303b51c1e28a85750e190a8e03580f3055a423c092812b054618b6079888087f711fc24c8946854720b417881b70599095660b82db1655094e38386b083c304ac43b41c98b0615d45a140bb85b60a8c2c185150bc21bec35e852107f61b9435782550d1a1b5413d87e303c221842de81c90176094c199862d083d20de2f0905e8fc7217c366460f84f6184a15fc48d11c1088e3f186b0843f160c2f0821f0d1a1bec30786d50d7a16ec10e8862843f087c36a86b30d923a64111886280d701ac15f887f10f101ae15f8cb700d624ea15fc2bf091620dc15f487f892611e44a4487990f22592042c085182d0afe43f8499057d221e16d87e691030af4155487f998201ac4a24879892611ec67d4877a11e21be15e82a890d30e6c1f0483f907e089a36ec19b016506460c886b086b3144c32b422b85b621a436e421f8a2a16ec10f822b06b2218a3f4c27b05b61fa23f3c68d0d0e1f9a3c7c78f0ae615e42ba8b3890d31a2c3f3486589861d8a431c5150a41217e42f8e9890c3179c83e822890bf19a435d41e185b609ec0f0485d898612ec6624859a1ba16f2428c4e101e64592425c5170b3e21160ef853c8847102427b43e788460f9a340c32d0a3d19863308680907f))) (q (q (ReplayFast.packedGroup 6 0x1f7e2c4820f00e614b23aac2db0ea91dbe07a876f05591f4e1d591048893022c04e80c90892084a3d3cdc70996131c66b45538fa61f7c66b43f187d20fc4064808a844b15fc2cf85170aa508861108fe5044a3e72110c22d04423e4a30cc47f0916301a255c25f0955106e2e1841a809f0dc4027456585aa1862255c2370529103e207820082df09ac205856502de0ed41db802309561e1410943cd879a1e9a0e0c59103812f7e2f38bde9bbb227c452848b1159376e02080f69bb3124c24c8cce84b72f2c2468be8827b04f412d4dbd9b7a045476a4dd79bae089410e8e1a9baf38541108ee0857f0cbc15f4bdf8bd217ac5ef482992ea20a46944d97822e34b2537c04506b525fe09682ce91673e847e581ed1bd51bde169817b0599141e28386f6912322cc44845cb9db6172c7b448b39166063c0c5897e916729bc0c48986912322fc459818d112134460678d968b53161c68885a90ba126ee16e82d5137537562c08af29ba70b6c16e89909ba30de41b88df298fb132c2668c7c8f5b15dc3d64dc585aa0a741718e3c90eb0b5c0fd827b0c311d26380864b02911a06100838e8cc7135c8aa430585aa0c120d5c8750e9206ac26f8f2289430e8c2bb86810941154e11781fb0aa6198a6c2c57f2301360e86081e88f37131c16c85eb031a1e6a6c0cd831b8a360410e8d849b8b08841128dc48147028c050800705f5370e03891829b07360c6e1822d1ba937362f38577099a1a323d5c021224e1eac2574dc7942a130c51a49c5938a2f6c26389c2938b130425d89c48c9b193426384c1183102061048081049e031c04646d98bbe1b626dfc2a9055601044434dbb85be131c3464db9866608a26dbd089062d36d64b28419126936c62bd918a8d8b185c3624dab8ebe0a8a36ec2890db9369e0cf850a9b4742c428d43df87be448a430c57510c133466688499127d3266245849312bd2c66249894a915310ec2ea48878412083c0ed47db8a2e167c3ed487382e2422a438c2e310db17ac16a905e90d707143b8486785e20c42117c2d7045d216e0079082908f00ec049483989ba0d34230418382fa060a0fac1df03e91a7e41c869f1b9520e641c81ef03da3e7241ccf8903e23f020c8c1eb1ba5030e26784db026500ce01980c2828b12f422685150666009c1d181908287113c745413d828a050c09e482581ba12c20a2c1450279203e683897108f6337a3fac1df0a6d1006200836a8c3307a41718618873b0e7428447118bc6132c346405f8022017a09ece3b027a38c20a1c1431e49046e08d8710870b17ec1ee90f501aa110a06bc38501ad1f8604d80af08851e9e1ff87a68f97164c2c88b0300fe30da041c00d01050b1e14e82c68f5705f409841818302041a3c3c9350ec3323407f8b70810700841ab402f805e020a39bc46f1e7d1c8e7e282b32015101e51788a9031e277a190c40706420802389c5890ad1190626784eb0961036e06d810484df09bc0f3417f82fe041a274c4e90c8212ba176c2ed059a436c188470d84e616f233ec4d7086e1422315c4090765105e0799158865f0cbc46c848b11a50afe59082bf16690cbe24c84931631095641d825481b3105c19785b901b2009a2d3c62b0b4e159a32cc3b1095d191e260853d85b21a32125c5150d6e1b1c125851c8a430a7426382d9225e0b8c32390c1058d128e33e84a286e714e480b43638ae615dc54543199a620aee2c08cb0856316442cc8292854316942e8429f8b4a15a213ec4d1096109d60959131229909862b283b4849b047c86842418a26000a0fac29d056907ce1ba9034821b0d1c403410ba0fa009a07cc10d02163702016c787005a21ca02dc0531d1d00b643583730bca1bcc32c802d04e61f2c8208047837a21ba016c5210562090412683730bca1bac33687f50b261f2c39185370fc200b417086050ba642cc13082ce805b21ac1b987f50bca1bac33687cb0e461bcc3618001101e0ac4120854310ce144c29f853d07fa1bb432c86b30e2601540288047056a0aec150829f005a06f415e8490805b0d8c0fa81f3063200b413a827d01f2016a29bc29d05c60ad2290c001101e0ac4120854310ce093443585e50dda16742c984a70b4a21b21b9c2b104820dcc2ce824d0516164c4358001101e150c43385130b4a21b425386bf0e6d129e2ba86b30d9245bc125c24b0eb90dce12682b10002203c3af842f0002203c15882410a86219c4128581049a164c4358513013200240029055066606f441c85fb04a2137c046424b837a07dc125424d90d6000440782b10482150c43385130f56160c3864241a35a0004407886b0562026400486c90a6e0dcc2c9828b094e09042ce85a5104a21b428b85770a42147c0fb83a30496093442d824709aa02321b9c2b10d660004407886b0156026402b805500a2005c00487ab0396219c2c78373104a023c3918e5500fe1d842fd84d510b60ecc7ea83a310da169410d47378e4614f229bc055057a221a253c59305161742238c0ff1de90ac643982b110d6179437986c30b3a1c8c29e86eb0cda1f2c2ed82b90e6e1f2c07f8846856321cc64c88710156029c02a85df10d6179437686f30dd61b0c33687cb0e46368c2cf886d05620ad414e87e105e2422c1748fcd0c0a12b410d8546856321c42cf886d0f9602ac05382e105d2181442382b10b1a) (ReplayFast.packedGroup 6 0x1c8c26b861f1cb60e4460083ed085a1d0c399872b0bca15f42f484bf0dde24643e687148c3f106c3a383270aaa1cb4192834706821cec395861f0e791dd616a8dee8e47106c3a3802d08fe1cc22dfc05700a63c142358f088aab106c3a3841b08f21cc220dc55510ae106c2aa847b1081155620d84478926121c419441b814e026402980510836068c079810e8837014c028811a864f014c028832702361ca2193c489014e026402980510e52068c08780f30e520a6624983268483015c02a846f0e4501f63fc87ff00fa09042a387fd0eea02a404c8299057a015c02a80510922075c3ce857f04f23fdc7dd85391c25090603e82bd0152026402a80510eea0a64657407d8ff221bc0048015088e01f42a181db0b2606f43ff85fb04821fc427d84dd0fe600b2120c44700fa150c3fb82410ffd01f615e807d00ae0154724407d8f7e16943fd85170b3a111c15e809900aa002400a877500fa077c4228543083616fc2aa86bf0fee129c0ed4de38ae6378a70ac4c10a791fce24587f29bff135c8a94dfb8bc20e0a6e8c4e71c2907ce16b82d9134902e605c8dff03e640f22dcc2d705b2264205cc0b91ba237ea026c59f009a16e2739c2e303ea46942f2486384520d74431436d80de0db20f8c66903e139c60bc88869c2b113c70a4e678d2a14fa732cdfd1cc709dc13f8b449cbf17842f18cda9cbb09fc13d89789cb7135c2344c09889e30224fbc48b153108b65cc8c2905c62fc203dc07b045a388c1e48f1c93eb27d4502847913ed395e23c848b153d39467fb846f1dfd37f655f8a4f04f629c20bbc51102ee1422250c4bf0a2e167c2504c01a2a610dc60043e587ca448a64fc0af076524de24d848312a11d4e21e85d28d533354348cd2b1a1611d4672451f84121aa2205c7530a190f1e23c893684c337f450184c7193d013e20582608063013c3488030809b0f1c1df851e8097012c0268ef49c9f30c426689ec9c9712c42fc85689c9340841b98fca8ca7194c26584c91409389e03f8e2691cf239c72388f308f223a2723c47b09262e12473c8e716e6121c5be4d8f892a318c240892487df0c446c78316807f136421985d507de031c01f474985ba1d221f4c49512a6313c24b8cfa807f0fbc01f83e89c8b39146538585167539162c18581162507260e48b3b0af234c2705c44f023e382a721c57d0df539060d783430a99381e70383029c7f15ec04a4e3d823e37ba71cc5e10af614f271acdef234e1fd2430c5e110c119d617186751bdd33866708577190138c61718e309c670b8c6c64e318996047c22684a389460b1a717c39d0346142a328c4c70ca1380e5f484c7139d37f626284cd146537be17182c69bdb3a9c07c8eda98f331fc2b98c80950b124c63c47c9950a15ec54547ab999e15d466945a78cee0b1a041c08308cd0bae69582eb147d146670184b4845f0ea43d541f18af208ba0a1c4bf028506460f8819089d3133c274401f8b0e169a006c01f001902ee28c80ba87ef02b43e4404f87ee013a65ac599213d1f3e2c78dfc847308e43e7429f8b0e0a7a128c59304a120ae26884ae8a5b05546f643df82a237ba0bcc5890a5904e60bc8138819303241ef414d8b0a0532094c587196900360068128843f179c10f47c985e620aa3e2c3fb0f891d4e26787528d33161c3e444778d3211da432c4f910c91bf627a86fc818b03148914423895a108a716c4d70a1138a62f0879a860b17ac1824e2589ba41ba710c5932215387e1718e1891530a3c2c7854311510e661cc9045072d1c760e5871d219d37062be8dc09c330a7484e4e158982047c40d4e13a2fe17926d3c4db1b4d1c362f9870d062d375e28988449b2b0b7c2bf86e498730b746ca491985ba1b92371c4d90dc51f5e2bf87d688870e7422185088ccf12bc2fc8566846b0b7c03f84cd0cce08d248bc343100d1a6648b84830d31245e48b8487092630e248bc91708f2246203ac0751bae38626e7c1df01fe0ae2088cf651dda04446e74e0f823e0b640c482e301d244f41634e0d84fe3ff26a0c0ff1a81382e1d1832d0a3d382608f82c69c0f428415a45338b1214ca32bc5eb053a195a4dcc6d70d6a21124c7d0ad062111262e085fa847b144c2ee416b8fa61654299816b036e00f411e8448931b26e44c782d5131926e616d82d71371381616f82d915c5380e098813702fa12ba116c07b1e2101d603a8dd71dbe08b477b400f801e007c07b4e01818a024229ec5eb0a7937f62a1852e9bf341a41c88df787fe0eca6fac1fb0fa1146e37285d70a351b160fa86c5108937ce2c9874e9b8f075c6e34df181ba04ca31bc03b0c6d37be06e8171026537b6062803b011937a6058826504be06a2177c2ef082a32523acc58b0eb107062c981c09bcf007c00681da806f00dc0304de58b1a08241274dc1883216e26c9c0c30bf513ee2c8904c87f30fe47b08fab09f63ea21fcc3f91b2607b47b484fb1fb1364e6e084fb1c010fe61fc8fd6993303c464c4d3d8b260a2c2ea40278666009a668c5d720a932660ea82ac84433264668421d8442399c724821d1cbd345664a85811a29108e0be8422821f043c74481191b49043e08a810f1b2534ee1d98566874b34ec69e83a49b7b164c2cc84428237046c6de465b85be161403f84cd0cb51f462b987d09bc7167c2dc4de1868201226e3c5970a65)) (q (ReplayFast.packedGroup 6 0x18543458d9f15f209ec1338103060210541778413083a059c0c6825d0b1618c42b4862503ee1b340178230815317a462d85e90bce02a462b40a78bd2179c62b8c5b014e02a62ce85a501323162053c5e90bce315c02a80a705ee083416640a7800217a42f38c5700aa367c57c807517ea316c5ac8c55188a13e44058809101a17b42f880ab014e181427880b3016a02fc13d80a901321794410825d05ca168c37686f5082218d431786650d161a0c3278307083e061406085f90a2103061de85ed0be2159c2b481ff076607dc0108231021201fc1e48d4501fe064a05fc001015617a440680a70c0a13c405980b506d6179c62b80551b3e2be462a8b5909f201d45fa880b101231642c38b0f053e44b43a989e9037246540638a7503be35ac6b18d4d1ac234fc6b383fd030e097403f80c0814f000405585e90bce315c02a8d9f15f201d45fa8c5b101a17c417082f9015202cc62c843d0b0e029c2e940ab8bd2179c62b80551b3e2be403a8bf518b6027c277860505c202a462c8291003d02a62f8860e814f09cc30940998bd201d45fa85ed1c2609fc53a4075800201d404784eb0bd2179c62b84ef09e2015417882d10e122d6462a820d037202cc0d083150d1e29d42a681df1ad1023e6c783e880fb161c150407580aa0bc430285e700ea01f404785a518be1e2c638408f878a20ac1c0407d8bd23144622847f18b501d602a85e900ea019c1988c5a80cf0bc430282cd211604bc09684cf095e019c6c9407580aa0bc430282cd2116179c2f484d70bf6158462b882b00cf0f142c8816e8007133c001405b8b16427a02bc4eb1b4d01562f58bb30bd22eac02a8bad099e13ac285850903c62ea423c8ba680ab17ac5d9849911e901466a1816080630b74260881a805b13ac5fb4017867619ca009c4730061002600080f11881000e275850a800300043ca87190efd00060098489002600b414c802d0f7e000400980ab0132015402884d70bf600243c2874d0b1a166400b8dbd1022153c21088030eae145400181bd0d3e156c1228015877e0f2473e40098002004c3e0879f00ae205c2f286f30d8600242c484211096204a004c0a901320a54009805500a2002400a81db0a9e1a7a02bc0010b1e161c4088707084100b63948013802600b402b847f00ae004c01684810e8d015e42b80570e61005e05580170b1a16641da405780261efa029d1630545004e00980530f0a10dc2c9916b00ad014e009843700a6135c02bc4d90249014e00984370152026402b805300a2002400a85fb09f6458c356808f0426076c3f885c900b60e4419280671b0201d4237871a80cf1ee43d787570f65004e00987210faa121c3e3405b80ae015402880bf0e82377c0f58dc88027016c08c807d015602a404c8017002a1d0c3a385e50de61bac361866d021e13ac39980130b3a1cf4425873f00ce06a4053829504220c54845819f04b1029e05580170b1a413c69d406780fa0b84178806680271794375866d0de61b0c39880a700ae0154009873d0b42212c422873f0bb6144c15a82b90e760b842c485fb1b26136c16787370e2a047c392410f8e620154029810f0b3a1cf42d08ef308de150208cc4e50e8e1cc42f286f30dd61b0c336810f0b3a1cf42d088450a82176c23982b8821f01f430282e105e21cf4033c1f50e49016e033805b088e215a02dc05b00ce135c2fd85110ae245a4208832507160d1c02a805110ae214c4248821032236c202dc06700b601f404c805700a2067c2829063072e0e44192852510ae21242f290531065019e087807d01520264243847b111a210426b85fb0ae2019c139830f052a14442c685970822222443d85bd0daa1acc0ee822880cf121c07f805500a60c3408c82a700ce1fda08cc1190e5e07bc193430d80aa014c0288da103be220a02dc10f00fa015c0298051061a215c07f87f90ff6135c285830f00b636b42358da880b70154029811900b60a9c1d087f708d607bc779405b9cb60e2c02d430d80fa369c2438853061a38b4223430d8bca1bcc36186ed0eb6177c04c8009082210b440f808d0afa1334410853d04e609e43ee87a50a3e213c425884c84830394741410f8b7e043c3a185e50de6185437782410e5a177c03e805500a2135c2888411085a1c34395857d0e462084399827307da0e2c65742418e62179437686b300aa014400480150e5a135c0f6873b048212440de81db0ee217ec2c6873e84831d0c2bd807d015202640298273052a0c342fd88210b1a166412282410e7e1cac70e83c90ead07b61a39168821f16fc03e80a90132015c02a805300a2004c004810f023607b40cf80f709ae17ec2f286ed0d6624641a38597072a0a542938490923321240ee88338452039c427858d0f4916fe3a3885703db01f4004805300a2043c009811b033e03dc26b85fb00ae015400a80ff0b7e3bb46d2850503da07bc1c88ee31ca20d1c12181da8e5b111c39884790e591ffe35786488ffb138c2fd47fb9c5a1fe6420847b0e8d1fde02a80531dc207b477547f39b02045403a407d857a01f238cc4870e311fc602b805119251efe24c802c8f3b15cc82b47238bd2366a30fc32507d915562cb8b0e883715e40fc432780ae014c743846f1d65049602b8051072e150c092410b8b02144c085407d864e01f402b8051083615543a3872d0bbe) (ReplayFast.packedGroup 6 0xc0c355906f0b16078c57c441d80ea17d416385d90d050c9e32c89ab099a12e42fd864f16aa019c32084eb105618d48cb911300910b1e2a782c7064e17644f98bb3030e313c4928b6301fe29f420e860518da09bc2a2c1df1e8a446477a441d89e213ac0c081351da10c9e0c884770a9e313c4928b6301fe176484580670e3629f406f85a1160609e4056809b052a3c0a163c19116c6313c49285d913e60b841788bb3030e17bc1634187823a047c20e4075830e0c9c03a8c72830f0c9c0c34075805e01d474e41878bb227c44918c73032211dc16f82d916022ec438d8186864f15143478925064e1c545d943278d1e01d418185e1005e15142fb8669032211dc38481f714fa1c841938b028e2b01d418185e1005e1bec5b18a7d18da0a7433681df057203fc627468f80ea043c2a2c68f05b20b7c0c884770a8a2ecc3908b028a8b1a3c16f871503220bc416780df0e1201d423b854503721c6439088cf14862bf40ef8ef501fe2bda390c08f0e370bc4167870909ae17ec033823b047e0c541ef82ac8e3307dc5af8ac10fb608245b047158d1e0b64386c8f5090e2ea2344c6b10d7a1d72181c1910bb211dc4f68303098e130462e8c53079f019c280430398d631a42ef85d913da064401780750bca1bb437786c90a7a36545d78afb0e1207dc1048c670fa2319203ac4770ae243bc03a41918d9a023c2df84770bb20f3c26b85fb0b461a2437e830303211bf637e84eb1c5d0c0e260861283230b742f0819105ba15c4017868d0d0e24940c4830305c20b3c440811d01c21d2236ec48713cd0f3e1e786cd92062fec2438bf2879f0f3c047467393e6226c24c89ea8ab331ac2ac8c5c879f16fc23b85010bb2168c34784d7079e184c26086728a03135c8ac864109d61402339c57b0bc200bc34686870d9a0644492867316051b362f0906f0bf60b9c2c6861303222ecc6278c3718e2047c22787ac8d97047c82546ab89821334616468f8bb21a264f9868393ce121c44d46738312040a333c4bf13c919664d584c716b5193e4d584c116b1105620a84cd098e30ba20ac9eb098a27921e7c9bb079e2e6a1e1c09d20d905d6302817505f5004e80b8e6f203e4074785801320210f0604f80af034501d603a841518610efe1e1864f07820efc734464fa01a0f2473543c39cda40641e1900e8147028c2a0463589d635fc1e8882a8c6313c40afc5b30c090146028815e8c5f11dc312c0f302b1184e62d891b090e31122f8c2e31bde17be8d38e1884af0b8c0c782571c31176e0fd8564817f02fc5cd82db159d17662de84768b9303cc23145bf98e6248c2438c4c8b7b03cc43c45ad815e16ca2d1cc49123e121c635436d801e0ab2147c28f06d916860998df11bce0ab20cdc27505e20b4418a819b032a14e417486050806007c6d5436d88e614e44a440c783421442033c4eb00cd02460638090800300041b643ef80020fba2b0c0010fbd156e00086dc85130004144454180023622176c00105d914e600085ac824f0004093452f80021f0a215c00108550f9e00083e680e70004039451f80024652259c0012309124600090de89130004870447380021a3a237c00120b902ce00080b2888f0004824402580020092221c6bf108910f636486be88430dac1de841f8b4a367a20ec64118b510562c0857b1869104e6e989d105be2b921fed06f220602ea1f4c5810ca10f8e2d2875887b700bc36543cf85aa0b644e843bd8b0637521d0c65f096245cc14f436b8b0215d4619433189d6197c14f91730c810c9e0e287d6861b144c4fd42ffa21e12ca177c4eb0a110b9e27584cf09d2110a054c0a9187d0b962c8909e8543144c15042b583be381a150c29d208e37ba14cc1b7053d0a462d28591024a0f3c2e7425d8b0615d457f4259886616442d2854b0b9d093e14e802f046314540fd9047059107c6171865083df16642fd84b91d39078e62b870714e9064e27781fc81131664044824e832300bc2bd8e9c830f1264630416f8396071413b81f10d75059e14e81f882c30a7436041418a9601f2096c3a310c504962c385a50acd046614e83da821f00bc74e40c185b23a7205fc2d705aa2b9205ac2d51bf502ae16b8e9c815311e462440a7a182390a03ac57d0b0231a2017c0750bce00bc1f18c7080c71534297402f805e01d41c0405580021964012402f805e133c275805522c617ec03182cd0ac2181203ac02f09a201d402a808f09d621fc37e8e2e80c701d4053806317f5029e053806380c6015417b802f00ea17fc300914f03ce15346cf8667052641ec05580a91afa35a46ba81eb14f214e46bd40ab8b121d3c0a040a98a9a17b46688d6914ee2d740ef8c64814f018c02a82f700ea17fc0f38c6d16c631cc53e8d9f03be09fc1498d5e80c70b8403a85e70bb217c45fc8b6118de312c53d827f06021a24338909d124100be2f485e718ae00bc62c85870152029c628807517ea17bc05a86890d5602ac13985d3082202fc17082ff00c6197a05fc0b50d1217a42f38c57005e31642c380a718a201d45fa85f1060606344f4910b05ce30ea05ac5e90dde179462d40ab8bd2179c62b802f18b2161c05480a700ea2fd402a85f106020b8404cc65f059e108c2b3402f8b6a02a42f480a718a201d45fa85e718ae202c40480550bda17c462d80990bca1bb437986f50cca))))) (q (q (q (ReplayFast.packedGroup 6 0x6341824741979e121c47e44c5935a13144da473f8f2628c2323c64716ca13344d74647899613244d646358c8e132c31a425d853a097239ec18d219d1cee4c484cd150d0f2e26683ca8e6f12fc2628d0e83370a2c0cd435186a20cfc0124733883e4562398c731140612fc5144731899a130464a472f899a13045b4472d944a12fc4fe472b85be2baa394c4c1191d1c962ca909e8e431c84637857916011c862b9857f15fd1c6e26584c914051c665ba84bf16c902fe14e80be8a33133c28c471585b20b5c4bc46dd8906123c65c46cd8782143a355c8650ec612f4596468f8e264444341c5af07651a061f980cf013e1a02144c2891b0d19ee63c857d19c119ce64484c522d233d2338c57f0afa2c32333c9730af2237a32cc4c91929193e54c8479154d1226189850b09121442323ca7f099a260a31ac4c9130118be2cb8c428c3702b404d82948c3302740588444877b395c1de45f1a33a426c22245ef8a2e382a276c4ed0a191746245882e8b9700e420785ce811b027404645c9977a11fc5e045c58c32304423c8c0a8b7f186c50545a3880e06240c6895e8b172f4424388fe858f0b1c58c8cb88ab30b6c16e899c8aaf229c497807f11b5141e2838cbb090e24fa283c49308f22532280c4c913fd13e624c847f1299130e2c085751951052616f8148896b2574245893c86ef26341bb82d905be2b32252c0230022076a000c4050b8a10ec0008314884309f4204841f89a2107628c80dd0969105625e84c91505104e25f8a0887eb0b744e043db85ba37321e7c429087602ca1deca8f08fe2a4a1cfc39f07250e96241849b11750b4607a82d086ef0b744c6436b897a130c5ed43318bf21742196c89f1282373449340c7888e031c059432781ba04da181c30319f2121c4b14303893211fc4a842358b0a08d2168c0ef00490b1e243847912790b0e28584f1088d0a8616e871084b3037407b424b8d56199c4f44141986613344f7413b8aea092a05fc1fb017d043e27382c48107063403ac07f0749014e26b8784805b04ec016814100ea0bc423b80832116043c5818693186e014c4f9807f18c631b4384892501be2d8c0dc8a7d0a96062c0ef85cb1c02395204cc5a50b0e02620a0c075005a11dc0a0813a849f139c22782c48277043c09d8c63124a1204627423185b237420c3d13f0b4a197c83a875e8277043c5d98c6b00ea11dc26b878516c62c0c14e85d913e6061c16b8c4f09ae13ec8b18c3718e213340fd80bf0592316c33d84eb0d8e04ea0c8c1c50dd1043e23b802d00ea043c04780838d260bc416884d700ce422c0c8828f218e04cc6f8808283230bc427888730c0a112418a414d874603fc0ef8ef08283164c8b582f1227e38843c28693210a152c2838d3c821f043c0a684770ae2050487783bc828301d4016810f029a11dc145869302820daa0a6c08f021e1764386847700ea00b426b87850b7213ec8b181910462093c14e82a104b231146158c4b09d6190426681fb0299096614e84d70f0a08c416181fb04b2184a161c4d722c60b0a150c9ef13d207ec12cc4eb0c8220ac08e839b059246dc1f0424f89ae26ac1938b5516c22d640fd84eb0c820536415811d073605341f0423184b2233a0c8c7850b720644127823113ce30ac625811f0982038c1d1814c84630a742ef802f089e0a8408f82310587121c49042a1805e27944f783a30a2a09760fd8376849f26ac5ab8b5516c2078e08f844f04b906462ef802f13222bdc5798aff1582047c227904b0a2a0584351410f821e093c2ac410f8ab22ebc5ae829d00ea11dc26b84fb22c61e146248c3118ce2bec0fd82d70b7a27b472780bf18a613ac320882b023a31941cd8517029a155a05fc3a3089e047c1fa84a4805b02fc0168924817f1b3405f810f0ae201d423b90ef084201d423b857121de30c42c2857715f6107c633410f832200b40f185df005e233c48e82a1021d078e03a84770b261d3c87785df021e246c48a82dd23821c8a029c4df00a506460c8807508ee00b426b916312421e14467870711690646016891e817f064405f847700ea177c016802f123e23d448e81e3119e160c150cdbb2359078e2ef802f0b2643bc3a789151236160432391ac832300b4087c4770b7a226a05fc19100ea11dc26b8785005a11dc48f81e3017e043c26085011235064623b84d7005a172444d402d811e064403a802d099a0c0c0c8802d00ea133427d8487185504ee434882a805b168c23b84d7032204ec03a8785082600b427d916b22c60a845fd87cb03121bf46388c37189e04ec62d844f07460b0c08e82c701fe2d8a161c2c309490b1e16786cf02fe008c1dc8e231c023b62150c4d70f0a04ec20984fb077a0f6a016c5a3058e06445d98187189e2c0c09d841300ea0a84198802d16c50a860c88bb3030e04ec20982a0860713ec61b42a1989e316c2278bb317f617840178c6d05422d8a163c1910276104c2d181e307b5097619680e284b3121c57b41e383c601d2127c47709ae45020c8c19108ee16f4339402d8be2178414e84f917f2145412781fb0502113c164859d17ea19e401686710c0a0b8470c41e3877a096412e41918c5e1b744f940758b7e01d425c83030bb211dc2fd8191082a162c33984c718c6317c3ab832508c1064603a819108ee17d4163841d079e01d426084b90bf6) (q (ReplayFast.packedGroup 6 0x15cc33342a18b7a04b404480470bce233444c880b0af21fac481834707da46ac48541ef85ba0b6c449412d8112011c2de87fb03de15543a6812c83df011c04485bd0ff6179c0f785791d3a42942f286ef0dda177c3d28757064a0fb41508dcd098224aa150c8a30e4622720f7c5e50dda177c4498dcd214a2342096c603129502260238487093612640968089056e07bc2f286f50d161bb42ef82a115ee0b6c31289e7031237340818c2b09f63132150c047090e12640968089056e07b40f7c5e7164a12545e782db0af20d1c1518e9d07da077650c84c119cd04b609685bd0112179437a868b0dda121c02387fb03ba177c5938a1b031237340818c8709f634020eec1dd025b16f404485e50dda126424380470bce2c9424a876314321fec2bc875509821e4c1f68ce68113126c24380470bbe179437685bd10122fca023c84d008d0136199812c808f07bc023804d0f82213c19682a10ae2413404442a185ba179437685e70bbe0a82196c5e50dda1acc453889f0a2a009c827889c85430a84827832c90bf227c23c88a0909f013402381ef0f82241c48787570666413c48247c18bce377425a85750f820b7474e84c7099624ea3e0c907091624320f7c84d03dd1d362f385750eae3a7419284c107da184c241894683df1f042f286ed03de011c2ef884f05ba37343a6904f125d213e0f78047009a077445347c1808e243c3a6c1dd03df2134023804d03de179c3b185750eae0c941f683db05ba3a7426384c112a90f6e452847f114107be486847f1211011e42683db056e07bc0238493009a1d3416382dd0bce15d43d5ce9d097213043fc86fd032d1d364278a0c87b708ac0f7c84d07b607bc2f286ed05ba177c6e68047090e1d348278c868e9b077402343db890e01344278a1a83df011c26b874d008e121c0ee8c12808f1264249804d008e302c42684930932282c16e85e50dda177c6e68a850bce1eac0f740478932126c243804d0bbe217c2f286ed008e20e442b8c2f07b627aa023c02d008e179437685df143237348528c84808f17cc02387c090bf12642438c1090af0d1c6e348499252120c48a45559142120c44d40898aea15dc497404d90a61554429884909b6179437986150dda1b242de82c70aea14543ab9055064a06f40448785009a11e41998928809b16f41e38927009a14ba429c5bd00d5212642485550b7a0b1c427c575008d2126424884d83ae21ba424c5bd0932124c25a87ab008f14540239054856f1794375866d05aa0a7417182b7022636320eec1dd0ead211626787848abb06242ae484184f23ff23e6c1d310dd18ce3e68633067e1092399c73305520aac36781d904b120ce14e8dce905f42b40dc82cc903f13743c243759a220dd46f5481b98fe1c8c664481785ba0b6c4ca481387da23aa408c2dd05aa269a404c9d7101237348528bfc900713ec468455d93c2063c5194329900615741948c1c8b8310dc2e04199899e066212bc2d504ad028e17880a2901f0b5471a43fd89c20ff23edc5730fb50a062a18280901b15ec3b5422f89a608ba006c021001915862ef8e5e8a37178428d42ed9b860bb2038c0710ac108f62f0823c8bdb17b466840818b1a020206cc58101b114be283880e884b14bc15440898112109457a480393ba229c0c78a2c86e3404480b8371203916fe2df848b08fe281a1fac3f505be0b5c4e543f595be0b644d0416982d20fd440147fb8ff62024243880b91320b7c466480995d20b7c4eb4807968e0b644d4480382d22e7a3f5c49b0fd51fee16d82dd1126121c4cb47f98ff211e424988f88ff323dc2438bbc8fef126c241894e8fe324c426688aa8843107c1da80af22ce10821adc04306b51f463e891688fd7120c4844797889e195a39ac7350f2d1f7e288806a89fb099c27e81028d571aac3ef873503f60daa3efc79703f62efc25d8bc08fbb217466747978f2e334a259c2f905ee12ca3eacc09180d1e4e19283411d3a1dcc3ab873f8f261cfc2668c9c8fa30cdc168815888c312e423047158e2a25f416f8a4082bb067c26d8d4901ba05723e5c83b05b608aa3e3c7c7138e0b7c56d47c785ae0b644ce47bf8f7e271c16e8ba28f871f0c4e682d713451f0e16c82df15c11f0651682dd18391efe16a82d913b91d8e42f88768e67074c1b6472d924e121c63a4659897a1962395c0db02b113a61f690a509d21ccc19b83b48e531cb42668728878f0f1c65f849312a1104e3b1848b08fe2dca0b1c163082613342608c768a031cac63e85008f3f1e7c50884c914011e7e26584cd18fd104e0b1841313e91c6e38d879e8f73364418a47b39702121c47747af96f211e45c047ad99b211e468047a5914e1334497479f9902133450945c189e238b2140c3470fd5070628b8280832b026c17a8195038205f418a85c10c0913ce27986048cd71eec43388730cd51e5603f811f1c6d1e2e28b83a304b91dfe2f585e714cd1ce639c8c7b097e33123b1c8ed09262dda039c073100d0f3630e83cd07291cae63e8a0e8ab3156439589dc8ebb1d744cf82d915b91d7616f82d713911d6e558848b152d1d663ac899f05b6277a3acc2dd05be2bb225acdd909691b2e22686ca82f705ec8b382aa8ea72d343a4c47f16951d1e07982aa89db002415544c5898a131c2668b6a83330664276474385520aac6f38dda860b) (ReplayFast.packedGroup 6 0x11403c812306a200b205cc477008a02e40d6c2a702f102e623b80450fb602e403c8123194601640d682d1004a05641a7843e835b11dc02287db0172328c02c81e5067610fc26b83850d3e0e920bcc159011d02e603c854f0a520cfc16882ac808b0abc154804508ee02e48b1817908be0aaa0bcc0b908ee01142c3916b08fa02e423b80450b0e45ac349831702f21a642a581d3053e19ac10841798d26161c8b583170b4a1d7a05cc04508ee02e40bc87a90a921f8c8a2808e82f311dc21a8044817306b423b804502f210d4252808f228a135c292846701ea04043d0802d01720e9424b8cae835b11dc022854f0b1206b2137c1b904de1c4a21ac58d035b45ac0474045808a0aa203dc3eb0929014e03d8a0517762c4c64b81fb023e3b0a022c0530f521fac23b808f0fb6152402284d70fc60aac21a81ac86cf0d9c28841ad8b221d3c0d647f1877e32c23f5c05308ee1f6c3d4854900a611dc04787db09ae1f8c2a785fb07ba103401647db88ee45a404747a99b86001a39bc1fb0fb50bb61098217013a02b405882ec8b8f42f48624495877e2dc218bc5c70b9a20d4381831688fb425424a408f88fa023a2a4c1d3067e1f52029c2a908ee1ea402984770f52075c2a4916b04860c448568caf005a0e961d287368f53075c24ac02d08fb125423e47a1a0f61e842b7437f820215a2062c0c50c5d08d62f1823481a303446a54287850e0c2410982cc86cf0d9c1bf90848e07419c38147678a2a382a350c02f13de2bfc3908c7105be3a72292c6a1131d1216010801101ed0de604e80ad034908762cf85ba81af06940568294819311dc23e80d7019245a207ec0fd0f51032626b87dd06f210340648525081a1cdc1c2869f0372092410e88e1090a2caa39bc8c7090a2aa21c2c30f070a100c285440d8a120164206904286f3135c18ec3790a9d035e23e831d0e6e45a415780d70ece37aa03ccdc300f10d864638aa914b20d8407f8f1a8a4b0a9c0ac436195520d8455d449781aa44321bfc40d0a110de629285fa863b0abc23e854d06f20c7480e8deb06fe404218ec31d06ce1034716447d8fd6125c23e89528fd725942428cfa855f0a9401b82ae8fbb0a9401b82ac80ef02c403b41cd9c72073203bc09f210a01da1bccdeb203a0de480b47d585a20aaa3e0c0ff15511ece07f8b928f57330407f8b7c8f4b2a341d18aac8f27254c67d818b14411d564b280ff171d1d360fd8b208e57132c25e8a2a8d8b145c2cf86c48cc71d34046cd09147a25d469c8b9701fe2af423d848119c634a4395916b214a32c469a81df011a215c3318b4301ea09e403f80931c2e06d470d408d8a8e166c77a81590372079c0d981b501ea0234124426584ca16ca3a6c97518e21214684473789ae17ec2a7852705511cbe2b890ef0f211c8e7868f070b6e3bfa36dc9b91b81196632c86da8e331cdc64884bb19351c464858487181d1c1e6438487125d1bf6643847918f51b8637084cd097e2662370c99309822c1a29bc537099a12fc4e14537976a13044de44338a6e2ffc26089d2835b10cc0d686e08dbb261c2608aaa8ccf1cbc4d684bf136518f65a08718886b42bc04584350a21187e40888068aef15d42bb8b6c8c07063471945ed8bda12d22aac47917a914de26684bf13b1146e0ef8e5489070b8c31e853688b3047c3ba432d89a61ab215bc7dd10ba12f468642a3a26e1812150cba709062ef2054c6dd015107be59b87d482af073c156412d8bce14546d1412b922e138a05dc20701130b4c37b8df0808f011c04488f1090e2e0a044c047011224442f286ed0d661bbc2ef894f033a1fdc23f892112c202ec45582dd214a04ac0f68968825724c42c089310fe21c8c28d861f12b102ee02385bd0339022624c8493090e011c60a8cf7197a0adc26b8bd50b7a287c16e86fd0bf633b42b885e92355011e02388e70176011c04488e9090611fc47281ed11d902ee023808911de238c2de889505ba15d42f387571d3a0c9426088128113011c47380470112126424d848716ae07b45bf40898112121c0238b510936121c4d88b57017613348528b6681770b743d98575054102262de88e7008f179c2ef8047011204ac05d812d03de17943768677054615e40158e9d0972055c26584bd1bba225c37e88a282af12e433b802b0af2179c44f88f702ae36ec37e893a8547179437681ef0bce177c197889311a6373438885731006199a150c5e71d39078624588fc817704b42f286ed0cee022402385e704aa1f2c2bc802b1d3a1fe405d84bd03c2065a05dc08901760b1c03580290112011c095812d04aa179c2bc87cb1d3a1794376867700561fe449384bf03c224e205dc089025a17943768677008e095401587f90bce15e43e58e9d02561d5c05d8459124e12fc13a893882570224023812b025a124c40b82b70932121c2f38b15196e281c2bc87aa82570a8402380890926126409682b70546179437a868b090e179c58a87f90f9615e474e8029162a11dc63a84bf032e20b409582e1211e1f3c180827b078d0a860238089090e124c15042a385462f02150cb15058e1c1c547412d845602260238089025a16f415085e50dda07bc2ef832d0aaa373441c8848865b07bc2f38347065a15e42308e9c865b0fb42f286ed03de179c2ef889311aa235c6e6847f0982234446c8e9d09f6))) (q (ReplayFast.packedGroup 6 0x95c646443385be2bc44f18b53180a305c5d28433183602fc6134189831221a22d6c1070c0a02b42d641038fb6040c18e8eda81071de44708935115a020c4b241038ef21f6c6ab868d0d0e040c3874811834e1de416f881090ef0bac03a47b38f66340a434c9b71442387c4e748659a7232cc5cc8d0b168a28fc3988d1f017e2fc2431c59f1c1521860d385e106523552161c2c30fbd16de2f38d591aa635442db8d388c6f14b431b85108a7737ec29d485d8bd6179c5f7465192ca22b4403865090b724044bb88e111e6244c43a89748f831f04611484f9442120451a484997d20b8c5c742dd85ba0b544e742d185a236620ddc563037520464088af0902f205c3d0cd850f421bfa133c2670bd21f14689426785be099c4898c1709023082404c1a70bc2340c194896d1a822e4a133c7790bee1a3434586d50e1e202413348359a46340c240896c905b2fc44bb8c291732342c12b8d2a902f204c3ed880682fb311c853817d0c09204e2fb86ff0d16040c57182e3159520464f18c050eb201d2405caf115c6238456589a51c1e2cba404cdb50fb6040a3e0c7c11a450bee30282698c0e09a417d8023193d201e48082e311e51e863d088e0867f01fc19f40818b0a15fc659403b810200ec6f24463813e118a19fc11f1b650b4619f82d0900737dc28647f78fd61a3c30382110b6218123f5c5fd0c56159a00bc01705a11fa618b88d08253161c2d281290fc3174c679829e8f5b13dc32f41299bee04a23b6c62b0766181405782fa87630ec416847119a0a11e466e46958d2a1bea1a6c18f069913263b684bd09923242333cb4908f22d2a307d1130c8117261bb85c508263354197860f03c107a63d681e883c307842e4464d89a203cc20e440d89fa1fec1a78e9d081a10ca27ec5e90bd623ec2438bcc881b1b8439885370c1e199a0eec76306060ddc2bd85e50dda1bcc37586f50c2a19b434581dd0c9a1c442f48e9c83bb077474e85e90bd6103447d8ad70fd22f6a0eec5df138a13f42638e1503ba255470f8b8689fb1f8425d899909fa28a23f0c1dd136a387c452477d853a144c3be47dd845620ec2b288e70ff2183e171860e83c3124c0f0405589d6133c2a78054869b06244cd42af855e0d323edc18f031228d23e9cae311c2095c59547c192da2e4c5f582571a051ee62c0858316111eb60fb87d28317062c3ac818f14690aee31c82ba82ef10dc26b81768c7f16042c18ae685bf0b7c31f8af08f531b3c37b8df08c7f0b7c31f47599226062c4f146f7815a084c37b46d38af603021e9c33307a6009a2acc6e90e310e162f28e9d0dda1b4c2ac83850eb103de41280f68f4b25b466d847b1a051e860c489a48e9b0c0c6d887628e6b1fec74e4721866e0b422b2c3c7074d14c613d8564863b14c44bb40f9863a2d142bd8b3a8193032407c8d9c8d431c843504401a32610042e7472d887214420bbc17703461442395c2290ed625ba157c2af0af6236a089cf7502263c2a390c2d705b62e92386cce5097a347a37ec2db20a11a8657182d515e114ee4308d348a3b144c29d916d0a3919ae671874d1795111606784448a9315243048d328c7f0b744d245d98bb216042c18b048c4f335c67284191905148608f85208c271bf42be87ac82db05b423c81688c1315ec2c08cb28bb32c6c2c28c7a8b731cac66684c11429153e267862685bf0b7c16d89e28317062c0c48c208a9315f42bd8ca68a632e6407f8d0a8a4728145dd8b71192e383c60244ed8bc2182a094c5870252159a0c9c541088e064a26ec771231a34d224dc975115a254c4ad890112da24d40f188e0892f28545e58b21190633343d5807f023e384224ac52322de0ccc655448d92c211fc4a7447d92a211e44a1441f9a56342c240897687630ec420f446384020e4221fc5e90bd62f8a21ac5e90bd62f72206c5e90bd62f821eecd39107a34ca1d2ca15199a2f2c6418e0b1981014e1d28052877f124c39643a5877e03fc64643858d6646321b3cd2312da123466d435192e2337c2468d26869f0d3c2bf857d0af62c2a1a7c34f16721614652434f8b02160c588434d855e237a18ec57f0b0634ca15bc2b70d560f8439a4317890e126464242af8afe160c4b541eba0123f5c0f58fa884970aa40e784ec8383167c0e041f383e638144e741d1a14e3afa0bcc7a5157903263048dec817309b40f340458bb200be3ee802f008a0a9c0bc8476805f00bc23b808f09ae1f6c06480b9081a074205cc4770fb6023c022802f09ae032405c86ad070a00b41d281e50d3d03e607c8dae83a31ab40164141a312039a064c477005e023c26b86ad0a9502e6349885b055a117c3564059918e1f0452c402f81720164157854d0282016423b80b9055a00b422f81d1069a06bc39080c9011e0b9c1258613062e422c0178bb316c627cc6278c37160607cc05f431787be37c43f085108283016405c854d02820abe0e9802c828314c4016402f805e1c342dc8e9c81930504350405988ee011405c805903a60a9c157885b09ba118a02cc0b9055e0164064885b07ba413404740c9855e0164208831708ee02e40e8834d035e1e4406483a5126e126c41082792151016615783171946016218bc477055a0abc22f831c855f02e401184770a9a023c07e84d70c7e0d9c02c41ad8a821ee205cc477008a1f6c05c81ad08ee) (q (ReplayFast.packedGroup 6 0x13ac2b1855f0c0a392c17a813082570e3c1ca83ff0889043604f803881cb24d44bb88c712e223cc4b280a18b3e145c36d406d807e0af4156915900da01aa04bc379062901be14a831480db1c9402284eb099e451c32084af0a4e14ac2c483210c6204c401086231afe438c1c9400b80de002c0368097014246f400c81a307e60af4385813d0e2d00fe15582ad021a04d41e9812b00d6379c09b8105094a06cc27d869d007e126c2dc80e50a5d0e961d28ce287c32ab45c48d1b17c62cbc68e81df03f63eda1e9c12b094a0f4c035408b8c8a00f4231808a87a7177c0de84fb007e2f7c330825511ce0b1c29781970ff2067414e851522de0b5c0fd86b121821af430682c9093e0f820e0c51704b904ae15e80451152076435683f302560af4022858f0a86201421b8398826b0434035810d05560af402282ad026a151c0e084d9085a1f7c28490e310ed0cfe5f88d1f147e0c74120c11f1da1070615681351bce04dc082810d0ac206cc0de869d02c61ba421f88e70aca14bc0728945120225b43a8830c81cb090424b888b08f6340c5108c8d0a2603941e94135821a0aac15e82ad036600a434e833f0b5a1ba40f9866310ca18c409a87550482125c723847b04aa14bc51081c117b11d564568971120223cc4ad81c111c118c605680af05ea18c2120c24119991ba60b182550dd2159219fc10d05560af40148163055a1a740e981b30c0e16c48c7868f0042041409b85ff04aa239c2b2852f0dd20cfc24b847b04822aa45108c8d17b2077c08f807f1c551ba62bf84fd01561fe219fc935115a2404479895b067e2382120caad1712346c6788a2b03be03fc120408181022c4c2be8b448c0f1624389918f2322181c04e860520c60c52234c5850afe24ca086c2ab057a011415681b3037a056423487550d2604346f384a50cc2156409b83b909f207cc24d880103c61f142408aa91a0e2e145108bd914e6077c08f8f4083c7078c59a44f98cc21d8c40b86e909f1205e40387710d621af440b88fd11b224b40718954902f0c5c2438b25179e038c673480799ee121c4b047e38cda1f8c5c48d1b17c620cc67847e38d7a1f8c07188268fc712045ec41e399f62fa46898d29146a078c650475585560af40228de108d20aac15e872f02b20ab40de87550ab21f4c2ac8bdf008a07cc04688010a2a13b22d6c17f030216b2341c0ad015e0bd40af4469855a0aac15e815905320a7c15682ab057a1c7c0ac8299037a1d5425284690bf21a0a3e9c76309fa1ba43ae8e9c88d30d3c2ac8469064a1d340f9843f20fe20d22acc7790ab21dca3b2cd211a4a072c599475585560af4022834708c91c362bf857d14890a661fb918e807f0a640944037857a00b42a5803706d237ac01f87e30ec91b8e2168df68cd70be44bf452397de362c4ba8a3d1c1e347216ec2dd13c60b645d244bd8a4624d21eec3bb0e1a12f45c48be307ba306a2bacc0510d224d21a5c5e90bd623ea14bc2970aea0d2a298c75519f5142e1678df1015e060c0af44dd89c213ac43f850a87bb2cbc43a8d1c87772f2c5be8c0d16423394335853086f7185c11e40b189ba0f7201fc591016200fa0bac1c90ac221743d38bcb16fa30343358888816341e41dd86e3016216ac0ba402b887e15846118beb1a5a336c5c9802b1a621d4414e837a8f43210c61145f38be615ec22e4459887e1b9c2fb86b70cfe1162182ca3b1a0e346c1268d2683d3158407c83770dce1adc0f48c23184a463461441e98ac203e41bb86e70d6e1e842fb867f03d20c148b78d36860b463451d8b95167e349c171827b060907a65c981e910611e865f68beb231a2fc2278ca2108ea28d222ec43f1a6e342c5f88ce51a662e64116844b09e111661168459137e308a116ca3f17e208b45cc8e091a3d116643e845922de28da22cc87d22de2fac5c984591a2d070614e811f03810dd63a8845c86e3405c808837506e119463e98af083130ddc37f87a10df6201c33681888abb0ddc32886ff102e15720b8c4eb000638bc0b884b090ef27541cc48159476133465642cb85a60b2c166441d85be28fc659887716890ed620e83b5102a02bc8b384b0912f01fc5dd488f97da28ec6838d1b172a32b405f8b3e910b2f645f48475179521f65f68a3b1a3638f45ca430d853a0c32421cbeb05c62e4a418cc231a622fac5c98dc5167500ae0158b929003329c6988beb146e2e4c68b8b3b017e340a015cd3117d600ac59d43a599be145c1d247ed908622143f68801106221f405a888e912b17a42f58ba08a43329c5f58a371726348c68b8b3b00fe14822b6c56d0ace16c48c74783834e1e0a446c9ad05c626f2444c2dd1b061bea341c5690d0615b2041c1a7102201d40414883926a25c44a28901016b0ccc05a4813801e1ea237fc6a10dfe204c11642278bc6089c4a2487f82a21902278c29d0cfe08f20e8c4db0fbe142c8ae84f103a107be21f8af116a630946028c0d174a07bc60d8c270bc61e2a113c5e3199a338c3d58c830746351a090c121044e144c69a42cb859617fc2b7487b92ee24d44b8895312b625944ba844f09ce1282205c2cd0856102a3acc1a715e2278c5a9875918091e0e04189128eb3305c3ac807f0f051f4e56587d3166901d62918779034e21e43ed8074907f0ccc41f4879936e28844e78257146921a66508bbb16e2) (ReplayFast.packedGroup 6 0x13bc315910708e606141c8832501c607cc24d80bf025a01b40dc8acb15c626945a18b13165e03fc08f83a31d9901b63f981f7038a039c35886b90d76426432586690466053c074806d140903a60748896829f28ac03f8c96825b07cc394880081c7177c071814f02c206e424388d711ba232c464844f053a04b20dcc99716522c8c56a80e90ffe08a20b0c8db090e2c9a0a7c1410bbe2f7c3e387290e0e162c0dc894b0aae259c477895712d2229c0a78517089e058432441b98fe6121c0dc8b8119fe33f46748a1b03be0e8c03f8e5281c7038c45784871491038e1f0842d090e22dc45888bd118a1cac1ae80e2885b2a744c28aa515021e5453043e19182121c550424180160a9c04682bd008a036c2a384b7064e09048a284d9085a4294007856103ca085c2b287a50cc60cfc1f085151116172c30a81c504f23e7418787de8c2b2b2c59f8ae30cae1afc42545cb80b2293c53581fb1df9159612a85650a5e1fe439b819c8483002c04682bd00f212dc1938547054e011406d884704821214007835b03ca1ba419f85bb04aa239c29782c104f2077c0668fc08a6f072c6cb44b789d6133c41281308483211c2a38045024603d426b87d10262008c1938281058212dc2dd811515962b8c4d28b2b11c22cbc07f8240822b04544b688ad120214dc4ad4115822a07142e4c5c9146d045677381151b95172668b8beb0f6609022ddc059151a293c713898a896f0c941a784b70f8e00143ae44b7864a0d3c0f684fd096d14de0e2811f1e6d12de2f286ed0d663a7437080e70e5107b61a781ec8503032c39683f283db0c9427e8e9d0dc21ca43c4873a811b07b4046806a81d7459c0758682811b002c15382bd008a07b441c8281068e14cc39783d3011a039420c83ed096d13de5658b3f166a028458944b78ef207cc43284b70a2e167c24a8acb166a1b6c58944b783e6223a24ac2790b3e16ec36a86d70d921ad46fa884b169d106655a848115510f4e1e987c30eba0fd438a85e50b3e1bcc01f86c30c2a212c6f18ac308322b1a1e9c3ed076b2f7c74e87310dc214dc39f87370e3107b60058029057a01140f6848507a60ed422cc58f115210dc2a185ca876b003c0f28485008a211c06d87910c62459c1da83b90dd2089c0f9808d10ca1d5424b80bf0383070425b89a48383070459f8ae316562cbc589851710c507063a8875517be09e4048847b0a5e2e1453981c0817f07cc05f43b5899e0ed21e9c00f090a00a42c491470fed07b60f6804483e3011c42e81c90b5213dc0f841758ac2011c42e817509221e9c418825303920f4a129c25315e107a62b081bd0a8e12542e480f90f4e11646bc81e8892b151c2b081b3037a0d3c34e86550c46021444285eb0dce1adc220833119ca125469946238caa0d3c6bc838487ff0ffc6b782ea8bef11d45c743318102195413f833107fd16e6683847519bd0cc614983308aff09fc6b8457d8ce215fc2be8ac315a239cc57340bf817e293a112c225157d094e5a98c25182e2e9414e851304a6072a27bc27709ee06343cd871d17d913de5f484f71a5107c61bb8acb15c6269457881f116690ef61de8441956a2aa423a8a9a86ab1694389821b06aa0ebc22045a9934a09dc2dc4579971e349c4078be88923011c3bf8abd14e2293c3d385790921110604e86990b52150c2204355a31e0d5410845db8b1e1d3a290c27715c1142655a8ab914e2262c5358dfd1c51127e0238b53184a30a44258c2685d7011c42e87990dfe0bac0c68849187105ae1d5816b0ada3902198c6a9010209fc198818d10b2189c20c882286632cd45c78d27066232821e6ca71079a2afa177c4cf05dd07d633681f4821f144c08743d3808e1b441bb83d30a1209dc0e283ff107a127a27bcd2702de348a131c5910b4a03542a5842f0ba6331c67784f704c6197a06ac5a500fa173c6638cef01aa43dc3d6440986ee09a40238bdf039210cc368852107a617840f180bf04ee17dc2dc868b0e7909a62c385a5053e159c134865f081218ac27b8023015a084205fcaad1316130405f45d7922e0e022dcc9cf136e176c51e449f893e2fba284caad156a2aa427385088ac7138c35640bf955a2af44c58aa914b229ac05f8a8c893f127c5cb4519893e2fba284caad1536262c52c8e3114d512de21f8a2b140a273c51d89b7147a222c3c5449f9a3a066469a409197da2d3c5f18bbb17de077c1d1807f1f7e024472943d387a6293a248cabd1536296453581fb0bc62222186c43f1836308c5388af116a6309460b8ba51852113c2f081c50619118e0b184458bca3a7437685e90bae17ac21a86b3177e009c5da43ff942a273c4db85e310e10f4e5658b3f15c626940cc8b2e879b2ad454d898b149e29ac6fe85e30afe1e6a112cabd1576293c5358dfd04490df613c833183be01fc72641a3999a2df466f8a9b1796066608f880e82870df4694406d945628f40a18a208017002c155403f84f2384a005c03f00da456400582bd008a04dc035413d861e0c2c1bc85d30922181209bc4eb099e10dc286819903420c2c29c8604826b463c8c882f3012d000602288a903a60764392858f0d5a150c1f988050a820e6409a83cd026e02b427a8605000212da09bc53908e60cc209ac5a50c0d01b601f82bd055a45640368de700d604c68a381350c6204c432041358a32)))) (q (q (ReplayFast.packedGroup 6 0x17fc18880d1062500de00a803700ea01e42b080bf01f21e9c089809107c604b4248409180ea01e4005800f002a00dc05f80f9012104b60f88830822715846118a71174a30342f582528123391404840f9808e0f8c32a837701f207842f58e9c81f3176425a85810ba102fe03c807506ee005400781e9055101e603a8037002a003c0058079017e0cb402387a3012103a60e98072817f0f8c1aa407980f202fc0748799092203e46128af11852125461340f98f4e0eec2d485e305d503a62ca816a817f01e404280790102211c3d3829306ee0f34354833104fe09bc1ff4079808e16240b583770caa01e42e28293077a3a742f58d710afe148203cc0790afa1aa203cc70d149a16145454075806e0054007800b00ea176c03c87c10ca2160c3498090817b069c44880591da9024632881a701b60ddc07088470aea1e0c3ac88790fb601fc71d40798016003c00a80370c9a01d42ed8e8109a203d41bb804707c616942c383a107620a7c3bd837f09ea082c1e785d304e601e404887771d3a17ac6ad8a5b17460714566409186ee179437686eb0dea1acc336868b060e224419485a3039604b41a6818d112501e603c863f183a11fc609407986ee179437a868b06020c1c19485810f7206344464075852601d42a3807901f220b432888410a1101e614981a70c9a0ddc02383ab108e0d3c03c87771af21cd203ccd791d3a3ff47378f7504c2051c72e4075852601d4023885d0f3220b4328883901c2211c40887790aba09ec6b740759d020ec40e981af0a660d1c2a64037802a00dc03a807901d2102203cc075006e00542eb80788107011c5cb8c270a3228f203cc01500ea158c01b4075806e0054005869306ee03844238269008e10cc40587a300ea1e0a01bc037009f00540354037802a003c00580db034e00dc2a3886102260d2c15781dd061a1b442ae40379072002c0078015011e0d1c1bb80e1108e118401b86510102020a01bc29306ee04dc048803709fa3a7201bc4690b0a0c5a00ac00f002a00dc02282a91bce013c27581310cfa1d0a027c015001e00dc0038045009e1d0c33e85c109de11cc1f7404f802a003c3a180150a8e002c00780370552010425285c70a4a001c02284d7214a45ac06d82810b360b0403c8caf009e16ea03cc4891bd2068414a404f8e2a07b201bc00b006e000e3078002806f0054007800b01c2013c252874322d605c427d8587108e011c1dc8037097a202c21980bf02ee17046ff852304ee027405e807882e3002c027800f002a1d0c26b80410366036c149854702e242941408847195e10342dd4171802a151c149800b009e003c25281b30082036c01682a506d232bc1b08047228a0d5c1b8404f801e0aa200ac00f001600540228007055201040e987d104b219040058327002a0114003800f0552074c3e885c70052149406d8485009e0ee422c87910dd207cc05f822710ca198c3aa81c1092d013e2c486070ada013c347414f8346285209eca9b151a37f45278235131502462f286eb0cda02442be8e9d0afe2252048caef15c22cf43fa8ac8811b291c00fc47914910056014800f001603844238015003e163c8a38047097a10cc05f880b0cba148c13b8079036a085403681fb0122273a036ce5900da3f9a03ccff91cc201b61d1814e803f211c070801f099e05c200fc293008e21743d18377097a10cc43280bf101609fc7308d6f029e12fc0c440158b12451c2c4800f00160aa42b6916b090a1a3c3f5821905f5003e005808d00da0af403c8045002a007c172800f00d60fb419b8420825b23645988b25158e20cc56c400f8b0e16943a7813d090a003c1ad812d085210ec10085410df20c542e68394803f007c349806a825b16943f0401f80d60af40228175003e126c09680bf03c61c3c2408d071a12072c3f186b082eb0af4022801f026e13e43b181c502c7058c24c847f11a9058e46c8487164904de09b849908fe22ea09bca9f090e22fa00fc5870b4a458c2b3856908be0fdc1088023076637e4066801e82430c2c84290730c09005600a806d00d60af408ad0a50089033e3de830904ca186c1744015811a151c005806d057a0a9c05c804500f20054067848506b60b0401a8680819f19343a7859b03760ec200ac06d002a01aa05cc1b503ce09b404b40158016211c0468547054e01b406d8327002a16ec19f80b90e1e09e40e28115019a3e7205cc5c912d9005600580f5011a0d3c4238547054e01b415e8045026e048418184fd0bca1bb43598161038a1b8474e875d101a0c941e980b9019a0fcc04e80cf03ce0e3c0f58321002a1fa20b0c34f0ab21f4a09bc34f02531c5427e8e9d0dba12ec1fd4121869e1f1c3b984351d3902e61a78045024202e413987bd233a06d41c983210402008c679856f0b3a17f470983f90ec902e618a80b90d3d0486187837903ce1a7a074c26302e9038e6918a37031a308a036c08d00160a9c06d80e1057a01e4022824109f604dc423832700da1214007816303ca04a433083b9042e038c24d80bf025a125c07f869b0d6e03a412a40ff88f60dd41998c8c81d3071429b812081c7095447382c70a5e1fe40ce81fb01c607140ef8f8281c710b42438479117101b615e8079008a04dc19384fb108e10dc15380db01c203d426b916b0fa219f42e08dff0502458c2b8802309ca) (q (ReplayFast.packedGroup 6 0x333202fc0c5000200bc00a80270e4e017c2f584b50b7e1b4c66a40278b1a009c3fe40c5802a00bc000858d0f0a16942718291018a152c21785d3053e159c11b832107aa0ab40668390818b075c10d83d50a65017e00a802f03c1009e0eb8e410a65005601780010b1a45142fd84b9018a009c2b0805f008a006400a854900ee1e9405ac8e70e9610fc14e852f0a2618346d18697016a0ccc22d80ff126902d64a28cdf15361eac11e81df0c2e0ae203bcbd9179611ec480405f804e0314000858d0bf612e48a2802f00ee017c05480e905ba1d2c21f85610be6117406b8b9516a602d45b840d785ba10fc14e80d70666368c28980a7984a029c43e40d7980a2a3450282e3187102a60a78c0c80ef009c16e802f087e03142b080010b1a17ec25c914517da2fac5e58bbb00db0ccc0854027818a00042c685fb097245140178077008a006400a87f9058e009c473404f8bd603044d74027878e15ec222802705b20efc42f40278b02179422286ed05b21acc027802708f2144c50e404f853a17ac2ef804f1c722824503806d141d013e2ef87111996013c65f407d94be11e4530407781ae17ac06280010b1a17ec25c9145005e017c03b861f0f5e3a742c0857b16dd01de02f80d7018a451401780770151017e06280010b1a451401785a501de00b42a583530802049403e85cf00be03f203bc07702da118a03bc5810af601dc6018e73195502a60628001228a00bc07580ef0151017e146805f1bed03ae3df861308c5035e06280010b1a17ec25c9145005e035c07580ef005a123c15040ef8b4a45142c684370ba60a1414f8567046e1db424282ac81d703ac2f4816d1d3a16042bd8bb881d72efc23c8bcc81af2f0c23c8bd0818b00048a2858d03ae14cc0d7884d008a13fc19c838b0fd6143c18780c481a32f945e788fd03be11c2048c0cb0da2024406b811f01d6034460b40eb823e178422784e7058a128c28982e31849032e52c80cb155903a668b8ab9146e34b45c98199184501d603a8be8817f11fc530402f800216343a7802e80cb0af401bc2a9039e1f52017c001001616348b58551005e10fc41a85e10062011400c80151c4a02e42a3841f0c1200dc05f87c500ca2e1411889b680cb1f140658065144212044564065853a17843e286d105b2047c37287010df61abc32586a72182093418282c910aa32343c98513070638fc8c686db02960cac2298064817f344c55a8a35171e349c298811f0a8900de5ec8be909022402018c5e1087e000401b8075017e2e145c48b53136e113c273811f006216042bd8b71103e2e6205fc07505ba10fc14e8091019602fc06bc9e3144228ec227837b0fe902fe16e80750122178408f80d1184a02fc60b40d1831a19d2065c5e115762aa44c580bf8a26093a048c29d1a3628ac60d8aad03be0b8c0c68e0680eb30846898ab5146a047c2bc403797da29ac5a789cf174a2fa40ef818d057a069c15481b31ec900be000800b0b1a45ac2ef802f006e011400c85fb002a389425c807500f61d241fd80bf012246b205fc47f136101ee5bf848711d901d625c8e250bbe45ac03a81370bca1bb4375866d00f201ec048849907b502463428e390a7a09342c08c8a80f70a7403d88a3144e373c50b407b9c72345429e4079893211fc47c40778b021f2203ac4b90606179437687411c720f6c029c487143100de2c6916b006e187c029849908fe23a2029cb87136a17a42608e9d0b0215ec5b5881f171900de01b80530bca1bb433b849908fe23e403a89091ce61dd408f8a1c80eb33ac7398c0e80db113c1ac40538bbe1d042f5829d00a601b460f89db1822144c0ef844f0bba0b1430b846d057101b616a82e31ce6179451786ed023e169a029cc191ce6343a027c5130f2d00de01b847f14da05a44c2860314c100de2ef8aab14c62a7c55785e50bd2113c3be402f8002002c2c6916b0ec500560c385a5001f0bcc17a83cf0ebd002e42b81d7005e21ba003c419118d00060078015006e011415481bd009e000434990eb05ca12e414c89170ac20a7c5ef800703e607241b3800b0a2a182a005cd09172e34a46718a3d1a6a2fbc68e844b021d001e5ef84b5065e07842c180aa8003013c01b800f00160aa402081bd000e005402986550002040414f866100da07cc42e85610dce1adc1b3916f06a101b63308655065e07842f580aa80031ab400084e280a7013c01b800f00160aa42e38007008a0054077813501d2129414f84210772014c24d883503c61c3c2408c8d17b234240fd806c80a7003c01b82a9008a001c005804f01de03a42528015026a0a7c21081bd09f1013e027800f006e0aa40038045002a002c03b80bf00a620e41a084a50a8e024410084310725014e005800f006e0aa405f801500ee01142f88053094a151c100839e80a701e401b8015001e01dc2f8800b055202fc09a80db0b8e01141a3807501d6014c326874f0642149c1c94053876e21ec3f8805300f502fe0658db6812301dc2a0831101ae0c4a03cc037001e005403b800b055206f40038079094a0584268864d0e9e10842af809106220c4c30283790a3d0246300817b096101e601b8015001e01dc2f882a9026a002c022834700ea1cbc03c80eb0c9a1d3c13e83210a4e18041c980cb062501e61818129076a1d741fa859f007e058a03ac5890e26) (ReplayFast.packedGroup 6 0x2ae455e804d153501a6005806900d5020e1458593008a075c45485430c5e0f9429a4069802a000401880270516164c00c80450016413c422870517be003c2a1859d0ff201a40ce88e7058e02fc297406980d2020c01780a5014e0a74528897b14aa15dc7058a56814f177c36f813b058d029628a8517156d020e54a8a8f130629fc54887690bdd01a654b804f88f22a92018c069009e005401880270016000482786310ca635b4083866300ee020c2b087a5016a13ac26782ff0736239c1d3852f0123029421e884a810701dc42e859703ae451c18f874b044e239c2978075853a077c28b91250cae167c337831d0571013e0278069801601aa027c03100160054000904f009e191c3cf850100961c6a027c0010016413c034804f058e124c29784790c4224a2027c015001600c4000904f0ff2013c0ce40698002005400580310ff2413c2cb9147033a013c473852f0c22065a027c67b009e0f1c297804b8bca1bc44254031801600540188a6b1536262c26582d9009500c600583bd001600c4032ca5300a711e452a40318002413c00a800b033a0d8c31a877f00fa014c01881190896124c45d40538182260a018c493118500be2268b9c804f002c00a8001008e00c4029802700020054005803100a6011c42e82dd005e32d4054807500ca0d9c034829d012101a623a8bd880cb000400a800b0062014c2eb802f808e0b744268885005e0b8c0424053808e2174827884501521d2c2f180650106213431c805300d22d3c4db8b711712047c1118db880d314542f182dd00d202c414e80a70d82309433c887c81630ccc28a8bed17b22f8c0ef876b028a1ac42358e66814f0a742f185170cae1b0433786a30fea306c36589e280d32eec5028cad180a066464b4065808e217455e8abb14b229ac4c58a71155a145c14e811f0bba19fc3ba4031802a011c42e82dd0016000401887a7009621342b0829700d21a3435f86d5093e01945ca8b97173209fc10e4065808e1e9c42e82dd01622fbc5e58bf10bc615cc066404b90ba2af455d8a5914d62aa454d8abf0a2e0a7422585e30f3900c600580150002413c01884eb099e0af415482ab03aa03da001c003055500b60238aa91536112c0164031808e35b4329885d05ba02a43a585e3005a020c032851700622e145a789b717322dc44318b8880630b74018829d0095019616e8cad014e34da025c2dd03be145c89286c10b3e19e41164031818a2fb2016c047157a2aec52c816714d5002e00a80010016012c01687850b261a4c8b584d100620064145800f106a167415d8065014202e45c28b95136e2e5c5b88b891722382a05cc0a10172034405f813b0d4a0c12068c9750197120468440b99a5202fc69340a197da2d3c05f8bee80cb2ad40658a6a80630004016878509a2164c8b5804b001600c4029c0e917d500b600a804b0002002c2a3802d00a6389405c85ad000e01940508b85171e120447940a18cc603940508d070902349a050c51303be3bd4298831d0b3e1b6c3b040659a6234cc6918d2d17260284653405380160a5c029806900ca2e545a78b8f136e2e5c5cc8b530b3e131c068406580d2178416e829710ba033405887790da23a0411780648163178414b868d0dca19bc34386bf0d5e127c24180b0819b21745f68bef1c0603165f88695109501a60348bea80a72ad452c8a6b155229c412b88c6805b00040058015005a0064062402d8002413c00585470096005414b885d005a014c03485e1019a362c5ca89b717322dc45a9859f099a034613f81cc819b0af42d68f0b063a01ec7e581df102a01e203dc1b3055101e60ef82b3147630e461240699a6234cc6968b930f421b12029c2dd052e21745f68b4f139e2fbc5f58bf11776212c2f084cd0d2900b614b8abd157629ac554898b15722afc54685150b3e382c06c8aad09d200b2025c001001600542ef80470032389406280b900961e142c98df3051612e45ef8cc300f6003c2ce8069026e1d8c066807901a215dc09d86e705b2014a068c49911e101e65c38b8b16fe26d403c8b6a819b177c2f286ed0de61b0c09d8dd7098628e470a8d18817f1454253844280f318ec3b3406980d21d4c03c80be801f164c022875f001e10ec89f90630c0902fe5ed8be711fa2f945e7814d176d01ee0bf810702e644fa034c0bf14c5012e0008015008e002c00c80c501723894022836f0bbe11540b285470b5a012c03d8763026e033413084c50e7e179428a87570dda1bcc82a8657064a1b2436181c7037e0c6c034884b0ce60f2c2288334819b38940b2807b0bd60304029c3db0932014a03dc0470b5a02e403c807b01a2298a062ce25008a45ac26b859302b218dc318854701ea1f441408023039e00dc06282490406111c43b8e2c818b0a0c18784470a21017e0368b70805f17ac2b0829d005e0ef402f80c5066616041a8876b03ea1ac2062c8231941017e6418cd7142a0fa4606402f957234b407182b51845003e0078044804f03bc5be4015805e000400a858d228e01aa00ac02f00020054062802700be158421f888506ce03341de84f1019a03bc14e86a90e961c9c16c80d70d7e03ac07c8e3f0b7103e66938cfb0a26077c162846b0a7d03be2fb8b8481d7346c71f8d1e81af1a1418285130cae2e145c4824d171d03363a58cdf19ae28545be8cc1021e))) (q (q (ReplayFast.packedGroup 6 0x92015c005038613ac0018031000200ac022819f03fa10e421381ac805700ac000800509aa000c3c28547161e00c40068105057a011c437862d04863c2c7fe822b074e09fc02c4031800200142c6856a80570004001859703ae2c3c8a1806a802303944ba400b882e01aa001c00110a6001400084eb0006007c0224003800a0af40014005800a0004015801120b6138432190e70f3218a421f80510ac200f42a9804b00620134027851500a6002c5a28d1f173200fc435400b8a2a10fc0058b2f089a1852029ca4f157e087c55d404f8f3234d45cb8d1d16860a7422682d7012901363cc8a9b1642338c005c2d7001500c63cc8a6b00622b8a025c799157234b459d8d31092a34ca01ec001002200f4015403f853a11348584033968a13dc5a1403197e22fb424a8bee802300444298000805f02043138ce519be00bc13c81df1aba35943de919c805f189c3ec8ce48023001400086250022017c0158001161e163405b859709b6067c2a3863100950046000862511ce000401580450c4a136c0cf803f0002001401580450c4a007c272807700be060421f8011103a089c14e874b144600bc01887e70066145c32b91090d7e0e8c4258cb28067341c23d89708063346c03a8d1c805f33346728cdf190612846714011800200ac0cf84db008a0e34312801f161e0b0c2d88010803f0e340cf81fd087210dc21381ad0146431c30285b1052900160158001000a0114017801f08260004028802a805f013c01980010056001431490e709c2190c82d878f00a200bc1108191057d00be5ef878f0bca1bb433b86c900a60a74026802f0bea0adc3558031093a0b22029ca6914be29945208a6706d6087a028c8510089013e0158001000a00f600f8044806700ac00080050c5201143b1801f833e1d12002c01f000a01aa00fc005003e00ac00080f309be442c0198593032a013c02890a70fca00f48a1404f9bce048a019c4df01e6119c1929143037a1d32002c0010056189458784db033e007c0028033016e16342a386310c9e012e0d88247048a191434f90c705e6079a019c0010056189402284db033e00cc01fc4370fbd00ce000802b003e18940028b0f033e151c01980ed01e20742019c4db033e35240ad80330272032423e4005805600041c68b0f033e01142da80050b1a18c40d88087048a431c1798192800b007c01580010c4a2c3c2b8803f000a179437686b310760b5c22284c903961ce2002c08d05ae01942ef85e5088a1bb426487390a26001432b845714fe12fc548403f8b6a01f42cd803f15a611e456a403f8b6a15c413c803f1042167420881fd0023012c2778601218e08e414d80110351012e0cf815d02fa3afa00fc001003e214a017c02f0096292c2458a468097177c16b86e70d8e37d43ad402f955e122c54a401f8bbe000458785710b12165c2c78625003e17d4264863d0cb200bc02585e5106e1bbc40d402f97be297420a808314fd007e0008625161e16245ef858f0b2e15c400f802f0a0e013c4738053009630f408c404f809e2d94640804b18fd014e74e82d708f22ca2027c04f1b162dec562859f04f20b5c36c404f8bbe013c0258517197e332c0398b1e809f02ac58e402f961e15c42c48597003e00bc5e98479178900be587858f0b1200bc3338b0f0b12163c2aa804b08f22f5a017cbc71792012c5a4401f8bbe01f4027801f14a229fc5228a89053a00bc16b841a809f2a8c23c8a94803f2f7c2ef808300a600bc14e801f05ae177c0fc804e81072a5c5238a5315222a3c28b80738746113c12e406d8bc63612015c001005601a615e874700d500b631c8318805700ac000802d00da02dc252886e805702840008047057a00b43a390e700da08ac05b802b0f4601a403d8b0f05520ee45378de701060aac078847704aa14bc0e8843702de05543f8406d80020af401687470142011c2c78b0f03561094011802100e60e0202fcaa9153611ec463402d8002214c02f82bd014a000405080470a8e35dc14b8b0f209e16b4158830d0e8e1a847858ffd07ba00b413f831c80bf0af405280010142011c2a38d77052e2f7c05387810e8e02141b3806d0d22220c13f825b05aa21b429d916105c6045c02f8626814f02942a382bd000201ec050804717be136c58785ad0b363c2c02c831d0e8e288c23b822b0fda09fc1258ffd0042004414d824300a20a0445940a5800202840238bdf057a18cc27f83dd07761e6442d86a10bc60294014868d05521afc0de8225093e1bfc0c78d2b1a4e34a44258b8e814b0af4000863300d6000415e8633014213fc587888101da03c4023879903de0eec2f183dd17be1bfc0c281d080db2aec5358a8d15360b5403640a1800216f4050916309b601aa050c0010b7a01ac15e8001161e16242c687470a8e0a4c050830d1cca3ff2050c7cb0fb9020e5dd8bed14d62d3c5f18bef03be0e8c7e3406990ba2aec52c8a6b157a2a6c5568179149e145c2f1844d04b901364fb8ab280632a442458aaa804f009c51584bf1409009e26684c1192d005674083ed0e424562005c515038a13b2000c00b00d601a400a885d0016000401380310f0a020c2b080190516003c2ce8593209e21143a5804d01421e9415d83a5014a04ec28a86df053a2e1423d88f2814b362c69a829d03be144c89240a181422faa026ca8d155a) (ReplayFast.packedGroup 6 0x6401b833b07d90016005800309a21e1400b8009008e001400e81a70a8e3dd40c58010803b000c4378019854e456200bc0011b86002c43781d50006073c2759147099e153c257823f004a0eb4025401385460b32005c005002e002c0028001000619ac437876f1bce040408482cd0c021d3c349882b0562151c1e883d707b20c8402482a7003a004a005c0050016005e15e874280170004001866b000a21bc6f381090d3a12944178009008e072416f876f057a040415582cd01c20bdc300874f1056166c07d809f198e0f041f9840b017a1e0c08887590fb61e340154009800a000c000800b0b1a016c00b81d50011005e01d82ac8017000c02d80050002000c335886f037a20bc6f3869d0212005c2b88587004e002c01786550526151c0428019088100be4378005002e161c00580270ae219540de85ed070900667318d750031002e00080170b0e21bc417829300160004001866b1b860bbc22382e6804f005c2c385f90ae20004001866b000a21bc6f381090d3a20bc0de876f110e0b2c1668547075e157c19084b3004e0af415580e1034e00bc40482df1022040c3c1402f834e35e48108fcb1cde3dd41c28373028e101a013c003000200143b781db212212b41ce4017800a21bc0048041110100260008887059a17fc2b44005800600046e1886f03ae0764002908f025e11bc00484d30b2a0ea419e83f0801300046e1800310de07640eb8005211e04bc23780df008e20bc0de80930f46002401985f90a4e163c2958293009a00bc0138017059a1804257861d02560e02019c001000621bc0eb80050e9e0af43994017837a011c017803305261de40fb9135002e18641e1826b0bce050c2db404d83ae0a4c0ec809305be134469780e1054e1e0c40881a7017a398c3ed8f6e8013001443781d70002370c001908f025e11bc2759147099e163c25783ad0012012e166839d096500be55e85e70279002684682fc800b21bc00081d903a6000c6e185890e9e01540354003800601a40028001000621bc4fc84db001202dc8b1908f110203c40a88101059a180417b842b0a1900260008003161e001443789f90012416c1fe91450562379c0238109167634cc55c827911020a9c4b687b31dfd00260008003161e001443781bd001208fc2c6824305a6011c08e888101e60a9c3a5802f0a8e08ac70683a6805f2af45468ab9153620fc55640098002000c58784db000a21bc6e184a50b36220407880090202424416682cb02a2180440140058002000c43781d7000a1ab42c784db09be012c58b4005800618a4002400b85ee0834138400580062204079806b0002000c4378881054e27e481b80f303ae0a4c40c87cd105e370c58785890a4e14ac02387b70d9e288c0a9802f059a0b8417b804d001632bc731806107e63eec77f8447013e00ac18e85b3000901365278a9b157e01b4538402f842602741f98caf00bd005e16d8e6301021bf42f1802f16f9000e44080010006005c028808900a6011c02b81f710de06f411b84fb0d2616441c0842f009d005e0288001110202240fb80031b86015c2cc80bb04124134023886f037a005c1a886a91052167c026405780a20004440808900a600b40db886e80a7000415e8dbe80a300044408003109a022443781b70f5200a438f806a809f174c2ce804d905200fc1b3404b81aa150c1c0403f8d121dc201ec5330f5100b601686ce8063165c0eb8dc70672018a016c6f70b4100ae59f81df1595009e4f18c05184a30a45a9837d15e1006673182df003207dc16682e11ae6417a005c047184a002c6144019810200644f18c05184a2d4c578807f0a35006600c8b45173234dc13b81df1f81006616f827f1e0635d47e08d7320a201e4565400b984e2d4c0488c05184e0e8c60d40038002370c15e82a9055601ec044800300160814104823f046e011c00c85d5004e0b3c17c842b079e023a013c2bd0556036c15480411be2096402e916b195e02f200cc001057a0aac04480030016082402380db0552075c2a582ab01120824016823f046e330c3c28041037a370c00c81a709c600dc22f832306be0e1c1c485d3023616744b8851d12d900668b5843704b2174c2ff82ce8017000415e82a9055602240db804102021ea42c785a50436002c73890610b9d002e00082bd05520aac04481b70f52010408085a50436163c2a1808f22d612143f583b31bee1b32001c001057a0aac06d808900f60aa400181d7041208dc2a38165008e009c3db8d771ffa3c2c7e58059063a01e43da400380020af415482ab0112010408081b70f52000c2c48dc3001639c403887210672037416785ff0bf6086c27186e320d204340ff400b80020af415482ab011206dc3d480410202162400587fd0016069c00082bd055602241548041020214a4149809303ee036c07081bd08c2006404080bd05be204420e878304ce09fc3ed8d4e803304dc2f286ed0cca058c18187fb0fad002e00082bd055602241548041020206dc3d48003041a16246e1916b090a09643f582cf05f217fc223821b0d9a0eca002c72304f21e1c7fa8e6107923fea001c1b70082370c2a682d11ce1000600080050006015c00540038002000c00282bd0b7a01ac26e82aa801b16c42d780b2800700ac0008005000600c400684d500d2011400c806b01e6119c1a4833702ae)) (q (ReplayFast.packedGroup 5 0xc42a3803880171014201860480132c3c11d90c6800f001442980010006001417889f90e1201146e184db003e431c277825f018d00160008003000a001c8278e2500d5001e1788709000e1a4c27d82e501320fdc40991350559001e8458045022a001c156836d04b212141a280350582151c392803c800f0bc48458709008a06dc0038009001a002c89a87ef012d002e6e1805b041a16841a1800a801b0bc404d887309560c52005c13307ce008404583ea8013108c1e2400780524514033802c800b00046e18003000a001c0eb8709047e08dc43382f1062a438c0048873001e14e42d582890b3a06f410481f7001a0044005883480231d8c01f848c801b003441a803f019634a2006c763093200fc403400b807e25d2004c8730e0617ec384820504120bc484580090016138c84284a902bd002e43985fb05e2422c02280c30a06008400d8605081e0e42004d16b0e9e42142d98120800f0014000800305e20ab4003913f0a5a0942003c001055a000c3848005040e01140038067002a01aa003c709040a0824178850a800b0004001908b0e1200140db800700820a9c08082590f760bb42c4874f07bd001e002800300020bc43848045000e42243f7800b01321ef48ce8008801700040018709000a001c3f782f11b86002c32f8183051d002e033870904be1fbc84580451b8612ac3de809b027e031c09985f900421faa003c001000a000c38481b705e2011418a887321c6001c8428379034a084c069809900130e642a3852908ca01aa003c8732116011403381a10b42001c28290630a4e21da003c2f11b86004c0068604800b000400182f10e12011415482ad000a002404c800706da0a1c04b8212800f0004001800900160bc402282ad000a0264070908b023a1c240fb8dc3002219ac2688017062a06141f6832500321de43878007003a25d44b68935115a179c2f081c50cb5007600e80e70d72192c0a4884e803b348c2408d0280331d8c09b814102c5005e239844909e500461788045000a02648458dc31be20f7c016809b015e060c02e83150046080430281ad0b860e5a005c7cf008900260008003008a0ab400282f121161c24004825906da121401a80430582151c29982130f62025a004c00100060114156800505e21c24004800b0b361d3c1fb850a8017002400082ad0006011400282a9068e002c1f680ce80170004001908b055a01141a382f1062a0fb41ef400980020ab4001804521160bc4384820d041e00546f883df013601ba002c2f12116019c6f883df015a026c0c183150c0a0a542d2867d1025000e000800304ea005c035800b10de000c0008dc3000a) (ReplayFast.packedGroup 1 0x46e18003008a1c24178800513f2001c64c8205040e156c093809f06ca0024005819b008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25421 : (runProg 6 (evenMask 217) (s25421,get4 s25421 0) p25421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h44 h52 h64 h76 h84 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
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
  have good : Claims4 f s25421 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4464 u124 124),Z7705,(R u1 Z5 1)⟩,⟨Z1049,Z5008,Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z5601,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u123 Z3256 123) 127),(R Z6881 u52 52),(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩⟩,⟨⟨Z268,(R Z4700 u115 115),Z268,Z268⟩,⟨Z1205,(R (R Z5139 u84 84) u107 107),Z1205,Z1205⟩,⟨(R u44 Z2249 44),Z5714,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3611,Z7038,Z3611,Z3611⟩⟩,⟨⟨Z514,(R (R Z4824 u76 76) u124 124),Z514,Z514⟩,⟨(R (R Z1628 u28 28) u64 64),Z5255,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2482,(R Z5804 u107 107),Z2482,Z2482⟩,⟨Z3876,Z7241,Z3876,Z3876⟩⟩,⟨⟨(R u71 Z749 71),(R Z4910 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1833 44),(R (R Z5475 u91 91) u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2789 62),Z6717,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R (R Z4156 u84 84) u107 107),(R Z7472 u52 52),(R (R Z4156 u84 84) u107 107),(R (R Z4156 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4520 u107 107),(R (R Z7768 u28 28) u52 52),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5027 u107 107) u124 124),Z1079,Z1079⟩,⟨Z2054,(R Z5636 u124 124),Z2054,Z2054⟩,⟨Z3357,Z6910,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4742 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1251 57),(R (R Z5159 u84 84) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2316,(R Z5736 u124 124),Z2316,Z2316⟩,⟨Z3735,Z7073,Z3735,Z3735⟩⟩,⟨⟨Z620,(R Z4845 u76 76),Z620,Z620⟩,⟨(R u65 Z1698 65),(R Z5275 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z5840,Z2585,Z2585⟩,⟨(R (R Z3990 u76 76) u91 91),Z7295,(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨Z804,Z4933,Z804,Z804⟩,⟨Z1877,Z5513,Z1877,Z1877⟩,⟨Z2829,Z6751,Z2829,Z2829⟩,⟨Z4212,(R (R Z7529 u28 28) u52 52),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4582 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5059 u84 84),Z1114,Z1114⟩,⟨Z2078,Z5668,Z2078,Z2078⟩,⟨Z3428,Z6940,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4762 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1450,(R Z5210 u91 91),Z1450,Z1450⟩,⟨(R u62 Z2358 62),(R (R Z5759 u107 107) u124 124),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3787,Z7175,Z3787,Z3787⟩⟩,⟨⟨Z655,(R Z4864 u76 76),Z655,Z655⟩,⟨Z1749,Z5307,Z1749,Z1749⟩,⟨(R (R Z2638 u52 52) u59 59),Z6173,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨(R Z4036 u76 76),Z7326,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩,⟨⟨Z871,(R Z4970 u107 107),Z871,Z871⟩,⟨Z1928,Z5544,Z1928,Z1928⟩,⟨Z2908,(R Z6791 u52 52),Z2908,Z2908⟩,⟨(R Z4322 u91 91),(R Z7586 u52 52),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4636,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),Z5690,(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,⟨Z3524,(R Z6982 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z440,(R (R Z4782 u76 76) u124 124),Z440,Z440⟩,⟨Z1553,Z5232,Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z5783,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3835,Z7204,Z3835,Z3835⟩⟩,⟨⟨(R Z704 u94 94),(R Z4885 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1773,(R Z5450 u91 91),Z1773,Z1773⟩,⟨Z2749,Z6415,Z2749,Z2749⟩,⟨Z4094,(R Z7409 u52 52),Z4094,Z4094⟩⟩,⟨⟨Z938,Z4988,Z938,Z938⟩,⟨Z1965,Z5563,Z1965,Z1965⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6834,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4394,Z7635,Z4394,Z4394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4481,(R Z7725 u52 52),(R u65 Z19 65)⟩,⟨Z1058,Z5013,Z1058,Z1058⟩,⟨(R u71 Z2018 71),Z5609,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z293,(R Z4714 u124 124),Z293,Z293⟩,⟨Z1222,(R Z5144 u84 84),Z1222,Z1222⟩,⟨(R u44 Z2253 44),(R (R Z5720 u107 107) u115 115),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3616,(R Z7043 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4829 u76 76) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1637,Z5261,Z1637,Z1637⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z5812 u107 107) u124 124),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3881,(R Z7254 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z770,(R (R Z4916 u84 84) u115 115),Z770,Z770⟩,⟨Z1854,(R (R Z5486 u91 91) u124 124),Z1854,Z1854⟩,⟨(R u126 Z2803 126),Z6724,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4164 u84 84),(R Z7499 u52 52),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4532,Z7797,(R u1 Z37 1)⟩,⟨Z1086,Z5033,Z1086,Z1086⟩,⟨Z2062,(R Z5650 u124 124),Z2062,Z2062⟩,⟨Z3376,Z6918,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4746 u76 76) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R Z5163 u84 84) u107 107) u124 124),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2325,(R Z5743 u115 115),Z2325,Z2325⟩,⟨Z3756,Z7095,Z3756,Z3756⟩⟩,⟨⟨Z632,(R (R Z4850 u76 76) u107 107),Z632,Z632⟩,⟨Z1714,(R Z5281 u107 107),Z1714,Z1714⟩,⟨Z2602,(R Z5848 u124 124),Z2602,Z2602⟩,⟨(R Z4002 u76 76),Z7300,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z808,(R Z4953 u91 91),Z808,Z808⟩,⟨Z1902,(R Z5523 u107 107),Z1902,Z1902⟩,⟨Z2855,Z6757,Z2855,Z2855⟩,⟨Z4224,(R Z7559 u52 52),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4598 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5064 u84 84) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2082,(R Z5674 u107 107),Z2082,Z2082⟩,⟨Z3454,(R Z6957 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4769 u76 76) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1472,(R Z5219 u91 91),Z1472,Z1472⟩,⟨(R u62 Z2365 62),Z5764,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3803,Z7179,Z3803,Z3803⟩⟩,⟨⟨Z675,(R (R Z4869 u76 76) u107 107),Z675,Z675⟩,⟨Z1753,(R Z5421 u91 91),Z1753,Z1753⟩,⟨(R (R Z2715 u84 84) u115 115),Z6245,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,⟨(R (R Z4044 u76 76) u124 124),(R Z7333 u28 28),(R (R Z4044 u76 76) u124 124),(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨Z883,(R Z4974 u115 115),Z883,Z883⟩,⟨Z1937,Z5548,Z1937,Z1937⟩,⟨Z2917,Z6799,Z2917,Z2917⟩,⟨(R Z4340 u91 91),(R Z7592 u28 28),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4652,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5112 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5695,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3534,(R Z6993 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z462,(R (R (R Z4804 u76 76) u91 91) u107 107),Z462,Z462⟩,⟨Z1565,(R Z5238 u107 107),Z1565,Z1565⟩,⟨Z2429,(R Z5790 u107 107),Z2429,Z2429⟩,⟨Z3854,Z7215,Z3854,Z3854⟩⟩,⟨⟨(R u7 Z714 7),(R Z4890 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5456 u91 91),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R Z2767 u113 113) u125 125),(R Z6443 u52 52),(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,⟨Z4108,(R Z7421 u52 52),Z4108,Z4108⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z4994,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1971,(R Z5570 u124 124),Z1971,Z1971⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4408,(R Z7647 u28 28),Z4408,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4490,(R (R Z7746 u28 28) u52 52),(R u65 Z23 65)⟩,⟨Z1070,Z5017,Z1070,Z1070⟩,⟨Z2030,(R Z5618 u107 107),Z2030,Z2030⟩,⟨Z3328,Z6901,Z3328,Z3328⟩⟩,⟨⟨Z297,(R (R Z4733 u76 76) u84 84),Z297,Z297⟩,⟨(R Z1229 u84 84),(R Z5149 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2257 44),(R Z5727 u115 115),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3644,Z7053,Z3644,Z3644⟩⟩,⟨⟨Z551,(R Z4834 u76 76),Z551,Z551⟩,⟨(R (R Z1654 u94 94) u128 128),Z5265,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2506 u108 108) u128 128),Z5819,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨(R Z3914 u91 91),Z7266,(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩,⟨⟨Z779,Z4925,Z779,Z779⟩,⟨(R Z1866 u108 108),(R Z5495 u91 91),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2812 126),Z6735,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4176 u84 84),Z7506,(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4548 u124 124),Z7802,(R u1 Z42 1)⟩,⟨Z1100,Z5038,Z1100,Z1100⟩,⟨Z2069,Z5657,Z2069,Z2069⟩,⟨Z3384,(R Z6922 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4754 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1353,(R Z5174 u84 84),Z1353,Z1353⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z5748 u124 124),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3775,Z7109,Z3775,Z3775⟩⟩,⟨⟨Z646,(R Z4855 u76 76),Z646,Z646⟩,⟨Z1726,(R Z5293 u115 115),Z1726,Z1726⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z5858 u124 124),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7310 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4957 u91 91) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z5529,Z1914,Z1914⟩,⟨(R u127 Z2866 127),Z6764,(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z4232,Z7569,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4608 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5091 u84 84) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2099 57),Z5680,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3471,Z6964,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z368 71),(R Z4773 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5224,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R Z5769 u115 115),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3809,(R Z7186 u52 52),Z3809,Z3809⟩⟩,⟨⟨Z679,(R (R Z4873 u76 76) u107 107),Z679,Z679⟩,⟨Z1758,(R (R Z5434 u91 91) u107 107),Z1758,Z1758⟩,⟨Z2719,Z6307,Z2719,Z2719⟩,⟨(R Z4064 u91 91),(R Z7341 u52 52),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z897,Z4979,Z897,Z897⟩,⟨Z1953,(R Z5553 u107 107),Z1953,Z1953⟩,⟨(R Z2926 u128 128),Z6811,(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R Z4356 u91 91),Z7613,(R Z4356 u91 91),(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4662,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R (R Z5125 u84 84) u124 124),Z1177,Z1177⟩,⟨Z2204,(R Z5703 u124 124),Z2204,Z2204⟩,⟨Z3575,Z7003,Z3575,Z3575⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4809 u76 76) u91 91),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u127 Z1583 127),(R Z5245 u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2437 127),(R (R Z5794 u107 107) u124 124),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3861,Z7221,Z3861,Z3861⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R (R Z5462 u91 91) u124 124),Z1819,Z1819⟩,⟨Z2772,(R Z6495 u28 28),Z2772,Z2772⟩,⟨(R (R Z4132 u84 84) u91 91),Z7437,(R (R Z4132 u84 84) u91 91),(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨Z982,Z4999,Z982,Z982⟩,⟨Z1975,(R Z5584 u124 124),Z1975,Z1975⟩,⟨(R u62 Z3183 62),Z6860,(R u62 Z3183 62),(R u62 Z3183 62)⟩,⟨Z4426,Z7668,Z4426,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4506 u124 124),(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨Z1075,(R Z5022 u107 107),Z1075,Z1075⟩,⟨Z2044,Z5625,Z2044,Z2044⟩,⟨Z3341,Z6905,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z319 71),(R Z4738 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1233 u84 84),(R Z5154 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u44 Z2261 44),Z5732,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3710,Z7059,Z3710,Z3710⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4840 u76 76) u107 107),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u1 Z1663 1),Z5270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z5828 u115 115),Z2560,Z2560⟩,⟨(R (R Z3978 u76 76) u84 84),Z7275,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨Z794,Z4929,Z794,Z794⟩,⟨(R Z1870 u108 108),(R (R Z5506 u91 91) u124 124),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2818 126),Z6743,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4196 u91 91),Z7513,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4562,(R Z7821 u52 52),(R u65 Z65 65)⟩,⟨Z1105,(R Z5047 u115 115),Z1105,Z1105⟩,⟨Z2074,(R Z5663 u107 107),Z2074,Z2074⟩,⟨Z3415,Z6934,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4758 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z5181 u84 84) u124 124),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z2348,(R Z5755 u107 107),Z2348,Z2348⟩,⟨Z3782,Z7155,Z3782,Z3782⟩⟩,⟨⟨Z651,(R Z4860 u76 76),Z651,Z651⟩,⟨Z1741,Z5300,Z1741,Z1741⟩,⟨Z2632,(R Z5869 u124 124),Z2632,Z2632⟩,⟨(R Z4024 u76 76),Z7320,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),Z4966,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1922,Z5539,Z1922,Z1922⟩,⟨(R (R Z2899 u52 52) u64 64),Z6770,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨(R Z4246 u124 124),Z7577,(R Z4246 u124 124),(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4616 u107 107) u124 124),Z162,Z162⟩,⟨(R u7 Z1146 7),(R (R (R Z5100 u84 84) u91 91) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2147 44),Z5684,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3512,(R Z6972 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z398 1),(R Z4777 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1510 62),Z5228,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2388 126),Z5776,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3829,Z7196,Z3829,Z3829⟩⟩,⟨⟨(R Z699 u94 94),(R Z4879 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1762,(R Z5446 u91 91),Z1762,Z1762⟩,⟨Z2741,Z6347,Z2741,Z2741⟩,⟨Z4084,Z7370,Z4084,Z4084⟩⟩,⟨⟨(R u90 Z910 90),Z4983,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1960,(R (R Z5557 u107 107) u124 124),Z1960,Z1960⟩,⟨(R u57 Z2944 57),Z6824,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4380,(R Z7630 u52 52),Z4380,Z4380⟩⟩⟩,⟨⟨⟨Z263,Z4684,Z263,Z263⟩,⟨Z1195,(R (R Z5133 u84 84) u115 115),Z1195,Z1195⟩,⟨(R u44 Z2245 44),Z5710,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3593,Z7019,Z3593,Z3593⟩⟩,⟨⟨Z496,(R (R Z4817 u76 76) u107 107),Z496,Z496⟩,⟨(R u127 Z1595 127),Z5250,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2454,(R Z5799 u107 107),Z2454,Z2454⟩,⟨Z3868,(R Z7228 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z742 71),(R Z4904 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z5467 u91 91),Z1825,Z1825⟩,⟨(R u62 Z2781 62),(R (R Z6563 u28 28) u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4146 u84 84),(R Z7459 u52 52),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨Z1028,Z5004,Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z5594,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),Z6866,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4450 u115 115),(R Z7691 u28 28),(R Z4450 u115 115),(R Z4450 u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4470,Z7713,(R u1 Z6 1)⟩,⟨Z1050,Z5009,Z1050,Z1050⟩,⟨(R u71 Z2012 71),Z5605,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z3257 127),Z6884,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z269,(R (R Z4702 u115 115) u124 124),Z269,Z269⟩,⟨Z1210,(R Z5140 u84 84),Z1210,Z1210⟩,⟨(R u44 Z2250 44),(R Z5715 u124 124),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3613,Z7040,Z3613,Z3613⟩⟩,⟨⟨Z515,(R Z4826 u76 76),Z515,Z515⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5256 u124 124),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2484,(R (R Z5805 u107 107) u124 124),Z2484,Z2484⟩,⟨Z3877,(R Z7246 u52 52),Z3877,Z3877⟩⟩,⟨⟨(R u71 Z751 71),(R Z4911 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1836 44),(R (R Z5477 u91 91) u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2790 62),Z6719,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4158 u84 84),Z7489,(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4524,Z7769,(R u65 Z33 65)⟩,⟨Z1081,Z5029,Z1081,Z1081⟩,⟨Z2057,(R Z5641 u124 124),Z2057,Z2057⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z325 71),(R Z4743 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2318,Z5739,Z2318,Z2318⟩,⟨Z3737,Z7075,Z3737,Z3737⟩⟩,⟨⟨Z625,(R Z4846 u76 76),Z625,Z625⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5277 u107 107),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2586 u52 52),(R Z5841 u124 124),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨(R (R Z3992 u76 76) u91 91),Z7296,(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨(R Z805 u76 76),Z4934,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1879,Z5515,Z1879,Z1879⟩,⟨Z2831,Z6752,Z2831,Z2831⟩,⟨Z4216,Z7532,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4584 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z5061 u84 84),Z1115,Z1115⟩,⟨Z2079,(R Z5670 u124 124),Z2079,Z2079⟩,⟨Z3441,Z6947,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4763 u76 76) u84 84) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,(R Z5211 u91 91),Z1461,Z1461⟩,⟨(R u62 Z2360 62),Z5761,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3789,Z7176,Z3789,Z3789⟩⟩,⟨⟨Z657,(R Z4865 u76 76),Z657,Z657⟩,⟨Z1750,(R Z5308 u124 124),Z1750,Z1750⟩,⟨Z2704,(R Z6195 u28 28),Z2704,Z2704⟩,⟨(R Z4038 u76 76),Z7327,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨Z876,Z4971,Z876,Z876⟩,⟨Z1931,Z5545,Z1931,Z1931⟩,⟨Z2911,Z6794,Z2911,Z2911⟩,⟨(R Z4328 u91 91),(R Z7589 u28 28),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨Z194,Z4640,Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5108 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),(R Z5691 u124 124),(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩,⟨Z3527,Z6983,Z3527,Z3527⟩⟩,⟨⟨Z447,(R (R Z4800 u76 76) u91 91),Z447,Z447⟩,⟨Z1554,(R Z5233 u124 124),Z1554,Z1554⟩,⟨Z2396,(R Z5784 u124 124),Z2396,Z2396⟩,⟨Z3837,(R Z7205 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u7 Z707 7),(R Z4886 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R (R Z5452 u91 91) u124 124),Z1787,Z1787⟩,⟨Z2755,Z6423,Z2755,Z2755⟩,⟨Z4096,Z7411,Z4096,Z4096⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z4989 u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1966,(R Z5564 u124 124),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6837 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4396,Z7636,Z4396,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4483,(R Z7734 u28 28),(R u65 Z20 65)⟩,⟨Z1062,Z5014,Z1062,Z1062⟩,⟨(R u71 Z2019 71),Z5610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨Z294,(R Z4716 u124 124),Z294,Z294⟩,⟨Z1223,(R Z5145 u84 84),Z1223,Z1223⟩,⟨(R u44 Z2254 44),(R Z5722 u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3619,Z7044,Z3619,Z3619⟩⟩,⟨⟨Z547,(R Z4830 u76 76),Z547,Z547⟩,⟨Z1638,Z5262,Z1638,Z1638⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z5814 u107 107) u124 124),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3898,(R (R Z7255 u28 28) u52 52),Z3898,Z3898⟩⟩,⟨⟨Z771,(R (R Z4919 u84 84) u124 124),Z771,Z771⟩,⟨Z1856,(R Z5490 u91 91),Z1856,Z1856⟩,⟨(R u126 Z2806 126),Z6726,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4168 u84 84),Z7501,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4536 u115 115),Z7798,(R u1 Z38 1)⟩,⟨Z1087,(R Z5034 u124 124),Z1087,Z1087⟩,⟨Z2064,(R Z5654 u107 107),Z2064,Z2064⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z329 71),(R Z4747 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5165 u84 84),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2330,(R Z5744 u115 115),Z2330,Z2330⟩,⟨Z3760,Z7100,Z3760,Z3760⟩⟩,⟨⟨Z635,(R Z4851 u76 76),Z635,Z635⟩,⟨Z1718,(R (R Z5283 u107 107) u124 124),Z1718,Z1718⟩,⟨Z2605,(R Z5850 u124 124),Z2605,Z2605⟩,⟨(R Z4006 u76 76),Z7307,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4954 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1905,Z5524,Z1905,Z1905⟩,⟨(R u127 Z2859 127),Z6759,(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨Z4226,(R Z7564 u52 52),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4600 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5066 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5676 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3456,Z6959,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z365 71),(R Z4770 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1487,(R (R Z5220 u91 91) u124 124),Z1487,Z1487⟩,⟨(R u62 Z2367 62),Z5765,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3805,Z7181,Z3805,Z3805⟩⟩,⟨⟨Z676,(R (R Z4870 u76 76) u107 107),Z676,Z676⟩,⟨Z1754,(R (R Z5422 u91 91) u107 107),Z1754,Z1754⟩,⟨(R (R (R Z2716 u84 84) u115 115) u124 124),(R Z6255 u28 28),(R (R (R Z2716 u84 84) u115 115) u124 124),(R (R (R Z2716 u84 84) u115 115) u124 124)⟩,⟨(R Z4050 u84 84),Z7334,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨Z887,Z4975,Z887,Z887⟩,⟨Z1949,(R Z5549 u124 124),Z1949,Z1949⟩,⟨Z2920,(R Z6804 u52 52),Z2920,Z2920⟩,⟨(R Z4342 u91 91),(R (R Z7595 u28 28) u52 52),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4654 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5113 u84 84) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2194 44),(R Z5696 u124 124),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3550,(R Z6995 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4805 u76 76) u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1574,Z5241,Z1574,Z1574⟩,⟨(R u127 Z2430 127),(R (R Z5791 u107 107) u115 115),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3858,Z7216,Z3858,Z3858⟩⟩,⟨⟨(R u7 Z716 7),(R Z4891 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5457 u91 91),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R Z2769 u125 125),Z6447,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z4112,Z7423,Z4112,Z4112⟩⟩,⟨⟨Z971,Z4995,Z971,Z971⟩,⟨Z1972,(R Z5575 u124 124),Z1972,Z1972⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6846 u28 28) u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4412,(R (R Z7650 u28 28) u52 52),Z4412,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4494 u115 115),(R Z7749 u28 28),(R u65 Z25 65)⟩,⟨Z1072,Z5018,Z1072,Z1072⟩,⟨Z2038,(R Z5619 u107 107),Z2038,Z2038⟩,⟨Z3333,Z6902,Z3333,Z3333⟩⟩,⟨⟨Z298,(R Z4734 u76 76),Z298,Z298⟩,⟨(R Z1230 u84 84),(R Z5150 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u44 Z2258 44),Z5728,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3677,Z7055,Z3677,Z3677⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4836 u76 76) u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5266 u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z5821 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3947,Z7267,Z3947,Z3947⟩⟩,⟨⟨Z780,Z4926,Z780,Z780⟩,⟨Z1867,(R (R Z5497 u91 91) u124 124),Z1867,Z1867⟩,⟨(R u126 Z2813 126),(R Z6738 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4180 u84 84),(R Z7510 u52 52),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4554 u107 107),Z7803,(R u65 Z62 65)⟩,⟨Z1101,Z5039,Z1101,Z1101⟩,⟨Z2070,Z5659,Z2070,Z2070⟩,⟨Z3385,Z6923,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4755 u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,(R Z5175 u84 84),Z1358,Z1358⟩,⟨(R Z2345 u125 125),(R Z5750 u124 124),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3776,Z7121,Z3776,Z3776⟩⟩,⟨⟨Z647,(R Z4856 u76 76),Z647,Z647⟩,⟨Z1729,Z5295,Z1729,Z1729⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z5860 u124 124),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨(R Z4018 u76 76),Z7311,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4958 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R Z5530 u124 124),Z1919,Z1919⟩,⟨(R Z2874 u115 115),Z6765,(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨Z4238,Z7572,Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4610 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),Z5681,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3472,Z6965,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z369 71),(R Z4774 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5225,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z5770,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3823,Z7190,Z3823,Z3823⟩⟩,⟨⟨Z683,(R (R (R Z4874 u76 76) u107 107) u124 124),Z683,Z683⟩,⟨Z1759,(R (R Z5441 u91 91) u124 124),Z1759,Z1759⟩,⟨Z2731,Z6331,Z2731,Z2731⟩,⟨Z4068,Z7342,Z4068,Z4068⟩⟩,⟨⟨(R u90 Z899 90),Z4980,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1954,(R (R Z5554 u107 107) u115 115),Z1954,Z1954⟩,⟨(R Z2928 u128 128),(R Z6816 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R Z4360 u91 91),(R Z7616 u52 52),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4666 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5128 u84 84),Z1182,Z1182⟩,⟨Z2207,(R Z5705 u124 124),Z2207,Z2207⟩,⟨Z3579,(R Z7007 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4811 u76 76) u91 91) u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u127 Z1588 127),Z5247,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),(R Z5796 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3862,Z7224,Z3862,Z3862⟩⟩,⟨⟨(R u71 Z736 71),(R Z4898 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1820 44),(R (R Z5464 u91 91) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 Z2774 62),(R Z6525 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R Z4136 u84 84),(R Z7446 u28 28),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5000 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1976,(R Z5589 u107 107),Z1976,Z1976⟩,⟨(R u62 Z3192 62),(R Z6861 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩,⟨Z4430,(R Z7688 u28 28),Z4430,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4508 u124 124),(R (R Z7757 u28 28) u52 52),(R u65 Z29 65)⟩,⟨Z1076,(R Z5023 u107 107),Z1076,Z1076⟩,⟨Z2047,(R Z5630 u124 124),Z2047,Z2047⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z320 71),(R Z4739 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1234 u84 84),(R (R Z5155 u84 84) u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u44 Z2262 44),(R Z5733 u115 115),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3712,Z7061,Z3712,Z3712⟩⟩,⟨⟨(R u44 Z564 44),(R Z4841 u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u1 Z1668 1),Z5271,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2581 u52 52),(R (R Z5830 u115 115) u124 124),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7276 u52 52),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨Z798,Z4930,Z798,Z798⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨Z2821,Z6745,Z2821,Z2821⟩,⟨Z4200,Z7515,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4564,Z7824,(R u65 Z66 65)⟩,⟨Z1106,(R (R Z5049 u115 115) u124 124),Z1106,Z1106⟩,⟨Z2075,Z5664,Z2075,Z2075⟩,⟨Z3422,(R Z6936 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R (R Z5185 u84 84) u115 115) u124 124),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u62 Z2351 62),(R (R Z5756 u107 107) u115 115),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3783,(R Z7156 u52 52),Z3783,Z3783⟩⟩,⟨⟨Z652,(R Z4861 u76 76),Z652,Z652⟩,⟨Z1743,(R Z5301 u124 124),Z1743,Z1743⟩,⟨(R (R Z2634 u52 52) u59 59),Z6041,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨(R Z4026 u76 76),(R Z7322 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4967,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1923,(R Z5540 u124 124),Z1923,Z1923⟩,⟨(R (R Z2900 u52 52) u64 64),Z6781,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨(R Z4248 u124 124),(R Z7578 u28 28),(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨Z163,Z4622,Z163,Z163⟩,⟨(R u7 Z1148 7),(R Z5102 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2151 44),(R Z5685 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3517,Z6973,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z415 65),(R Z4778 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1515 62),Z5229,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2390 126),(R Z5777 u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3830,(R Z7200 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4881 u76 76) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1763,(R Z5447 u91 91),Z1763,Z1763⟩,⟨Z2743,(R Z6363 u28 28),Z2743,Z2743⟩,⟨(R Z4086 u107 107),Z7378,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R Z913 u84 84),Z4984,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1961,Z5559,Z1961,Z1961⟩,⟨(R u57 Z2946 57),(R Z6829 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4384,(R Z7632 u52 52),Z4384,Z4384⟩⟩⟩,⟨⟨⟨Z264,(R Z4686 u124 124),Z264,Z264⟩,⟨Z1197,(R Z5134 u84 84),Z1197,Z1197⟩,⟨(R u44 Z2246 44),Z5711,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3594,(R Z7020 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z499,(R Z4818 u76 76),Z499,Z499⟩,⟨(R Z1600 u91 91),Z5252,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2463,(R (R Z5800 u107 107) u124 124),Z2463,Z2463⟩,⟨Z3873,Z7232,Z3873,Z3873⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4906 u84 84) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1827 44),(R Z5470 u91 91),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 Z2783 62),(R Z6647 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R Z4148 u84 84),Z7461,(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩,⟨⟨Z1032,Z5005,Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5596 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z6867 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨Z4454,(R Z7692 u28 28),Z4454,Z4454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4474,Z7715,(R u1 Z15 1)⟩,⟨Z1051,(R Z5010 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2013 71),(R Z5606 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6885,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4704 u115 115) u124 124),Z270,Z270⟩,⟨Z1212,(R Z5142 u84 84),Z1212,Z1212⟩,⟨(R u44 Z2251 44),(R Z5718 u107 107),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3614,Z7041,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4827 u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1630 u64 64),Z5258,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2489,(R (R Z5808 u107 107) u115 115),Z2489,Z2489⟩,⟨Z3878,(R Z7250 u28 28),Z3878,Z3878⟩⟩,⟨⟨Z758,(R (R Z4912 u84 84) u107 107),Z758,Z758⟩,⟨Z1845,(R (R (R Z5479 u91 91) u107 107) u124 124),Z1845,Z1845⟩,⟨(R u62 Z2792 62),Z6720,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z4160 u84 84),(R Z7491 u28 28),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4526,Z7777,(R u65 Z34 65)⟩,⟨Z1082,Z5030,Z1082,Z1082⟩,⟨Z2058,(R (R Z5645 u115 115) u124 124),Z2058,Z2058⟩,⟨Z3373,Z6912,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z326 71),(R Z4744 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),(R (R Z5161 u84 84) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2320,Z5740,Z2320,Z2320⟩,⟨Z3738,Z7076,Z3738,Z3738⟩⟩,⟨⟨Z628,(R (R Z4847 u76 76) u124 124),Z628,Z628⟩,⟨Z1712,(R Z5278 u107 107),Z1712,Z1712⟩,⟨Z2598,(R Z5844 u115 115),Z2598,Z2598⟩,⟨(R Z3994 u76 76),(R Z7297 u28 28),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4935 u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1888,(R Z5519 u124 124),Z1888,Z1888⟩,⟨(R u127 Z2853 127),(R Z6754 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R Z4218 u107 107),(R Z7537 u52 52),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4592 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5062 u84 84),Z1118,Z1118⟩,⟨Z2080,(R Z5672 u107 107),Z2080,Z2080⟩,⟨Z3446,Z6948,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4764 u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1469,(R Z5212 u91 91),Z1469,Z1469⟩,⟨(R u62 Z2362 62),Z5762,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3792,Z7177,Z3792,Z3792⟩⟩,⟨⟨Z663,(R (R Z4866 u76 76) u124 124),Z663,Z663⟩,⟨Z1751,(R Z5310 u124 124),Z1751,Z1751⟩,⟨(R (R Z2713 u115 115) u124 124),Z6203,(R (R Z2713 u115 115) u124 124),(R (R Z2713 u115 115) u124 124)⟩,⟨(R Z4040 u76 76),(R Z7330 u52 52),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨Z877,Z4972,Z877,Z877⟩,⟨Z1935,(R Z5546 u115 115),Z1935,Z1935⟩,⟨Z2914,Z6795,Z2914,Z2914⟩,⟨(R Z4332 u91 91),(R Z7590 u28 28),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4644 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5110 u84 84) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R Z5693 u115 115),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3528,Z6985,Z3528,Z3528⟩⟩,⟨⟨Z453,(R (R Z4801 u76 76) u91 91),Z453,Z453⟩,⟨Z1559,Z5235,Z1559,Z1559⟩,⟨Z2401,(R Z5786 u124 124),Z2401,Z2401⟩,⟨Z3839,Z7208,Z3839,Z3839⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4887 u76 76) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1792,(R Z5454 u91 91),Z1792,Z1792⟩,⟨Z2761,Z6429,Z2761,Z2761⟩,⟨Z4100,(R Z7413 u28 28),Z4100,Z4100⟩⟩,⟨⟨(R (R (R Z967 u84 84) u91 91) u115 115),Z4991,(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1968,(R Z5567 u115 115),Z1968,Z1968⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R Z6840 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64)⟩,⟨Z4400,(R Z7641 u52 52),Z4400,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4484,(R Z7742 u28 28),(R u65 Z21 65)⟩,⟨Z1064,Z5015,Z1064,Z1064⟩,⟨(R u71 Z2021 71),(R Z5615 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨Z295,(R Z4722 u124 124),Z295,Z295⟩,⟨Z1224,(R (R Z5146 u84 84) u124 124),Z1224,Z1224⟩,⟨(R u44 Z2255 44),(R (R Z5723 u107 107) u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3620,Z7046,Z3620,Z3620⟩⟩,⟨⟨Z548,(R Z4831 u76 76),Z548,Z548⟩,⟨Z1640,(R Z5263 u115 115),Z1640,Z1640⟩,⟨(R Z2504 u128 128),Z5817,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3899,(R Z7256 u28 28),Z3899,Z3899⟩⟩,⟨⟨Z774,Z4923,Z774,Z774⟩,⟨Z1863,(R Z5491 u91 91),Z1863,Z1863⟩,⟨(R u126 Z2807 126),Z6731,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R (R Z4172 u84 84) u115 115),Z7503,(R (R Z4172 u84 84) u115 115),(R (R Z4172 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4540,Z7800,(R u1 Z39 1)⟩,⟨Z1088,Z5036,Z1088,Z1088⟩,⟨Z2067,Z5655,Z2067,Z2067⟩,⟨Z3380,Z6920,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4749 u76 76) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5170 u84 84) u124 124),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2336,(R (R Z5745 u115 115) u124 124),Z2336,Z2336⟩,⟨Z3762,Z7107,Z3762,Z3762⟩⟩,⟨⟨Z641,(R Z4852 u76 76),Z641,Z641⟩,⟨Z1723,Z5285,Z1723,Z1723⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z5855 u115 115) u124 124),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨(R Z4010 u76 76),Z7308,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4955 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1908,Z5525,Z1908,Z1908⟩,⟨(R u127 Z2860 127),Z6761,(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z4228,Z7567,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4602 u107 107) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5070 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5677 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3458,Z6960,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z366 71),(R Z4771 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5222,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u62 Z2368 62),(R Z5766 u124 124),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3806,Z7182,Z3806,Z3806⟩⟩,⟨⟨Z677,(R (R (R Z4871 u76 76) u107 107) u115 115),Z677,Z677⟩,⟨Z1755,(R Z5424 u91 91),Z1755,Z1755⟩,⟨(R (R (R Z2717 u84 84) u115 115) u124 124),Z6299,(R (R (R Z2717 u84 84) u115 115) u124 124),(R (R (R Z2717 u84 84) u115 115) u124 124)⟩,⟨(R Z4052 u84 84),Z7337,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R Z888 u26 26),Z4976,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1951,(R Z5551 u107 107),Z1951,Z1951⟩,⟨Z2923,Z6806,Z2923,Z2923⟩,⟨(R Z4344 u91 91),(R Z7603 u52 52),(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4658,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2196 44),(R (R Z5700 u115 115) u124 124),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3572,(R Z6996 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4806 u76 76) u91 91),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1581,(R Z5242 u115 115),Z1581,Z1581⟩,⟨Z2431,(R Z5792 u107 107),Z2431,Z2431⟩,⟨Z3859,(R Z7217 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4892 u76 76) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5458 u91 91),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R Z2770 u113 113) u125 125),(R Z6455 u28 28),(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,⟨(R Z4116 u124 124),Z7427,(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩,⟨⟨Z973,Z4996,Z973,Z973⟩,⟨Z1973,(R (R Z5579 u115 115) u124 124),Z1973,Z1973⟩,⟨(R u62 Z3181 62),Z6856,(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4416 u124 124),Z7654,(R Z4416 u124 124),(R Z4416 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4498,(R Z7751 u28 28),(R u65 Z26 65)⟩,⟨Z1073,(R Z5019 u124 124),Z1073,Z1073⟩,⟨Z2041,(R Z5621 u107 107),Z2041,Z2041⟩,⟨Z3335,Z6903,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4736 u76 76) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),(R (R Z5152 u84 84) u115 115),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u44 Z2259 44),Z5729,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3696,Z7056,Z3696,Z3696⟩⟩,⟨⟨(R u44 Z555 44),(R Z4838 u76 76),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5268 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z5825,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z3974 u76 76),Z7272,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z787,Z4927,Z787,Z787⟩,⟨(R Z1868 u108 108),(R (R (R Z5501 u91 91) u115 115) u124 124),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2815 126),Z6740,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4182 u84 84) u124 124),Z7511,(R (R Z4182 u84 84) u124 124),(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4556 u107 107),(R Z7810 u52 52),(R u65 Z63 65)⟩,⟨Z1102,(R Z5040 u124 124),Z1102,Z1102⟩,⟨Z2071,Z5660,Z2071,Z2071⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩,⟨⟨Z334,(R (R Z4756 u76 76) u84 84),Z334,Z334⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z5176 u84 84) u124 124),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z5753 u107 107),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3778,Z7145,Z3778,Z3778⟩⟩,⟨⟨Z649,(R (R Z4857 u76 76) u124 124),Z649,Z649⟩,⟨Z1734,(R Z5296 u124 124),Z1734,Z1734⟩,⟨(R Z2612 u122 122),(R (R Z5864 u115 115) u124 124),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨(R Z4020 u76 76),Z7313,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4959 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,Z5534,Z1920,Z1920⟩,⟨Z2878,Z6766,Z2878,Z2878⟩,⟨Z4240,Z7573,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4613 u107 107) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5682 u115 115),Z2136,Z2136⟩,⟨Z3489,(R Z6969 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4775 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1504 62),(R Z5226 u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2384 126),Z5771,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3827,(R Z7192 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z689,(R Z4876 u76 76),Z689,Z689⟩,⟨Z1760,(R Z5443 u91 91),Z1760,Z1760⟩,⟨Z2735,(R Z6341 u52 52),Z2735,Z2735⟩,⟨Z4080,(R Z7343 u28 28),Z4080,Z4080⟩⟩,⟨⟨(R u90 Z907 90),Z4981,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1955,(R Z5555 u107 107),Z1955,Z1955⟩,⟨(R Z2930 u128 128),Z6818,(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R (R Z4362 u91 91) u124 124),(R Z7621 u52 52),(R (R Z4362 u91 91) u124 124),(R (R Z4362 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨Z247,(R Z4668 u124 124),Z247,Z247⟩,⟨Z1187,(R Z5130 u84 84),Z1187,Z1187⟩,⟨(R u44 Z2243 44),(R Z5708 u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3589,Z7009,Z3589,Z3589⟩⟩,⟨⟨(R u90 Z486 90),(R Z4814 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u127 Z1589 127),Z5248,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),(R (R Z5797 u107 107) u115 115),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3864,(R Z7225 u52 52),Z3864,Z3864⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4899 u76 76) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,(R Z5465 u91 91),Z1822,Z1822⟩,⟨(R u62 Z2777 62),(R Z6527 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4138 u84 84),(R (R Z7451 u28 28) u52 52),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5002,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5590,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3193 62),Z6863,(R u62 Z3193 62),(R u62 Z3193 62)⟩,⟨Z4442,(R Z7689 u28 28),Z4442,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4516,(R (R Z7761 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5024 u107 107) u115 115),Z1077,Z1077⟩,⟨Z2050,Z5632,Z2050,Z2050⟩,⟨Z3352,(R Z6907 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R Z4740 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R Z5157 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2304,Z5734,Z2304,Z2304⟩,⟨Z3713,Z7070,Z3713,Z3713⟩⟩,⟨⟨Z599,(R Z4842 u76 76),Z599,Z599⟩,⟨(R u65 Z1689 65),Z5273,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u52 52),(R Z5833 u124 124),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨(R Z3982 u76 76),Z7278,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨Z799,Z4931,Z799,Z799⟩,⟨Z1874,Z5511,Z1874,Z1874⟩,⟨Z2825,(R Z6746 u52 52),Z2825,Z2825⟩,⟨Z4202,(R Z7520 u52 52),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4576,(R Z7825 u52 52),(R u65 Z67 65)⟩,⟨Z1108,(R Z5052 u124 124),Z1108,Z1108⟩,⟨Z2076,Z5665,Z2076,Z2076⟩,⟨Z3425,Z6937,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4760 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R (R Z5188 u84 84) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124)⟩,⟨(R u62 Z2354 62),(R Z5757 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3784,Z7173,Z3784,Z3784⟩⟩,⟨⟨Z653,(R Z4862 u76 76),Z653,Z653⟩,⟨Z1744,(R Z5304 u115 115),Z1744,Z1744⟩,⟨(R (R Z2635 u52 52) u59 59),Z6043,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨(R (R Z4030 u76 76) u115 115),Z7324,(R (R Z4030 u76 76) u115 115),(R (R Z4030 u76 76) u115 115)⟩⟩,⟨⟨Z864,Z4968,Z864,Z864⟩,⟨Z1924,(R Z5542 u107 107),Z1924,Z1924⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6783 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨(R Z4316 u91 91),Z7581,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4624,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5104 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z5687,Z2161,Z2161⟩,⟨Z3521,Z6974,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z418 65),(R Z4780 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1516 62),(R Z5230 u115 115),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2391 126),(R Z5780 u115 115),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3832,Z7202,Z3832,Z3832⟩⟩,⟨⟨(R Z702 u94 94),(R Z4883 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1764,(R Z5448 u91 91),Z1764,Z1764⟩,⟨Z2744,Z6405,Z2744,Z2744⟩,⟨(R Z4088 u107 107),Z7399,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z919,Z4985,Z919,Z919⟩,⟨Z1962,Z5560,Z1962,Z1962⟩,⟨(R (R u57 Z2948 57) u59 59),Z6831,(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩,⟨(R Z4386 u107 107),(R Z7633 u28 28),(R Z4386 u107 107),(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨Z266,(R Z4688 u124 124),Z266,Z266⟩,⟨Z1199,(R (R Z5136 u84 84) u124 124),Z1199,Z1199⟩,⟨(R u44 Z2247 44),(R Z5712 u115 115),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3595,(R Z7025 u52 52),Z3595,Z3595⟩⟩,⟨⟨Z500,(R Z4819 u76 76),Z500,Z500⟩,⟨Z1606,(R Z5253 u115 115),Z1606,Z1606⟩,⟨Z2469,(R (R Z5802 u107 107) u115 115),Z2469,Z2469⟩,⟨Z3874,(R Z7236 u52 52),Z3874,Z3874⟩⟩,⟨⟨(R u71 Z746 71),(R Z4907 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1829 44),(R (R Z5471 u91 91) u124 124),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2786 62),(R Z6711 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R Z4152 u84 84),Z7462,(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩,⟨⟨Z1044,Z5006,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5599 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u123 Z3254 123) 127),Z6875,(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩,⟨Z4458,(R (R Z7695 u28 28) u52 52),Z4458,Z4458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4478 u107 107),(R Z7716 u52 52),(R u1 Z18 1)⟩,⟨Z1054,(R Z5012 u107 107),Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z5608 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨Z287,Z4712,Z287,Z287⟩,⟨Z1217,(R (R Z5143 u84 84) u115 115),Z1217,Z1217⟩,⟨(R u44 Z2252 44),(R Z5719 u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3615,Z7042,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4828 u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5260,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2495,(R (R (R Z5809 u107 107) u115 115) u124 124),Z2495,Z2495⟩,⟨Z3879,(R Z7252 u28 28),Z3879,Z3879⟩⟩,⟨⟨Z761,(R Z4914 u84 84),Z761,Z761⟩,⟨Z1850,(R Z5481 u91 91),Z1850,Z1850⟩,⟨(R u126 Z2800 126),Z6723,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R Z4162 u84 84),Z7494,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4528,(R Z7780 u52 52),(R u1 Z36 1)⟩,⟨Z1084,(R Z5031 u115 115),Z1084,Z1084⟩,⟨Z2061,(R Z5648 u124 124),Z2061,Z2061⟩,⟨Z3375,(R Z6915 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z327 71),(R Z4745 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1328 90),(R (R Z5162 u84 84) u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2323,(R Z5741 u124 124),Z2323,Z2323⟩,⟨Z3739,(R Z7080 u52 52),Z3739,Z3739⟩⟩,⟨⟨Z631,(R Z4849 u76 76),Z631,Z631⟩,⟨Z1713,(R Z5279 u107 107),Z1713,Z1713⟩,⟨Z2599,(R (R Z5845 u115 115) u124 124),Z2599,Z2599⟩,⟨(R Z3996 u76 76),Z7298,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R Z807 u76 76),(R Z4952 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1898,Z5522,Z1898,Z1898⟩,⟨Z2854,Z6756,Z2854,Z2854⟩,⟨(R Z4220 u107 107),Z7547,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨Z88,(R Z4594 u107 107),Z88,Z88⟩,⟨Z1121,(R Z5063 u84 84),Z1121,Z1121⟩,⟨Z2081,(R Z5673 u107 107),Z2081,Z2081⟩,⟨Z3451,Z6950,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1470,(R Z5215 u91 91),Z1470,Z1470⟩,⟨(R u62 Z2364 62),(R Z5763 u115 115),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3801,(R Z7178 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z667,(R (R Z4868 u76 76) u107 107),Z667,Z667⟩,⟨Z1752,(R Z5418 u91 91),Z1752,Z1752⟩,⟨(R (R (R Z2714 u84 84) u115 115) u124 124),Z6209,(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124)⟩,⟨(R (R Z4042 u76 76) u124 124),Z7332,(R (R Z4042 u76 76) u124 124),(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨Z880,Z4973,Z880,Z880⟩,⟨Z1936,Z5547,Z1936,Z1936⟩,⟨Z2916,(R Z6796 u28 28),Z2916,Z2916⟩,⟨(R (R Z4334 u91 91) u107 107),(R Z7591 u28 28),(R (R Z4334 u91 91) u107 107),(R (R Z4334 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4650,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5111 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2187 u105 105) u122 122),Z5694,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3531,(R Z6990 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z458,(R (R Z4803 u76 76) u91 91),Z458,Z458⟩,⟨Z1564,Z5236,Z1564,Z1564⟩,⟨Z2402,(R Z5789 u107 107),Z2402,Z2402⟩,⟨Z3841,(R Z7213 u52 52),Z3841,Z3841⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4889 u76 76) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u107 107),(R (R Z5455 u91 91) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2766 u113 113) u125 125),Z6431,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,⟨(R Z4104 u115 115),Z7416,(R Z4104 u115 115),(R Z4104 u115 115)⟩⟩,⟨⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z4993 u107 107),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1969,Z5568,Z1969,Z1969⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4404 u115 115),(R Z7646 u28 28),(R Z4404 u115 115),(R Z4404 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4486,(R Z7743 u28 28),(R u65 Z22 65)⟩,⟨Z1067,(R Z5016 u115 115),Z1067,Z1067⟩,⟨(R u71 Z2022 71),(R Z5617 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨Z296,(R Z4724 u124 124),Z296,Z296⟩,⟨Z1228,(R (R Z5148 u84 84) u107 107),Z1228,Z1228⟩,⟨(R u44 Z2256 44),Z5726,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3632,(R Z7051 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u44 Z550 44),(R Z4832 u76 76),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1649,Z5264,Z1649,Z1649⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5818 u115 115),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R Z3902 u84 84),Z7265,(R Z3902 u84 84),(R Z3902 u84 84)⟩⟩,⟨⟨Z777,Z4924,Z777,Z777⟩,⟨(R Z1865 u108 108),(R (R Z5492 u91 91) u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2809 126),Z6733,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4174 u84 84),Z7505,(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4544,(R Z7801 u52 52),(R u1 Z41 1)⟩,⟨Z1098,(R Z5037 u115 115),Z1098,Z1098⟩,⟨Z2068,Z5656,Z2068,Z2068⟩,⟨Z3382,Z6921,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4751 u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5173 u84 84) u115 115),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2342 u105 105) u125 125),Z5747,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3763,(R Z7108 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z644,(R Z4853 u76 76),Z644,Z644⟩,⟨Z1724,(R Z5290 u124 124),Z1724,Z1724⟩,⟨(R (R Z2608 u113 113) u122 122),Z5857,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨(R Z4012 u76 76),Z7309,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4956 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,Z5526,Z1911,Z1911⟩,⟨(R u127 Z2865 127),(R Z6762 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z4230,(R Z7568 u28 28),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4606 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5071 u84 84) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5678 u107 107) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3469,(R Z6961 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z367 71),(R Z4772 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5223,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z5768,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3808,Z7183,Z3808,Z3808⟩⟩,⟨⟨Z678,(R (R Z4872 u76 76) u107 107),Z678,Z678⟩,⟨Z1756,(R (R Z5429 u91 91) u124 124),Z1756,Z1756⟩,⟨(R (R Z2718 u84 84) u124 124),Z6305,(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨Z4056,Z7338,Z4056,Z4056⟩⟩,⟨⟨(R u90 Z895 90),(R Z4977 u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1952,(R Z5552 u107 107),Z1952,Z1952⟩,⟨(R Z2925 u128 128),(R Z6808 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4348 u91 91),Z7605,(R Z4348 u91 91),(R Z4348 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4660,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5120 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2198 44),Z5702,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3574,(R (R Z6999 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4807 u76 76) u91 91),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1582,Z5244,Z1582,Z1582⟩,⟨(R u127 Z2435 127),(R Z5793 u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3860,Z7220,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4894 u76 76) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z5461 u91 91),Z1818,Z1818⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z6493 u28 28),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨(R Z4122 u84 84),(R Z7434 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨Z976,Z4998,Z976,Z976⟩,⟨Z1974,(R Z5582 u124 124),Z1974,Z1974⟩,⟨(R u62 Z3182 62),Z6858,(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨Z4422,Z7660,Z4422,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4502,(R (R Z7752 u28 28) u52 52),(R u65 Z27 65)⟩,⟨Z1074,(R Z5021 u107 107),Z1074,Z1074⟩,⟨Z2042,(R (R Z5623 u107 107) u124 124),Z2042,Z2042⟩,⟨Z3339,Z6904,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z318 71),(R Z4737 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1232,(R Z5153 u84 84),Z1232,Z1232⟩,⟨(R u44 Z2260 44),(R Z5730 u124 124),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3707,(R Z7058 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z557,(R Z4839 u76 76),Z557,Z557⟩,⟨(R (R Z1658 u94 94) u128 128),Z5269,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z5826 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z3976 u76 76),Z7273,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z788,(R Z4928 u107 107),Z788,Z788⟩,⟨(R Z1869 u108 108),(R (R Z5504 u91 91) u124 124),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2816 126),Z6741,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4184 u84 84) u124 124),(R Z7512 u28 28),(R (R Z4184 u84 84) u124 124),(R (R Z4184 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4560,Z7818,(R u65 Z64 65)⟩,⟨Z1103,(R Z5045 u124 124),Z1103,Z1103⟩,⟨Z2073,(R Z5661 u124 124),Z2073,Z2073⟩,⟨Z3413,Z6926,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4757 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z5178 u84 84) u115 115),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z5754 u107 107),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3780,Z7153,Z3780,Z3780⟩⟩,⟨⟨Z650,(R (R Z4859 u76 76) u107 107),Z650,Z650⟩,⟨Z1740,Z5299,Z1740,Z1740⟩,⟨Z2625,(R (R Z5866 u115 115) u124 124),Z2625,Z2625⟩,⟨(R Z4022 u76 76),(R Z7318 u52 52),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4964 u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1921,Z5535,Z1921,Z1921⟩,⟨Z2888,Z6767,Z2888,Z2888⟩,⟨Z4244,(R Z7576 u52 52),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4614 u107 107) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5094 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2141,Z5683,Z2141,Z2141⟩,⟨Z3505,Z6971,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z389 1),(R Z4776 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1509 62),Z5227,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2386 126),(R Z5772 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3828,Z7195,Z3828,Z3828⟩⟩,⟨⟨Z693,(R Z4877 u76 76),Z693,Z693⟩,⟨Z1761,(R (R Z5445 u91 91) u107 107),Z1761,Z1761⟩,⟨Z2740,(R Z6343 u52 52),Z2740,Z2740⟩,⟨Z4082,Z7365,Z4082,Z4082⟩⟩,⟨⟨(R u90 Z908 90),(R Z4982 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1956,(R Z5556 u107 107),Z1956,Z1956⟩,⟨(R u57 Z2942 57),Z6820,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z4364 u91 91) u124 124),(R Z7625 u52 52),(R (R Z4364 u91 91) u124 124),(R (R Z4364 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨Z261,Z4680,Z261,Z261⟩,⟨Z1193,(R Z5132 u84 84),Z1193,Z1193⟩,⟨(R u44 Z2244 44),Z5709,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3591,Z7017,Z3591,Z3591⟩⟩,⟨⟨(R Z488 u76 76),(R Z4816 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u127 Z1594 127),(R Z5249 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2449 u107 107),(R Z5798 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3866,Z7227,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4901 u76 76) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u44 Z1823 44),(R Z5466 u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2780 62),(R (R Z6561 u28 28) u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z4142 u84 84),Z7454,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z1023,(R Z5003 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5591,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6864,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,⟨Z4446,(R Z7690 u28 28),Z4446,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4518 u107 107),(R (R Z7766 u28 28) u52 52),(R u65 Z31 65)⟩,⟨Z1078,(R Z5025 u107 107),Z1078,Z1078⟩,⟨Z2052,(R Z5633 u115 115),Z2052,Z2052⟩,⟨Z3353,Z6909,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R Z4741 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1250 57),(R (R Z5158 u84 84) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2313,Z5735,Z2313,Z2313⟩,⟨Z3733,(R Z7072 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z609,(R Z4843 u76 76),Z609,Z609⟩,⟨(R u65 Z1692 65),Z5274,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u52 52),(R Z5835 u124 124),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨(R Z3984 u76 76),Z7294,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z800,(R Z4932 u115 115),Z800,Z800⟩,⟨Z1876,(R Z5512 u107 107),Z1876,Z1876⟩,⟨Z2826,Z6748,Z2826,Z2826⟩,⟨Z4206,(R Z7523 u28 28),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4580,(R Z7830 u52 52),(R u65 Z68 65)⟩,⟨Z1109,(R Z5054 u124 124),Z1109,Z1109⟩,⟨Z2077,Z5666,Z2077,Z2077⟩,⟨Z3427,Z6939,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4761 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,(R (R Z5190 u84 84) u124 124),Z1447,Z1447⟩,⟨(R u62 Z2356 62),(R Z5758 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3786,Z7174,Z3786,Z3786⟩⟩,⟨⟨Z654,(R (R Z4863 u76 76) u115 115),Z654,Z654⟩,⟨Z1746,(R (R Z5305 u115 115) u124 124),Z1746,Z1746⟩,⟨(R (R Z2637 u52 52) u59 59),Z6051,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨(R Z4034 u76 76),Z7325,(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩,⟨⟨Z868,Z4969,Z868,Z868⟩,⟨Z1925,Z5543,Z1925,Z1925⟩,⟨Z2905,Z6786,Z2905,Z2905⟩,⟨(R Z4318 u91 91),Z7582,(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4628,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5105 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z5689,Z2180,Z2180⟩,⟨Z3522,(R Z6980 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z424 65),(R Z4781 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),Z5231,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),(R (R Z5781 u115 115) u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3833,Z7203,Z3833,Z3833⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4884 u76 76) u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R (R Z5449 u91 91) u115 115),Z1765,Z1765⟩,⟨Z2748,Z6407,Z2748,Z2748⟩,⟨Z4092,Z7404,Z4092,Z4092⟩⟩,⟨⟨Z926,(R Z4986 u115 115),Z926,Z926⟩,⟨Z1963,Z5562,Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6832,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4392,Z7634,Z4392,Z4392⟩⟩⟩,⟨⟨⟨Z267,(R Z4696 u115 115),Z267,Z267⟩,⟨Z1200,(R Z5138 u84 84),Z1200,Z1200⟩,⟨(R u44 Z2248 44),Z5713,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3596,Z7037,Z3596,Z3596⟩⟩,⟨⟨Z503,(R Z4820 u76 76),Z503,Z503⟩,⟨Z1614,Z5254,Z1614,Z1614⟩,⟨(R Z2478 u64 64),(R Z5803 u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3875,(R Z7238 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z748 71),(R Z4908 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R (R Z5474 u91 91) u107 107),Z1831,Z1831⟩,⟨(R u62 Z2787 62),Z6715,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7469,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨Z1046,(R Z5007 u115 115),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5600,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u123 Z3255 123) 127),(R Z6876 u52 52),(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩,⟨(R Z4462 u124 124),Z7698,(R Z4462 u124 124),(R Z4462 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25421 ok25421)
