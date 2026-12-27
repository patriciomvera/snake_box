import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s40439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2023655) (lf 8560027917512914272268) (lf 90117)) (node (lf 6375612447) (lf 864790093561856052) (lf 8781623047872106397734) (lf 6375612447)) (node (lf 12819325103) (lf 8265060165114212745244) (lf 12819325103) (lf 12819325103)) (node (lf 1008925627905638552) (lf 8855401037858544992332) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 221195) (lf 3244321) (lf 7231844334202947633172) (lf 221195)) (node (lf 11611185315) (lf 131948912115719) (lf 8781650092559614853200) (lf 11611185315)) (node (lf 44535120453641) (lf 8855355984270085161004) (lf 44535120453641) (lf 44535120453641)) (node (lf 1013430876934635680) (lf 9150666053121420951658) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14026940553) (lf 3375445) (lf 7231916392896497319958) (lf 14026940553)) (node (lf 130304007577765) (lf 136348502573176) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 8634031088580233429044) (lf 7449862223) (lf 7449862223)) (node (lf 8121098345) (lf 6124994647185017716744) (lf 8121098345) (lf 8121098345))) (node (node (lf 18143619768329) (lf 3473791) (lf 7305766425083811184672) (lf 18143619768329)) (node (lf 99517816152213) (lf 8855392002071987912728) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679573217428) (lf 8855392024062220468288) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8855513644349823500462) (lf 7674755336560062316552) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1138823) (lf 958525) (lf 7305793435686459179020) (lf 1138823)) (node (lf 14966841503) (lf 1080962875676033076) (lf 7674737344151785357360) (lf 14966841503)) (node (lf 1597507) (lf 8855491083462813499420) (lf 1597507) (lf 1597507)) (node (lf 122060556353690) (lf 8265105231896812109908) (lf 122060556353690) (lf 122060556353690))) (node (node (lf 95118293049477) (lf 3375413) (lf 7010555462912068419604) (lf 95118293049477)) (node (lf 7046750245) (lf 1117004866834595916) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 9150620983040286703660) (lf 1663051) (lf 1663051)) (node (lf 15235326117) (lf 792723702222815268) (lf 15235326117) (lf 15235326117))) (node (node (lf 14161240211) (lf 3375457) (lf 7453376400973216923670) (lf 14161240211)) (node (lf 7449468967) (lf 7822194189957278826520) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 8855473082258443518004) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411962059) (lf 8560009900915381501960) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 88520954929289) (lf 963853892201398296) (lf 8191291205416773091360) (lf 88520954929289)) (node (lf 135252682260630) (lf 6641602571436743295004) (lf 135252682260630) (lf 135252682260630)) (node (lf 135804653084887) (lf 8855491103254022799424) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192107241) (lf 6124985642184786214924) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 5682272796012252938260) (lf 2483134469)) (node (lf 123708011454623) (lf 1053944576715079738) (lf 8560262132181328658494) (lf 123708011454623)) (node (lf 42336097181701) (lf 810742499382820908) (lf 42336097181701) (lf 42336097181701)) (node (lf 69825498701903) (lf 9150666041026793046100) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1187979) (lf 3277119) (lf 8560181044298291658772) (lf 1187979)) (node (lf 860169) (lf 1008923973335646294) (lf 860169) (lf 860169)) (node (lf 44535388921869) (lf 9150422829054728552500) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798886) (lf 1044949470611832912) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 99516071190661) (lf 3285391) (lf 6051252716781923729434) (lf 99516071190661)) (node (lf 62126769446957) (lf 810731504266543128) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118928) (lf 102263037689914) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175177963) (lf 7453232278088559411208) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671595675) (lf 837755301926486044) (lf 7969759141945038684196) (lf 10671595675)) (node (lf 34638576050203) (lf 7896017197248293535772) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 1053958868151468104) (lf 1777753) (lf 1777753)) (node (lf 958515) (lf 6493929530858903093260) (lf 958515) (lf 958515)))) (node (node (node (lf 581639) (lf 3326223) (lf 6272586620770541846548) (lf 581639)) (node (lf 8265006124671490523280) (lf 1080969471201902603) (lf 7674755370644922777670) (lf 8265006124671490523280)) (node (lf 98531217821735768226848774) (lf 8633941012189639344172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1585320401457315920) (lf 1117010363788755030) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1140957193) (lf 3424585) (lf 7231844335302459260950) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 1117015861950873696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898132676) (lf 1035926877187407924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407143297191) (lf 5534689829625983565832) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517438318590189256710) (lf 3473785) (lf 6125057710773940551712) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 963853888912949272) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 1035933474257174592) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 69826438324303) (lf 7969786148149640167432) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10478020865789331144716) (lf 85771236130844) (lf 8781442903887011250214) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 7822284264148849655836) (lf 4362575925) (lf 4362575925)) (node (lf 66526426865689) (lf 1080990361923141704) (lf 66526426865689) (lf 66526426865689)) (node (lf 1728691) (lf 7969687071156861091852) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 155659) (lf 13872496543863466164312) (lf 7010528436916257636364) (lf 155659)) (node (lf 4228112407) (lf 954862086109429812) (lf 7969786166841337839658) (lf 4228112407)) (node (lf 4362592317) (lf 918820094346887196) (lf 4362592317) (lf 4362592317)) (node (lf 1117015867454554264) (lf 9150593979034708475980) (lf 1117015867454554264) (lf 1117015867454554264))) (node (node (lf 1269899) (lf 3227943) (lf 7969714097152671875092) (lf 1269899)) (node (lf 12148056197) (lf 136348502523976) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 8855392013067104190508) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925347) (lf 666607519896076296) (lf 1925347) (lf 1925347))) (node (node (lf 7674638256168252833928) (lf 3490133) (lf 7969786155846221561878) (lf 7674638256168252833928)) (node (lf 1062946280693907596) (lf 7084252369413516525592) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 8265105214304626065460) (lf 16040730831) (lf 16040730831)) (node (lf 16712016103) (lf 7969669054559328321544) (lf 16712016103) (lf 16712016103))) (node (node (lf 48929945346057) (lf 702645113813434392) (lf 8781505950983259668512) (lf 48929945346057)) (node (lf 12148048020) (lf 8634040080386325397528) (lf 12148048020) (lf 12148048020)) (node (lf 1761367) (lf 8486466149786613104704) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 8191291192222633558024) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204363) (lf 1933532) (lf 7674737324360576057356) (lf 1204363)) (node (lf 53330676293661) (lf 1116991672963498036) (lf 7969930285327948841008) (lf 53330676293661)) (node (lf 13356277955) (lf 1116978477951549468) (lf 13356277955) (lf 13356277955)) (node (lf 1843421) (lf 9150548947436481200212) (lf 1843421) (lf 1843421))) (node (node (lf 6346382602072256233604) (lf 3506485) (lf 7969786154746709934100) (lf 6346382602072256233604)) (node (lf 319497) (lf 963886877550231636) (lf 319497) (lf 319497)) (node (lf 12175328513094792527882) (lf 1053936879261270060) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906414757) (lf 936845487368699952) (lf 15906414757) (lf 15906414757))) (node (node (lf 46731190542357) (lf 3490145) (lf 8560181045397803286550) (lf 46731190542357)) (node (lf 12819243183) (lf 9150359763266782461976) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 9150639001836842729524) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1071986469458690250) (lf 7231862342004387381256) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 119307817394325) (lf 1008889885857349643) (lf 8560262115688654241824) (lf 119307817394325)) (node (lf 8120705077) (lf 7822194192156302082076) (lf 8120705077) (lf 8120705077)) (node (lf 135804250415255) (lf 1080969472141819968) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507191877809) (lf 7231790286609372577804) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 6272568606372032331796) (lf 11074084997)) (node (lf 106113677893777) (lf 102263910547514) (lf 8191246189211708604484) (lf 106113677893777)) (node (lf 14295802051) (lf 8264979109117012951084) (lf 14295802051) (lf 14295802051)) (node (lf 15101321423) (lf 8634085150467459645526) (lf 15101321423) (lf 15101321423))) (node (node (lf 1695889) (lf 3408193) (lf 7969930269934786052116) (lf 1695889)) (node (lf 58827831877675) (lf 1053959969877868630) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124497688531386380) (lf 7822284277342989189172) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 128108608643271) (lf 5682227753418909384712) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117108525670533) (lf 3408241) (lf 7305631313796454940698) (lf 117108525670533)) (node (lf 132503030849709) (lf 864774696171208728) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 9150539925943575281722) (lf 1728595) (lf 1728595)) (node (lf 1974509) (lf 8560036922513145774088) (lf 1974509) (lf 1974509))) (node (node (lf 12550627475) (lf 85771235688476) (lf 7969786163542802956324) (lf 12550627475)) (node (lf 105015911276715) (lf 8855247889082935050268) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603545) (lf 1008923970718318664) (lf 48934106603545) (lf 48934106603545)) (node (lf 974899) (lf 7674521151578461880332) (lf 974899) (lf 974899)))) (node (node (node (lf 1630343) (lf 3277079) (lf 7305604288900155785236) (lf 1630343)) (node (lf 11208532131) (lf 105562176995392) (lf 8560226107782356140102) (lf 11208532131)) (node (lf 127008023109831) (lf 918828887084433452) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212065) (lf 1035951068054077536) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 2214731785) (lf 3195211) (lf 8560009908611962896406) (lf 2214731785)) (node (lf 26941055131685) (lf 1080990363466727526) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 98964502806580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8781695141208057757862) (lf 6272559592575707807752) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10268893331) (lf 3219847) (lf 7969741125347505913888) (lf 10268893331)) (node (lf 12148170915) (lf 1080947480969412632) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 105561572573248) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 110621361578709332567638062) (lf 7453367386077380771848) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86322065875085) (lf 94567060275244) (lf 7674737338654227218470) (lf 86322065875085)) (node (lf 4094074909) (lf 8633941003393546321948) (lf 4094074909) (lf 4094074909)) (node (lf 66526426767385) (lf 1117021358502264904) (lf 66526426767385) (lf 66526426767385)) (node (lf 958517) (lf 6493974566855176880140) (lf 958517) (lf 958517))))) (node (node (node (node (lf 548883) (lf 16712122584) (lf 8781415867995595816972) (lf 548883)) (node (lf 10805829783) (lf 1008905281637974068) (lf 8781623050071129653290) (lf 10805829783)) (node (lf 4362477601) (lf 9150539909450900865052) (lf 4362477601) (lf 4362477601)) (node (lf 14832787659) (lf 9150621000632472748108) (lf 14832787659) (lf 14832787659))) (node (node (lf 42334217805837) (lf 3260715) (lf 6493992585651732906004) (lf 42334217805837)) (node (lf 10847144907794593103878) (lf 9329164360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 8634040091381441675308) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007363) (lf 972854493178429452) (lf 15504007363) (lf 15504007363))) (node (node (lf 10134659219) (lf 3424599) (lf 7674701301061115166742) (lf 10134659219)) (node (lf 3288719403) (lf 8264843990133075312664) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 9150548929844295155764) (lf 14966972615) (lf 14966972615)) (node (lf 1925227) (lf 6125012661583527231496) (lf 1925227) (lf 1925227))) (node (node (lf 5972893717) (lf 810731504870522904) (lf 8191237162221244547104) (lf 5972893717)) (node (lf 12819161239) (lf 9150593950447406153752) (lf 12819161239) (lf 12819161239)) (node (lf 52232641372183) (lf 963875881829974080) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856716849) (lf 8560262102494514708488) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597587) (lf 14093884496544902529086) (lf 7674755338759085572108) (lf 1597587)) (node (lf 87046201075363972919820312) (lf 102263641669690) (lf 8781623053369664536624) (lf 87046201075363972919820312)) (node (lf 13624729795) (lf 7527082324569524437036) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 1008922873220038740) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046286980775231620) (lf 3227961) (lf 7674701299961603538964) (lf 7527046286980775231620)) (node (lf 3288637449) (lf 1035944471856726100) (lf 3288637449) (lf 3288637449)) (node (lf 15772262603) (lf 7084387492795500675124) (lf 15772262603) (lf 15772262603)) (node (lf 129757540286628) (lf 1071953476190060592) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 99516071190675) (lf 3424615) (lf 8781559988681230073878) (lf 99516071190675)) (node (lf 16040452267) (lf 7527082313574408159256) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 1116991672091082804) (lf 123709085573325) (lf 123709085573325)) (node (lf 1071985919098699946) (lf 7969732104954111623176) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 972865490711134356) (lf 1080947482513244184) (lf 6494001601647080685604) (lf 972865490711134356)) (node (lf 532505) (lf 8855211860285916020764) (lf 532505) (lf 532505)) (node (lf 122609976533143) (lf 1008918473160097864) (lf 122609976533143) (lf 122609976533143)) (node (lf 132506789224625) (lf 7969660049559096819724) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 7674521155976508391444) (lf 13221601413)) (node (lf 123705863905425) (lf 963875882433953856) (lf 7969930296323065118788) (lf 123705863905425)) (node (lf 14295801989) (lf 9150422824656682041388) (lf 14295801989) (lf 14295801989)) (node (lf 14967038159) (lf 8855473100950141190230) (lf 14967038159) (lf 14967038159))) (node (node (lf 1302663) (lf 3227973) (lf 8560262109091584475156) (lf 1302663)) (node (lf 102816082665643) (lf 1117010364661170262) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 8633941016587685855284) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407277777063) (lf 6272523563778688778248) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822122132367603810436) (lf 3506545) (lf 8781370839695903424538) (lf 7822122132367603810436)) (node (lf 132503030833297) (lf 8265006119719660945432) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 9150639005135377612858) (lf 14295916739) (lf 14295916739)) (node (lf 1941677) (lf 7305676339897124077576) (lf 1941677) (lf 1941677))) (node (node (lf 18143888236557) (lf 963856091493089308) (lf 6494019617145101828134) (lf 18143888236557)) (node (lf 104466155454634) (lf 8264979100320919928860) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426882121) (lf 1117010363385823304) (lf 66526426882121) (lf 66526426882121)) (node (lf 811059) (lf 5903651734897633214476) (lf 811059) (lf 811059)))) (node (node (node (lf 79791760533807327459983364) (lf 3244315) (lf 8191048004439824875540) (lf 79791760533807327459983364)) (node (lf 11476983971) (lf 116557292929096) (lf 8560289158177139441734) (lf 11476983971)) (node (lf 1035945575865442438) (lf 1035922479140896812) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 123709890961617) (lf 9150666047623862812768) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5436088337) (lf 3440973) (lf 6493992586751244533782) (lf 5436088337)) (node (lf 90673421238059478307651620) (lf 126453166358630) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 8486421107193269551156) (lf 5436465223) (lf 5436465223)) (node (lf 1908841) (lf 7453151213295266594824) (lf 1908841) (lf 1908841))) (node (node (lf 14429659287) (lf 3441021) (lf 7010555469509138186272) (lf 14429659287)) (node (lf 1466515) (lf 8265060162915189489688) (lf 1466515) (lf 1466515)) (node (lf 121510330785989) (lf 8633995066380284166208) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192090831) (lf 8560172030501967134728) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 990879889489084564) (lf 1008900883859898412) (lf 7969903258232626429990) (lf 990879889489084564)) (node (lf 11732417495893935505438) (lf 918820090991411228) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136904298930391) (lf 136347898544200) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 7674566187574735667212) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1138821) (lf 1007723) (lf 7674638245168773726220) (lf 1138821)) (node (lf 12819095707) (lf 1053941275965161479) (lf 8781505959779352690736) (lf 12819095707)) (node (lf 12953567408) (lf 9150593952646429409308) (lf 12953567408) (lf 12953567408)) (node (lf 14967005339) (lf 1053954471447314508) (lf 14967005339) (lf 14967005339))) (node (node (lf 95117487743109) (lf 3391789) (lf 8781388850795878055956) (lf 95117487743109)) (node (lf 1035923583015338118) (lf 1035940073810214988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 9150593961442522431532) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709731) (lf 891794098334777364) (lf 15906709731) (lf 15906709731))) (node (node (lf 10403111059) (lf 3277151) (lf 7453367393773962166294) (lf 10403111059)) (node (lf 3154468903) (lf 702645113209454616) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 8855446060660679245876) (lf 1712209) (lf 1712209)) (node (lf 109412288176133265261609002) (lf 7231844327605877866504) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5972893705) (lf 864774700667502616) (lf 8560181050895361425440) (lf 5972893705)) (node (lf 104465551376534) (lf 8855491081263790243864) (lf 104465551376534) (lf 104465551376534)) (node (lf 103367511432038939215052822) (lf 1008911878103760960) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510992432) (lf 5534689831825006821388) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8781587004781436207116) (lf 872488965)) (node (lf 106113677910173) (lf 963872583899070522) (lf 7969885257028256448574) (lf 106113677910173)) (node (lf 15235375299) (lf 8486313016404165951532) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 1035944470984310868) (lf 14832803997) (lf 14832803997))) (node (node (lf 385031) (lf 3473723) (lf 8781532965983954173972) (lf 385031)) (node (lf 7046733833) (lf 1117009264881107028) (lf 7046733833) (lf 7046733833)) (node (lf 15772246211) (lf 8264979113515059462196) (lf 15772246211) (lf 15772246211)) (node (lf 61029942616103) (lf 936859781422514250) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136283283) (lf 3441003) (lf 8781587010278994346006) (lf 117110136283283)) (node (lf 1450033) (lf 8486313005409049673752) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 954865381221662778) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315742765) (lf 6272640657369000624136) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269787) (lf 83571944439832) (lf 8191102056431446442020) (lf 1269787)) (node (lf 1405189058732654616) (lf 7084360458003596869660) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 9076798002144061571222) (lf 112158642372680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367650955440) (lf 5903633720499123699724) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 8781325800401094754324) (lf 7231862348606289805445)) (node (lf 8264866511433774596240) (lf 1008911878976176192) (lf 8191327254005001420868) (lf 8264866511433774596240)) (node (lf 56630687899719) (lf 7822284272944942678060) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 9150639020528540401750) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695903) (lf 3260743) (lf 7674539171474529533974) (lf 1695903)) (node (lf 129205167055019) (lf 1035951068926492768) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323589) (lf 918833285130944564) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143526567) (lf 7453115184498247565320) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7822230220957885309060) (lf 3375481) (lf 7305703371390492999706) (lf 7822230220957885309060)) (node (lf 1080961229026328720) (lf 9150449835259330035736) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 918839882200711232) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574827) (lf 7231916385199915925512) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 33537319477261) (lf 1080949681804935196) (lf 7453277330577507614758) (lf 33537319477261)) (node (lf 4362575931) (lf 9150422815860589019164) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769429) (lf 1080987063388209224) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 7231817308207136849932) (lf 2023635) (lf 2023635)))) (node (node (node (lf 83572078723204) (lf 3490077) (lf 6125039689778361270292) (lf 83572078723204)) (node (lf 15235113123) (lf 123154362794056) (lf 8781623067663315697738) (lf 15235113123)) (node (lf 57729259987013) (lf 94566456295468) (lf 57729259987013) (lf 57729259987013)) (node (lf 1013431976714764496) (lf 9150639029324633423974) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11879456909) (lf 3211601) (lf 8781397859094644441110) (lf 11879456909)) (node (lf 130304007577771) (lf 128652189614186) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 918833288486420532) (lf 6375989323) (lf 6375989323)) (node (lf 66527500755017) (lf 8559955857719852957704) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7969786161343779700768) (lf 7895918115861830975622)) (node (lf 3557187605) (lf 7896161310237346398232) (lf 3557187605) (lf 3557187605)) (node (lf 121510599237781) (lf 7896161332227578953792) (lf 121510599237781) (lf 121510599237781)) (node (lf 131407411994831) (lf 7969885227341442498568) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302559) (lf 1116987273641295883) (lf 8560226090190170095654) (lf 1302559)) (node (lf 106115691405487) (lf 1116978477548503068) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622493337) (lf 8855392030659290234956) (lf 123709622493337) (lf 123709622493337)) (node (lf 16712130791) (lf 8781370831999322030092) (lf 16712130791) (lf 16712130791)))))) (node (node (node (node (node (lf 155653) (lf 2023639) (lf 7231871351402665394188) (lf 155653)) (node (lf 2080595991) (lf 864790093830291508) (lf 8781695105466144456742) (lf 2080595991)) (node (lf 12819325087) (lf 8633995046589074866204) (lf 12819325087) (lf 12819325087)) (node (lf 9150593986187843240088) (lf 9150548943038434689100) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 352267) (lf 3277089) (lf 7305631310497920057364) (lf 352267)) (node (lf 12148056227) (lf 131950455947336) (lf 8781695128555888640080) (lf 12148056227)) (node (lf 57730333745223) (lf 9150503889449974857772) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859683) (lf 1080992561886003306) (lf 1859683) (lf 1859683))) (node (node (lf 11879587985) (lf 3391829) (lf 7305703369191469744150) (lf 11879587985)) (node (lf 130304007577741) (lf 136348771008632) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 8855392017465150701620) (lf 14027448523) (lf 14027448523)) (node (lf 7584161865) (lf 7231799291609604079624) (lf 7584161865) (lf 7584161865))) (node (node (lf 2214797335) (lf 3506559) (lf 7674701306558673305632) (lf 2214797335)) (node (lf 12148162724) (lf 9150539907251877609496) (lf 12148162724) (lf 12148162724)) (node (lf 972894631594852500) (lf 9150539929242110165056) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1080995317913600174) (lf 7969903241739952013320) (lf 1080995317913600174) (lf 1080995317913600174)))) (node (node (node (lf 1204359) (lf 892989) (lf 7674728317161321299980) (lf 1204359)) (node (lf 1318945) (lf 1080962874132037643) (lf 7969885249331675054128) (lf 1318945)) (node (lf 4765294659) (lf 9150638988642703196188) (lf 4765294659) (lf 4765294659)) (node (lf 122060556288154) (lf 8486466160781729382484) (lf 122060556288154) (lf 122060556288154))) (node (node (lf 112710479093893) (lf 3391797) (lf 7231916391796985692180) (lf 112710479093893)) (node (lf 401447) (lf 1117004865827602443) (lf 401447) (lf 401447)) (node (lf 12175202411205714526218) (lf 1035922480751755308) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906709701) (lf 792727000757698602) (lf 15906709701) (lf 15906709701))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7674737329858134196246) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 7895981166252251250712) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 9150620987438333214772) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411962027) (lf 6125057697579801018376) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 119307817394327) (lf 963853892469833752) (lf 8560226086891635212320) (lf 119307817394327)) (node (lf 1107989973884518550) (lf 6862963500321660567580) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610110881943) (lf 9150639008433912496192) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107185) (lf 6272559594774731063308) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 5903633724897170210836) (lf 4630618117)) (node (lf 88521223381137) (lf 1080966174479351866) (lf 8781623061066245931070) (lf 88521223381137)) (node (lf 11953832472922519257092) (lf 7084387488397454164012) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 12913153249393488019486) (lf 1080980467258097748) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1187975) (lf 3309887) (lf 8781541973183208931348) (lf 1187975)) (node (lf 10920940892388130586632) (lf 1008923970718318603) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 42336231399437) (lf 837768495193604148) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214755541699262988326) (lf 1044949471014486096) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117108257235077) (lf 3309935) (lf 6125039693076896153626) (lf 117108257235077)) (node (lf 7583834161) (lf 837753098406936600) (lf 7583834161) (lf 7583834161)) (node (lf 8855446076609906966672) (lf 8633995063081749282874) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1941739) (lf 7674593206973476683784) (lf 1941739) (lf 1941739))) (node (node (lf 10537361555) (lf 864776899422322716) (lf 8560054952304818077732) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 8264952078723155656732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 1080980466318344264) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007735) (lf 7231799293808627335180) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122439) (lf 3227925) (lf 6493947549655459119124) (lf 1122439)) (node (lf 2617548835) (lf 1080969473014235200) (lf 8781560015069509140550) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 8855301941074556616748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457315872) (lf 8634112177562782056544) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 2214731789) (lf 3457353) (lf 7305631311597431685142) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 1117015862219309152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8117504253868195217548) (lf 1053941275965325364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805189808295) (lf 5682263782215928414216) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10256777027746147745798) (lf 3506553) (lf 8781388857392947822624) (lf 10256777027746147745798)) (node (lf 3959857203) (lf 1008889885857742872) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 1053947873035092032) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438291535) (lf 8560081958509419560968) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10478020867438799912972) (lf 810742500255236140) (lf 7305793449980110340134) (lf 10478020867438799912972)) (node (lf 4362575917) (lf 7896071240443822080028) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769417) (lf 1117019159478976584) (lf 66526963769417) (lf 66526963769417)) (node (lf 135255098540210) (lf 6051252709085342334988) (lf 135255098540210) (lf 135255098540210))))) (node (node (node (node (lf 286731) (lf 136905775456473) (lf 7453250294686092181516) (lf 286731)) (node (lf 6375596055) (lf 954862086377865268) (lf 8560081977201117233194) (lf 6375596055)) (node (lf 4362592305) (lf 8265096193911231774748) (lf 4362592305) (lf 4362592305)) (node (lf 14967087315) (lf 1008918475173527628) (lf 14967087315) (lf 14967087315))) (node (node (lf 1400971) (lf 3260711) (lf 8560009907512451268628) (lf 1400971)) (node (lf 810742502000967812) (lf 136347495497739) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 9150539918246993887276) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859779) (lf 792708309462679560) (lf 1859779) (lf 1859779))) (node (node (lf 1204243) (lf 3539285) (lf 8560081966206000955414) (lf 1204243)) (node (lf 1062944631225090188) (lf 702645109585575960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 8486466143189543338036) (lf 13893198023) (lf 13893198023)) (node (lf 136905372803303) (lf 8191029983444245594120) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5972893719) (lf 702645106632753163) (lf 7305793446681575456800) (lf 5972893719)) (node (lf 12819259559) (lf 8855401009271242670104) (lf 12819259559) (lf 12819259559)) (node (lf 52232775721043) (lf 8634040102376557953088) (lf 52232775721043) (lf 52232775721043)) (node (lf 62129856946257) (lf 8560226073697495678984) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1335435) (lf 69826975227999) (lf 7969885229540465754124) (lf 1335435)) (node (lf 53330676293657) (lf 98965107228724) (lf 8560226095687728234544) (lf 53330676293657)) (node (lf 13624713411) (lf 6862999537914772619308) (lf 13624713411) (lf 13624713411)) (node (lf 1810645) (lf 8634085149367948017748) (lf 1810645) (lf 1810645))) (node (node (lf 7526974222789667537028) (lf 3522869) (lf 8191147083631627206676) (lf 7526974222789667537028)) (node (lf 860199) (lf 963886877818667092) (lf 860199) (lf 860199)) (node (lf 13893214411) (lf 9150666019036560490540) (lf 13893214411) (lf 13893214411)) (node (lf 129757943185604) (lf 936845487771353136) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 46732801155093) (lf 3514795) (lf 8781541974282720559126) (lf 46732801155093)) (node (lf 16040468655) (lf 6862999526919656341528) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 1053941277307781172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1071986469458690218) (lf 7305649318299359805448) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 119307280490633) (lf 1008889888743620632) (lf 8781623044573571514400) (lf 119307280490633)) (node (lf 434201) (lf 7895981168451274506268) (lf 434201) (lf 434201)) (node (lf 122609976631495) (lf 1116998269160849472) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057856721) (lf 7305577262904345001996) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 6493929535256949604372) (lf 13221568645)) (node (lf 123705863938193) (lf 105562176553024) (lf 8560181070686570725444) (lf 123705863938193)) (node (lf 14295867589) (lf 8486340038001930223660) (lf 14295867589) (lf 14295867589)) (node (lf 15101321375) (lf 8855446079352376918102) (lf 15101321375) (lf 15101321375))) (node (node (lf 1302667) (lf 3522881) (lf 8560226080294565445652) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 1080981567373705302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531337228) (lf 7896071253637961613364) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 128108608643239) (lf 5903588682303826657288) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 117110136348821) (lf 3441009) (lf 7453205266386399789082) (lf 117110136348821)) (node (lf 132504104607919) (lf 7527136356769936703512) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 954865384040333370) (lf 5839167571) (lf 5839167571)) (node (lf 16175177933) (lf 8781397851398063046664) (lf 16175177933) (lf 16175177933))) (node (node (lf 6862900449933387776138) (lf 954848891969896476) (lf 8560081973902582349860) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 9150395794262824747036) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348809) (lf 1035945568885194824) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007699) (lf 7969669056758351577100) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1122313) (lf 3293463) (lf 7453178241490100633620) (lf 1122313)) (node (lf 11476967587) (lf 105562445430848) (lf 8781587036667273412678) (lf 11476967587)) (node (lf 963883583311200390) (lf 954857684640268332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123710025179345) (lf 8855491120846208843872) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3288473609) (lf 3244363) (lf 8781370837496880168982) (lf 3288473609)) (node (lf 26941055131661) (lf 1080990363735162982) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 7822338320538517733428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9076843046387410583718) (lf 6493920521460625080328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 118207768879251) (lf 3375485) (lf 6494019613846566944800) (lf 118207768879251)) (node (lf 12148170899) (lf 1116976278525247512) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237843) (lf 7822338327135587500096) (lf 121510599237843) (lf 121510599237843)) (node (lf 110621361578709332299202606) (lf 7674728314962298044424) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 121506840682645) (lf 94567328710700) (lf 7969885243834116915238) (lf 121506840682645)) (node (lf 4094009373) (lf 8855301932278463594524) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 128651317035080) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023543) (lf 7231844329804901122060) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548899) (lf 136905708339416) (lf 7010555458514021908492) (lf 548899)) (node (lf 12819112095) (lf 1008905281906409524) (lf 7305766433879904206896) (lf 12819112095)) (node (lf 11806208975238779502624) (lf 954848891365916700) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14832787611) (lf 1035940072937799756) (lf 14832787611) (lf 14832787611))) (node (node (lf 80999653353768227677749252) (lf 3309867) (lf 7305649324896429572116) (lf 80999653353768227677749252)) (node (lf 11745419427) (lf 963882479503720524) (lf 11745419427) (lf 11745419427)) (node (lf 57729259970569) (lf 8855401020266358947884) (lf 57729259970569) (lf 57729259970569)) (node (lf 15504007331) (lf 972854493581082636) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403094675) (lf 3490135) (lf 7969849206241004863510) (lf 10403094675)) (node (lf 3288719399) (lf 8486204919017992585240) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 963869284760207412) (lf 16040714439) (lf 16040714439)) (node (lf 59930564976683) (lf 6051252706886319079432) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214797321) (lf 810731505138958360) (lf 8781532972581023940640) (lf 2214797321)) (node (lf 16577454247) (lf 8634112137980363456536) (lf 16577454247) (lf 16577454247)) (node (lf 65427317907479) (lf 8486511185782886891584) (lf 65427317907479) (lf 65427317907479)) (node (lf 62129722499121) (lf 8781623031379431981064) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597603) (lf 14093884496544902398014) (lf 7969930265536739541004) (lf 1597603)) (node (lf 87046201075363972919820304) (lf 102263910105146) (lf 8781695110963702595632) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 7822230229749414133804) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 8634112170965712289876) (lf 15101305037) (lf 15101305037))) (node (node (lf 253969) (lf 3277113) (lf 7305793440084505690132) (lf 253969)) (node (lf 7046832165) (lf 1053958870366240852) (lf 7046832165) (lf 7046832165)) (node (lf 13893198019) (lf 837768491569725492) (lf 13893198019) (lf 13893198019)) (node (lf 129757942939812) (lf 936853184352747582) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 117108257235091) (lf 3457383) (lf 7969930271034297679894) (lf 117108257235091)) (node (lf 12819226791) (lf 7822230218754297856024) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 864793387868880954) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941613) (lf 8191093033839028895752) (lf 1941613) (lf 1941613))) (node (node (lf 972861642219094152) (lf 1080947482781679640) (lf 7453232293481722200100) (lf 972861642219094152)) (node (lf 991297) (lf 9150359765465805717532) (lf 991297) (lf 991297)) (node (lf 135804653068439) (lf 1053954470104891464) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919587536) (lf 8191020978444014092300) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 7969669061156398088212) (lf 11074183301)) (node (lf 123708011454617) (lf 963875882702389312) (lf 8191291225207982391364) (lf 123708011454617)) (node (lf 954875284410613892) (lf 837764097147093036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967038111) (lf 9150621006130030886998) (lf 14967038111) (lf 14967038111))) (node (node (lf 1433735) (lf 3162439) (lf 8781623037976501747732) (lf 1433735)) (node (lf 129204361732267) (lf 117656804900950) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849541) (lf 8855301945472603127860) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805324288199) (lf 6493884492663606050824) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7822230220957885309074) (lf 3359091) (lf 7231871359099246788634) (lf 7822230220957885309074)) (node (lf 132504104607889) (lf 8486367048604578218008) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 1053944575842664506) (lf 14295916691) (lf 14295916691)) (node (lf 15906480301) (lf 7969759126551875895304) (lf 15906480301) (lf 15906480301))) (node (node (lf 15944730714125) (lf 1008892087766876188) (lf 7305676356389798494246) (lf 15944730714125)) (node (lf 104466155454618) (lf 8486340029205837201436) (lf 104466155454618) (lf 104466155454618)) (node (lf 48934106505241) (lf 117656200593480) (lf 48934106505241) (lf 48934106505241)) (node (lf 679987) (lf 6051225687487578062860) (lf 679987) (lf 679987)))) (node (node (node (lf 684626317392527492) (lf 3326235) (lf 8559982885914686996500) (lf 684626317392527492)) (node (lf 12013854883) (lf 116557561364552) (lf 8781650087062056714310) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1053936877918814252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709890961569) (lf 1080987064327864416) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5436219409) (lf 3457357) (lf 6272640665065582018582) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 1080992562758418538) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 8633995059783214399540) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642343) (lf 7674512142180183867400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671546515) (lf 3473789) (lf 7231916398394055458848) (lf 10671546515)) (node (lf 12550824099) (lf 8633995044390051610648) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785941) (lf 8855355995265201438784) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192090799) (lf 8781532959386884407304) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 990879889489084556) (lf 1053936880133685292) (lf 8560199068592405823526) (lf 990879889489084556)) (node (lf 96114251527134608856825886) (lf 963856087936204828) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709622509721) (lf 8265096220299510841420) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 7969714092754625363980) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1204357) (lf 1007675) (lf 7969786150348663422988) (lf 1204357)) (node (lf 14966579355) (lf 1053941277911760948) (lf 7305793455477668479024) (lf 14966579355)) (node (lf 12953567392) (lf 8634112140179386712092) (lf 12953567392) (lf 12953567392)) (node (lf 14966939803) (lf 9150666036628746534988) (lf 14966939803) (lf 14966939803))) (node (node (lf 95118293082253) (lf 3440941) (lf 7305658332095684329492) (lf 95118293082253)) (node (lf 3288653861) (lf 1053954472319729740) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745161) (lf 1008900882987483180) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638225093) (lf 909808496844292116) (lf 15638225093) (lf 15638225093))) (node (node (lf 12013723795) (lf 3293535) (lf 7674728322658879438870) (lf 12013723795)) (node (lf 4228243499) (lf 6641602569237720039448) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 9150593965840568942644) (lf 53331750412361) (lf 53331750412361)) (node (lf 109412288176133265261412394) (lf 7305631303900850290696) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 88520954929301) (lf 83571943997464) (lf 8781541979780278698016) (lf 88520954929301)) (node (lf 135252682358950) (lf 9150638986443679940632) (lf 135252682358950) (lf 135252682358950)) (node (lf 119311441748167) (lf 8855473088855513284672) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510795824) (lf 5682263784414951669772) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8560262104693537964044) (lf 2483101701)) (node (lf 123705863954589) (lf 963872584167505978) (lf 8560181067388035842110) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 8633886968994110799916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 8855491114249139077204) (lf 14832738461) (lf 14832738461))) (node (node (lf 385055) (lf 3522875) (lf 7674737328758622568468) (lf 385055)) (node (lf 401417) (lf 1117009265149542484) (lf 401417) (lf 401417)) (node (lf 8634004080183119200394) (lf 8486340042399976734772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 57731273252903) (lf 972891876573773904) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 86321931657349) (lf 3457387) (lf 8191327228716233981974) (lf 86321931657349)) (node (lf 7583703087) (lf 8633886957998994522136) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579089) (lf 1008908577555415098) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194637) (lf 6494001586253917896712) (lf 7584194637) (lf 7584194637))) (node (node (lf 85231410240267290920763402) (lf 774704907143184412) (lf 8560036937906308562980) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 810733699665920028) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 963886874261880904) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085497268139327664) (lf 6051207673089068548108) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 73735) (lf 3244303) (lf 5903651739295679725588) (lf 73735)) (node (lf 8265006124671624773784) (lf 1053947875249963072) (lf 8560262135479863541828) (lf 8265006124671624773784)) (node (lf 98530627489893313900199942) (lf 7896071249239915102252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018337) (lf 1053959969005453398) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695919) (lf 3293511) (lf 8781343815899115896854) (lf 1695919)) (node (lf 129205167022243) (lf 1053965467436007520) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 954862082686779444) (lf 114912724033677) (lf 114912724033677)) (node (lf 127008828350631) (lf 7674476113383164837896) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1237015) (lf 3408249) (lf 7674737332057157451802) (lf 1237015)) (node (lf 8855301943827497320592) (lf 864774699795087384) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728707) (lf 954868679756546112) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 7305703361494888349704) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 33537050976269) (lf 1116978478555529244) (lf 7674638259462424887334) (lf 33537050976269)) (node (lf 4094124085) (lf 837755301054070812) (lf 4094124085) (lf 4094124085)) (node (lf 53332287332377) (lf 1117015860944044104) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023603) (lf 7305604284502109274124) (lf 2023603) (lf 2023603)))) (node (node (node (lf 83572548509830) (lf 3522845) (lf 6272613642368306118676) (lf 83572548509830)) (node (lf 8338730055520019054755) (lf 123154631229512) (lf 8191327260602071187536) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 7822338316140471222316) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764448) (lf 9150666050922397696102) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 14026940557) (lf 3244369) (lf 6494019608349008805910) (lf 14026940557)) (node (lf 95119232770189) (lf 1117024658043895920) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 7896161325630509187124) (lf 7449731147) (lf 7449731147)) (node (lf 8121032807) (lf 8781316786604770230280) (lf 8121032807) (lf 8121032807))) (node (node (lf 1253401) (lf 3383707) (lf 8191147090228696973344) (lf 1253401)) (node (lf 4094074901) (lf 8265096191712208519192) (lf 4094074901) (lf 4094074901)) (node (lf 119311307415701) (lf 8265096213702441074752) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407411994799) (lf 8191246156226359771144) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214846491) (lf 1116987274916986924) (lf 8781587019075087368230) (lf 2214846491)) (node (lf 106115691405471) (lf 85770363273244) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762026649) (lf 9150539935839179931724) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712130775) (lf 6272631652368769122316) (lf 16712130775) (lf 16712130775)))))) (node (node (node (node (node (lf 286725) (lf 2039929) (lf 7674593209172499939340) (lf 286725)) (node (lf 4228112411) (lf 98965106786356) (lf 7010555475006696325162) (lf 4228112411)) (node (lf 864796144299262110) (lf 8855355975473992138780) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1117012018962530456) (lf 963882478899740748) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 614411) (lf 3326241) (lf 7453205263087864905748) (lf 614411)) (node (lf 12148121765) (lf 131950724382792) (lf 8560289168072744091736) (lf 12148121765)) (node (lf 48933166964745) (lf 8265096202707324796972) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181492323) (lf 1117021358905032810) (lf 7181492323) (lf 7181492323))) (node (node (lf 14027071633) (lf 3424597) (lf 7453277321781414592534) (lf 14027071633)) (node (lf 792728653582860428) (lf 6346382606463792283672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 9150539922645040398388) (lf 14027448519) (lf 14027448519)) (node (lf 8121032777) (lf 7305586267904576503816) (lf 8121032777) (lf 8121032777))) (node (node (lf 48930482233367) (lf 3539327) (lf 7969849211738563002400) (lf 48930482233367)) (node (lf 12148162708) (lf 954846692342661144) (lf 12148162708) (lf 12148162708)) (node (lf 990909030104334484) (lf 954868682575216704) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1080995317645164718) (lf 8560199052099731406856) (lf 1080995317645164718) (lf 1080995317645164718)))) (node (node (node (lf 1335431) (lf 1711434936395595836) (lf 7969876222341210996748) (lf 1335431)) (node (lf 35736342732825) (lf 1080962875944468532) (lf 8560181059691454447664) (lf 35736342732825)) (node (lf 5033730115) (lf 9150666010240467468316) (lf 5033730115) (lf 5033730115)) (node (lf 120960373571738) (lf 8634040113371674230868) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 112711552835717) (lf 3424565) (lf 7305703368091958116372) (lf 112711552835717)) (node (lf 3288653833) (lf 1117004867103031372) (lf 3288653833) (lf 3288653833)) (node (lf 99740291179273090748661770) (lf 8855491092258906521644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906709669) (lf 936842188833816618) (lf 15906709669) (lf 15906709669))) (node (node (lf 1220629) (lf 3440993) (lf 7969885235038023893014) (lf 1220629)) (node (lf 11879702699) (lf 8633850929201975492632) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 1035926878798266420) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411765419) (lf 6272631650169745866760) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 119307280507017) (lf 1008889885857349639) (lf 8781587015776552484896) (lf 119307280507017)) (node (lf 532533) (lf 7084324429206577840156) (lf 532533) (lf 532533)) (node (lf 135804250415303) (lf 1053947874377547840) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074449) (lf 6493920523659648335884) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 6051207677487115059220) (lf 9463472261)) (node (lf 106113677893785) (lf 1116994971498381370) (lf 7674737355146901635140) (lf 106113677893785)) (node (lf 117111747289283) (lf 837764093523214380) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913288357382309134366) (lf 1117009264277127252) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1302673) (lf 3326271) (lf 7674755343157132083220) (lf 1302673)) (node (lf 1400875) (lf 1008923973604081750) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 864790089333997620) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118569510) (lf 5460866824533992112136) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117110136316053) (lf 3342703) (lf 6272613645666841002010) (lf 117110136316053)) (node (lf 91882494649641645491191824) (lf 7896044216647034552344) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898670224) (lf 9150503897146556252218) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 15906726093) (lf 7969741112153366380552) (lf 15906726093) (lf 15906726093))) (node (node (lf 12550643867) (lf 864776899690758172) (lf 7305703376888051138596) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 8486313007608072929308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 1117009263874179144) (lf 48934106603593) (lf 48934106603593)) (node (lf 974947) (lf 7305586270103599759372) (lf 974947) (lf 974947)))) (node (node (node (lf 1237127) (lf 3162391) (lf 7010456383720266088468) (lf 1237127)) (node (lf 2886000675) (lf 1116998269764829248) (lf 7969930297422576746566) (lf 2886000675)) (node (lf 127007486173379) (lf 9150449846254446313516) (lf 127007486173379) (lf 127007486173379)) (node (lf 1585320401457250336) (lf 8855473106447699329120) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 3288473613) (lf 3490121) (lf 7674566193072293806102) (lf 3288473613)) (node (lf 8633913991695749628042) (lf 123154363039840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707800064226900869260) (lf 1080962874132201524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870068535266394310) (lf 5903624711100845686792) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10256777031044749778950) (lf 3539321) (lf 7231871362397781671968) (lf 10256777031044749778950)) (node (lf 1482931) (lf 1035911484024619032) (lf 1482931) (lf 1482931)) (node (lf 102762974708232082422267924) (lf 1080969471201968192) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826438291503) (lf 8781442887394336833544) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521223397525) (lf 837764098019508268) (lf 7674728331454972461094) (lf 88521223397525)) (node (lf 4362575901) (lf 8265006121918684200988) (lf 4362575901) (lf 4362575901)) (node (lf 53332287234073) (lf 126452293746760) (lf 53332287234073) (lf 53332287234073)) (node (lf 991349) (lf 6125039685380314759180) (lf 991349) (lf 991349))))) (node (node (node (node (lf 548875) (lf 136905708339416) (lf 7969759128750899150860) (lf 548875)) (node (lf 6375858207) (lf 963869285364187188) (lf 8781541985277836836906) (lf 6375858207)) (node (lf 4362592289) (lf 8486457122796149047324) (lf 4362592289) (lf 4362592289)) (node (lf 14967087307) (lf 8634112166567665778764) (lf 14967087307) (lf 14967087307))) (node (node (lf 1663115) (lf 3309863) (lf 8781370836397368541204) (lf 1663115)) (node (lf 1368103) (lf 136348770959432) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 954857687458938924) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859747) (lf 792710508083281932) (lf 1859747) (lf 1859747))) (node (node (lf 1543675923) (lf 3359063) (lf 8781442895090918227990) (lf 1543675923)) (node (lf 1062946280693858444) (lf 7526974227183351070744) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 8634040095779488186420) (lf 14966972619) (lf 14966972619)) (node (lf 16712081641) (lf 8781325793804024987656) (lf 16712081641) (lf 16712081641))) (node (node (lf 2214797333) (lf 702645114081869848) (lf 7674728328156437577760) (lf 2214797333)) (node (lf 12819259543) (lf 9150548914451132366872) (lf 12819259543) (lf 12819259543)) (node (lf 52232775721031) (lf 8855401031261475225664) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913489) (lf 8781587002582412951560) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1597579) (lf 69826438225983) (lf 8560181039900245147660) (lf 1597579)) (node (lf 87045020344130017658339344) (lf 98965375664180) (lf 8781587024572645507120) (lf 87045020344130017658339344)) (node (lf 14161584323) (lf 7084360466799689891884) (lf 14161584323) (lf 14161584323)) (node (lf 1810637) (lf 8855446078252865290324) (lf 1810637) (lf 1810637))) (node (node (lf 7527046280383705464964) (lf 3178809) (lf 8560081965106489327636) (lf 7527046280383705464964)) (node (lf 7046750217) (lf 1008922873824018516) (lf 7046750217) (lf 7046750217)) (node (lf 13758980291) (lf 1080958477025542188) (lf 13758980291) (lf 13758980291)) (node (lf 129757943185572) (lf 1044931878425788464) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 46732801187861) (lf 3359079) (lf 7674755344256643710998) (lf 46732801187861)) (node (lf 11745452199) (lf 7084360455804573614104) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 9150666023434607001652) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1071986469458493610) (lf 7453223270889304653832) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119307817394313) (lf 1035911486239457304) (lf 8781695102167609573408) (lf 119307817394313)) (node (lf 991285) (lf 8486276978811053899804) (lf 991285) (lf 991285)) (node (lf 118211661586583) (lf 954875276826345544) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856689) (lf 7453151215494289850380) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 7231799298206673846292) (lf 10000375941)) (node (lf 123708011454621) (lf 918839886428602432) (lf 8781541999571487998020) (lf 123708011454621)) (node (lf 117111747289221) (lf 8633913990591875072044) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025162959) (lf 9150593984532266614870) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1433739) (lf 3547567) (lf 8781587009179482718228) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 1080981567642140758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 8265006135112823734324) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726957799) (lf 6051162634893771505672) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 117110136283269) (lf 3457393) (lf 7674566195271317061658) (lf 117110136283269)) (node (lf 106114751766673) (lf 7822284261949826400280) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 9150548933142830039098) (lf 14430150867) (lf 14430150867)) (node (lf 16175177901) (lf 6494019600652427411464) (lf 16175177901) (lf 16175177901))) (node (node (lf 1286173) (lf 954848892238331932) (lf 7969930278730879074340) (lf 1286173)) (node (lf 105015911211163) (lf 810733703289798684) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769431) (lf 1053959967663112264) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007667) (lf 8559964867118130970636) (lf 1007667) (lf 1007667)))) (node (node (node (lf 4899086345) (lf 3326231) (lf 7674539170375017906196) (lf 4899086345)) (node (lf 12013838499) (lf 112155286896647) (lf 8560262136579375169606) (lf 12013838499)) (node (lf 1035941177349128326) (lf 963864884029227052) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025179297) (lf 9150639026026098540640) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5435957257) (lf 3342667) (lf 6125057705276382412822) (lf 5435957257)) (node (lf 24741897609229) (lf 1117019160485757030) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7896125296833490157620) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266164902) (lf 7231790284410349322248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671562903) (lf 3391869) (lf 7453250305681208459296) (lf 10671562903)) (node (lf 1532083) (lf 83571340017688) (lf 1532083) (lf 1532083)) (node (lf 119311307530437) (lf 7896125303430559924288) (lf 119311307530437) (lf 119311307530437)) (node (lf 110621361574202983892762670) (lf 7969876220142187741192) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 121506572181645) (lf 954857688331354156) (lf 8191246172719034187814) (lf 121506572181645)) (node (lf 1564735) (lf 9150449837458353291292) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 1117024657037197384) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523817079) (lf 7305631306099873546252) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712007896) (lf 7231916387398939181068) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 1035926879402246196) (lf 7674701315354766327856) (lf 14966595743)) (node (lf 106115691323553) (lf 9150548916650155622428) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832722075) (lf 8855491109851092566092) (lf 14832722075) (lf 14832722075))) (node (node (lf 81000833945388945089052676) (lf 3326251) (lf 7969732111551181389844) (lf 81000833945388945089052676)) (node (lf 15503515811) (lf 963882479772155980) (lf 15503515811) (lf 15503515811)) (node (lf 57730333810761) (lf 9150548925446248644652) (lf 57730333810761) (lf 57730333810761)) (node (lf 15772442819) (lf 1044912087619141644) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013707411) (lf 3162463) (lf 8781505945485701529622) (lf 12013707411)) (node (lf 4228259887) (lf 8855139800492854706200) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 8486511179185817124916) (lf 16040845519) (lf 16040845519)) (node (lf 61030076604459) (lf 6125039683181291503624) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48930482233353) (lf 837753102903230488) (lf 7674737335355692335136) (lf 48930482233353)) (node (lf 16577454231) (lf 9150620972045170425880) (lf 16577454231) (lf 16577454231)) (node (lf 103367511432038939215151174) (lf 8855446067257749012544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 8560289124092278980616) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544365527102) (lf 8191291194421656813580) (lf 7158066364012550996100)) (node (lf 87046201075363972919787536) (lf 918836587893719098) (lf 7305793463174249873470) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 7896017206044386557996) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 8855473099850629562452) (lf 15101304989) (lf 15101304989))) (node (node (lf 385041) (lf 3359035) (lf 7674728321559367811092) (lf 385041)) (node (lf 303113) (lf 1080980467862077524) (lf 303113) (lf 303113)) (node (lf 129206509461699) (lf 7527109350565335220276) (lf 129206509461699) (lf 129206509461699)) (node (lf 1892455) (lf 936856482887630916) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3359083) (lf 8191291199919214952470) (lf 99516339626131)) (node (lf 16040452263) (lf 7896017195049270280216) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 8633941019886220738618) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194667) (lf 8560027915313891016712) (lf 7584194667) (lf 7584194667))) (node (node (lf 972865490711134344) (lf 1116976279532273688) (lf 7674593222366639472676) (lf 972865490711134344)) (node (lf 8120705049) (lf 774704906270769180) (lf 8120705049) (lf 8120705049)) (node (lf 9076798002144061571270) (lf 1080976068271767624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919587504) (lf 8559955859918876213260) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13221666949) (lf 3326221) (lf 8191029990041315360788) (lf 13221666949)) (node (lf 123708011454609) (lf 1008911876090232839) (lf 8560226106682844512324) (lf 123708011454609)) (node (lf 1630279) (lf 864785691287486508) (lf 1630279) (lf 1630279)) (node (lf 1008928926440472734) (lf 1035945570495938646) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1695879) (lf 3211591) (lf 8560289130689348747284) (lf 1695879)) (node (lf 102815948431523) (lf 117656200593419) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 9150449850652492824628) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288167) (lf 7231754255613330292744) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7822230218758660702340) (lf 3473779) (lf 7453232287984164061210) (lf 7822230218758660702340)) (node (lf 864788446912544912) (lf 8633941001194523066392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761491) (lf 9150666026733141884986) (lf 1761491) (lf 1761491)) (node (lf 1957999) (lf 8560054936911655288840) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 1035913685531148316) (lf 8560054953404329705510) (lf 18143888187405)) (node (lf 104466155389082) (lf 8633913981795782049820) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882073) (lf 1035951066443415624) (lf 66526426882073) (lf 66526426882073)) (node (lf 111830139851395718072385586) (lf 6125012663782550487052) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 684626317392527492) (lf 3391773) (lf 8781343814799604269076) (lf 684626317392527492)) (node (lf 15235080355) (lf 117656804573256) (lf 8781695123058330501190) (lf 15235080355)) (node (lf 44535120453701) (lf 1080958476085690412) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709890896033) (lf 1117015861346893920) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9731940489) (lf 3490125) (lf 7453232285785140805654) (lf 9731940489)) (node (lf 90673421238059478307602444) (lf 1117021359509012586) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 8855355988668131672116) (lf 7449747535) (lf 7449747535)) (node (lf 62129454243913) (lf 7969660047360073564168) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14429642899) (lf 3506557) (lf 7305703374689027883040) (lf 14429642899)) (node (lf 12550824083) (lf 8855355973274968883224) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 9150503900445091135552) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058063) (lf 7453376393276635529224) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 990878240020267148) (lf 1080958477897957420) (lf 7969930279830390702118) (lf 990878240020267148)) (node (lf 11732696719620923834398) (lf 1008892084880998428) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 136903762043033) (lf 8486457149184428113996) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 8191075021639542636556) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1335429) (lf 1007725) (lf 8560081960708442816524) (lf 1335429)) (node (lf 12819095703) (lf 1053941275965161483) (lf 7674728336952530599984) (lf 12819095703)) (node (lf 106115624206496) (lf 9150620974244193681436) (lf 106115624206496) (lf 106115624206496)) (node (lf 14161633435) (lf 1080976069211586636) (lf 14161633435) (lf 14161633435))) (node (node (lf 112710479126669) (lf 3457325) (lf 6494019607249497178132) (lf 112710479126669)) (node (lf 319525) (lf 1080976070084001868) (lf 319525) (lf 319525)) (node (lf 99135754527527676485877828) (lf 8634112148975479734316) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638225061) (lf 936830094608564244) (lf 15638225061) (lf 15638225061))) (node (node (lf 14161207443) (lf 3318163) (lf 7969876227838769135638) (lf 14161207443)) (node (lf 7449468971) (lf 7084324427007554584600) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1008905281033994292) (lf 53331750395977) (lf 53331750395977)) (node (lf 109412288167125515646877738) (lf 7674566185375712411656) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 84122774184073) (lf 83572212432920) (lf 8560199065293870940192) (lf 84122774184073)) (node (lf 135252682358934) (lf 9150666008041444212760) (lf 135252682358934) (lf 135252682358934)) (node (lf 119311441748119) (lf 9150620994035402981440) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488242360368) (lf 5903624713299868942348) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 8781623033578455236620) (lf 4630585349)) (node (lf 106113677910169) (lf 1008908580441292858) (lf 7969930293024530235454) (lf 106113677910169)) (node (lf 1613893) (lf 8855247897879028072492) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 9150639019429028773972) (lf 1826911) (lf 1826911))) (node (node (lf 647215) (lf 3162431) (lf 7969885233938512265236) (lf 647215)) (node (lf 860209) (lf 116557293273172) (lf 860209) (lf 860209)) (node (lf 1679437) (lf 8633913994989921583156) (lf 1679437) (lf 1679437)) (node (lf 61029808136231) (lf 972891876976427088) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516339658901) (lf 3506539) (lf 8560262110191096102934) (lf 99516339658901)) (node (lf 4362477613) (lf 8855247886883911794712) (lf 4362477613) (lf 4362477613)) (node (lf 1080987069898670284) (lf 1053944574500208698) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584194605) (lf 7231871349203642138632) (lf 7584194605) (lf 7584194605))) (node (node (lf 10404098780955983101962) (lf 810733703893778460) (lf 8781397866791225835556) (lf 10404098780955983101962)) (node (lf 34638710399019) (lf 7527082315773431414812) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002144061472918) (lf 1008922871206674504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974965) (lf 6124994649384040972300) (lf 974965) (lf 974965)))) (node (node (node (lf 188423) (lf 3260687) (lf 6051225691885624573972) (lf 188423)) (node (lf 8265006124671624773776) (lf 1080969471201902599) (lf 8781623064364780814404) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 8265006130714777223212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332689952801) (lf 9150666042126304673878) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7600842271574581133446) (lf 3342663) (lf 6125039690877872898070) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 1080987064931844192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 963869282075738164) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805726941383) (lf 7969624018563054534664) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 47830836387863) (lf 3424633) (lf 8781541976481743814682) (lf 47830836387863)) (node (lf 1080969475564880016) (lf 918817891968155672) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728659) (lf 963875879145504832) (lf 1728659) (lf 1728659)) (node (lf 69826572574767) (lf 7453277314084833198088) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10477894764999764770828) (lf 1116978478823964700) (lf 7969786164642314584102) (lf 10477894764999764770828)) (node (lf 4094124077) (lf 864776895194464284) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865737) (lf 123153758814280) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795)))) (node (node (node (lf 83572548509828) (lf 3178785) (lf 6493974571253223391252) (lf 83572548509828)) (node (lf 1351717) (lf 126453166161992) (lf 8560262142076933308496) (lf 1351717)) (node (lf 48933703852103) (lf 8486421102795223040044) (lf 48933703852103) (lf 48933703852103)) (node (lf 1013431976714698912) (lf 1080990362862747750) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10805715081) (lf 3260753) (lf 8781415873493153955862) (lf 10805715081)) (node (lf 130303739125925) (lf 1117024657037197323) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 8265096207105371308084) (lf 6375989319) (lf 6375989319)) (node (lf 7047274569) (lf 5682272789415183171592) (lf 7047274569) (lf 7047274569))) (node (node (lf 18143619768341) (lf 3408255) (lf 8781442900588476366880) (lf 18143619768341)) (node (lf 3557072917) (lf 8486457120597125791768) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 8486457142587358347328) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796814) (lf 8560181037701221892104) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2214846487) (lf 94567329153068) (lf 8191327237512327004198) (lf 2214846487)) (node (lf 12953575599) (lf 7822338307344378200092) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930329) (lf 954875279644983372) (lf 136904298930329) (lf 136904298930329)) (node (lf 2040055) (lf 7674584201973245181964) (lf 2040055) (lf 2040055)))))) (node (node (node (node (node (lf 548869) (lf 8121032793) (lf 6494019602851450667020) (lf 548869)) (node (lf 6375596059) (lf 918833289090400308) (lf 7305703380186586021930) (lf 6375596059)) (node (lf 1581121) (lf 9150503880653881835548) (lf 1581121) (lf 1581121)) (node (lf 1117015867454570648) (lf 8634085144969901506636) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 1155211) (lf 3211559) (lf 7674566191972782178324) (lf 1155211)) (node (lf 11611185285) (lf 136347495497735) (lf 8781695132953935151192) (lf 11611185285)) (node (lf 57729259986953) (lf 8634031084182186917932) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892579) (lf 1117024657439916144) (lf 1892579) (lf 1892579))) (node (node (lf 14027202705) (lf 3473749) (lf 7674638250666331865110) (lf 14027202705)) (node (lf 1062946280693907620) (lf 6641530511643681980440) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 954862085505450036) (lf 14966989007) (lf 14966989007)) (node (lf 16175145191) (lf 7674521149379438624776) (lf 16175145191) (lf 16175145191))) (node (node (lf 1677910025) (lf 702645106632753159) (lf 8560145022098342395936) (lf 1677910025)) (node (lf 99517749035156) (lf 8265105198911463276568) (lf 99517749035156) (lf 99517749035156)) (node (lf 990910679573102740) (lf 8265105220901695832128) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1076488969238724782) (lf 7969930263337716285448) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1597575) (lf 1941725) (lf 8781532961585907662860) (lf 1597575)) (node (lf 53328528777241) (lf 1116991672695062580) (lf 8781541988576371720240) (lf 53328528777241)) (node (lf 5033746499) (lf 1080949680932519964) (lf 5033746499) (lf 5033746499)) (node (lf 122059885199514) (lf 8855401042256591503444) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 112711552966797) (lf 3473717) (lf 7674638249566820237332) (lf 112711552966797)) (node (lf 7046832167) (lf 112159515197516) (lf 7046832167) (lf 7046832167)) (node (lf 12175328513094859710474) (lf 9150638997438796218412) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15637979301) (lf 891809491497566256) (lf 15637979301) (lf 15637979301))) (node (node (lf 29139004497941) (lf 3473761) (lf 8191246163922941165590) (lf 29139004497941)) (node (lf 11879702695) (lf 8855211858086892765208) (lf 11879702695) (lf 11879702695)) (node (lf 62127843385361) (lf 8855491096656953032756) (lf 62127843385361) (lf 62127843385361)) (node (lf 129207851638955) (lf 6493992579054663139336) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 88520954912905) (lf 1008889888475185176) (lf 8191327234213792120864) (lf 88520954912905)) (node (lf 4362510361) (lf 774704902646890524) (lf 4362510361) (lf 4362510361)) (node (lf 119311441649815) (lf 9150666030031676768320) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192074417) (lf 7010429357724455305228) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 6124994653782087483412) (lf 10000343173)) (node (lf 123705863938201) (lf 102263642112058) (lf 7969885260326791331908) (lf 123705863938201)) (node (lf 13758931139) (lf 7527109346167288709164) (lf 13758931139) (lf 13758931139)) (node (lf 15101321431) (lf 8486511197877514797142) (lf 15101321431) (lf 15101321431))) (node (node (lf 1433745) (lf 3350935) (lf 8560199058696801173524) (lf 1433745)) (node (lf 32438747504683) (lf 1035945571368353878) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124497688531386436) (lf 7527136372163099492404) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407277777123) (lf 5534653800828964536328) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516339626117) (lf 3375473) (lf 7231844337501482516506) (lf 99516339626117)) (node (lf 106114751783085) (lf 9150422813661565763608) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653840) (lf 8265096210403906191418) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 15906726061) (lf 8191102041038283653128) (lf 15906726061) (lf 15906726061))) (node (node (lf 12550660251) (lf 85770967253020) (lf 7674638258362913259556) (lf 12550660251)) (node (lf 94905178115550791936065562) (lf 8633886960198017777692) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882133) (lf 116556688949320) (lf 66526426882133) (lf 66526426882133)) (node (lf 974931) (lf 7453160222693544607756) (lf 974931) (lf 974931)))) (node (node (node (lf 1368199) (lf 3227927) (lf 7231817312605183361044) (lf 1368199)) (node (lf 3422904355) (lf 1116998270033264704) (lf 8191291226307494019142) (lf 3422904355)) (node (lf 127008023044291) (lf 864785694911365164) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401054597152) (lf 9150621011627589025888) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 5435957261) (lf 3162443) (lf 7969714098252183502870) (lf 5435957261)) (node (lf 1417261) (lf 1053968765970890854) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1116991671688036404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870068535266394278) (lf 6051198663690790535176) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10256777031044682629126) (lf 3187075) (lf 7674593220167616217120) (lf 10256777031044682629126)) (node (lf 12550840499) (lf 1053925882802536472) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 1116998268757803072) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 110620845065368920025317422) (lf 7305793433487435923464) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88521223397517) (lf 864785695783780396) (lf 7969876236634862157862) (lf 88521223397517)) (node (lf 4094074925) (lf 8486367050803601473564) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769369) (lf 1080992560946430024) (lf 66526963769369) (lf 66526963769369)) (node (lf 958549) (lf 6272613637970259607564) (lf 958549) (lf 958549))))) (node (node (node (node (lf 286739) (lf 16712122600) (lf 8560054939110678544396) (lf 286739)) (node (lf 10805829787) (lf 963869285632622644) (lf 8560262121186212380714) (lf 10805829787)) (node (lf 35738356162593) (lf 8855392004271011168284) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967087259) (lf 8855473095452583051340) (lf 14967087259) (lf 14967087259))) (node (node (lf 1155085) (lf 3408169) (lf 6272631656766815633428) (lf 1155085)) (node (lf 6912532515) (lf 9060728904) (lf 6912532515) (lf 6912532515)) (node (lf 57730333745221) (lf 8486466138791496826924) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772475619) (lf 936825696562053132) (lf 15772475619) (lf 15772475619))) (node (node (lf 1812127763) (lf 3408215) (lf 7231979443291280621590) (lf 1812127763)) (node (lf 1433647) (lf 7895909108658213191704) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8855401024664405458996) (lf 16040714443) (lf 16040714443)) (node (lf 136355549880550) (lf 5903651732698609958920) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1677893641) (lf 774702708119928856) (lf 7969876233336327274528) (lf 1677893641)) (node (lf 12013854871) (lf 8855446045267516456984) (lf 12013854871) (lf 12013854871)) (node (lf 48934106488855) (lf 9150548936441364922432) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 8191327221019652587528) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1335443) (lf 14093884496544902529118) (lf 8781541968785162420236) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 864793392365174842) (lf 8560262124484747264048) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 810742495758942252) (lf 15235326147) (lf 15235326147)) (node (lf 1810589) (lf 9150593983432754987092) (lf 1810589) (lf 1810589))) (node (node (lf 7527046286980976582794) (lf 3211577) (lf 8781442893991406600212) (lf 7527046286980976582794)) (node (lf 401445) (lf 1008922874092453972) (lf 401445) (lf 401445)) (node (lf 129206375243971) (lf 1116987274044571692) (lf 129206375243971) (lf 129206375243971)) (node (lf 127558517031076) (lf 1044931878828441648) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 83418980840616371656237060) (lf 3408231) (lf 8560199059796312801302) (lf 83418980840616371656237060)) (node (lf 12819226795) (lf 810731500642664472) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 1080962875072053300) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1062978719843958954) (lf 7674584199774221926408) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 720660063086346376) (lf 1053925885017407512) (lf 6272640672762163413028) (lf 720660063086346376)) (node (lf 8120606745) (lf 8633850931400998748188) (lf 8120606745) (lf 8120606745)) (node (lf 135804653068487) (lf 963882476215304264) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057660081) (lf 7674512144379207122956) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 7305586274501646270484) (lf 11074117765)) (node (lf 106113677861009) (lf 954868683447631936) (lf 7969903274725300846660) (lf 106113677861009)) (node (lf 13758931077) (lf 8855274919476792344620) (lf 13758931077) (lf 13758931077)) (node (lf 123710025162911) (lf 1008923972731666518) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1695883) (lf 3178821) (lf 8191327227616722354196) (lf 1695883)) (node (lf 96218878664867) (lf 1117010364392734806) (lf 96218878664867) (lf 96218878664867)) (node (lf 130306155323595) (lf 8486367063997741006900) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407277777095) (lf 6124949611188743929864) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 7969714100451206758426) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 7896071238244798824472) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 9150593969139103825978) (lf 1745107) (lf 1745107)) (node (lf 1941709) (lf 7231889363602151653384) (lf 1941709) (lf 1941709))) (node (node (lf 18143888236565) (lf 963856091224653852) (lf 8560262117887677497380) (lf 18143888236565)) (node (lf 102816351084699) (lf 7084387479601361141788) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348761) (lf 1080981565829988424) (lf 53332287348761) (lf 53332287348761)) (node (lf 811091) (lf 8781325796003048243212) (lf 811091) (lf 811091)))) (node (node (node (lf 4899151881) (lf 3195163) (lf 7969687075554907602964) (lf 4899151881)) (node (lf 15235063971) (lf 112159246352456) (lf 8781623065464292442182) (lf 15235063971)) (node (lf 1035945575395639430) (lf 1008900880974020652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025113761) (lf 1053965466563592288) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288604689) (lf 3391821) (lf 6272631657866327261206) (lf 3288604689)) (node (lf 26941055082509) (lf 1117019160754192486) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8265060178308352278580) (lf 5436465227) (lf 5436465227)) (node (lf 9076870067985174806694) (lf 7305577260705321746440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 118208171548823) (lf 3416479) (lf 8781415878990712094752) (lf 118208171548823)) (node (lf 1466531) (lf 7896125281440327368728) (lf 1466531) (lf 1466531)) (node (lf 119311307530389) (lf 8486421113790339317824) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192090855) (lf 8191237149027105013768) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 720662262378037388) (lf 963864887586111532) (lf 8781541983078813581350) (lf 720662262378037388)) (node (lf 69823350956091) (lf 864776898818342940) (lf 69823350956091) (lf 69823350956091)) (node (lf 119311441764505) (lf 131949851967560) (lf 119311441764505) (lf 119311441764505)) (node (lf 8121147495) (lf 7453205258689818394636) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 1106053) (lf 1040507) (lf 7305703363693911605260) (lf 1106053)) (node (lf 10671579287) (lf 1035926879670681652) (lf 7969849220534656024624) (lf 10671579287)) (node (lf 106115624206496) (lf 8855446047466539712540) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967005387) (lf 9150639015030982262860) (lf 14967005387) (lf 14967005387))) (node (node (lf 81000834017446539126980612) (lf 3375405) (lf 8191093040436098662420) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 1008918476045942860) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 8634085127377715462188) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772442787) (lf 1071933684980760588) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161191059) (lf 3244383) (lf 7305793441184017317910) (lf 14161191059)) (node (lf 7449485359) (lf 9150287705672744402968) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 8634085131775761973300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 109412288176133265261609034) (lf 6493974564656153624584) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5972959257) (lf 864774700399067160) (lf 7969885240535582031904) (lf 5972959257)) (node (lf 16577257623) (lf 1035911485635477528) (lf 16577257623) (lf 16577257623)) (node (lf 103367511432038939215151126) (lf 9150593972437638709312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992464) (lf 8781695088973470040072) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1089541) (lf 3227907) (lf 8560226075896518934540) (lf 1089541)) (node (lf 87046201075363972785569808) (lf 954865384912748602) (lf 7674737351848366751806) (lf 87046201075363972785569808)) (node (lf 14161633475) (lf 8264952087519248678956) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 9150621005030519259220) (lf 14832804045) (lf 14832804045))) (node (node (lf 385035) (lf 3391803) (lf 8191237155624174780436) (lf 385035)) (node (lf 860197) (lf 1080980468130512980) (lf 860197) (lf 860197)) (node (lf 15772278987) (lf 7822257255745224917044) (lf 15772278987) (lf 15772278987)) (node (lf 61029942616135) (lf 936857582399258694) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108525670547) (lf 3391851) (lf 8560226081394077073430) (lf 117108525670547)) (node (lf 16040583343) (lf 8264952076524132401176) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 9150449853951027707962) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315742797) (lf 8781388844198808289288) (lf 7315742797) (lf 7315742797))) (node (node (lf 972865490711117960) (lf 1116976279800709144) (lf 7969741127546529169444) (lf 972865490711117960)) (node (lf 991257) (lf 6862999529118679597084) (lf 991257) (lf 991257)) (node (lf 8191327264458147414166) (lf 1117004865827602504) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919390896) (lf 8781316788803793485836) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 8559964871516177481748) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 1008911878707740736) (lf 8781587035567761784900) (lf 7084274890716363292816)) (node (lf 47834058006599) (lf 7527136367765052981292) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 8855491115348650704982) (lf 1843297) (lf 1843297))) (node (node (lf 1433759) (lf 3227975) (lf 6125012669280108625942) (lf 1433759)) (node (lf 129205167038635) (lf 1035951068658057312) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301381) (lf 864790092957876276) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608413863) (lf 7305541231908302716936) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7674593216869081333786) (lf 7822230220957683957892)) (node (lf 1080969475564880044) (lf 8855301930079440338968) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134467) (lf 1116994970625966138) (lf 14430134467) (lf 14430134467)) (node (lf 62129856929895) (lf 8781415865796572561416) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 33537319477269) (lf 1053928084040663068) (lf 8781415882289246978086) (lf 33537319477269)) (node (lf 102816283967642) (lf 8855274910680699322396) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332425) (lf 1053965465221333064) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023651) (lf 6272586616372495335436) (lf 2023651) (lf 2023651)))) (node (node (node (lf 79174032212100) (lf 3440925) (lf 6051252713483388846100) (lf 79174032212100)) (node (lf 12013887651) (lf 117657073008712) (lf 8560262138778398425162) (lf 12013887651)) (node (lf 48933166964805) (lf 1116987273641525292) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709622460577) (lf 8855491124144743727206) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10805715085) (lf 3178833) (lf 7674593214670058078230) (lf 10805715085)) (node (lf 97318390292645) (lf 1117021359777448042) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 9150503893848021368884) (lf 5302214727) (lf 5302214727)) (node (lf 7584161895) (lf 8191020976244990836744) (lf 7584161895) (lf 7584161895))) (node (node (lf 14429708439) (lf 3539325) (lf 7674638256163890004000) (lf 14429708439)) (node (lf 1482805) (lf 9150503878454858579992) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 918839885556187200) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192058031) (lf 7674737322161552801800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 990879889489035404) (lf 1116987273641295879) (lf 8191291208715307974694) (lf 990879889489035404)) (node (lf 12953575611) (lf 1053928081825792028) (lf 12953575611) (lf 12953575611)) (node (lf 136904298930389) (lf 8634031101774372962380) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986798679) (lf 8560009903114404757516) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1597573) (lf 958573) (lf 8781442889593360089100) (lf 1597573)) (node (lf 14966579351) (lf 1053941278180196404) (lf 7969876242132420296752) (lf 14966579351)) (node (lf 12953452704) (lf 1035913684658733084) (lf 12953452704) (lf 12953452704)) (node (lf 122060556353738) (lf 1117004866230616140) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 112711552868493) (lf 3309873) (lf 8781415872393642328084) (lf 112711552868493)) (node (lf 2617548809) (lf 1117004865827602439) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485877768) (lf 8855473077860397006892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906660517) (lf 936836691678330912) (lf 15906660517) (lf 15906660517))) (node (node (lf 12013756563) (lf 3342687) (lf 8781532967083465801750) (lf 12013756563)) (node (lf 4228243495) (lf 774702703623634968) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 8634112153373526245428) (lf 62127843418185) (lf 62127843418185)) (node (lf 109412288176132714901618730) (lf 7969714090555602108424) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 119307280507029) (lf 954846692946640920) (lf 7969930276531855818784) (lf 119307280507029)) (node (lf 135251876954262) (lf 1116976278928293912) (lf 135251876954262) (lf 135251876954262)) (node (lf 122610110881991) (lf 1035933475868033088) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312604388730732592) (lf 6051198665889813790732) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 8781695091172493295628) (lf 1409392645)) (node (lf 123705863954585) (lf 1035930178205564986) (lf 8781587032269226901566) (lf 123705863954585)) (node (lf 46734412161093) (lf 9150395803058917769260) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825498701911) (lf 1053958869493825620) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 81605370723245044590002182) (lf 3244351) (lf 8191246162823429537812) (lf 81605370723245044590002182)) (node (lf 7046832137) (lf 116557561708628) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 8855274923874838855732) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118798918) (lf 999913474740699216) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117108525703317) (lf 3539307) (lf 8781623039076013375510) (lf 117108525703317)) (node (lf 7583703085) (lf 9150395792063801491480) (lf 7583703085) (lf 7583703085)) (node (lf 1008921229322190992) (lf 1116994970222919738) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7315497005) (lf 7305658325498614562824) (lf 7315497005) (lf 7315497005))) (node (node (lf 10404224882845061103626) (lf 810733704162213916) (lf 7674611236765148987428) (lf 10404224882845061103626)) (node (lf 34638576115755) (lf 7822230220953321111580) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798001593970114710) (lf 1035944469373550664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958563) (lf 6272568601973985820684) (lf 958563) (lf 958563)))) (node (node (node (lf 319495) (lf 3293455) (lf 6125012668180596998164) (lf 319495)) (node (lf 8265006124671624741008) (lf 1080969472745799744) (lf 8781695121958818873412) (lf 8265006124671624741008)) (node (lf 98531217821732469624815622) (lf 8486367059599694495788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332287299617) (lf 1080981566769725526) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187857) (lf 3408201) (lf 6493974572352735019030) (lf 1187857)) (node (lf 8633859947400709554314) (lf 1080987065200279648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 1008905279020531764) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805726941351) (lf 8559919828922833928200) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10256524826167014998022) (lf 3449251) (lf 7969930273233320935450) (lf 10256524826167014998022)) (node (lf 1080969475564863632) (lf 954846689523990552) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1744981) (lf 1008911876090298432) (lf 1744981) (lf 1744981)) (node (lf 69826438324327) (lf 7674638242969750470664) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10478020867438799962132) (lf 85770967695388) (lf 8560081975002093977638) (lf 10478020867438799962132)) (node (lf 4094124061) (lf 7527136358968959959068) (lf 4094124061) (lf 4094124061)) (node (lf 48933972287513) (lf 1053968763756265544) (lf 48933972287513) (lf 48933972287513)) (node (lf 1859763) (lf 7674539165976971395084) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106507) (lf 3211553) (lf 7010483405318030360596) (lf 106507)) (node (lf 3557138469) (lf 128652189450312) (lf 8781623070961850581072) (lf 3557138469)) (node (lf 57729796874311) (lf 8633995055385167888428) (lf 57729796874311) (lf 57729796874311)) (node (lf 1013431976446263456) (lf 1117019159881777254) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11879456905) (lf 3342673) (lf 7010555464011580047382) (lf 11879456905)) (node (lf 97318390243469) (lf 1117024658312331376) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 8486457135990288580660) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642313) (lf 5903633718300100444168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1677910037) (lf 3441023) (lf 7231979448788838760480) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 8634031073187070640152) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990910679573217476) (lf 8634031095177303195712) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1080995317913796782) (lf 8781541966586139164680) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 4228128799) (lf 837768496066019380) (lf 8560262118987189125158) (lf 4228128799)) (node (lf 12953575583) (lf 7896125283639350624284) (lf 12953575583) (lf 12953575583)) (node (lf 1117015867454570708) (lf 8634040108973627719756) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577781975) (lf 7969732107153134878732) (lf 16577781975) (lf 16577781975)))))))
set_option maxRecDepth 524288 in
private def p40439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2474461540f85460aa47ae48ed918e23b297ac04925e905f6086817d02bd5036044821b27f9502e02492b8a813084406e540782d2048aa02c7b101fe0c9c20d835ca53f022c94f540386621e1a42ec0f5008a4ad205fc85d017d500607f93f8a7ff041c28280dca7fb041c9fdc50701b94fe6012801d00ed4e3e9c78096a6f7016c05f805b26f5234e3c8852a919f233c46953f781064a829fad371108920ee02d808510764f6a9f9d3b904694f5621393d4a7e3041c9f7496991aa23a64b488e8a7df022c19280dca7db0d4406e53eb820609629bec0bf26fa0582959d2b30a5d4fa6033832701b94f9e2468528a7c7081404093e2a7cb101c1fa53e3821e4a829f0c7571bd5233e4b388cf08854f7e01c8096a7b713bc02d842727b54f7602d93db890211729ecc8f70a55218643080bea7af016c0c08160a7ab1c54254485790ae02fa9e9c7b106b923064a088c0a7a31ec41ac488b817e222c11a4893923a224a9e7c32b0f0d4f36032821f0b4605e2468c95711a1237646388dca7971e9c1ae538fa71e02fa9e4c26b0515216642c80bea78f0cac3d953c580a64f0e134828aa78303141aa53bf908e21429dec32908090b2e04182caa77725f445bc96f116d4ee64338880a76f1c2440752b780c6011c95b5393810e03e417f9392a76b094c34053b38446106a9d8c82512b625bc4b653af87da106a039c0c501a201ca420c84112114eb62a3866292bb257c4ae485f90be02fa9d5c9131256260a481c96f12054ea609e838490671fd431f883292d725ac412497992f625e49a653a7834201e29d2c50901b94e8e0238078a743012403c539f84ca1af4148488992ae22229cec881108f255c423539b830208b2950c05d017e4df40b348b592f622d2427c969109d254e3ea88252542254a9ccd39510654e5e3f2934d272b2094950897892e325c44125393809e02a29c8c24d083d4e3e42b8967109920ee46e80bf1076218242dc85b017d4e3605f845d10b6235e4ab88d6a717109c2c88462a5d3011c9745389821e4dfa9c3c04925554e1602492b4a6f34de405f4073808e01ca03ec0fd00f94e0e046850301b94e069be80bea6ff4dec05f486792ae219a9bec86712ae216a9bdc85d25ca057a9bcc85f113f0d1441cc839113d21964b38864a6ef10f435853758406057a9b9c06300e521be4b4886ea6e3259c469536f81060c44208936d81de4dae1169361817e222e9b0887c90d321a44a0888aa6d321944b38844a6c7022c9b1488d907222329b3c333073d24de4b78936a6cb223405f883910bd4d8e19782e0a6c3259c42b535f80ce0ccc1348298a6bb26044a6c799107f20fc4a6407581ea01d29adc7ed10624a5694a8808a6b3007c019828a9087012c955483d92f225fc421883d128e24c43cc82a30d814d5e401817106de0e72982c5e30a461bfc98253558bda2042139c27304ea1f8a988c63b262121064208962a6a7089c331535182e20e7a9a7c7ef0df220229a6c7ed265d4d2e3998828914725bc4515349827a4d129a3c7f708b216529a2c36507094d0e110840501b6195299ac8250cca4cd44b653418ffa204299bd3370cc54cfe1378034a67b198c3f3854b124a24142b1533b8ff617d4408533986ce0e1299bc903266b25bc49153338a9a17bc998c639027e1602997c817106522864bc897b11414cb61b3932b828a0e12994c62d10514c9e3ad845924d521de43b890592be2412992c105083d4c8e38593218ff2203a406c70b10194c7e0818354a63b0934340531b8b2a4c66480890d92f6243298bc3d307aa0dcc16f48a592be229298ac35306960372125c63b013a092c0f9531384f20cc416f5311849202740f9530f865e0b72986c32d05bd4c2e3a2862d09621382984c817105e1e5c983c97912f6251a982c809260719842a3c95d12be249229ec53d0192151a980c6ab25ff209c2bf52fd8fce17142a58560a5f7006c0188452a5f30f4c1eb92f7811609ac19782dea5eb018c07f807280f3018c03c52f38c66096c12c821308314bc60cd8111029d4bbe9778f8708fe3de2977d2eb1f16120c7bb48bd92ce22f2976c0c901b20962975c49508fa3df2974c06301fa069c03a52e791b24b964a08868a5c711b436486d30fc54b861b38382a5bf033c06a803484df09b413787e2a5bb01a4285846aa5b703f410881a104ad4b663d987bb06564b5e28a80dca5ab18cc27352d38fae1f742dc52d18ff2204a296c4ef0a594b3e018842d085e055c1c087e2a59b03f403181ad00e94b2e0d48608922b259c48a52c983364b1e0888150a58b18cc27542618186034412e425b84c2031412d52c38ea620a2960c66f257f141c2a252bd86ba4aee06b825ca573018c95bc0ff00ed4ad60318076a567234c4b388f68b7b0cac3c245b78b7a1f642db46758cea20a2334c21504b219a441452b18a0a4abe034842908d94ab62828544a557018c0808076a553018c0808074a54f141423552a585120a0c01a52a38c7620a2950c97b12d54a7e19882e0a53b09c416e529b85e24a66412889d129e25ca94bc63310514a564ac929392f625e2725d2931c5a171c72552938b9a176471352918aa2154c01a528f8e7a0d043cf52898b961474944528d8e76131a945d28b0b9a17446af528b9aba178c6c348098fca2022704c51f0a463822944c4590939) (q (ReplayFast.packedGroup 6 0x112c2c2551791ce248a38dc96b126a1c6aa8ac1712a27200c2df551186ca5402a87c8030739543694c82f28e3b20dc49d871caa171f7435686ab00ae10b422955098a9a1602a83c935112d541622586b0aa0718d49a55501900653fe0b8839ca9fb0b5c1eb54fb8d121ca2a7cc629105153de126841aa9eb18b4258861ea9e718bca7554f190f225b2a77c9030c7e248c33054ed900605c42f785b8a9d7071431054e98d1a00d2a73c9050ac553961978404a9c718b4a0d54e18a421cec26454df82921612a42c68d2909537649a896aa9b717642b18561024a10f40fb84eb0446146433354d98a9e187aa6bc6332109535604280830e6a1c6a9f6c34927d9534e3a48828a9a30d3c20f54cf8e1a203aa66c2d70e55532e9d88808a9930d9c1e854c7869e1edaa62c26b05bd530e4ae8938a983088c20e54bf924652f69d98662a977021c07b80dca973006c14553118c764c4406e808703e552de3168624a96b1b043eac9330fa952ce1169437012552c602880aaa95f213c46a5013862e0c8c809523fa45a0c5491f54ad842a04149fd54ab80ba16444ba92e702cd52a601f805d01c652940be94a790ca2132a52c1d50125528e3478728a9430c54207885f11860fc2072c0e50986010c04b549f8c6a07daa4ec03d08f611749fad3f500e1526ea4d92230922486aa4dc47b090a487aa4cc0450155525e19587a90a121e02a4ac6510aaa187aa49c2170232072aa48c75309d1523e0499437045d523608f83670395522e07f948980964ad2a43c7e304de52163458034a907155431486470c3d5206089820f03ca072aa3fc0e70086131404b53df8e864f7aa3ec1cb0242187aa3dc35901b61502a3cc0ff00f551de0bd807aa8331a5ca0c54758c7220a221ac43508661f8aa39c42f08a551c6282846ca8df055431c81f2a8db15342bf546b882a51a61098404a8cf0ca41aa54658a2611b2a31c3650705518631d941aa7a7041c9e9545f89e6215aa2ec065043a0372a2dc039091a131403893bf012951663a2872ea8af006495a54558d121aaaa29c32b0f4e0d62a04c065281151463d78828a89f18dc414544d880a512e1b683d6a8930fec06e544786024f7aa22c32904424ff296bc22125ad510e0a88159022a0e0aa20c7850f061a3c397543f8ee20372a1ec74b105150ee02b8452a87308bc04a9437909e21faa1ac01b26e55086a1083c2a86714549f15431885211aaa17c395285b0e343f152d7866e4b5aa15c68f0dd550a62628094a84f1d3c96a54258a0a14faa11c7ab1051508645a896aa83f10a42cf846aa7ff10a422953e78b22059a9ecc85727b14f8e19b8784a7bf1a2439753dd8a264aba9ebc42308b9136e07d84db015901f6024807ca7ab041412c442f885e10b43f1539fa72a20ba9ccc96d272f24a4330538f820a14fa9c5c6a510514d6e47a896ca5e706049ba43a182f2200c1cd439987321f6c1d04891912223041f852ef80fe4e3a975c81727314b8e03492e2a59f0154967483b89ee20ea95ec0ed27cd4a3604293d492f70c7c9f1497780c24e7a4bac4f9271525ce40b939692df1bc497749678c764bca4afc103257905f60fe817c80ef01a403b495780d24ffa4aac1fd27ad253e27893dc928b01fc9ef4943902e4d6a4a0c49725d501c602d80708e3f206438f471b90321c6a38ec8190e391c6640c87188e2f206438b41bb810206ea04bc07f012d0b3604182cc837b02040de41bf810206fa22fc06108bd1176030845c812701fc04944a5810a129222dc06108b5118e030846288c30184230429180be0a420b3c05d02cd058602e816082c701740b1416580ba05920afc05d02bd128e04284a2894f0214253409580fe0252498c52125190dfe3f4837e8acb1f9c2b245698fce15a22b3c7e70acd158e3f3856289530214254482f902e20ba1e1c81b07850f1e40d83c6878b206c1e245618fce1582418c817106120d640b88349257257c498491192be2442470c95f11c123be4b7895491cf25bc477489992de226243ac96f10e900564ab80149163255c458486392ae218a42bc96710ad23364b388e69197233446548bb919a22ea455c8cd115521ee466887a925324ac49449139256244a484c92b121123d649588f491cb24ac4724879925621e249dc94f127524ce4a7893291e7253c47948e3929e238a49ac97b126924b64bd892c918f231c4a2491f918e247a47fc8c711fd247648e89429233250448c48b3928222ca441c941110520964bb882492db25d4412495592da209241bc97310491f564aa87d4802b20dc00a541d8782081418d83f0a6eb043c02e93749067205c41953558ff64d52989c08b26254c36045930ca61f022c98752a780d24a9a956c10125594b0608292c08163021c05840ad810e02b225dc08d09750a66033829885cb022c17242dd81160b7216fc08b05bd0b8604582e0a53b022c94e42e381160b8a236c06908d901ee031807a8157021c05540a9810e02a2057c087015d05e60328178839702240e5446f80d211ba238c06908e111ae034846a901b1fe440652dd88624b72966c04b2599506e3a78828a8331a5401a50858e8a20a244ec94f11393fbe7f781d1039e3eb27f7cfef03a642129dcd3b90459505e3a984e080eb01140318074a82b008c018846c88e701a423954138caa50462aa86249187) (ReplayFast.packedGroup 6 0x203a7b1c29b1ec5596631781c503e1272e4e59658ad1b034c0618023002e1d3cb46882906b218ec142815107115a364148967083d5a2e033806506ca0e7ab44d68907620eac500568993220e944cb568780ca018cb438f0703063c72b43c193030e4392b42c6870dd55a0e033968305760ad48d8568380ce018c79d82af1e455a062a593470cc224344904a4b94960e94502567f90922364240845b000e01c2b3ec2e52cf70db41e956798c5e07dab3bc42308ee116ab3ac04b00f1234646888ea94874b7c2364a3f811a022c3aa87151486290451f96738d1e1cc2b38c6d72b6d59be06480c70f0d4dae0ff840d26d559b6101810f02cd59ae02e820b10bd59a6104810d02fe057ab33c19b02f1599618c8290acc708240b356618c5a12aca4a565f918e1d9ab2ec45100a61ac2b2dc2550a7219f2a16d42d0b7d1c862878721087212eab2cc989133e04b44c849cbacb226f409589caacb304a40938a08acaf01940bc802901b9595603382990056037243bc09107d621dab29c7ef101159462a6964f90061f8ab26c17110065922b25c6350cf959262aa861f2a7616fab23c2132b0d59163f68808ac870facb1d5641904e58fe0f981f1009a02b2b1ec4b109d154b635686ab00ae54b2169c68905a61caab1dc73f012258e641b88f3099558de40185b4ac6b4d6c49856338eae1a1438b487783c621dc2b356318bf2549ab17c051016158b637b8aeeac57021c0458751050a0c2ab14c5fb1021589e0438089048a07bab12c8ef0f96158ab11c817149157fe2f1934ea3c31c548f04a43811a022c3ad875f148657fc5205621921a165ab0fc2530835509e0468087284d506e31b941aac3b1f9c94c55078d561acc341827d0e32541c178561b8a3e1e5ab0cd6191f9212fc7e156198982130c88d56178a424e62b0ac359083d584eac58662ac231804408560f8be254a2afcc6332bf15836129841e95b702340458adaac174a4c4184adba7be2b6ab04c63b09cd577639f95dcac0f18bc04680890c45581631e8972ac07023404593deac031f7c1c155ff8e821cb2afcc74b2bf127ce046808b0e6e4f7c4f95145810e022c1a79144abef021c04495f6abfb18c42f59508abf741dc0e88f9eabf30234043853709cd41ee1648fd781163f5cafc81d103a641eaafccfd7010e022c7d181cf1fcd57de31a824d03e55776046808b0e725772afac2c90e3157ce04680890c5657b2af8c54b0b92158aaf7c8ab121551be043802900320224a3781eeabdb153c31255eb930624a433255e98e1a204a363c6c70fc5579e41b883f0f2d45163a6830891731ce416483c70e3224ec45c5061929a20da7ebc087011602247eb914503aa4182af2c087061203041ae54dda9ba1c62af1d3951061508640d83dd2841578641b883f0f35577e046808b0e6a1cecaeed3df1535576e4f18739143d27d64fa8af30e7a27ca4fac7350e7227d2aecd40b083d575e2a284e6a77f02340449410928b00e403893bf1289575612295d38c5e07caae8c2450835573e3178828908321042b155cd819e03042a255cb907e20daa73d4e712e15726a958560ab8f074c7f955c5865a09c414c5369a6d2057aae1c1032b8209a4400832706aa0d6414587490e0e1a1c355841506ca20a43f18385073a15c40f592c8ab830c9cadb55bf8f8a1f3c2ca55bd82e215342bf85b90b76144495755bb902e1ce43af88ef12fa56aaa10c73905925082adcc27704f21f8aadbc2690531150e32a80c50a8525a627b842708c625a425455b58cda1952ad9c6bd08c156c6087937cab5f021427c8856a2a745542619152a32356bc32c865f232156be92c865d231d56b610c83cd039556ae3f98830ab53040cad3c21301b95696081821501b9568e2898470ab431ec42828540ab3f0c9417b959d84d60b72acdd59b1ec60aa48ef559b857a0a8c15d8f4892f325e44ac559180ca5642accc55529d5565e3cc9595907e25829fad3f508b5564e7d881891f31564603485b6ab1f041407b8fae912b231c44a558d80a60552253c4fb0e2a039c2608095109a2334253558b925225b2ac4c7150ed1561e045832f01b9561631781f4ab0704340878f9aa6fb01749be558180ae00d2abfc6912afb20043f1557b8192031c3c1409f869a1d4c04f8308aaf3036c06493f9a7f20a62abbc59f2aeb1444238553b8a1654ea9c0c1fd27020592ab9c3cd261d55c61938358aadf1c64ab6c3ed058a0f42ab5c30306bf03e4056435786be031c1ab55698836559e0f58828aacb0fdc1b683d0aac7150433e555daaba107aab0d293105d557e66183e718a554e612986312a715576a228680aab718d4a9b54bfaaa6170c31f955907da240ca5f55598a96170c2b155538a96554a99bc54b0b8618fc99b8562aaaf198caaac9291305554e2e188330ac624144bf55518c6220a2aa7c6310afd55363fe94ceaa97155431041598226072a0a9c1590036054aaa4c7591061551e43b8562aa8b0fb4419554390ea248aaa0c43d0ac154fe2a7857eaa7b18bca69553b886211b2a9cc6810cf6107ca22841aaa6f1d4441455358e921eeaa99c837107e1e7aa98c0fb015954be02884d52a5b10ac229552b921225b2a94c7fb1021549e315854f0b0154962589482aa471024418552186ce0f5aa8fc54b12061582a8ec54f0b09546e1b38386aa33))) (q (ReplayFast.packedGroup 6 0x2d22b5ac3a9076a2cba4a0d69f1f1625047c8569fad6a5a7ab80c12d2aa54ee60c1810f03a2038c9dc549981ea5262b7fc047022206740a856fd8c525bee2a78620adf31f8c21796f78d2600d294ac7ed252a20bab7ac429254d5bce21284bf09455bc63679464a61b09c498656ef81fa01ea9dcc1fd081a4ee40af56ed86aa1d341ae56eb8206095c12f835506ba18d4b57477f811a01941cb838f04e61f8c21c80348efb1df406d877eadd30b5c18356e78fae1f7413996e5864e0a62b71c0510151414e77a818720a55b862e485cf0baa38bab6fc04b26e55b7600f846aadb75b6c55685cd15515b6e2ec85c715815b6631b8584adaf11d47c447a181aa034c3d08782a87300fca1c558bab16199a338c67110515b560fe80ef26f95b4e14586b0a967038ca5956d1a5ce118ab67ca0d08b228527f0c1d5039e3f82b66c5f904ad5b2eb65848d092649a2b65d2450932492a013c027002e18b42bb8452ad9318b4273409583aa038c04a56b3804e005c31896b2a8730754a1c56c78d565b163ee8584ad873c6478e84751e353c1e23a8f06ab6311fcad856c1ab2a1e5ab5fc023002e055c2fc814ead7b1a1c35548e591ca1272b5dc483091e3d9ab5cd6b9248e126c92556b98922124c93656b788f6121c242925aad6b1214240848724f956f640195bcad6718cc22956b19efa11dc7b856af8e9a20a2b56c18503fa08d27c0cf8109863b6a3d5c1c52cf5133e06a80c30f56133c2a056a9a31612048c6569fad3e125c24c926cad3f499424d9268ad371a9c773569791b2235c972885b00120582ad8c4791ed5546634386aca6331f743eb85ba9ec73d8c7a448e591ca258a938c70f0d0e1ac27edc0d301861eb43a883588ddb23a444346e98dda1f5c3744f958c6e5422785c1fd22853b96006846295d32ba48a481d31fd92ba60ea81cf1fb52ad62a686372a312a0e3f6882e94bf12c43944a57863e4e02525c2032b6128860ab81ae92cf259c7728ec503a23b8a4b3c9671d96074c787496783aa073c7644565949615944b38a2114ae148caa68a5e94430e9452589672d4a2844291954d1441292eb528565149529e611181ae8acb3c2c9a089670aca17ec4cd96a90e1a259c407969f1f2915962b2968e938f1d2435545658aca271a537c3ed2aa5271e4b3870d150629e429094e314dd15963868709138e0494785934112ce5aa42fa92710aca2ab42918ab48acb4d042e0896715d2148c2b25271a682259c3868f0b2d5217d424692709463152c9a3456595822b5c2a59347263215924e3c9c71e164d042e0896714621c2438696a90bea5a5c2918ae915695a5e034806700c62b0456b845921360aa47774ae995ba2ba4565854b268e4cf698c95589463271c78593410b820194031899b14f229c42fa81af14ea088c99e49c7a682170403280632d2e5a6c0d78223048a0aa4b578a7914e2271cb5687e7140a4ce41c48a3110360f7c3868285150627a439e9612ad5f259c0348067004e005c240848d23c6114c3519328ad5b29c409689c6ad373c2c4b3969b13355a5e785806500c65a5c4cd8a71035e09144e3812d2d4a2812b4bcf0b12ce5a5cb4dc70d2d515a5e9a085f524e20354068806700c619547a38f6f0d4e0a74799527192ce0354068806900c611d432a8f7a9e17259c06880c300d2019c03280630046005c0bd968f2d4a0e641fb8f0b02aa49c4b4b82590c5e20a43518eed031e5a6c23a817f1e095a6e032806302fe3c0a776c0691dda120424690b29ddb01a40318eef08ea3bb2b4bc06500c65a6a938c02302f6005c0aa806500c629e45388a0514621f9c095881b07b649c482196992d2d49c69a085c101a2030c11182592c26449e317934a9e1701949a0806707320fdc1f696a50b82259c06a80d10bda19547858a7914ea28145188a8f0fd20f6c3fa8833130624a49a989c70c7220a439992ea9e17449c0328063090211d47858f6f02fe15ec77b4f9580d2018c7ca927109323dea7cac48108fe3e52893c06900ca018c7bd8187224d5aae3fd880ead53269c29189b0ad4f152c2b056a58ffa5a2aa4ec42329395a8e14d829f1ec1513e06a80d100d20194a278654ad4301a4032854d0b755a7e06a80d10ff61952b4ec06900ca018c7c78f0b0b1e3dea4b3c9672681513e2aa85baa3ef062c77f4967a3ee513c4b3569ba0865a5c0c6969983063b82b4bc0652086018cb4aceff02fe3b92821c193031e061c8215687852221a40b3544f81aa034432a85a1289e5a1ab46c0d5018614fcb4b9328a89f035406886550bda16840bd80c30046005c12f82590c5e20a4b4b880f2d2a513c0aa81e528260354013870d2d1a1d0c25d569580ca018c0c7817f1e0d513e03280631de6061c828496792ce47dc06a80c32d2a14fca27969781aa030c2a2874b0a7d5a5603280632d2d259e03191f702f6019430087fb101e5a54b4b80c301aa151429f87b112ce508ab4ad1f702f618043fd9687901e035406196952d0d5a5e89a81871f1147deb4b968f0b8247dc2fa89a713721fcc3308921252620bc3ad870d136147deb47969701a2035432a870d0d6a035406980c300d2019c2a2878523ee499c35e9280ad2f5a3cb4b870913595a5eb4780d501a2030c03380630bea195438685451f120aa48fb56958e1a1512b49d32f2d234e5c4c1568f8ffa) (q (ReplayFast.packedGroup 6 0x7447db47d197da30741f097c28e3b1f9c1f4812d0e3a1f3c3e855418d0e1c1c35686ab050e10ac96f84baaa470ea46b75325875235da38dd4f926521c6c678c34f2ec65d3c992853e8e3712849949809058a53e4678871b2b9e5e74bbd97cf05ee55045dc95232fc65fc634387070d595506162954099e353e41629329094233e467b8cef0fda1764c0f834f2ec612ec21c842b0d561bc438388092fe233c2c0fd32919ee0ecc663579d858a4ca4c0495cf094220a43149763097610e4215981f0d561c6c383977b2f9e5504bf1952317715d8e281979caa471fb43af871f1276548aaa0d77b2f9e0f9466685d92a82608cbf1554189421c7c49c895d269e5d8a38dc7370fce5f0c38d87552a825d7e3839708aa8320643f3896d12121c743e78d231a2a1764aa0975eb03f128467c8cf719de1764c0f8cf130471a1c383952cb04315740e48620b03f1c7c49c895d269e3362c0ec3f70831606e28184bab0330fb420c58178f761ed42819402af871cdcbe158158b8e17746e6552baa5615a2c09c12d29cd604628e958ab01f1ffc372580d86da55fac05c63f2c256026218850b0975601e3f083d2b00b041c20e58038fe2396ac00c229234d5d7e3f288190e3a25c434187c512ba1aac3788808a80f04cca0345478cc6151c4044be997d25d7a699cd3319660f6466254df8c6e1134a6f57ff8226053a699c3e107b634ca3e8c8190fce25c438e88a5120a1a0c3e857fd864a0b92bfdc3a51b455fe610c8404afef0e946d357f58062007c0aa57f3876e2d02bf8c95b126e1c7abf7c3a9075e2d32bf6c3af07522d5abf5cdab074e2e7abb4c5570069548e4c095228487090c0aa54db8c76256c4b189031252536aba1d7692e855fa63fd85b4afcf134c41457e584f209ac35657e3978a0f9466757e18bb217746ee57df8bb217746eb57dd87523692bedc6f32ca55f662ec85dd1bb15f5e1f6967cafab1bfc40453778eb61bcc4a14d7d875235f23e8c7d106fe159c13e9376afa704142a257d187d20f845f657cf97960f9466a57cd87ee59f2be5c3ed10610dee482837b0ac55f2638486872f715af638496bcaf8f148cac555298b8254a2be2c93712921e5abe1c6850e395f063849320af7f1fcc3ad882eaf6b5ed471d57bd8a46338abddc10706b95ee63fc86e4af6f0fa41f08beaaf6b1d6c71957b387d20f845f757b18eb21d7c6f057af8eb21d7c73257ad8eb21d7c71a57ab825a04ac58c57518bb65d42bd4c5cd0bc636eabd3c5610b2a11d433057a5806a0dd44b7c5590fc525064b78940af4704441cf57a18ab205d4a89579f81e64f62bcec50f0f6d5e6e1db8b36af330d3418657978eae38e2bcac4590d7d1c7e342875f0e3d5e4e13586b0af23591440487f11a255e3e48489632c89377e6ef8de6af1b11ac377578b82b6165abc4d30519c55e1e48487f112c62022bc2c75912855e0e2e28de8af03175c2e18dccaeff308cb808e58aefb2f241f28cd2aef72f341f28cd6aef3113cbbbc2870d615dd6612812d1c815dce3f287e71a095dc63ad95aaaedf113c2754bd187b60fa45e8538180ba4e02bb6c6bb25291c7640c871caed708a4ac5576987b60fa45ea5767902e23bc4ad9644aecb2f241ef8cbe97d30fa41f08be8aec72eec1f28cc4ae8f5d1c65883df17715d86bb083e907c22f82bb0cbbf07ca3322bafcbc707ca3342baec8172a65270e4e18a0107ca26f24e1c3e907c2270abadc5cb1c495d6695a81aeaeaf08ac5835755869e1062aa1c2290cce550c0ef507f84e20cb4172507d825a08a483e840b20fd5d4e2eb85d90b863742ba8c5d70b862d82ba7c7b70f760cc43838786ae9b0f6c1f483e1179d5d2e1988782ae93206c40c8cbcae8f0f941ec8bb68e37206438d57458bae17646735743997a0f7c5e3570b902e2064695548f81c6523aa1cc0e3287159fe076967e91730f7445c45438a0e150aadec5ef2b7952ae10594aa907703b441d56e98a325c2ab5cc7472dd156c624395b0ad6f5adcb5c4207840e06fab1ec62d2c7956ce27f95b2a853039ca1455a1820e5682ad4c3292b5156d610a95b4a7a3041c9e854a5807e5292a2dc0e728b54a3627b928c92ef0c744bb497580c225d2b9cc62f2e715ca63159728ade713bcb795741835a5bba04ac03f01290b4e3a382d2accf0844b3356338e6a58caab8c0ff2ae15666317959882fb01740be407781fe01daa7dc74329f55b9e36596e693e71cfc4f956239036588a989c72326254a76196929cae6b5cd4b9e80acae7f12ec2a7842b0b0953ae25d8033086e53ac171573d803a007cb9dc2df01b612eab9cc1c50c455cde0e286210fc20f5ab9ac0c701920b7c01984baae671454b98c33101b9507e288941eae5f1484330572d86721072b95c24d2c955ca60e296faae4f0db41cd572584465c8e19c841eae431fc4404571f8d121d0c356571d8fc20e7ab8dc04927855c661b383d288bf108c22f571781f602bab8ac50f06621c943c0566584ca5992b89c05302ad571e643873d1c75453e1f483eb187d3f867f095c7229d5c463188580ae1f1fdc3f887f51cfd06460c88ee0ae1b041c081867eae171204b6553e19bbe4f846f24ddf8eb61d646ef570990021a1c37257078e021bdc6f1569f96d61bcc5b2496fad3e25bab82c0ff06b95c0e1eb82f725f15ad6b5a8cc5075e) (ReplayFast.packedGroup 6 0x2e0ac47c0cb311d63de2868654abaf021c04680c1019e575ac77c54b2b9163b6031806503695ea6044802131955d4ec7797532f5263b2c7ad8c307a15b86c779753318e2e0cb708e28b1df63dcc7a98eeb1ef388471785d11b7963d62e385dd1b9163ce5b68b6516d61bec4a158f1811200acc3258ef9bb6171472658ed9c52172c6e258eb82f20e62c74c639027e17ec2c087d92c51639e290852319b163962e68cdcb1c730c41f18cc6b1c31a143ab8718b1bf30bc1f18cc4b0e715fcc398584b1a31bfc37a8d22ad83346cc6896c0b1bb637459785cf19b963762f285cb16695b066778d171a3a346466f87592c8a147cb6058db99ae0f8c62058d998760f8c66858d7987a0f8c66958d58e021c1467258d39a4e1bfc67158d199be1bfc68c58cf8766335ac66c73f19e5632e1e983d50116630ac64c08901160f52c63c5e70b9a178c5b058c5b18a17542f48dc8b18b2d8c2e88b86b1870dcc1ba8034b1831a3413d58bf8a464a3ac5ec32505bd4c4e1e893130fc561de1f09876b17718e42a795f32e520714312850d311e1954c5c857f0b4262cc1b69864b173112cc5bc42b097562d63ac8a82b1670dcc34687e2b16317ec40a4ca5994a1ce439a8cacb15f1bc499058ad867e54ca640c3e107ce319a63fcc7f0e6e1ce439a8c80a71301749c45691ad2220bac55c4552f915e9e2f297a6a72f172c9cb58a98a3a178c330556f8d0a1d7cab795aa995332a439c87351955629ec5387370e72320ac53cca70e7e385ac52c70925a1628e3848812b14318fc2e696911505627e9ca8a82b13b1fb43ad86f32611612e09f984ab1370fdcb9358998d1a1a1c52158978a121512c4ac75b0de61e5ac49c6eb0dce6246289846ab11f035c1109316b11b09bc145587186da61c2c45c74f2d791f163ac87170f8a20c2bcec3f72aca200cbce58898de2204ac43c5e30dfe5d9ab3dc7550f3137ce1f6967a99e31bc435742438c5e33c46f9874f048532a6740873d194d3296741873d195131fe63f8e150e7e3292c42c3f70835620e0d4841aaac325ac3f9875b0c7e558263fc73b0e7a31fabf4c54d2fd1494e2e085829f13494c933847b1f1162061f083e718c155169499544b0ff0ebc592587d87ce2ebac3dc5e319c561e61f38c5eb0ef0f9c62e57e98bda5fa2c3ac3e7176561ce09f8606b0e35e741e8586f87c20f9c632586d90021a4c3f1585f8fba1f64c2f586b999e0f8c61c5869986e0f8c666586783d21612c32c3d707a60cbc16f58638a3a1982c30c36d2ca1617e14a86eea9971f94a654483892a123c2419244aa7317e4a9c585d8e921a1c38386aa85a30b44c2dc62b29a5384e3f687ef1c2561663ff87e2b0af24dc38b56cd8cfa5b3433c56f990025be249cc93912561b02c2ac62b0a9e015c02985849aff1d246bf585386da61463fe87e2af275e4c16f584f86961062a63c74d298d4c0e9819644a9d753ac5d083e3177161361f083e907ce2e92c25c24503ed5e4e34697928d071a0c355574f905e5d3c330584999ae0ed45a058478ebe1fcc417584586f2254ac21c09103c5610607b80a8b07f04a45a042d18e920b42c1ec3cb0fc560ee31f882eb0731ff41cd583781222f2a168d32905a160d6342875f2f2953a635986ad089e53a2c19c5e319b54f1e9e387baa79f4f3c3dd57a78456562a26ac929122624243fa854b0c7e5e9a121c62d304212ac0e28cf10c421f743f092f907a61ac419784d5089e0b7c0f98243004a591ac18c36d305f20041cf582d8bea1fec409582b8e1a5aaac14c5552c6d609e30e87e2ab931f9cae4582582562c2ac11c3ed25d5607eab283f72f39090e04e81f3048607d2c0bc80302e216e2bebc3ab16395f3629b867caf874c5420f579da61a5c9abbfc229044a2cdaba7c5192e7b1d543d9573b809e02c2b9bc2530cf533c6317973685a333c41688d7f09765594b9d4d7f8066007c6bf573b81b603241aa9762ada71a143af8716abff1ce439b8c30aa83041c1aa54eb87d60f946164df39be65cf4b9a930d29d60714acc81f309664b7c31081f504ee1f64b33839e99e30b446f98cf0aa1b0244179544b8a321eeaa01c36d07ee0f4a992c5490ac537d6048950c9be700bc018973a99e35cf467880331aff10e421596d299e312ec96f827904d61c8622986b08e3f013c05544c98a32132238ec3ad1b2d1c6e281867c85a30b44414861528950b46a7c82d505a24ca4ae7871d0e3620a430a871f1a0238f41d497cd1afd1c7e67882d528061c74162976109421c843f4871f1bf65f0c71b471f8fd2128438f97c31af91c7e2508dfd1be637d438f89391b5a2574aff4721aee633acbe18cfe8e3b1c34a01981705ee1ab421c87210976140c3d9471ba9f20b5416893292b9e1c6c38e93251052184430a8e6d1d0a6024beb977f2a47544cb1b81710c114c9638d83ad0e391f463eb86aa8e3b0b541688d29105218541d997cd19a11c6ea7c82d52652573c38d88290c2a4c94678940309420b1439b871d0fce0eb43e85403aa825fc401882f72ec612ea992c2d505a233c4250940305ee5fc499283a51ae94c96a9182c50fde4c943af871f12762604beb8830a8075d8c25d974f0062007c21c842b2a82055c358940305f614fc082979d17be0ea4603579d825a41d4bce8e1f0ebe3842bced3250ebe548a83ad075211a)))) (q (q (ReplayFast.packedGroup 6 0x14facc0c335053164fec9f8b5f0bce36f2c9fc5e10bb22d8ac81c51d0ccd63e6c8198f9327e38bac7fc1a32c8e0e6238ec71d3301633ec6783ad074a36aac19c8030ab20dc43f15817ae8a0ea4c1957e1b3325f84c7f45b782e2605c2db855708d96656cca8d82b33f05c41cc599dac6e200cc24c7e107355faecce98492fd566765ad8dab075e335ac24c3a93091666e30495150bfd60cec198d671b06175c6cb5833b06617742ec8d5eb33337c472285d71ce95d46205840d22f14c5eba89316b32f0154229815506ca10bacaed95d074a0eac5ac5995874a34121e1c3d90785664e31793bb838218921e1c3ef07864eec41a559bab360b0415e82ab1e7566463fe998c822b045408b87e2b31f1c243fc86eab31b0dc41cd598b874a0eac5ad58cfb19e34c2cc4d7071bc21bec6f659878c5e187acc2c6fb15ad660e08981f28e3b0e9438e59819a360ecc66659798a3a65e2754cea92a6565fe03280d1080a0e62cbec55d0c4139563f78e54b2f70cac1ae5979887e175c928597799aa0d0c6965917b22e3612a24c3f9289165c63ac9308b2df343c2e88ce4b2db35a42e88d90b2d765c4cb745dfb2da65ac2ef85c91ba12de62ee85e916f16056c0a8c6d0bd22c8ac0ac5d10baa2c7a712d8151b82174471259759ab617446bc5971b2e22e242e28b66b2e71ffc37359718bbe17246e6596f9c4a2dfc2e98dc0b2db38a45c185d31b8965ae5b585c517193c0e88d8f030902445acb4c3e718a9659e3f687f11cbd65961da8cd0b2c7071431259618c6a20a2c6cc4d90d016206c4098d8b2bf1fcc729595d99aa0ec459f57fbaff634a2bf5d7eb1a61656e1238680b2b31f6c4085957885211bacaac8010dcd654e40b88191c7d565e3ac95972c895e563ab9794ae475c8c3cc59518c7a5caaca7c8e911f163c62fe8810849763c412181c530ca092c01280dd09561924b9c594d8c721602ca5c3b5140165263ff87e32def1a44b7b5947b0da00d2ca2cd090ba2337a9d5d3ab0b2d650e1119612b25b056c1cc592b8c7a188ab10d62112b1636e1d68c4099033204c6d59178752341a9a8c80326a161de3a584eab0d3155cabf54db813a536abd7c4550dc9582eb058946abd761dcc344e73af5e57ac7395557aaae4cbac7dc12504fa0e1ab12c7f52c49638e2f28660abdb18e40e295ecaa2f545c26358bb921a25aac47c1252f2717042b1524f887e494492784c1204959060f881f3009a0552b08d9170d554c5ec958dbb0b9e2d7a5c3cb871b9217245b14df381921952121d461325a090c98b9792848762ec1218df3038a63ec31796110ff64cec2aa86510fc618941ba98e2ac2318bc41481c5311e62ec32a80c90a1a590431282450fb25842ca0c43f198964b60e2992cb27f17946e2593d81b214fac9dc5df19bd64e62ab92a4b26f6334330574f924625f4ba75935867e1e62c99d5952c8964c62ab87e2b2532414c948562b25f04949a2592d86ce4be49704b878b8a177c5c3592b8b9617945bc522b8e0648aaa77c5d729de4bf2c94c1250709649e40788150ff61802c71c4bb003e0554c88574f8fea18fcba758d78c7e5efac66c92912a1627e290851d1b855e9e28e97a6b0df0d0ca995793ad1e37cab60c4530d5d372e3f98dcaa62f0714c7d98bb048618bc6f9836d0ffa614cbc998650aba1a8c98b801d102263340d48154925b24b44a355eb8eae39a2af0c75b0f3136661d28d989be70714a0198bb1be657ac61f8d1b2ee657841f18cd4abd75b04c5d81c528c254f46f9862f0486500c31e977318fe20a498b822330de636cc6c98e331ae1484af598b4b0df5c2cc3797358bb2584a98bd88f03e6590404380c701924c5ca269735282561beb858d011a0e627c68156c1b17637ccba294612a7a37cc63f96c09be70714a018df2ac4b1d649cf4df38fd20eb4c378df32bc35184c5398bb2a7a090c31e95e1316623bc49196251aea369c29086610bae359ac59c81710323a12b12d8bb2bc20714c47863d314e63ec317836d07ae0f4cc3283ed065e0074c888125324e64a429096250b8662cc7308e590a86195464a8759019214541a0835b245962ce2aa880331655896330892312065892c94ce171c3e20643ac88ef12fa20d2c93ce872aa64bac72e87eb0aaa1f8aaf0d8a71c7a322c6fd8e451b06390440c83410a421d64af04df3875a61bca3098a70fd239b440c88ef12fa62eca9e8e711cda07141218e750c7a1d646f98834b24b143425d579387ae0f4c1979792b24710fc97e4243838a18bc1218622b2436254aca97dab23f258449986c0b13f1d64c4f591d84d662f2c8dc6870d5d5fc63a497f0b2331d24359591780ae0a2ac8ac5d7087e14742b084c711e6241ac89d9130e7e1cdc64359139bee1ce463d58cdb1f64be4c3286b1003a209cc8855ffabfe633461d591183e207d407b80acaf275e4c16f990f803a00cc229590d9c2610fc6f2590b8f8e5722abec6872af95dbe37d976eb213382c21f8ddcb20f61bc66a83e3187d640ec8198f8b20b17642ee85e116c5571eae387350e723222bb7c7051b7d028e31d874f01465dbac81c5db0bbe376ac80c52307ce62b2c7fce310bc6371ac7ec33f05e163ee3ef868d30c960cec7d8d7aae8b5d146738d1b0bae3412ba2d8fd2e8a60cac7eccdf0bba33f2c7dc5e31ab563e65c88b6b0bae) (q (ReplayFast.packedGroup 6 0x2b967bd82a923d92b862f193ad269d2b7612281b495af04b42b44ac180ce0194556c7df0fae0e7a508c1af028a17fa4d3c9a715c2553456e49a7804a2b9456b99850fde0eb41db8a11134e0d94995838533f62ab40928ac12db6152c420c84110113c363a6834f0f692b961d68f7f14212b7656e8a1115ca0eb47868ae09eff2004b454add95ca2b747bf86cd2d153dfe572868700d2019cd314f0d8d0e01a4033998e95cb2b7406a80d30f092b7656e806700ca3c3457083ad076e28444d3836526560e649a8968b2db60fb4572880126ee2b5a786c0692f921594572806900ce01940318ad70eb63c347a590f923de061c2c889a726762b02786c5650c7a01a4033806500c60aa43fe839f1e1a3dfc3f085912a262b02d4dc60d0e5169763a896c50d6153363a394ccb4631624b6d8ab90b862b82be8c3312b7259f2bd9c6e133015deebd9977aaf9f5f44be7567f89e259facb1c741346161363179962a9d76134a7557798ea65de2a82c74f2a0958f63a2963ca94b038ca525a378c5268dacbec62f32f963c63a89a5c9aa7205c6a9553f8c5654fab33c1112ccd5a5e3fe98f0aa0f1ce4a834a5780be295a9bfc05d26fd52860ff94a0a88f0bdca2344e580ba5a5a271c4e5104e138ad4cc48d007a01c29fac1812cfe120497289550022000c9fa4a4b8102292ad4bc049267d6a561a6834701b96a4e02a92fb02a16a4622c806f1ef16a3e9a594cab51b1d243da5a8b80aa114ad44c5f92e216a1e19595a4ae6f17e4b9b53cf8452198a4a9d3cf0f651a0e71286472fbd0de64b889050ac657241bc843d0d06254abefd7df1b82178c715497992f25912d42c30d06160d1c1725a83876e0eb4599579981365e62d40c72b253a1bbad3fda1f06b169f6043808d09d1677eb5b8f6d33be3e42a38d53b28e21382d3dc1750b7667bc2dc5a7982ea0e7acdcd9a1337169de0b4839eb01f11a43ba980eaf531dc4a7d544d8112022c06580cd289a5ea2d3ac9b714ce0e9c5145a73876a0ea44c940f581ea02b2d38c68b08921aaaba8d1c10c494616ba8921708224612a4ac62f292969be35986ad0d16114a4d5c9ab0bc6179c4ce49ab935617a453d5a6d8fbe1f5c1ce5a6b8baa17a453b59db8c5e676acafc7ed32bd69a601f81ff29651b7e36f87e2b4cf0934a4f5a0d8e921a24a969a0cb4cb08842025495b30e1894a4a821b01b9698e40086eab4c3696c18459cf90024a44ce75a5f85320e62d2ec68d05021ab2bf2d7e505c9696e3b7877705c9696602a8154b3b74efcced5a57ab3e0b9406380db066214fc3dc5a558d1a4d6ad29c557087569461b69350b263200cc984e55ae1e39521a4c30b061a0d241725a4f8c7e4e62d26c6190b0166ee14499bab4971774d24c3b3075a3312d23c3a519ed69161d68cc6b4870a2cd20c26926a1683e0fb81f3026a683ad1fc3652afd68f616482f0b4771bec6b05a3987b230aacbad9750b8e17746ae5a378c8e552ad1ac4591cc16506ca08cc69aa7206c40c8d52b46711242a88584b4631dbc3955a2f8e7e1ce46b8496f8ffe25bad07c08900696836cf69a0eb023022404583d6a6b71d24d0644c78a3a645426387cb26b55fce39f9810a3830234bf9500d84420f4a7ffcfff2412406c17691c89fff3ffc17482ef20193ffe7ff82eb238168b61f783c4b4576684b275a29a822188cd13c5070ca9689606080cd06a965ce374997325b965f60e1997cb4470c94170564f8aaa593ad10d4130c4535fe6bf84baac23036cb085a1f864a0cac3955a1daa5a53ead0dc32505b964f6062993cb433085c0bc59b38d121ab4cd980570d555dbebb785d90bba1bec6ea53c181ae4f02b08c0c906a950a60219428a0a709ac171426d8fbe09b4b08417fa0a6063c0bf8f08b42f0b2494d5a159f22684e15491fea97300bca5c57f3885600d26a3c3ad2fe534e669c8d3b0bba351a69cc5d91a71683ed0794fa98930f9c1ed8c48b4230f741ed8c40b41f1d2434499b7341b00740198720918b231c4625a0b82c2002442b5a09869e0c3220ec34f060e1074d03c32f05c9681638a82ccb4071614d00c7e1070967fe1cf839b043a05e2c9cd9e9337264e2cfec3a51a455dce3f49772b2bf5c3ccaf59fb82e24d44a8799f986660a62caed95d33ef0ecc1d683b7165967d6c7b8624b3e754ecc9285b4b3e30cdc3c359ef8a2211b2cded9bd195d67b6344874929f61cbc13599b6b3d74d241b283a0b3d30d94b2759e7895a1382cf2c2c905e5678e25c94fa87430e841cc59e19ebe487423d9220b3bf11e47bc59dda8e251943dc59db806a675e317855d0386675ccecd9250c49675e31799870c4212ec0e192deb3ab070431059d38ede53eacd1c7bb33461ed2cddd2a5336266eace8c801339f66843f14935926a1c62c63c42914856316c6398c4b39b34441d28d8eb3970ecc1d68ccab3930eb41d98cc89a73178c69c59c79b060fbc6a459c5873e670e08e87e2b383031c0628404b37f33041648d28b37b3a141648d56b37704d41c259b9900625bab00d6010d5966de397877305b966d663785d918d566ce344872f27921ab2cd8c36906d600d2cd0c36f334166be03380d332fd66b6b3787b689b7014426d59ab98ee32642eb8c8ab35316a4cd3c59d0fc566962aa9986a50b4a1c920882d2509668e284853eb3430dc401a59998a0e) (ReplayFast.packedGroup 6 0xa2c3a886aaae972cdc59a863f16815c8e080854510ba14f428184e8adf703fcb4ec32706b958ce08c9a18a9ab142c2188472a96b0d940298384a94f529c1158229161d529e5a7822717c54feeb7395c10d614f9e28084f50cc115e63a18578a75b1d34183532b896252da992c3390f3d497e0b881b4a3df1baccd093508a5713bc29551a7852a0a2a89dd9b1006a04c41c25047a08e320c84dc6f12d1d411e3828c688dd71a4423386ea95a7152c2e3978f0ac524be1b29a4133f5246e0a5934491cb09f4a3144398fba18843128439324922fe1fe841891234c3c20c47d58faa1afa1bcc54b06f120f634786e68e335d8c3b887288b1708f4293c3ff082d0efe4998980877b147cc4a433b91ca2022165c4b90c3d0a3e122841684cf1e2438886b50efa1a143ac87ed103220143f283b3107a2b4caa498b5041a099c3cc8949129624dc49594d52c661c6435f86c109f20c6c030858d05520a3c16582c907e222fc46088d7017e28e4b3b85270e1e4a0c92f88431f2d0b2e18d820d11de0ef416542678fda1d64342883d2a9262d41068ad3076620643f2833f06760a8c360892f125624dc4a596330e32625427c865904ce52d42c586431236230c1f883bd11dd099e1df8267059722441654ad38d0a1d643f6959710120a8cc8f4acb8eb21fb420d83ed2a92260441f9722957b5f1438b4a9380ae4702547c92312fa19843c6882e91a7083c0e540f381e6234a534c6d7255d2946080806304424fea523c08b065a037251cc4f7084e116a13cc2e105ba09e439449df84164f9a04ac095294e05f24e7c1010cd666624dec7252e9515e6344872a84c318acb7d41e59206237a013c261004e079457289a7075a26f451585c1158215e24dec06700ca663a2bcc63f00d2019c419897912fe1bc44ae86eb142a4d3c5024261804e0eb4506402795ca269c1308a0d159e159454789bd14a22b941308acf101e009c2b289a715a6205c50681e501aa034432a857907564eb22bcc6f1024a28343f485c10046005c2fd81a902ae2aa43178829083e1ccc3d683391596148c3cf953314722522013c261159e15944d38a0d03ca0354068865515ca019c0328063004615e44d085fb151e2aa40d789bd14a209144e7812d13be626c0e5968d0c4218b40138a931dda10fc85a49df80ce0194b8e49bd80ce01941cf87e132fd15e613083ab1419098613089a70af218fc1d58a2a8af30794130817b0aca181a130c1e501aa034432a8ae5134e034c033806504c226f409289df0aca2c041cc839f07da1f841b69553080a2ae4d4e85790c41277e13081e5137a049406a80d10caa2b944d38023002e18fc9958a2b0bf62af40ab95590c5e240445a806700ca0e641cf83ed0fc20db43108a4703725db24dec26103ca17044d3806700ca018c0d78223137a2c04995866312424a4ccc78832937b019403181af03ca2b944d380670aca17ec31f8abd145626f41cf836d335d26f631f806900ca018c12289df025a26f477085911ddd26f60338065137a0aa482349bd80d2019c2c882a92135098689d89a683cb0354068865515ca269c032806303ca06cc13089bd14d244ee4da93ad0ac929a62e7817e937b2044567426180ca018c0d982611342179c0bf426180ca018c0d980670b9a05fc9d6913b2d3907960f2826115a628ac06a80d10caa2b944d3806700ca469c2b2969d160226f41d489b914d20e7cc4d87e123dd469e4d391a7275a0ebc9a08b00a34f18ac06a80d10caa153c31080c300ce01940318023027e06d40e5989b04b9079606a80d10caa2b94033806500c6008c00b815702aa06d40f281eb2e3a188256ec1c5300d098606a80d10caa269c1308add0c7e5a742b29a3100ce44ee15491fc95bb008c00b826102aa055c4d38ae5141a44ecd51806500c62b7251cca3912064c9289dc06500c615945678add87522b7452849bd8b9e061c89d4261934e035406886550046005c2a7862b0c426a942b29a9f2d3a6a8451385cd234e053c4de9a9d04c2600450051a780ca44ec99881e5234e2642d50d69d0aca153c315862100ca0eb4d5389db35424cc40f2913b136a469e0c091a6b54f008c00b81cd029e0344061806500c606d4d4e825cb53f15942a78a0d159e6a9c4e79331353d6a9e2a78a0d0c5618840118017039a6a9c0a75aa58a9e035406886550c5618844d38ae50046005c31f8a0d354a07340a79629159e6a9e1d49a9d14a16a962a7863f139e4cc49d683af354720449954a3987b60fa451c597f880e034c03383a9158265fcc29932ab54317044d39a310b9e4cc44da4a39939e53cc51c594b875e652ad4fc3af13416a76068806500c6008ccc283f70396091409f81aea97b52f4404598580ce01941cc54bd92c624a4a5e576d86c60f6c1e251ef80ca018c01180172ed92b9657283ad23dd5db60d981b5048a52040ab862b0c412b964d38803141a03540688655145618fc57289a710062834515863f01aa034432a91ef0b9a019c03280632eda3d1ccc28979331f0fb41cc576daeda200450a5985890e2812bb6c6bd2ed94e76074822d273a01c2b6dc47b24a94eb64dc863f13412a3e53a863f151d47be40189a723de1ff4995cb010c7e2b3a8f7c0d501a219544d3856516022b3c54491ef08b2200457651ef8c7e2b96034806700c62b928f6c62b1051))) (q (ReplayFast.packedGroup 6 0xb5cab25a9fb136524ad4ec0ed35316a1e1f78972b49b01140db5a4187523372d1ecc1102562f2ad0cc245036d0e8e40083a2a6270f3c30c9312b373147ca99597f8dde0e2c3f159638b3e4b72c5bc60d1051612608a8034af2b0e6c1cf821d338a59440bc56fd87ba68f2b7ac04d01615b7e3a89358ad371d4435656998c6e112c2bf54edb37200d2a1bc515350d50ae2589738a01b086c80651df8dea5e527b1d1df1ec63cd28efd1df054a0a7c8e551dfa3760ac48ef541f840607ec77f5407904e07ca9d9c54f06da0724a0353ab8a9a4c6e40181710b75451e3fa93ab265d23462a587f5106618fc2e193aa8887209c18440f5884a12944688442808b011407a42f985f20d5a86ac54d29d942feafe86310bd642ae02a857ea12f5a9c2a5931aa12705c40d943d58e8e0b5c1ea83d10fbe186c39744578a2a115a83cc7e70fd22cca838c68f32c541be3a786b2a0bf044c08b8620a0ab18e42c24fd583aa073c7ea50498fb26122822c1ff01e22182820c33105c91f1640c8735208224ec38b87c50f7e4e52820c981106e1ef44184fd98a0a11c2784cf09057a0adc15591b09e133c2414e82af23bd3c268e582a323753be631b85869def19e4082867a9de31f9c4774eef9dde074c0e78fea9ddf3f640ea9146931326247d5495592aa3e82771c78328561e12770c1011d334a9c5a2c01f25692c8e7d8906f03a242224c4d08303a241a24aad05f03a241e248cc049311922d65428a7d151a6274548487f8e2a29fa431d437046d164e01d807088af0cdc3c142c78306064c0cb8f0883b31d0c414404184460104318857b0d026a7c33d412fab720b72020c041031a04ba0dec219079a51f2097c0e32dbe07640479a67008200fc2af8657080e06ec11198b7046e2c5c4408863075a04ba0ddc5f72681010611196df316e57f40ec863108ae1a042fb81bd0082023cd338193058e088c34085c10cfa18f45878b170e0a1fc40dd8959121a20a42cc86a30902432a163c2230cfa1a04a0f8181162e1c1441486a30467432c24090c083771c14b2288b4808318c4b6f81d92bfa088cc5b84570d0206f433e86570082164c77040419de6507c777847f1df213c403080e300fe101cb1993cd168a500c017810b03f608cc43f887d10de213c42b81bb058e024c020969a858f0c3c17382c732fd164e31896df03b257f411198b708ae06f40479a670b2624642258b0c9233023cd33898d13123bcc33e84c10a3e3bc458a850d0c965f0a2c9c15b2d3106f6111867d0d02023cd3384070cae2c2c0c9969901c658cc9e68ee3021607ec119887f10de06f222bd6df03b2023cd338223316e115c2c98193161524560fe81812739164e2c9866b122a3bd477081851615164eafe8ef72dea2fcc77785911dc258ccb7e445784465b7cc5b808f34ce57f40ec86310cae2c8c0dc9633349a17042fb856d0cd6164c4aa84571dc23bdc2c89a19161d115e2c9963308ae2c3c0c0905509fa246222bc4572089164eb1996f50a3210f4777904f217e06045878b170e0a164c19d4b23adfa19aca934915abfa18c4335821f0b02154c0bc44d984e21b4414c41d9844607440ea81d91d326a74afe96f5122a1364d26906f090a41a226cc91503b23a64d4e95fd2dea088cb6f98b7276607440ea84070c62195c2fb856d0cd613648349071090e08048398b2320821644d514b23843a05e41c8838d072a1a6cce244d983aa58cc26c8955840207f482a44d9ac665bd40ea904509b2415427e904e89b313b426c82192dea07540e680e3080e060411a888110ce424c824861f12aa1334b12810b16de1a9c0e580912d722c8a849d093171a1c1486a84fd2181424e22b9093057e4292822d6332dea246482290492126121cd2050498c3e140c26c86a72091424e86a8591218141268248591214a0ac48495049a1560ac484b5045a09e121c82b861f0a061364353904b0562411248cd63300b6038c03f84073546415430f8643099a140cb12891909b202fc8258311062e41243929058b547038c0c082351102219c0b2491583b26a74afe96f50446038cb6f98b703a2075420386571dde3b8cb198ee103fa69343358ef709fa1644d0c823510fa24543215a4d8c626932d50d5b9261d6a7e28384d9083d6936d26867ab4833bbc16090c089b320a426c9a409d333a64d4ec1d92aa2136431882230af619ec283841f348351440838540a9830fb4a60598f807201c274cc6311052076411196df316e57f426c8e990ea2663ad18c0c501b21502cc7cb5d01222c7ac5bc5f9036d589628198b69d1337b4b128df083b318c441487512dbe088c31886810af617ac2fb85f903b23a642258e889d3307440ea9a189d132ddc0488b2883b318c4414998f044618c434085f90af617ac2e0867d283e5b7c0ec4b45a0d241b42408ee2916b0eb49a28b4083b3088c0ea81d134323a2420d83ed0e661f940ec896b346222d43e487f1078a0fdc5a24e899d3a3a64744848116d968c639981d929960eb49a281d103aa68643828b2eb433064cb4c96331dc5663e11186310cfa18f40ec934b275e25cacbfc2dd1dd1647e10d81cab16b0634b4cc22320865a62c4ac391082d601e27a84ff20515b7e11196df300303fc20f53f383fa4fcabe2c1fd03064fce9f9815eadbf18c411196df0bf2210c340576d8092) (q (ReplayFast.packedGroup 6 0x1f94b0946f3819603048a294248b2b00841bdc62929a50086835866f0ace580c1bd8a250042094c1d48a6280432a745798737103257cc55b82230fca2b7c2ec8021159a152c1d48a63048a27641f4981280432a74579873710320084046802d003200ac044855533b6189c4ec863d07d2584a1bdd06b2c0657cc010808d005a006401580890de2577c53e837b277e1554ced88270c4e18f42ca868708a61aaa2cac5670de6285c5588ae715b22bc44ea88190bb21fb454783e91de10dee53e906b2bbe159c37996032be6088c3f288070b2a285c5588ae7158e2b6454c88190a961484333958b06f624922caca7d20d6577c2ca5425a0ee09728a5c81b1032290283bc08701125612403c8070b8e176456248079556173455745958d0e580caf98567019e0334065808d01121bc43c191d30caa209c31786270d5615243ec87e1087a1b94c0884551aa641dc40387e511de243cae48aab155e2afc3f8863f0b2941de83b83e92a0d41de4df83db138129f683585670de61bfcb0180cf019a023404486f1346e18a43c1862508721f64067802d14fa11ac372506b9fba0224046862d0c46021c960874f2d913f7631695f923a53f5e2908666932b0f9c048812d03c51c4e043808903de159c7ee960320ee26fc50f8fd7132a1c4c38a906b145941ee2e38a0ea0d720643f287ed20d6280c8a289e307d60b2447789ff12fa5f2cc64506b8fca0f949ca906aa0ef0eb42b35075abe6273404485c70bb22744d1b89d2a0d71fb441883ed07de63244ff4fef8a96171c2b14fddabe6021c04481ef019e0334b0195dd144a2bcc4ec8ab71fae3f744ca4fe5825a41d27eec715025a1e0c83a466f8cde41da4c7c74f2bf519be33780870112263c7f281ee931f19bc4c785671fca3f744df8fd71fde280c8a289e3289a27fc1649603143d3fbe1da89929fbb19bc7f2934494b7159c38289c8945f548451796032c56296c16489e6964754841f583df2c5627924d9cfe11645263eaf9898e932b023404380891fde41ac8a581d51fb9263e1bb866f003200a40aa89b30ace580c043808903de50941d794d1280626344d7898f20f62652835c08d010e02247f7906aace70f9c4dd55fb8c6e112cd3e49b38ace57741d789b2abbb1c042b355078ace1c04512544d8112500aa13c3db07ce2792a12c3a9075e26628ebc28b2fe145b6d398999075e280a4f9d5dd13e6411a83bc5670e020edc4d9466f81960304046802900320224af9907704b2054431486250fc20e1406580c120ee09643149537018241dc06582590c52022404686230c4a57cc3ee866f284e1bc400c802b051600b400c96c0a0ef18bc06680cb20ee09340168019289a1014044808d0c4a1f843ec8029277e45060bc839ca0ef18bc8e94fe5abe60084043802d00520064015815102aa18bcd074567abe6580c83b8b031fca2b8c04680890ace18f431f9ac48acf41dc57b85671fca474c3168abb011a02248a085490a96189c8b68ad0a3a7033c065808d011268828a0cae316062aec22a80cf01962a9439b91410caa45b62cf8aa515762b8c060802d00322a34229942532f1450640b87e7011a022431396070fc215544ee981115a229142e187f507be62ec2ca50778ace00b40148019005662bc5214fe59fca159a82ec63129a53f96067802d011268dc2354fe3811a022c044916d0782452a7e8c087011602247e883c11fcd24d6046808b2ce5225eb7e82c9126a225a7a8c7352c062bda79cc09109953c2637884872d952be63fe8812913757ec82e41d39fc645040e990768d6f2bc4563863f15b115ce15682bf057246c22b3c2c1019e0334045802b0de2580c2b3889b053215ccd65954d15ee2bbc5228f0915f258ac4fd82c90f0e1ada57cc019005628a414591451ea115ce2b3857294931d3caeb46b994920b2457c46b79e721ae435b91d29e73483435d91d691371bc4b4783390ace15cc44d8a67018203341aa962b35992ba60e98fe49137159c577960315ee1d2401580cd0532033c04580890de2500c8a28a4513f60f741648f391606254c3af88432a0d15ce378968f15d1159e37885672d1e2bfc3818a8c8acf1bc4b849ad30672580c06680c1003200ac044874930ba5fc421e827d35aa0d54145968f28060d9457b89fb148a0e1439c96fd024a226c414957d120a15cc2a4856715756b56b159145315e58b2d69d457010e022cd6987492fe20c24b018019011600ac145954d2a422bdc52289fb05920af47a65ad3ac06033c0668782ac5b28a47a8c3a514cd3ce67a886bb1e712ba6b168afe93132ba44c44ed3810e022cd694ed19da26b5476682e91da56b5617582ed1e4d6b4e3a88308b5a31954d67c6290c496b361d28a28a8af0304a2b5acb86da6042d64cf390e2a3d2ad63c54d0bd616ea117c1d1045d548604580892a413b467688f2505de3d32d62cad13587155431354e98e9e53a2d60c74f0d556afe099816b0bde06cab62c63708965b14a825abd90321cdc4775abb8062156ca5b991fb23e187a951c753254563d6d5d82d531e96aee01a81c931955dde3a884512eed5ae616b96b935730c2c055c0f901556ade34682812a096ad61f588eeb567209c3d95ab18cba080411a5aaf8c0a094c2ff5aad83460e72d55c85d28160c22d54c1c528056a9e2ee85e1165d6a96126867ab547) (ReplayFast.packedGroup 6 0x18740fe81832b06057a566c4cd2c492b2627b84f11f5a3ebc0468a50958b1d9c25e871109752afe37086cf1f420a9c7da4ab78c363e6a559c2bb1d892ac6ae28fa2955f0ac47cf4aa790863ea254cc66b0ca92a5ea058a95853a3e7a366c0fd034201ea363c6cd0d8d2a3e3a892708137026c0fb4a7d827e0562535c58126620562531ca631eda12049284a6388ea11ec7c34a5bb1f264fcc8285e90bc62dea52cc383268a014c0a84a0f941e29641d783a71ae9296666383b519ed169650b83dd07c632c22cdc5a50b361f8a2d7c5ab0b5e09ca527ca4f1e3e061c8734a4f833247da526c0e9273528fe51f82ed05d23f0251fcfbb05d643c251ecd8317da04b466a4a3b91ca2e1251bd9a12a1d28d651a8a37175204ac5d04a37824e04a46194a3596422c140968b1a945f18bccea4a1787c20f9c1ed8c42942718ec2704a0f96ee2cc41d48b4a941727fc86284c31f5d27fe26284bf1f5927f60c0816484eb09d49ad49f38a265ecc370803308e527c60fe858f02c927be278865f08fa14ba4f6c01f08d9279e086937e93cb05c42ff494581c22512252c4bf0a561c5447c88e90949278e02a81568a5712fc29549d1ab8a570418549c5863a56224e0c3e52ed520f63b7883c937f4df4272801108b526564ca91bb05823c8a4cac2b5056e3d224b9cb13181a04ac5e248e5af5660fc5e648c98fc60f2439747b9a3a603722b9c11f03950ae67b182b90ae61ee47b182b90ae63c9a45ada590d12045215ccf6305660ae41508f3a8f730a9c7914713902e206c6a046b98fea372a337d043316a5a522cac48108ea3dc22b3c48b24c913262a6985885e7509c4ff83dd13c50086af980212c560084a9096230b2a19bc2b387e5019603044f988b50992265417983390d7227b482389e713ca26ec38988ef04ba27c446485d904525dac2098fd109823f8a35cc66f004216544f984c9132a0bcc19c95212c46159c3f28837113a580c47287b901221ae23dcd52113821ee44eb48e5aa422a6c51a87b991ca5bf235cd5210ace588c3f28837113a239417a44c9827a41da179c8b50b2a27cc01095212c46159c0468089137e132438982f3138218a435c89e08e27023404489e50c5227f435cc62307de5812264c7e5019a032c0468089149e68dc314840514d6294c311862512e21fb42a585c70c7a1f643f089110b2e056c1ce42f38e2626fc45a859513e60084a9096230ace1f9406680cb011a022437888ef106e25b44be889d11e621e4b018629080a188c312863d0fc2271404882f30d7225cc54183ef0eaa28fc26487b885e7021c0459009200e103c17949c5946a6a1c55342f385e663ec0f149bf94b616544f980212a42588c2b387e5116a23bc49180cb01820974043808b138a26fc54b8a5915b628f404882c9200e10447f349bf8042165438988b52a42588c4f985670fca23bc49189bf138a021c04586f113a208a45268a2f01220acc80349d1ac4627ba4e2c56713da411c4f389f10bb208a4c8189ea937f00842ca8713116a5484b1189f30ace1f9447789230de226fc4f689e7137627c42ec82291416199a4dfc0210b2a1c4c45a95212c4627cc2b387e5106e227437889d1138a26fc4f7c9ef14171464a9a49ef8fca23bc491808d01121994ac5863d3586201a4e2c0212a4216544f996230ace1f9445a8837113a580c4e289c113ae0cf4b7e49d1952e2b6c51e89d3012267924dfc229149a28bca8648b58b2a27cc01095210e26588c33785670de24d149a48125132a22d420f84190446094c1f689bf0fca23bc4b6897d10f227444f09843154d27463f688310eaa6a324dfc7e513da27c48e985d92b16209ca2548b5804219bc9a4899528c609f49a281250b2a27cca9096230ace0ce45058a0f13a227b445a89bf13dd283ea908a37116a26fc51d4a0bac062acc45a89bf159127462b387e5342d1c4e2ca80212c56580c63f9521229619bc2b3934528c64d2409288b50e2626544df8701156d26fe3f2854b0b8e539a4cad521164627041ee89ba916b0d942aa957d125d1c4e2b38701159916560108fdd0112023431686230c7a022ca5b87dd28b2021cb15874f13ea5b2428c87128043021c0148019011200842ca95f32ba6055a389c089011a18943ee87d92822159c40280cf019a00b4378846b0f061b9445a86f90dfe2baa379d07b14151656010866f0b2a091c0f591d28b2b008401480192be6055a010c5670fca02340448713044657cc83580210b2a1bcc4f99077137e27442aa86270c7a283c4ca8a0b2c06284cb859734932b023404485550c4e18f49df882713e657cc2b387e50de2285c4ca85d913da2a5455f9ab5266a25f428c973d1505285e4f995f30ace1f9456d8aaf152e27c440c8a8e932b198c50b8923102e2a5443a8aa7132a27f2507d07513a62a6450b49bf937e0fa4b3949bf937e0fac4f149d18ace088caf9906b0b2a00843799077100e298c06580c104ba27cc4e89603143e283c40c8a170c7e28b24e8d5f313a229f45558a95142e18fc55f4a95abe6205c55f4a7d8fca022c0968a7d152a556448495652c4625b24e8c9d11532285c31f89e09533205c4f04a7d811a04b453e95590ac627bc3e58a8fa9e2265253ec90b1212240c43d896d1246078c74d84c10ccd298e5098aaf158a2a5c4e989f10a9604b4aa38994942f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea2ac0c2c11d89551e17b8358a80b03fc1938299256a0124025991aa8030e442959401280a3ebaa00d48b1f520e5c1c796e70fc614ac7ce83911f4e1034a7880f128021b5caa384751f55500619394010531551e35a86d70da23eac7db806109e2108c191845d11b2235c460885b07ea02044168f9b0c323ecaa86d5c127970ad47cf53a7820650227cac0ed03266ac2528c333020214ac7ce81fd28ae210c95a8a511f5200747d984230532164435a8f9495932d147d3852b1f3a060c0fe82b7053a0abca2b8fb51f423e94a45833301fe4ad47d48ac9003a108c14c86b515b23ebc5288fb30b223e56b68816495b35b9c1c9838b0fc6522c7d4842306662b2407f852b1f3a515c0c181fd00c623ac23a8fad08ba2364972816502be2b642c895832df60d547d9821b0a1a4fb25a2c52b1f3a060c0fe8061168a3ebc278829d1f420adc1578fb51f4a522c07f8327256a3ea400e842308ea0a6435a86d108ba3edc46c88dd06464b94822800902bd2d169ad8aa7954e14ac1f6815b34da2d14a028a94968b10f413e86ae952b0abc7d2452b8a563ed407e82b713ff4e147cf480d901a3e82295c0fd168a3eac2958a951f6e27fc7d294532e823e540318399042206849d38019003650dccce81789f2b1b443a889d0968b03f44068fa1168a4cd254ac52b1f6e03f454a89ff1f492a5619b84152795203607e8a94801f082402e800b10b64a84444800f0521002e004800b2d0d1d863c8979e8d073edc06d80c709ea13fc28084fb1f5e3eac7d98fad0b3e3ec434190710c8e1512341c59f30123e5432392bf101a5f843b086831bd239b42eb8e3caa0f4dcc76254f183fa07fca26cf9907223e9aa25c11b338550d6110872535a1509e0808a95a70a2a52a12c0491529504647d88f710ce682a9ced385256a3e7c00f939ba66a4d6e14e8fa0a66b1b5cabc846ca663018c07f80dca59b020405b80011f360fc49ce91f787763d260e681ca8b27037c061859300e20aa47cf80371f4209a48e0484b80d6040c0d7817102f6041c7d780df01922334a188fab27b6120416088dd1f6a212c2c98f48919b041c7d780df1f526a6442288cd2de52b9e0ff831510ad22561c88fa7066a0e3c1cb8a9902d205b4032817b011a143c06e80df15ce3ec40d18f9d20ea3e8c1388725112a59f436c9826a0eb10340ff8083063602fc9b588c1039a50741f88f9b0776072a44ac33504e21c94b8a967d112a0b7a835c0830636216a573c06b0b8206dc0818abf85763e9254cc16d00ca13b48238ec5153241d455f8fab09ee13fc8358fad1f6e3e84046833501b92afe0b884ed08e201940b89047153206dc55f8faf1d8a47dc7db84fb0a023eb47d9808d15ce52b414b8fa0957f13c427784f309ea3eac7d68fb31f6e0234a6a9437157e3e9254cd0471d8a05c454c8faf09e213bc27a8fab1f5a3edca6a91f78dc243c254cd0471d8a13b40b8816d23763eac27e8a991f6546ee7ec846b100210d41c790f185523e82823c1a5208d2b9e0b890f11f662b9c03584ed0a3205c40b691bb153206da8ddc0652b1e41aa878c4fd15cd41ee18983191f4a4fc47d15047834241ec8238faea18b10d4953507b82e241ea83ac17120ea06dc0808faf20f713c42778fab20ef4b747d65075ab1e040c27884ef09ea3e947d58fad1f6e2afca6a5047a08e04040db5047a08e06da835c4ed09ee13fc7d68fb7011a037419582a51f49411e0b8816d00ca13b474c8fab09ee13fc7d68fb7011a0374821c33506563e84804c2a31f493f8e15d82c11f4a5b9c7da4fbb885e5602475c8eb08ea3ea4a458fa5055e3d263538f9e91d703c4213806109de02140318fbb1f4a13647a488eb11f6216c0ff820103fa07ec7d38fb31f323e6c08c8fe313de3f9e7d881a527993f8e04484ef0f121e447db92d72af61c442544fdd87223e827ddd48b1f52109c2778fbb08ba23547e8c8e92de53eee07f86b5270a4ad47cf801d053a5b947d04f63843e05e27a4c4ef084e235c22e8f1f8d6a0abc7cf9385018e56dc5754e9b810a11fc7da84751f52522c7d284d915be3e7407884f100c2080442b8e9a89b30c3c1888313062e3e8c7d084d91f6d3a6e56f8f9d0cba080423a8fa929163e9402580f110fa01e46e5c17b1a83104411a4cb185623e92564c4fd15923eca606d677154d27fe4ff8aeb85463e824ffc52b1f6e0cd436895b70d9b0abc7cf452b95d61b347cc852b1f4a5bbc0bd82a31f4206b47d884ff01fa52247d484772cee236446b92e511f6018c0b181652b0607e4104820b01123e9c7d9833314a203747d7850d13fe03ca295caeb09fe522c7d497411f6211dcb3b88d911b6235c972888d11f65bbc0bd852b1f420c8435e8291001e058a295d48b1f5203f4b3681651f3607e40598209041602249f48fa71f66105428685072df63eb47d787890a552e1610996ea964751e47d24b21952e3e82575c5892e823ec42c78f99042203f40d0943502f12b7e240847d08ea3b147d892cd1f51225630a96ae859b0c7416688950ecd2b6e192839115be2b6c7cc4adf90da247c1c88f99071657144008271065a03140fc8403042608841ae907f1f3a3eccd2d868f1f6e1f8c2808adf1f5e197432185890b222b9e96e8faa95bf1844a284adb95b20d5416b94e50432084c7cd8f9d03064dd256cc4151f3a) (q (ReplayFast.packedGroup 6 0xc7c7d380bd017202dc0858031003600a41dd98c3079a3e6c103887110e623b425496f30e223ea4b818f9f04c6005401d948b1d892ac61908fb700da142483d46598cb2125ca418dd693fb1c547d149f386de617cc36494f80ba017c7ee8f98863713d427f84fb1f5e3eac7d6808d12ad004618d8fa2800f082402e80ed0302001c9ad8845108e4dc443289fd02be1624004801125723edc4f98fab09e2253c83586b515614d6e0769a991f5210bc03884810932125c7d58fb51f625b9c36b859b08dd001e104805d01da000400380030076057c7cf886d10ce570446e86b5129e3eac3708fb7257313d4191885aa567040c47c8358a55b041c95a92ad284a3e82956c107256a007c9c38f9f266a50047d592a995923e627e8c32b27493e568358fa29d3303a40ca8070952f13fc030831d01062a5c106820b04023e9c7cc8f9d139e0ca424084ff1d32040c076806d2dd60d740d187891f62163432c92b308c13a6635e8fdc952f020c18e84ff152e0184076885f111a54344bb8fa0952f0184076886111ba215c422848100da1ad44a795d308c2001c7cc858900e205ec0bc8371023a55f24e7c40701da10547ce820126c23e522d5c32706b214342d58fad27b6235447488f9251a3e8a4bdc61932fd23e617b93ca901b0c74d0245ab8d6a16ac762880d2a1a3e82406c9ff0b5701b42958f9d28ae23ac7d6850d27d24cc47d0832b0b551b262958f9d11d63eb4286808d00da3c7c7d280ff27d21e9c7d085ab8d7a3eda159d38505663e7a266d3e9042e3e82153c1010a0e01b41538fa528ae4fa4a138fa088b7139422d42a7a70e1b32150c52b0542007c21484310b563ed403b810125520a9c26681b080ef007c03b8fa50a563e7407784311f5a10a47d48faf141613bc3648fb10cbe12242948fd111f11b26abb86d715d516ae150801f257225d2266c5b11d310a9e33589cf255a1d2c31684e8854314442958f9d33de11ac2c4859f0b623ec47cc82a11f421b8436b8fb71f6a008415384cd0b563eba266c4f509990a9e036830f062e0a9a2d5c10110864e14c8d44cd83fa0174076865f0f1a1254a08852e8543144423585b11f3216ac2c499ef00c6509c7d782a101da085c7da86c90d9e3edc1908a4b1f36509404499d0854f4cc47d242a1a84e3ebc27a8fb72de23ed410bc2a1054e3e7ca058fa483f32234b32416f881a08d2036d35b1f5e01b42778fad09e63ecc4bd8fab02de658c7d8416fa6b63ebc03684f31f6608847d3821f1f3208547ce821b2b0603b432f8185081a4fca036d35b1f5e03b44068f9d2c463b140b78fa7043a3e640c182211f66197410c958300da3e849f98411152e3e920b7d35b1f5e03b40b796231d8a085c4068f9d12f63eac0368fa100be07e406c80c5063e02fc44184cd1f32087c7d9865d081a08d40bd94770b4e59b42355477abf63ec2266c06d1f424d6c7d780ed063e25ec7d5800f0b12133210bd35b1f5e03b44bd8fab00da3e8406c8085010202dc7d68f9b0862085c10c8f991f4e003c2c4846a94af169c7cc480d80da3e8440689fe81db03b4078958482df1ad4b118ec50a563e744bd8fab00da3e8406c80c508da11c4a9d801f086616247d69373010a05ec0b78f9914ae3e9c10c82210c4d25ee0368fa112f627fe1548ec492f725ec7cc89ff034a51da4ffd35b1f5e25ec7cc82111f3a087c7d9865d1f6219fc4ff847d0b1a2d8c0b78dc893ff3ec44bd95fb1f3125ee9ad8faf09e201b47d081f912f63e7407889ff0b223ecc110821b1f4e3e6cac1831f01024dfc0bd818128ee3b124ffd35b1f5e25ec7ce80f109e227fc7d382191f3659cc0c18a4aace701b47d083131f4a4d6c7d7897b1f3a13c407893f51d8a01b459049ffa6b63ebc4bd8f9d09e203c49fa8ec5018a27fa4bdd35b1f5e13c40368fa1101a083c10a82131d8a3e6c7d98fa701da16444bd566d803e4dca9add6231d8a4e1c7cf806d26b558961528fa0ac4701b487855ddab720b92ac4c0d9018a1512075c0ef01d656167ce852b1d8951de062807aa7f31b5c14c4b23830e3b12553c1831f3927fe5a289fe899b036406296dd256901b6553806d099a3e64062816d26e601247cf82b7055e3ed4a008fa4954f03140bd8aa71d8a4dcc0248f9f055e2c8a553d5dd099b1334762818700d9294643688dd08c1133626686b5018a4fe436886d71f6e3eaca3b84ff018a52247d4852b1f3a56147d793871f3e29445538fa6ab0b13fc21180f108ea562422e8fa711b2086411092e52b06277c7d953f9852a2b6e7da940512eb0af47d244cd818a035c9fc417389fe3eda036c0d71d8a01b4adb93ca80db56047da8ec50d6a1b4436b86d51f6e3eac27f806d1f3208447ce80e9293a3ea406880cb052a0ad41c781731f763e7a036d5811f6a1b447db86d71f5613fc36586d51d8a01b47d982152b0a3e72036cfab0b223edc35a81f901b203140b2886d25ca2374b3f89752ba6118c7d78fad00da11ec210800d00224dfc7d48323062e0c742668fa71f4a3e8c25d83ff15b665fab02d2e702c957ee10881971f3957767cc821103263e72ae9c59108c156167629585279556260fc832309fe56242c88fb304363e6cac1808126fd56262729381010600347d184630d6a5712ac2d5811f6a3b1407480d72ce256dc7d586b50da23edc27f949d0d4e) (ReplayFast.packedGroup 6 0x42c01186bd10de216c9bf88d7111205ec15182911f4a004c131940d08ba3e7c7d7848125ea3b1217cc00b1f6606fc7cd86e305f23e94063811f1f4202d47cc80110216006c9bf817b054a541a17cc11f1f4200147d580b51f320174008832b064a3edc7d186bd01064d94b32411f80163ecc05a8f9900ba004408f832d06660c9c19a8fa31f4e3e947db8083041203ac43088ed02b9058e0bd80791d8905760df8f9b000a3eac30d928d1f59047e08f8869000a3eac05a8f9902161a7c762848105f21ad423088d925ca061c0b1411f90d2002c7d981bf1f3600147d580b51f320044017811f02ba1a7c762861b1f5a1b7c41d411f823e3b1434fc1bf1f360484018801b004600a4017829933a21b2c56d411f816a3e640058fb3040a06fc7cd8121023e0044085886f26f607f41048f9d1f4e0724307946b072632c441487e30d3e3e7a438c5152b6921be0058fb3037e1b8c7cd486980163ecc10281bf1f3602d47cc80110216008c014806d1f5e52b42838f9d01ba07f40808ec50302186c7d6808526f51c9e3538fb48dc7021418fc61b1f590816011802900da037c07680dd0a0e3eba005c00b1f420c7c19980b51f32082c0028fab0b2206fc7cd8121023e004408582052542020c0428fa31f5a0f3483f872707261f8a102c02f04090c7e0058fa1005e0c7c0758fa5064e081610286df8d6a0a6218fcfa7000a3eac08580b51f32277c433800b1f42082c2c881bf1f36047c02e8011254241ac7d1832d0a163edca87882d15a9002e1518fa5000a3eac18f8fb70d7a1b7c05a8f9904161644008810b040a002c95046df800a3eac05a8f9902160c947d186df13bd0c7e1518fa5016a3e6410580051f561644008810b06560c7c950850b837e3e6c0178083010a3e8c2858fac8d071c94820450b8e4a07241724205800a3eac05a8f990216008c014806d01be03b406e8faf0a0e140c7d994ab1f5906fe0dc80b506e202da002c0050a223ecc05a8f9909da082c2828faf01da042c008850b1f5a02149bf817b0192006c9b98b22800b006c0028faf037e4aac76241bf837e3e94018846d054a3e8436b82bf1f6906fe0028faf006211b42358023005201b4102810712ae3f449f78682800b00c423686b508d602d47cc801101da21a47d9859f1f6221c4762886f0dc6564c24b8fa510d64b940df888d10923e840388005052121c629582a1030a3e72437c03108d621a47d9859f016a1b8c972959310921c8cb12486981da00c423686b508d615642c480b51f320044085820b09e64a84040800b1f363e8408f80148e4703acd4c82bf1f5229a47da41bf805e01b41028327037d1b8e05a8f99021616242cf959302c5081605a8f99021600c4102832706520c947d08fa71f4611ac23685890d6a598c36fc8692cc9081605a8f990022042c0188023005201b406e89572662037c0818faf1d8a3e740c081fd02be4dfc9728081000221247cd8071023e048424c92e31f6906fe18d8fb70dc20a6205ac0b5037e410c7db41bf816a1b7c7d28325064e3e8c7d081bf110e081435a9664840b06fc44380b50dbe3e941938fa1064a3e8c10289771f55081605a80db282906fe08c8f9b016a1b7c7d283291f4e0c947d183c1040a042c43781be8dbf2acc05a80c700364ad2102c0b501b604647cd8023005207ec1028f9d1f4e14acad483331d8a58947d246438a1a3eb22d9cf9d0a5627fa213cfa5054a3b1218fc023005201b406f80ed01ba14247d740b5816a0c3e7d0811b853a0a8c1548f9f1f4a502c76240b582323e6c040811d02360044036839702d20e443f18fa7040a0c3c7d5806105f202d43478fb7063e41fc27f8fa3084e217c461941d080e102c2068fa52dd63e72213c01b01be4dcc7f18ec4861f046c08e83970fc600bc36d8298802b1b6c37187e2802300447db801506e20c3c2ae80b4861f005418782f9805e0a62008c011002a0c3c017875506460c7418b8fa71f463e94213829929461d043a382f907ee0b72213c011063a3e8c39383231f4e00541b883930aba1f8a091c75529f5004600a80111f6e0c747d1907f06463e9c1e680310052008c00d98c3072202de2ae81228023042c05b85090a2614542878faf1f563ecc7d6842700223e642c889df25ce28e2008c015023204741cb83911f4e5f44008442789023a6c762431f86e204641c883d2816f00541878029005e01b405b82e51f460c447d293311d8a0a64189c6d1040f0b047da40b780520c3c01180150062006cc61855d0f0e02d636c86de802b0c3c0118029005e01b47d0832106260c647db8fa51f46005405a82df27da1e0a05acfa106323e8c18f8fa7016a0f3401880290046006cc61801506423edc0178723016e3ecc10385592f4a16cc09142078aba50d205bcfa106323e8c1908fb70e4a3eb4388831f1f4e02d41e68f9b07760c4c7d28029002a008cad48f9d15623ebc05e80bb021600c432e820710e623b448f84a90c86109c2c498911f5502d67d083131f4a01b4014830f002a0c7c7d3802301ba0c647d1802f261e0d34a72401580463e845588faf06323e8c1898fa5063e3e9c1908fb7016a0c3c085802f00da14547d9801528d6101417283711f3a101c391865d338a0e54be28f98802b0c847db850f1f5a144c7d584270a2a3ecc0118ab11f5e0c647d183131f4a))) (q (ReplayFast.packedGroup 6 0x20b4106885f11860fd210bc069042e0372131c6b500da02d47db86bd1f5614144ab8217805a11b20cbc6b5001a54347624161801a5602075c273053101de95a957913d900360068077019203ac7d2816100ee00347da82172af23e820b0d40b2912646a075c077019200341598fb480ef00347da8975001a3ed4010806d01fe1332006c2911f5e03b42958f9d032e3e640fe805d054e3e9426c80eb1f6e00347d586cf2de254ec00f80771f5a01e47d995af0cba21f46e5400d8a563e740cb8f9903060a447d7852b1f3a23ac7d681971f3200342c88fb302c2020455b41618a563e740cb8f9905223ebc07682a71f4a136427881fd00ba216c46b816104c64e847d0829b1f3d05861538fa509b2065c7cc805d0a563e740fe82911f5e03b4278885710fa00342c88fb30b1203ac7db88eb1f5a143c0368dcb0cae1952006c52b1f3a065c7cc82911f5e03b41538fa509b213c49c082a71f4a13640cb8f9905223ebc278852b1f3a07f407684e501d63edc4758fad0a1e020c004800d1f46058422d846306621c9443384750d6a1e044408fa90d9259d47d9865d1b95081e27881fd030a11f42c782a1001a26fa075c2a71f4a13641488faf01da14ac7ce81971f3207f402e84f50f2203ac7d582071f6206144f7858f2821081e7d582911f5e081c57542a1830a11f418940eb85223ebc27a82a71f4a1364076852b1f3a065c7cc81fd00ba060c20882a11f661974075887d10ae00249f942a781fe502c95a8f9f003e0a9c9cd8faa854f4aa40cbc1971f5e0a469c38f9f255a2a52075c0eb1a81065e148852b1f3a065c10081fb1f663e6c2d88fab11d60c7a148c00500da05e41538faf0a560a447d58f9d11d63eb417c8197832e109c7d242f99f3a08040fd82f8854f0a447d59047034a3ec40bd852b1f3a0a9c7d982010cb616342138fa501d6104411a888111ae3032213d40116410a460bd852b1f3a0a847d9820105223b847d74291832e3e9407f939c832f109c26c83390a563e74076851905223eac208819702f6069415082351f6619fc43e817125ba3eb4ad7894f082e29520cbcf9d01da1464002806d02f2169c2d88fb11f6619fc0cb84f31352269444544278a563e74002865d0cbe3f9c7d94291852206949d086cc85232bac2958f9d11d60a447d6431383fa163c22d42918a5602340318005055e3e7c1348049006a01e421b877f0361081e2958f9d11d63eb414881a51f32081c46b83131f4a109c7d48f1f0659109e03180050096470413486cc865b13c423a93d68627502c5648f9e840f0a440d28f990a563e744758fad011a0184036820706263e94998940b2af23e7c35a8b4515b23e9a189c8810a563e740d28f9903fa13c403080ed062e372c42d865d01020be655b8fb2852314ac7ce88eb1f5a13c4a3c807b2cea01e41318fa5018e03247d4801d003e236c46b83170f2211d414c891d11f603cc35a8ac484c713c403d967500f2031c7d4801d08ea108c14c86b508b90816105820d289907e6a8695770a223e940fc84730b1216c42d78f992b261c8c42288650409081e0768333065a0cd47d38fa31f6e082404192b8840b0a64199816504123e9a0fcd5771f62125c0768033084210a42188fa91f5a13bcae299811f463edc3c884a482cf064c074805b000a01b40b38fa5064e41d418d81bf9f6e0b0415a8fb51f3e1b44ae0416786722afa01dc03b1d323e7415881031f49057634486b0816b02d47d28fb502ba0404559416388525bc20aec5091f4a2bac036811f866a1b44b2a40b59f6a02d495686d121e23b12085c5410c66151205ac5091f6a1e942de4013864e0e447cc818700263eac14c86b500da0c4c7db831b293a03b40748faf1f3a10549e9820680270c9c9fc8fb5280a5602008c329082a4c7a007c3270f624f94bdd400b9d8a003c008806d00160cac9fe4011800a00ac00c802d011a00847d68fb509ee3eac3678a42801f019c878400b95663e92002c0051f5606fc7cd800b09fa13dc18f8fb2801706fc7cd80b51f3200440858023005201b40058fb3002605740078fb70a16145406e811f1f5e563ca0681011f3a3e9476281812da9047e0078fb7023e3e840058fb3004600a40b18f9d0a5650dc213416382ba003c7db850b00163ecc1028013000a3eac05a8f990022042c00d81fd27ea058c9be400f80163ecc0ae8205002606fc7cd80051f5602d47cc80110216006c011802900da059c7d2940d1f5e003c7ce81fd27ea3b1499880ff0a1a4dcc7d6817b010a4df2007c15d00163ecc01181bf1f36059c7d2940d1f5e004c05a8f99023e3e841028011000a3eac35e800f1f4e00a429595a5082a040c56f8ec50a1a58441ae95b3053e3eb43c488db1f3e247417b89fd0ecd059e08f8aea82bb004c08f8fa1000a3eac05a8f990022059c0ae8fb70d7a003c7d383292011059e009811f1f4200147d580b51f32042c05980eb1f4a0cac19281671f6e3e8c43586bd03f1057600980b51f320044085833706623e9c7d1820927ed004e08f8fa100163ecc0028fab002603ac1028fa506560c947db8fa30d7a5994376815c802702d47cc811f1f42004c0fe85b2802700147d580b51f32163c7d8858900163ecc008810b05f2004c7db850b10e22a9c9bf401385f2047c7d0800b1f6606fc7cd80051f5602d47cc805d0022) (q (ReplayFast.packedGroup 6 0x5b4c3428938842f035c14c420f90020e741cd86cb2c9e58ca102ca63091a3de20fcc7fd2d1e4d04c1c839d08325b9ccd39632837f0eac6174199841e096205fc067017d06561638a4e83231534b4c418b8bde54220c0c3eb0e7e37d20bfc73531c1047e1b6811e82e71d44358416f8c7261ca0b3c2c9241d05861ee8cb8823f53ccc26900d31ed046e3a382d70e5d04260a698552a3503ee2589458816b02a406380fb26160b7a038c7df0fae0e6a036c73d0eae1a1444b405b82fe062c0cc8190807b0cdcad3403b8076482c17691ca80770bbc17591c280271344a98801f3035003e078945e801b0c9c13495c106b2617402b800ba68a0a2a003c051238100163be87850a1e1cba000c00d1d8a43c4000800d1d8a00147d38315064606fc7d24005801a3b1400293ca8003002c7d2800d1d8a0a947d0800b1f4a00040068ec5000e2aba005c001001e003476281071f5e43c40058fab001a3b1427984f51f663edc37081f88017003427884ff09fa3ebc7db800b1f65001e134800f018e00347628299000e3e9415f8fb52ce21b440b98faa800f003c063806d020e0c6c7d78fb709e21b847d54005801e031c13482991002030c060800d1d8a00141c58fbb05763ea40098fa48003003c06180c1001a3b14002800102363e841c5839305760ad47d28f9f04d202fc0098fa880033e9c05a8fa1000e00047d4800501063e8c13880851f5a003c0618a931f3e003415a8ec48003001c004800100763e64104800f01be0034762803d1f4a041c0818faf1f3a12340c0936900e1001e01d8f990412003c06f800d1d8a016c42b885b10fa219c003803b1f32082400780df001a3b1402d800500da3ebcac781071f3a3e94979840f29423e6c8fb8a4c800f00347628007157d02fe1348fba800f003c06f800d1d8a016c01d8f990412216c433800500da040ca868f9d1002060497980071f360db47a4936a816b00ec146839880770c3c01d88bd001e047c0818f9d001a3b141c894f11f4e103405a83bb07e20c8c0df40b5801a3b14007811f02063e741c88fa702ce3e8cacf93ca8077003c08f81071f5e040c7ce80b500763ec42d18fb30cba046c7d0887d01be00347628391032653c40b78fa6807702d4007800d1d8a047c08d8fa12a1a1ffc42281031f3a041c7d780df018603040028497032a00ecd4c8f9f1f5209a41c78fba816b00347628abf001a3b1405a8fa7072243c205ac00f02063e740838faf016a3eac002806d02f22a640bd80df001a3b1402d81ff017e3e8414f8f9f02121ad435e86bb1f6e3ed43d386a71f522334d4c8fad108e5c547ca4109801e037c0068ec5053e3e7ca4e82ad0e4e3ea205fc00f02063e740ff80b51f56003476281071f5e1204002806d02f22a640bd80df00b6543435a840d293a212c7d48fad0b26225442288471f6e22f496692b8816b0014036817902f6003c064800d1d8a02fc05a943102c20424466907682c3003c064800d23763b1205fc0bf023f00f47d240bf801a00140368179001e040c0db40b5834605e2007c00f007b0034559400f801a3b147d281611f6a003c08d8fa10dae5432007c30f017e058401e80b51f6e003c006806d00ce0c9cb2a93e927de24d4ab28089011a3e8c7cd8fad0e2a29041e08fa7072210540d7866f135d02fe0b08fb5007a1ec408d969d1f4100f6007806d017e3e8c045803c817f0b1405f8fad1f5600347628faf0902003c0b08fb500da046c7d096e7023e4fa4398887f1f6d065e444966481db0c94aa340bf801e01b4046803da7d20c3a007cfab007a05847da80db01da209c0cb800f042e4f4c1ae8fb71f5e1e2405f8fa10e0e274205fc2e709da0034762829f1f3e0bdc7d18a9704ca02fa007c30f032e0d3c4138161007a13b406d80d5019e3ed40068ec500da27443688fb704c63ebc9fe85031f663eb410282911f3a4acc20a8fa31f4e0c7438a882d0eda23140074291801a3b140748193293a3ea426b86290a79098e0cb81611f6a003476285ab1f662a5c47c8fa2832f058406d8fb506b20034762811b1f424f2c07ac7072b8103b60b080db1f6a003476280ed28a60d6415a82a91f3e3e84baf95c081db0034762882906024f2a05fc2cd1f661c54321403d832e3e8435a81611f6a02fc10b8fb70d7a3eaca9d803d1f5e1ec4ad092b10a0a0d5c0859490807b02fc0cb8fa1001a3b1401e832506aa0bdc14f8f9e807b03b40b08fb5017e085c7db81971f421af47d586b52a763eb427d8085064200347628fa304ca1c5401e8fa908524abc23799ef01b658447d996ed05ce1cb4406865911263ec4b358a56807b1c5428c84fb007a123450580f4842f1e9ccbd40bf832e3e8435a81611f6a098c3c487a70f620d2c1a78fb71f5e0c8435e8fab01da01b418d8407001a3b1402d82172a7614447d68fb3010a273c7d3882d041a02fc43088c1118e0fcc3b489c507761c44d118fa284c7065c7d086b502c23ed4131945306b23edc06d83250d7a3e8c7d592af1f5211b4a9d93df08423eb41488faf2b42042c3a784e8852313ec0068ec501da12349f084a484c7065c7d083470d6a003476282631f561af47db829f1f3e0bdc2de877d0a1e4f7a131c1610d6a065c7d082631f5e01b4a9d82170a220a442898fb685233ecc7d684ef010a03b4203800d1d8a016c19089cf1f4e) (ReplayFast.packedGroup 6 0x240c48f87e72e1604a449c85630ad230ec2a4843d0ea6188427581b9011e077249fc6330b821f9c1bd8d272e16152ca308bc70252158c4828939127b4b0c61d493987d61cf44b8493586f623b4693491f978e23e6126996491db147c67148eb8b820dec69385fd0be6338c6948d0d0dfe5e1cc9148cd8a1200f2463c54b1a191996332874f19e5199639988ef12fa248c41b883f0a42231cac585c10cc9231e290873311de25f41158b3b1a56231c207909b2a65231ebb888331a3e34342fa98a48ccb148433288c7314a347cbb88d2a918f1ccc695882d0ffa62241f848c58b8217d4ac5822b1675230e4448970918318c4b9b48bd80de127a45dc7052c8922d631997cc912f338c21f8d290fca5c2cb218895aa7a2f1a449d5ff11dd081610292648a6f30ec39e8d2730ba347c39995ff19c6201450d8a1f3232271c136935929721f743eb9a97290e013c02996d91a021774b298963125218b427594710a3214dccef8d170c1217fc330863d2c9922363828ce2911330ec1ee83eb197a090c5e348878e7a63f243fcef70a8219e2439c7352b2d21c63f0836d06de072cba8486f825a077a434d7fb10c30eb41d98cd090bf217c73d875f1d01217e3ac875b1cf1212e73f8e870eae3a12422c7ff0b7520ee89d814126891b06342875f0d81194e3298a2e906b0fac048929905e92086347869305c9207e397872906621e123e2d60b0f2d1efe3df85d116f11efe3df85d50bc236ea3dfcb5f0b8e2d823ded317170e36f45bd85d31c410bbe1778a3f1f7d1dcea5c9712837f01542bd92fb02a90426a3181bf18f21ef462a877302111e861b183db06fd04269a085c1185e1e842f685f70ade31bcc298c4507b631b431f87f5102e0424c1181093286106a3d0cc2f024a1e820fcc36d07ee07e4a0147a198d61e841d58b1e8f435a5c99d8c6f297e31b23b9d3412d1e31e40df87fd28c627ac4f487330ee631a4aa68c750e6a54143588c73116a015422399a10f411ef6a318c2f0f7e1ef23e0c1c530c91efe63c87fd10225a5c63781250bf617d43d08c6b18da0db4aa983ef18891ef61d38b1e837f06fc63c87df26821e86b4b8c6f0ffa04942fd85f5033e31ac6368a6f073906fea3181bf163d1c5e1ce839f066603aa2a9c7490d590576cac8382821304243f487a0821304243a187e9185e1f9c63589eb13d205342a98381336211240ae45538fd230bc3f38c6b13d227ac08485530d121f94c288c768aa71d0c3f085510aa64a940ae8575070d042663988450fd230bc3f38c6b0fca31dc315854f106a06e438b84a129b2042462287c107da1ff41b2839d1236524a084c7e718d618ac63988450a9e20d438b84a129b21efc63a863d13d227ac3f28c770fd230bca0d8c69103e1ef4084836703920714a4280b10fc61fe463c8c710efa1bdc74b84c126111f0631e88450f821ef441083c5117626144178c788f7f1f9cc2d8c6a8e2f1f9c635862b0e2e534c63a471798e62114410881f0f7e1c5c49f88bb0f821f9463b87e718d61fa4617862b283624f4494883b058a153c41a81b918f2207c3df88450e2e24fc45d87e9185e1f9463b87c110421f141f694c9188a68b462a87fd0599211663c87e518ee1d64aa68c74906b31cc3f28c770fce31ac3f48c2f2836207c3df88350c4a248c2509856907727ac4f4854f106a06e41e38c4502120724a429852906b153c13086250c7a649425998b9346615fc0a581450b8217dc5d38b1f26a631ba406c75b0e451e869a28c2e8ee71cec3868c748edb0d94c9c476987ee0db4a8047678e86057218dc17126b20c6ccd09a428e6318b4b264727925e518a392c0710dcd12966f88ddd0b9a374a218c4a508611bb62d196328dbf1b7c110862f03e61bb4044851510525f0c3a184568e474d7441a46df8dda18bc36f88290e861e82371c54b0fe2210236fc06900ce18bc19b85150dc6107c36f88011dc51bb619b82210c5e07cc0e284048dc7534ca1946df8f4620a2366c44f0e9e0a1c0528593038e0c2c9f8830c8d935de4d1546c58bc6146c3209302816b1a2407d874f02ba58f4135804f05f602d2361c7f72b7e1b0a35dd50106da0dc42aa964d2a2a18bca9d841b11a6189a34fc69f174a0f645d1469f87c60f745e746918fce54aa32ccf6b09823da2321d61922310bbe0478a3f21de0bbc87d45b3886a11aa2d8c01d005e05422d7c9730b5e04a40968b388b5f2df40938cfe8b5703dc05745938c5a13aa295c4fd0b22118a285c0fd2c8d128e27c84a2809b07cc02681f083eb014c02781f489ef0304065825c89e7045cbb444e586ca68fcca344d98e9a47b2268c43508dd13362ae855b25491296155899488b71474a8b990288632654154829d1e69109e3a28a5e87eb1764a6543f3a90a1aba16bc74705ae0c2a1f8c5210f2d0f063a5929682330fdca01811907390eee3a6834f0f750e4e3b9943e86ab1134b6c4325a96a518a18fc69108ce1b9218dc053009206ca189c36526a10c3e1b2868732725fc217cc7e520c10ba63a9830c859b0d94a3193450832106c1cd80532b850b1e3188680857f147caf342b38252539a156c031003e053a095c2ad025204ac5e442ad981e049c681403b8076407480082e9201d0a9e1d58d1085430eb459e429ba5da1952148c7d90fc20e72138c34b0531099622c86c484c7)))) (q (q (ReplayFast.packedGroup 6 0x22349978cd1130624a40268cbd07b24f3c5e3897d116e088c1158b3b0be20d84d1681b903e2049409f95531a0107c631781f08be3023c68b86c519a209c4695858908122234997897f1222260c494804d2686047c9e78bc712ba17c404786c519a209c42c48d2b0812223499789831252013465e83d9268625fc488897d116e06e41e287d30b2e056c1ce87fd10d117c6047862f0c4a143432a821f073a1ff440086651a51047e2a4978b052101360478d17279e2f1c3178a1b143e0db42f8811f04860714111855b0aba01341eb82d500692236668840d0be224a44e788688ccb347c9a78ce28be3023c3318d16881321a44f68d2719a234acb858ce30be22cec2048d010bf6265457c4409811e345c29187e709aa53bcb498983087a1024c6b86652d7a347a362c6c504e222346948d270b1234ac0478d1719c6148cbe08d1f0efa55d499392bf0a0e031432a488d934a1b1604782711a2e34acb8589e913da223469487e50d8a198c11194d1111257fcbb388ef0de21d24ba746c58fca023c68b8d2b2e16248c492895d2c8a1bc43628889112522364f68cf30b12023c68b8ce313be618c59d89231252240c4469923316234024f6c08f1a2e27ae2e58ce293d318b4a1e49df811e345c2e7858919e6618c49489cf911a5a3a4e2c215053526fe46e832c935363a45e34985811e345c29189851306635c4ab4985811e4e5c68b488d8de2258cbc889a884e3023c68b8d0d04e219b459d982d1a5261ec4468cd10cda2cec4c28d0d1a5626fc0478d171a564d344c18929279e22524dfc3ed07de54041b68cbc911b19b459d8271130a34340478d171a565c2c99d8d290d8a22244df888d29964a54399973c937f4cec694808f1a2e146444693028d8b3c341dd87550a325a42336c2711a1a5aac3364271930a343469586c504e226a63868d2884e3338c68f86f1011e345c69585e3269e4a544bc89630eaa0fb4494986319e64c0c570827119a20fbc1158803197a2cec1b694fe84e314643a5808f1a2e1edca9e8bc7044e2cec9ab8271333d1c2e2d183988d8b1bc43c4808f1a2e286450e86b50e16338c69485e32c8a258c4948979252a0c8c98186c50cc6597c8224985930a34321f8c73b07e126164c289a51a5124fe3439685127e1b924d2cd27011e5e2468b4985a67626124cac08f1a2e1bc43848ce31a3e0d0c29197bf0eb64c1c3ce49859a4e023c68b8d2b1676261468f97bf130624a4671852331c526163fd8709130a167c96849858d0e1c24b4297b9127f0cd449f466d876e34a22dbd33b1675047614a827a811f21846949697167617c44308d292d2e2cec2db808f2682583c33685f7023a054c3379479083d16de4308d290b6e255ebe08d1e8be30ec466845b79a5616dc31a88611a52023c31e837b1a4e5efc4bf891112ae146434085c10bee17c46808d0d1462338a4abc37b1a4e023c31e8d2b0fe61d6c37b9503261116de4308d290ffa023c33685b68ddb1f9ca7345b790c22044694411d823a1bb443085b68ddb18d44308d29011e19b42fe86ed279a04440f8411d978e2184694808f043e06ec6808d0d0a96056c31e9697167605e409485c906e20474af88901121a165c3fb957d1a3d21864ab8805011e21842e0866d134a21a2430c80510d2023c4308d0d0c9e193469587ed0fca18f450d8a1f04a623ac5e389851436287c20d841f07da6a5497583eb187523ae31a955d29ed21864758d010b8e265443089a59a56023c31e837b31a64ebc4bc48eb91d62656129886091d717e40479631027e04cc0a18995036a087c3188d2b011e18f41bd8d271436287c34085190a9e54fc43896f911d52656b1881430bf218c4955868092eb04fc0db4973ac4220224a6c635263924fe28a8782927b1a1ca8248df88162532047c08f12e634a2047c9750b825c2c2fb85f11a023434671854b011e26144188cf3087e57245f4955b310120c63a79296856720c4983879a83bb1f9c159408f92ea338c2f88d0d0bee34042e081dd1676023c49e898511bd24f61bd8d270e0634ac3fa89491296251c48188e12526648c4bb8cf3106218cc1f694f711da24fa46fc37b1a4e25d467187030be234342fb8d010b82077459d808f1a5626543cf88df1206648c6798633067e24f24cac9770f2d26161bd8d270e764d2c3198cf292ef1d543ad8d1f00de62ac24f49758b6e25ce0ee8957876e2cea49ac635354916de9a08d2883bb18a40ee8cf3126a34342f986790cf614c412985b7314a21a249fd70b12ad24d6314808f06f6349cb8596971a5224d44ad8961107e24fc668825311823404c69894f12af4d2c778494f90464c9420f493fad2e101c43449359a561fd41bd8d2719c61744bea491fafaa338a475cd1f269662720eec1dd2d2e21a20eec62904a6230433d88eb1a01023e1bd8d2703ba146404788f9123e094c5f4837b1a4e34ac33c85c10bfa17e46718d292ee61bfc9a59766923f14641bd8d2703ba19f247cc2472c95023e28c8b3b011e340431886790cfa17dc69488f9011e3404318837b1a4e146433c8ce30a3e33cc47685c11a5617dc69486ff0bd634343fa970b351d23b65e383eb1279023e28c837b1a4e023c33c81dd8c6623b4679408f967614641bd8d271a56170449a8cf30c6619f4111893f1a1a17c46948ce30fda5f544ad895d10ea) (q (ReplayFast.packedGroup 6 0x23c68b81c719e603bc28e8ce281df03bc67141df8c7e5a4a077c20f01de34040478d17038e33cc21f81df10261fec69594ef1a19077e04981c719e603bc68081df0fce013466886f10e1a349c39d986e841f338c0778d01038e33cc1078bc7224e024c0e38cf301de34040ef843f0fce023c68b804d19a2231446395c8841f10fc0478d170126013466882290cce248c48199230ad2343409485f51675077e21f808f1a2e0134668881d0f965d24c8a85610942240c49198630cce18f41149739178d03be0e38cf30126023c68b804d19a2077c69385210a7a03bcba48ebd0bf62cec1158e9f04b6090c0f8c75128e903be0ef808f038e14f46718d1719e6349c290873b0126013466880ef1d765e9cbb589a91675077e3fe95e901df17ec07741dba546090a0e3d4610126023c68b804d19a22f1c114954d1a4e071c67185230cce249c41f81db1876426c94741db8e9e2f1c0498a1b143e076c0ef844b2d326adc77c87dd2cba4a420efc08f009a096c59d8cd11a2e2f1c1148d0102a604a484441db811e345c0268cd1012608a467185230cce2494470892312062cec0ed8d0d0bda340409485632a861f1c0dc862d2a9618f433641db811e345c67185230e9e2cec04985890c02112cb5e8d1f08b21bd445e41c7838e4cec68641c7aa9a349c0268cd1011e345c5e3822901265a3c3848ce31a3e148c33389212526635c69540ef809a33441d88b3a812727b4a948d0c809b338c0ed8d271a56024c694808f1a2e0134686863f0fea4c12049c04d1a1a34ac0478d170c7e076c693898519c5013620481c7178e518467980931a5234ac077863d04e20132077d70b19e6024c6948665011e345c0ed8d270a421cec0e38bc7334a1284c0497e919c634043f3843f126258d422d88f5044625444a74093811e345c0ed8d270a421cec0e38bc7143228743f281df12b625844b1895d11ce20fc49486610cce18f4100970b1a56230c32082e731a60fc43cf99a50eba03bc2508ce310b224c4a70884f0882024a0efc1db0b5234aa0e3cd2b039a076c6938a1b143e205c0ef875b1a3e1ffc0e38cf30aaa18b4b3081f1041e14dcaa5861f1a5220ac41681b9095a1f94c69880912b6257449c8c3b078a5d0c343983d0b690f1645b8a1b143e1a1c3f1977906c2630c1e28cbc83e3076c69381df0eb6347c0f897c11a5114de0ed8d27011e345c1078d290fda5e22107c1db1a4e077c0478d172676199459d853719c6249429188e112ed071e0ed8d2703be1d6c68f81cd0d8a5d0c0e381f11a524cecb47836d07ee083ca0146c5811e345c0ed8d270a421cec25e81df0eb6347c40b86c51a524cec3328b3b0a7a089cac587091d811b163f298d32ecd077e0478d1703b6349c0ef933b1a521f940f886c519e61cec29099211a3e071cc438ce28d8b1fb40f887e5102e349c50d8a1f123e257449c8c3b0aaa18b430f84ad2c9a1a1c36445b58d9a63d20efc08f1a2e076c6938b3b0a6e248c4938921107e4a4c2da8d290cca0fc467981df04e31fcc4ab41df90ea023c68b8227105e18f4316954b04e206e40ef812502522ad4680466583b6349c2dbc70319c516d6492895d0b53349c3f6891e8a6f023c68b8b3b044e076c69397bd0ccd076e29b8755011e345c695970b2a7a2f1c0ed954d1a521f940f889e919e6338c2f1851d314234342d48c3b2fe6225c1138d0121aa2cea2d4d54d1a52338c29b87551a56023c68b89e919e61474c508d0d0aaa178c0f885b509b2640c6809523124a10fc22a88e10e0a127229bc7490a6e14642d487b68a6f14dc3788d2b0b6e347c3f9870d1a52023c68b8ce30bc620244b1892903b61f94bb381f12a7a2f1c98186670c7e089c2da8d0d16761cc4aff45a98a6e1bc40478d171a56076c3868d290fca338c2f19767069e27a4aff45379a5616dc68f87f3011e345cb85874903b6286c50f8f0d0f6a1eccb47834b1a521bec2f88665297216a44e385370fba52141fa94cb00a6494c68045a98e923c343da87b318765a3c69487e50b6e0d2c2f8866504da347c37d81f10a32023c68b8d2b2e1654f45e381db1436287c21e963b19e614cc2258ce3262a3404bef83ff29de4a141cc839b0b523432332c7490d66210c21845f18532570434686ac8b6f6174bf887070d0e200402b8f0d27861b9a204c40919c5076e04788892eaa076c68689ed011e222468b83ed1a5618fc41989831252198c2dac22329a1076e047888919c6076c26c8d0083b7076cc158d2883b710240ed895b117634aa0edc40903b616d467941db9206239c411808f1a2e147421f84cb0ad2076c44a45b5aa7a18b44764409811e345c2f185e50b6e34a20ebc75b0f89071e3ff81cd2e8634ac2aa81c70b7e16d435a8ce303ae10fc680868730c1075e67185c1011e345c29084bd1046162420489691262116c47881d7044e241459d85690bde3402204c789011e14f467185c1248a102468085ed1a521fb4c69833a881307342af92fb13c642ec09481d71676068c8ca41c7897a1024668808f1112155450d8a1f08d26024cd29ac30c3e5d0c0e38827352a107c20c83f9079a52ec1844409880e2fa41ec9599197909c604792c3111107c631e8d2b0fda01360478d1704e227ac04782710b12345c69586c50812223499789831252198c138808f1a2e34ac2c486c50812) (ReplayFast.packedGroup 6 0x13148174e73a32613147fc4e55a4ba12fc93c4cbd8e5232f2710c0891971080e27a805d0102080c087876126fe03c48ba4d4d8f921fd46c783c3878635326fac0cb2a4210126e5c4112f891dae27a83170f221daa22fd26b08be495a6ddc8030b764c643f08d169a8349943c892229a570cf41a18caa8107020c03f8085201534a694885849a4f108c6864d1fa14e432c858906d0002103c0e8870117d9345ec9894ec98db31b48be4d0d80c213fc9c64d019002338a679c8ed0b05338e1b2839c99a3441c86f865f2211323e0468c8f107532f683f830891fb27ac70b422f845e039c0788fb8845f215429488fb11fa235c441845d045e445c7e280e5224132e63f18cb78aba156c01a4cb18d0e5db2647c437347d190eb0c86431f8e1314896485590a2215446b88ff08ba14a4892865f21c506160fe818502bd31c6a5490a498df2a645e54c21b48e35d2117d22322ea456480b865f045d30166108737180913be27884f509de498a636c207244d31ae607858f081e488261dc2911089303e888858f246d303688394a920312fbe27a87910a5d294627f8a5097d723142c78a5097cb043c9f94073833a0444039817897a307549b5435b820610541ad4bcf8d122f1e50f881e977b5c4c4f186b097475a5c5f2933b17c62e945f08bdd177a2f9c9918beb0a462e8ca778bee974710f421f8ba2977b2ef4aa68bea977b5a5c5f2933b17c62e945f08bdd17de13544c198d6974b1ff4b144ba3b1162f7a5c5c4dd29612e1e5c383e107d22f7a5c3ccc707ca2ef25becd1b0f42353a5bdc3df07b62f2a5a2cb451ac92de62f485d117152d166f683a919c92cf640b881b1aad2cee59d81fb0406437259dcf0b21ad2cb6a0f8f0f03fa3bf2591cb2321d607ec86d4b23840607f48a84b218c5219f257cce731cd52bae94e9363073502de0e480b680ef4cd436b803300ee031c14c4ae1a95e51fa56fc08b2e650f2e10c83cb0ae52b6e06380db2ac500f620c841f049e00f2175d1bf1ffa0bac8e346978d2a1a5c476417fafb6530c0bf42d185a21efa517ca2f25a52b662ee85d918dd2b56031804730912b261ed8ba28b7315542dc4ac582562c540968b3c957f1fd4647476189ea1d823c7d27f0f1e48a255bc6290c92188a108c21d0422106c9e04ab58fc60e1408b8fba90b7020c188885a9567041c2a245cf8b1263146ed85cf16d52ac6413995a9097217c4254aafb18a2e346e885e51c99139e27396e309c12a9e156973e893b1e9c2bc41e58b8a4bf40f2849c95330e945f64a9786e2247a54ac5b30ddd29beb4c87dd2a0929a6387971e94c729a4531993b19f929a65978b370bae2cca531c5e50bb6336a52fc5210f3d062e2a6818b0bde222447684290afd295e421972294ab03f49c249c18a462702527c561087a1d9a526d06520c6103c82d4a47866e1012520c3b30686309251dc2992b8a0c9c18248e58e6a1cdc67a412791ca28ec60981271a0d28fe65b85dd196528c6018801f02ad28becf79318943f1deca5147018e022faa50ec2910666071a505c0cd3342282a50dccc317b604b46a54a19a5f6278a505c80326ce28da4ffc54d2a9d21be111886e93fb27f4d1e8129024e34124fecb83162e04b459f49f1844e2cb24f7cef112461f9c21f851d0bae1a4433381d52c7127b63f387e9199127ae3ac872293bf08a4b0949cfafee34b24dec9bd19a60eac5ab49bd874a0ec459e49a9818e6704d2f49a5876669124caccf51c360ea46b9498595ca5a824bfc5692bde1e824bbd5ef06fd234ed1b864711a619f24abc5a32926552a4a7c7db0fc257724a2d76507b60fa45eb48f597a223d45e149278982251248fd91f0c4923d65e883df197123c6d208d5c86771bfc19d48ed8266050c01a48cd84ba06ba117c1fb045d041608288cc90df0fa443746c18fe61b0226ac5c509a904661b88118918f13f4ae9420781e2081a462c18513e1230e07889ee917b1fd4c1d459588fe165245dc4ad3575225e39c96fc912b17d484940f389ea03ca38cc7410e3116d601785b48a17018c28547538ea64ca218fc7ff063d169617385a491270384cc7488d869e4eb2444c5ef275521d6194946a8dd71ffc37548598a1e26f2427c067148d134640284d090571d34d0447d38c66596a3dfc62b29b11d763a194548e63153485f4721a5f6665a366c063352d131e3f384c6883b1d3420e46c584d6695a336c555292919961b899c48c831d04cdb43498e9a0d222efc7490e4116de3f297668b6b006cceb45a98c5a679a29bd16d34e913463f68e54890b1efc2ef445b8d166262220c36f30d91026394872f0a265cc21ecc0f729610f16029933e84e307f40c18234845f038c117422b864e5692107c14f02a60154a9f420589f212fc32e96f3329e4af20edc6330d01071e3ec971c81df03bc531848508fa11dc7b540ef81de071c24884891eed071e92284971ecd03be102924681271f5c3ef84d0811f642c1fa404d811e0134434408f809a03bc5f4808f1112024c693874d2b9d024e0268cd101de0f6465e8be9011e345c69580931a02338c291862f038a071c6798439087e53bc686855530a5071e047804d19a203bc1ec8cbd03b62fa2049c08f1a2e5ef407781c70b6e208c049808f1a2e01346688661124e20fc1a1879e838f013466883d9197a2fa431e972881df))) (q (ReplayFast.packedGroup 6 0x2ec02e809b00924ad406395b727425c2435a817b01be502c52a885d04fa0bf4231844308ea0cb410588d911b6235c97288831072247447d815f035640f47f98e911d2610443c880f303fa08b41a2885b0301057e37886b502f60004384985d021a05f40af8ff904121e443b589791bd9110e231885d00924e8452a940b256a037c06395b70d6a026c05d82fd2e1205ec06480c5204a409c7f581ab0f221c24c2e844315fa0eb49a28a2288c709a442e804927422954a0592b501be031cadb86b5013602ec17e84f100c60304b8486cb100205ec06480c500fe0c5423181ab08864204086937f041208bc8bf444389e201740fe938110ae4dfc2c4859110fa043422190b688c713c40ad805d02f6018c6dd918f03fa4e0442b859110fa4964221c6550cae104413842fd85fa06ac91891792036487c0fe807f08ea349a17ec17b05fa00047f49015088605f217ec4f100fe0c548b990a303fa279a05dc049256a031cadb93a12e121ad4080940b14aa217405d8ee105fa437c7e09107221206ac82586a703aa4404a1494af06590bf602492b5018e56dcb8480bb1dc21ad4080885d0d4e0bf489c83239f9e447c18ac4c5008611d421188cf06590bf60318049256a031cadb93a1018209a4b84809b01760bf40d58ee100c21b2c400817b0202037c52a885d09fe0c548728fc920a201fc0ea936b045e444218ac0bb09fe012495a80c72b6e4e84b84809b05fa06ac353985d0e123b84030817b01be502c52a885d0f220c546808417168a11d47e1807f21c23f0c8878bd120990c560318049256a031cadb80c104d25c243658801045d0bf6770806100924ad406395b70d9609a4400810101be032406280c114aa4e8442e80631f9644fc89990e700fe13fc3c881b115aa104417e838b062210bc2718643223a11d46ac97c31b690bf66809113051607fc17393788177502c9d080bb2206069491140bb80924ad406395b700c6030413497090d96200417e82e701750bf604d8049256a040406f8a552742217417e91252256438c7e2912303561e4482794a50822227c42942fda74205eca058a5510ba0e440ce81a5230a42f48159239232e0754d344165a44645d480b81ab18e1026ea05809b14a2012495a80c72b6e018c06082692e121b2c05e82fd100221740b2907f197a32e425c99a0862309a402492b5018e56dc4008a5527420e441c58e970361059606080e586da32e205ec063009209a495a80c72b6e200406080ba8137018c0248269256a031cadb80c12e121b2c400809b01775c6c05cc3651971026e05e80bb00924ad406395b727425c2435a817b0202502c52a885d05ce026c17e80b901ca0c4418a8165063a0c8c8d581ab211a1a9c08691930886057a191c85d2742295402492b5020209a4173831d018e56dc36588010d6a0304a058063064606ac08a924308220e2c74b8fbb197a138c92e8e5507ee11d46ac43238d4e0c8ca54817d204e110e4df886c8647000485c8ae106590c7693f91a5207206aca5490cc82cb02f405d817b0b1e059443688dd08c259dc23e86a724ad0c46916917d1dee11f45f540e58172012495a80c72b6e4e84b8480bb0d6a05ec080940b062e03942c788c708fa11dc353921c81cb02e40318049256a031cadb93a1018209a4b8482e70d962004a058a5510ba0394117c38b1971039618b8323202645c490b94a90356428205cd3a105ce02eca0580b906460c5c072822f0722069490b422f80924ad406395b700c64e8406082692e121b2c400817b2816295442e910921fe437c7e081ab071665fc8258d1725221c2401f81d50bfe195ca4740e581720c5c1918049256a031cadb93a1018209a4b84809b05fa0b9c05e86cb10021ad40bd81012816295442e85c101ca43fc8838cd1071665fc23e81b115aa3a5c210842d197a190c1e6822e81cb0c5c19180bb274205ec02492b50202502c52a885d07220674809921522e2428432f803f03aa523a05cc06300924ad406395b72742030413497090d962004080940b14aa02e4886922d22fa0e440d2838f312a05c490c92310fc61034384847d063902e60318049256a031cadb93a1018209a4b8482e7017a02ec36588010202502c52a885d062a0c4405c80e507220e3cc4a8171247e46243f1847d08221c2418ed29132ea359a072c0b900924ad406395b72742030413497090d96200435a810101be295442e91391f9e445423e838b32fe06c456a8e97084210b4898864310aa039488f431182f606940d590eb1f9e416401f81d5082252ca05cd13f0722490a04dc2e7017a02ec05c8049256a4e840bd80c52816295442e844308c60c4475d8ee3072206740d2838f02d20f44869809b235648c490881cb1fc24dba188c311063a0c5c8b59007241252a40d5909c86233bdc1889211202245bc0d594a9213d3bde918901f22fa06aca5490ae9dc7502c75d8ee288c7012495a80c72b6e1b2c13488010d6a4e840bd80c12816018c2318ebb1dc23b8e87e831122193b8602492b5018e56dc3658269100203040318ec5871e32e275dd40b06460c7418b90fb07224812231c0bd0176163c0b2886d11ba118c2108e9bb34232e2528ca51244e0c749034a5186220c5c90648c794a20592105c20b0b2258144634e9983fa08248c1408181024e2274bc08d0fc610dc56a4e79a49a) (q (ReplayFast.packedGroup 6 0x4e8406088010db23b1400780430fc20e2c0018c3b2a2606ac414860f00b9010e031842f1f761f8c56a812100b9000e02492b5051632c40608063334210ac1b88049256a670414893a102f6040406f80c9018a502c52a885d008601840d89713039a000c32b8655330d000e173800300fe0af4914407f88fe0af49114003a27a49048d4903b27e608240014061835617fca4f857300bb41a4839847f20d9010e8c281ab0bfe2934a4f8572801f502c02492b50202002406395b70db21b443aa82691002037c0608a552742217413e80630b82003c1458cb105ce1aa47628dbb196e32e4ce8980d06c20e2c1b89a7108564b440d8841713c65d4c09299870c6a18f4312830903720b1402e804300c20ecc03f83c31cc101fe2e28c0f1a920fbc7224061b2ea363c2e28d82808732dcce89a710b8220047628dbb19724b44ba9865706e206c44f181cd071605ec0218495233244a491d902d244a372c0fe840b0007000ca59405d9a66633c02e897d15063534417405d914622dc1bf83c7147e339a021c5c110023b146dd8cb925a20e2c20b847d0086163c4788dd0808713c423e85c110023b146dd86b5196e32e4ce88371084269c421592d103621174ba989e311aa235c32b867f2a7a23a447d893f0a5e1c44254912f0f2a4412007c8010182018c05c400984d2012495a80c72b6e200435a93a102f6040406f80c9018a0304a058a5510ba018cb8486cb01361a9c02185c11dc236ec0048061001e13c402e8323010a44048708fc30f2201fc46188f715ce08bc887408588fa0cb418a88d71f823ee447d865f17dd0176278847d040e163c105846111ae23ec042852900ba39ca042c5c10cae19547fa8315232101765f7852922e613147f4400f90021ad40bd80df001e43948c68ff1234a163c211847700fe13fc1058d0d1496468474c897b2299003e06085c11b76200435a817b01be0324062805d001e02142c788c510da237404a84ff1dca4e0204ad25708ee117a042c6b522723f2488d807f08ee349c0ff81fb222225ec86c400f8b8219fc007858d09fa372456184772702446a02ec6570cb61954007d135250240d42c784ff00fe4e02004c063009209a495a80c10086170406395b72e123b846dd81010192031452a8009232a003c32b865b0caa499a007c049256a0404004926b14aa4654a059221018e56dc9d0970900863b8489185c10d9605ec06f800f0a0213ec9339261062248dc207861b27e6043c8ad400f80c6012495a80c72b6e4e84134970900863b840808009224629548ca81fd10ba40a403f805d01361b2c400817b01be502c9c08857010221f48ad96ad010a31aa004c049256a031cadb970900863b8442e940b0d4e026c08080df14aa003c7e28fed205e405c810805d03fa197cc03848917de23ec47b886710ae00240c2400f80924ad406395b727425c240218ee128161a9c04d810114aa003c88b8489098a438c895809500fe197c05d87910ec22a04536874b0f6d02ee0bd910324360674262943921490256007804928164ad406395b72e121a9cc2e86a5017607fc04a879122060e4490940bb80924ad406395b700c6030413497090d96200452a8ec521c5025600780430092217495a80c72b6e5c2435381010cbe07fc04a9117072248d204ac489098a36d49628dd8801f01fc021804904d24e84a0592b5018e56dc40080632e121b2c353809b02f6037c52a805d001e466c8ba918b09ea1e4424484c527b2080c1049149230202161c58e20801f017403f80430092502c95a809b01be29540fe865f010a31b42088dcb2d5a043c43e915d10ae003c277861b24e5021602492b501be026c021865f03fa017403f84f510ae213443e96ad0092502c95a80c72b6e5c2436586a7017a0b9ca3f84112435010e04d8049256a031cadb93a12e121b2c08080df2816295442e80bb00ba02140798043035640ac911919724de01fc0fe84111a8213d41389378808703cc04280bb009221749d0940b256a031cadb97090d961a9c04d817b0202037c52a870930ba010c7f6902f202e00040fe98070f2204340be937f15fa21ac1d98839017a0b9c1a2404381e6021405d809b00924ad406395b700c64e8406082692e121b2c400817b01be295403f80432106466c08684f526fe08241179180808703cc04280bb00ba012442e93a1256a031cadb97090d961a9c04d817b01be07f404a90c3216613d4262804304e24bba04ac1fd00fe043404a937f09ea39e2079c0850176012495a80c72b6e4e84b8486cb0202295442e902924ca46540d590bb04e252a2042c049256a031cadb93a1018209a4b84885d14aa037c08088010d96026c35380bb01e6057c35a817b045a408c7f890390002108c0fe84ff021a05f4040937f10da3f7c04288dd206214ac30d9034845b012495a80c72b6e018c9d080c104d25c2442e8a5501be040440086cb01361a9c05d80f302be1c240bd807f045a421c8d2810d09fe4dfc1178e98845b01fc9d0817b00924ad408080df281607f4116922d214e13fc4f3422d80fe056c9d08a55036205ec1348049256a040406f80c110ba018c11684ff063a09c617380bc845b07f402e938110ae162443e841104e2195c2ff862b1a51057e0bd81ab24fe467c8198ad509fe07f403f80812702457c2c8927b0c36186421d40f389e2) (ReplayFast.packedGroup 6 0x2642112c3d70bde0894a9341fd86460f0c034806503fa26821e1c06700ca103c3188323133617441d6839913220fb44148f7f0e920f0a207c3c70b120f5e0be8026878f269c2e687f100ce01944cd870510120e644ac954513710f0e4da89b113724ddc4d6434581a2034c061834510510e9e15a82a923710d1620f83018602534c1ac423780c6019c7a280d131da0a8c7b08415330908c60338065038e67a2012c0d30186019c0318017004a0d6414587ad086108be11782a92d0502ce11b80b304610ac6033806305760ac2198c47b23290cb62fe8310864717e4188c0d100ca018c12981b485d318aca8e42bd8c8e592212bc14b01e5029e05382e8844b05144c2420980d2019c03281c72a25080e0a59a0120a907f64019ac681a30c4410482bd03fa0344061806900ce019403181c7158267a47bf99af26720ecc5448acf15da11641018605136a052c12b89db044a3c6c0c390e2840707f415e82092d160c44cd783b31602205c0328067038e2b04cf48acf267204943f5839907da0d942e09349265a080c0d489db15720f943f3854b065a2404a7392930e664cbc338863d16410c4610482bd03fa019c03281c7158267a47bf99af06220ecc034806500c62a244da8acf15da174c22c8f79030e4492188d339024a0194033839907da3dfc0e38ac133d201a403181b526924cb411183b31512276c5678aed15720f9422c854b0b8a3de48f583230ac50bf617e85dd0ba22aa217eca750b8e29c2104c2bd03fa01a4033806505fa071c18883310412009c57285ba8413018c03282bd144e652c4c881b5044607f4033839907da01a41048247141a270c2e899af30622854b67934f1ef2259446582bb08250cc61d281fc8647242c46582a508250c460328067057a0e641f68ac1038e07f417e8025335e60c41b6839f0fd6200c5728323074e0ea44da8b0115da2b3c2fc8ab906220cb44809293265e5dc4ad5863d15f61d543af8af50c521d04a6686212ae61caa196c54b2f250c8e2e08a2b144e2854506994b0df24d3c4c8894312b617e43aa875f120628244309923084e281a18ec4cf10510c460328063024a04b40d7824713b50bf654483a914090af60338065038e2b04c2999ae8413019cd2899ae83fb07f45009689075a2994b4b933b004d07f60fe827104110ac61518f4284e35a947bf870e845f018cb41829d045b0a8c793420b83063c62104c1fd01a6030c033806306ba566a103c6310cf107f60fe80d301a2019c032839f07320db420241fd8fb607f440280d101860194031837b15ca200c101899704be181c0ca420381a2030c03280632752097450881b483fb29943fe94cf14c907ee39a87570f2d07be21387dd29e907562e396a683a70ac47a241cf8fc232dc16d83d6833b2ec41f48c3c82bf057c7c596db24d106168ea82a91ea905f60a29344825f1ca43978331025d0596197894e82bf5ba42ca8f7c82430e9461b410d8e9e112c31b96c6801f0fa400740f38c72161a072c0fd035a52242c340bd8e76586a05dc7b30f6a550406380db0a7e4f1a05cc68d04d21ab204dc3b31989025604a889a812f1e343ca9230812b074c0ea81cf1fa502163949a8480ff16dcc6740779ce25f64716400981220002001c063009209a495a93a10182031c06495b7000601dc36d80090852668468b846a80132004060806319620d9421a883a800709a402492b5018e56dc40080c100c6002436c80b90005018623c856680bb502c52a841e807f496c936847524f9000e02492b50012031cadb86d12d1e000a007cad7025a25da001c063009209a495a80c1018e56dc00486d928161b44658800f10022954001803f28e60e2c20b8043808633141d68d6680870e941d98ce6807f018c0248269256a030406395b700121b643688cb11002111c74d4003a816295420f8063009209a495a80c1018e56dc00486d90da232c4007880101ca000a007c449339d000e134885d2816012495a8101018e56dc004828b0da232c43549a6100c6030440086d91d8a0b9c0078a55000600fc0219037226e52a48d1404385ce010c15e8c0c80870af48bb403f80921aa414582e727424ad406f80c5018e502c52a885d008601748748ff7007e018404b885110ce59a4202918680c312f4260952d2339010e9d08a55024a06c4024828b05ce4e840bd92b501be0304a058a5510ba018c021805d88fe0af40b291028087010c32b85230a3a17fc68b99a1088e2652021c043021a52a46e5901c8087442c7e6841103aa218ca52400384d22174a058049256a031cadb800905161b4465886a934c2018c9d080c110021b64762800f01be295400181b900ba018403f81ab0bfe010c32b908b20ae42b40878dca80ff018c024826927424ad406080c72b6e200400486d928161b446588ec5001e295442e81b100fe2b5489e91a9207610bc9dc838b2481018602492b50202037ca058a55274201840d59229057a49f2030c17b0362414484390a70bfe043c208865727e5017600181b904d22174a058049256a040406395b700120a2c3688cb10d52698403193a10182200436c8ec50d6a29542c48dbb1a2e60cc0d5838b15260c240f7894f0e2201740218d1f210d01768608969218d010e0f7847f131242946378a410e01000e1348049256a040406395b700121b4465886a900c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d405b854f0c561d0c344816b1522073c0e484b90c36632a0e4c0170a9e18ac3a1868902d60f549ef94fb0c4a0b6c16c93130a2a072401a87850dba112421d41cf902e02dc2a7862b103237ac3a1868902d607d45488713304208dc1b982db07a105ae228965d0b0902de00b81f51032205c6f58a910e261a2405b84b128b20ac416d80b5089e111c65b803503924caa05bc819102e37ac34482fd1bba07d46f787131b7214f429080b702d6073c1ea8bfb18f2024474780b1816258bc0278766839f206440b8deb0d121c4c1588617060505ae40b87132fc23af42ff85a10aaa0db43f140b783ea0bf429e88171bba37bc6dc85211d66371c75f820d039e205c6ee8db90a4220646f586890e86371c38987cb0f8637c4bf08ebd0bfe1824acc8bfb059612e4a9686f11082049414d837502d602da165c5891d7e1a2440b93df1d726b0c1e784f90b36191475b891711ae28e2158cadd30990a6e00b881715221c4c092812d19d24a94a8d41f5802e205c6f788191bd62a4438981f505fa377416582210562153c31583231b7214f429086890536549c2bf80550892630c3f187fb0ff21954a1984b729f50c8e19683cd26550a6e40b8ddd103237ac38985ed0bf619545b684b72bda2fec14d82271d3d0ac6165822105fa206440b8deb0e261a24191862d09620cb415884268647205c6e382fd1bba07d46f78db90a7a14841a283231d790d1640b82fd1bba37bc6dc88191bd61a243a18dc7059618f40fa87cb0b825cbc49189030ac210f4b5e94330606185c394432d8e8a12c407d872d0d1e50ca165c817103237ac18082fd0e26205c40c8deb059614f46ee8def03ea371c0e7c1cf0647176c2e18b6d2676374a0e7c819102e37ac3448dc71b72148438987cb103a07643178bfb039e10f42b0890711e624c426584a10122046c63c41cf802e206440b8deb0d122a4438987671d6a0c0c3098611039e3ae402784c31d1d0c0ec29871283b3206440b81d8859753d4a1587dd037907d600b8817103237ac54887131be207d42e082cb1bba5f8425285e72a4e2db434b986085970b2c0fa88171be2191c6e985d50b8e2db46e38017102e58c40a28ce91be22a441d495391ad10b2e00b81f50b82206440b8deb15221c4c16597e1094a153c315972904c21efca93857f30420f2c1e684b700aa65249f18578859707d42e08819102e37ac31483031b8e153c3df94f505950c0e40b862903ea17046f888191bd6171c6e9952529060b2e25b887e83eb205c0fa8ce9059637c20fac81705fa37bc40c8deb03ea0c0c110863d0e260d9c40b8ddd103237ac3e59929124a5cbc3448db90c5a12c421380fb056314541e6941283eb005c3898817103237ac54881f51b8e18ac3df982109724a9497041f5902e1c4c54888191bd607d41b382fd1bba37bc2af8689037a36e429e82b10a423af418ec5ff0b36666a0fac62f03e90c461d78b6c8607371c180c74323d90bf640b8629103207660ec8dea85971c4c40b83a907ee35a2158c0170ab61334a8d9a8b0ecd07d600b81c503ea53cc0a381ce84e3049499c41bd8c5a12c407d81bd0c4508de00b8cb7059600d20fad51b06ce0714a1581f529fa6442112c62b2be610e4069c017283103462e78aae818763341f840bd8c5a4212056c74f2589019e20a8b8480cb0a54caa4063afaa1bfcaca80bc804f04440bc4025a89605e2011c6591da9005e01296a5004e034401280c30046005c1968065044a17dc06980670cd60554407823700c6272ccb0939134ce0c0c3a780ac80cb0194033c7fd00490196012880f1022034c138802700ce01940e386290c3e0c7433e4237804e5acc11b4271802e009c012832d004617dc0aa80d1049a19dc33989cb00c608de351882881a7009c012832d046d009e01296a50aca034c013423793360eac502423188f64792117c68523bd08969a0802484131f0c3e5884083fb152c37640d5850a1d44b0040d38c7a0822034c245083d018e03480631dda42ec85a847b1de500960128a8903fa269c11280d304620354117423183fa5a32069c1fd2d1a07f44d380251512089406980d58a3a18b455040d381a60094544806900ce018c06a8f431eee0aac7c587a72ebe3e3435e8aec81ab01a403382b505520b0411840d383fa269c0128a8901aa030c03480670a8a2bec291870301a60ad41548231a36a47e48f4847b0d4e4792069c02515122bec38181fd134e148c06980c306b203542a28225104e01a4033806500c63e2c7a1870f053a1a1c79780ed050a071c40080270b7e1bbc3069440845f0ac4033806323b60aa47af422580ce018c112959b271608ba112c0d30186019c03188291fb60c0421841fd81a20094033806500c60dec31481fd04a626d41d58399144e1054138959a83fb034420f80d3018654dc1ac4025876e034403380650046005c0fe8225004a266c4cf8705075a17741cc8ac1132226e41f69345046225e40a886050c7a24d2012c0d1044a094c188806300ca06bc01294630c520d12012c0d12d7e18d4414841f0ea20092112c22503fa0344033806500c60c8c2ff82fd036a08dc15d82a9330a10548ee4323844a07f41d6806900ce0194cc28313038e54541f68a2b140a5d1431e870512f108960fe83c713421824ac88803289d07f61e181fd044a26841d68ac10462) (q (ReplayFast.packedGroup 6 0x3c341dd81052ea911a61cf8469073923aecfc8857ab821062422c0210de269c4225810d0d561a342ca41918bde0642362c68b145d176e22185da8a6767ec05cc0b926a113be29d853301b911a605c99f8801b1d2401086f110026174bf8868700ae11a44228469100a1d24a9e985d2fe213bc362800d00ae0084378950b25f61394cae46c580ae1a1c40080210de21b14422da710db3624c14a88708d8b015c343880100421bc4c8784530bfe10a4b428003259e005c0d944ef88d26174bf880570d0e200401086f1088e624c22182950c1d11a6402985d2fe2015c343874900421bc442b86d90de21a1cc2e97f100ae1d24010846934e212a2234c171100a215c37888010d0e11a4006985d2fe2015ca9e87490042643ca9684532a16674c375831f08ce6034362829700062114ccd9a652a22286414581af042a0f342778308801b6174bf880570d0e20043a480210de200344759a7111db110c43e48eb91d66174bf8805710021d2401086f108a6542c97d84292d0a55f4272838b2eaa09b2475d85d2fe2015c343880100421bc42239893052a00d408a934505160eec26b94d2801b6174bf880570d0e54f43a480210de2215c00686d98db269c42a684fe8db3114ca8586090dd61b6418f400db0ba5fc402b88010e920084378855f052a000c0069a71357e00d2006d7f110020084c2e80570de2157c343846908a623aca9a83bb06a64b3c00648eb913e0e2cb27485780426174bf88057088e110c34386f1100255f4c1980bf10ae0e7a46ec3e130d5236e1f4812d0dd90606162818091b3152c31f91472aa6555c092815b14f1083e107952691af17ec31348d58752342a467c40d0cc5218631f82292aad1a7e34f886107be0fac62148cbac660e62464cd25075e2e5a463c29101d52316130850d1105230e11c862f038258fa329c5550ca509e613c872c916f06c40da80472555227e29f938f30090b1e2fc8253058d16160d794890b09226e11c841a9107153c31586e5923e044c31244698eea11a4372487f818a37ca43ec54f0fc521c618e84fe90db547c4be486b83460e7a431c16d07311fe61cf858186ca05e408883848aa305343fc444d8c6e11342c0857f088a1652226c6370aa20c742ca844d0b0d0bf61b682fd07a521861f2869e8dc308fc0da46d98dc21b64422838f2c9d216e855858090af1f742d69a6290ab0f142c2485390a62ccc2ea8cfa90a7171c2f08b34909b0f944ef483b848e25d241cca590b6205d432248358c8e60a240ec73f10691fe609c803483bb152c0ee472590020ca419587248fd70dc4d3b47b98cca67fa3dac54b025a25dc2b1479588861f8a181c30317ba0fa466242db85b6637a3c6c5570ac91dee08981508237046c6d6476d8bd627fa2dcc6470b711dae25c87288b130934afb858912691d863bc877b01b91d2e553992489b756e417141d989b6076465947138e2633141d58b488e270e941d88b2e83130bbc0c48ed08c87417c10744c5818e4aea25fc643030e008e0118f81097e131476c47119f22061c89e44db87b60f9c62240f3827e18e412385f903ee1a0426d80f28e0317546d746ff88860e7a37cc21d0b7d1b26183830b01f20d7234bc14b340119e63ee87e1152919b60949824870f16c41c3466b87d20fac617465f81f202ba00bc0171d89196e00b8d288cb3005c56f4645802e36ea30bc0171c41183e00b8cb88bf7005c65b45db802e345a2e7c017191d168600b8cf2807b005c01e418b802e062a1e2c017078908ae00b822a8b37005c55a4595802e23b22c8c0171415102600b84088637005c18d458f802e21c2082c0170209162600b88ea87e7005c1f9430f802e0c3a266c017099913ce00b84f28acf005cb7b4565802e65222afc01723dd157600b86c889cb005c2724393802e0e4a297c0172705001e00b80068a57005c7dd4529802e2a4a280c017146d13fe00b99d089fb005ca4244fb802e1ee227cc0172f4913d600b9a9489e3005c89d44ef802e50da267c01733b5130e00b866c8983005c8e044a9802e68aa252c017341d11e600b99ba88c7005c3b64461802e512222fc0173361117600b98fe8887005ccd04421802e5f0a209c01729d1103e00b93ee87af005cac343d5802e54e21e7c01727d90f3600b94ba878f005c98843c3802e4b5a1b9c01728890d1600b9314865b005c96c4323802e4a9206ec01701b900d600b8034863b005c9484129825a04a4597430387c20f945dd42fdac660e7216dc3e132d10b2eb8b80af01f21eda158d8090c4d0a6ea3e862284e30eb466f423786ca16ca106c3a5177507d63479a8083b30f741ed8c2e839f4d04c47934483930edc5a4411bb13e36f205bc817103237ac05b80bd30b6205c6e388191bd602dc3a081d90c5218bc6ee8bfb023615542ad855d2a16374c14d86f10e1a170c1048df08237205c0ec862f17f636e440c8deb0d121c4c0e4860f0c2a4f7c08d83cf18f202c40489853102e18a440c8deb0d125f8418e8e928393205c0ec86291b8e20646f58689016e1d0438981c92a5a1bc43868df12fc20eb4104827119d1072640b81d90c5e2fec3148db91b8e20646f58689016e1d0438993df29f6046c313877118f2024405881c92e320f4c6748375025a2ef400041c9902e2324a1a87fb0b425f8474940b7802e205c38988191bd6) (ReplayFast.packedGroup 6 0xc2255ac44900692abe441952695532aa4634873718e52aa639c873f1b652a9e55383e307c230f2553cc6307ce334a550cf092b623d9c2458f76952b117c2a88384952710f4c8d4a399472379c39c8c7494731cd439e8c728cd719ac5d383e7177506760ce8a3907d62f22544c7cb0ac12a0e1d495fe8f6b0fa43da45658aaa1592373c3eb07ce2eda230c5670dcd0fee1fd8461049e1082540c419083608f41a24a79903620646264a758fe21fbc6854a71ad3e2da2536c04503ed29962239ac0937f57144df4a51822a0542472c8e50099283634396850852624a42ac54d00421a1c220983333d221524d8ca0d1361293640d88191a69292e48b946294831f7c38b4a07940e39dc39b8e0e8ab3156404d485590aa265e224899690ab1a1c378991b0d565b7c42a4a3f88966b0251cc37707ce067251bd64f0d1a133a517c3f7082d28ae39e873b18f9289e2fd861e94470fb4a7b4a1586da55ba508d483301220d2506c7350e7a3272505cb990e722c9a504cc3907ba0fac65d82431789281e39a873b1c1928161f383db07d2312c1218bac9403205c40c8e8293ff0f9c1ed819d0486313a4f3c4290c89259618e8964930b00142bc4373883619ec1b986808e0b0ff41cc400b8016261438249df8d5e1acc3ee92fe93b76b042d0810c9397035c06283588b431f5c3ef87dd0e2e04440bc80d7043a16824e1c0c7296126fe14c8327060d26e61d68d20936b1fbc65142a1876e0a824d8ce770e72327a382c705100a5c1c37d8de0935b084429346d98d0e200401086f13236114422486d8934f118ca31485580421bc4355882710a926462d6839e930b1a1c4008021132226141b282830512183a4cbc68708a221c24c8d463130b002c1d698d480ef178c03b4975aaf6625a1dad7ef076925a644b889d120d25962ca9a88923b18c406c85152d9923ee11f81ae91ef18a4a9b400b86f6002a466c68930650ed659983b51991226e3e387ef2b9238e2431cd6b0e7e31623bbd5c533021caa366c1750e2d1686346829900e10f3e1e7830885a70a64cc082d2880705b420183988b37206c6a5453399da1cfc61a4469a8d20e621ddc3ff10c50e5e1d68d24865b0ffc44d429790021ddc14b86e6817704540d9409b900669ea006c73f185d002e0068985017605f4005800d0e0a68ec1d4809a84bb1c7c18440bb801a26144f487490de2542c005800d100a54f4010832d077605a40b680bb0fae1a2c34684fd0e921bc4a858021072e64641e286cd04b90e5ed45804b04b902ee1dd8805001a002c4f487490de2542c196953d08d24d143a486f10d5a2014a9e800d13d2002ca85832d077611a41428365138e643c0b880212dfe166c1cb959b0e921bc44e3995701761bc43d48941076668ea234c6f1138e643c3a486ad02da5dbca858a1904ba2954a058705347650bc8c2425d836e131412e82990206566a1ddc805001a002c4f487490de2542c196953d11d6271c356990f25f623c4b89828507760e64234940b10861eea234c1b50022566a1ddc299000613140da432daa7a1d2401086f10bfe05c429988eb06de0dc41b68365138e1ab45de80570bb610a4ccd832d333e6704110938511990cb614c8003098a06ba005c74900421bc40059a71065a518c9a2813906450cb6a9e800d065a25d4234800b11ee0eec378874912ee23ec3ef87d70d1a25941c885a1297210c22d0c68d0fae1f7c3a48021133e14ac2d048fb8e92271c35684512972053ca9348f78e921bc44bb805b11d623ec4e3400b865a27a4a9e83bb11ee643c97d891d00ae0544005491d93d223dcc8786f12a7a0034196897508d224743a489770d5a1f7c4b448f78de254f400689e9065a25d4234891d0e92542c355875d32321f7c3eb868b0d1a25941fb83ff132223dc2c04991a9261f5c1dd94b902f267cc01086f10c4e1944210938f12a524763a4897700b623ac0a989c706ca4bec52c4469865a003440286090c0e200c3a486f1077611a40ba89950b431d243788021133e1aacc2a84fc88d311a44c8836504d90cb62d089972a7a00344f4832d2a4e24722d0d53d001a27a44cb832d0e9205a448e899f02fa168402b86a10aea4bc44d645a18de269c401086ab0fba1a342d0491d82d21bc43a480212a162474192934509fa066c4d6491d8e921bc4a8583bb134e4d643b9826d123a50ec4e3491d8e92008437887d70d1a1b3448e49a78e921acc3569a6f34aa28643ef87d7009624764b281b7049e1054cd1432d8e921bc419688eb138e1ab447888fb8afa20a2475c7df12390cb63788749077623ec010950b134e0c94a31934502620a0c27e88eb2a5a0e641fb83ff0396189c43f99990659269e4d386b334de286402581b2934f1dcc47849978de21d2400683bb11f620142ff899702d2068c4cf89a70ada1a844d6d42f0835269e40286f10e9200341dd88fb0bfe265c0cf82e893430eb4aff499f80421bc435986ad1337114427e499782fa1d244c8826d08d21f5c4e389958aee20a24c8c6b30d5a15b43ef87d70e2d23ee39385330fbe23ea4c2c3b712e925ee01086f109fa14ac4e34977a74259d435949758df61c145b249698fae25941c8843092cb0e6cc278298923b1f5c234491786461a2c23148fb84da1ab247bc80306ca29640ba846891e306cc52a81b08777534401086f1020b))) (q (ReplayFast.packedGroup 6 0x1a1c9a28365100255f409281310a92185ca0184bd01de2fe46e28cb31a7d12f61b28237086a4b7a211c2ab080e58344ba853d097a17fc0bd828505120a0c3438377268a0d9440085cf0772049430b88af2806107c65e8e8f11d2414c96085051d26108c6b74e938576526a748c70f0d0e33b236ac2ab0daa3a243874e8f9ba237146f894bf1bb53a261428365100255f41cd832906b2030426646d585120a0c142870f0d0e0c9c36a835906ca39e6060860e9c1b0a149e88d2901b620c455942ab9c1a5a3a0c2c1850555350e14185288557350c15584a2830b0b04154818524061c548f94e778552480a739c3290a7a041c3a983589c1b3834a3146bd85760ad415491b0862b3cac79b8ecd1e463cbc79486bd062939be7968f370e2a3c92735cf2b1e5e11d47944e4b9c963d0a72ac2b5055246f48d78715236538363848e0c94ef29cc53d8a772aa62a42725cf3d08ea3cfa724c385071a06ba715d40f1c433d9438a8f4c9c1b0a143528de11c1a33cc20d810306b2035c12c8df32681383667984189beb18046f9c673105137869a0880b191d377e15482318462123424091e2846308c48f44dcba00a12348014dc39daa3b6c23a8ed69b7747448f091d89b5b3d4c7c987151f0533467ac84751eb52a869f08cd089476b247a0442581d208d20afcaa102bd108e212847708463e0c2518f8e884b3dd47bd8425094535be7a78f730e2a3da26acc1871a9a3c0a105c20b1e053536246847b2245352602a8057071131d663a86269a873e147aa87151f2d350677f93751e1d34d62918cba9a675adcb584d29820e51ea693c4812505010679080411dbd34963ac87c486ab15ec22283548ba7174c2f285cb1719174e5c885d31c99347e425877d0e1e1c0c9434d17a7464e841c44097812e4a1c917879124f9343606d80c925da5852679d46306ca1ff41fe83ff2b6e1fe2676d34514b2200408a4ba785922e9a668d7b11bdd32fe28e8e1a997b2accbe9841e997764dc3cf445788ae65fa65cc383070a014c96346db8db60e7a65bc12502fa38f4c5986ec9967206c1ef86ec996332c46e68dc10b86375a658ccb12f0217147244cb1aeb638aa479c8f30a3e10fc79c4ca39b9a37046f595531bad327e0d395d8993b39ac72b8e3b2aa63a0a647d463268a0d94141819f310667e41cf4c859bd21c0c7404c7da5da5f4a63ad577087531c66ef8dea98db1b2ccfc4077afb201da635c8030be605c42dc407780ee370a634c4fd088659424d1da6b134617444ce414988a2052417446bf9ab260d46b7458d8d0a1d7cc23858d0d7d2f562a78bd508561892631c36d1176110a62bd57f0ace13fa629c7ef0fe236225e8c7f10b9a532a2f3cbd10bce17846bd4c4f88161e62625c98f2d8a5414099814309f9196e32d9a5c988b1f742c14c43887e02da18bc5210e760fc47eb972f0f3e4f9c18b820126d9196e143865a9877022c043830a959f52345674c2b87b20c32607ca65299530363a891ec97df1d44ae745c78b8e17742e88cfa8b8f33742e38cda97d72174a45830c97cf263cd5b844c95db20645764be187920c8c20940638eb2018a5ebc74f24e241ba1aac35507092f562a799d904c12f4e1f283e316092f465a685d916a12dbe5b785d116b92c3e58785d116152f263a784470b511ace93886b2978b0c2cbfe830c97030e1c1b392e126726194144877a8e9b052409b84fc86a31d340638351129f253c18344cb8122132a562c73718ad04ae562812b1701132e28f84ca976f1ce41fa41fb8a4607ea5d8c7371ae519b63ab83f0825304a43368bba975f0f941f18ba8970b5dfc5c24aed8e726ad21aac7e106a9299657694ea8d8b1a1c3624725864e1c9241dc5f9107509d6134827484cf1cd413344138792104a373c3dd0dcd21163a7884480cb1a4c032435b86520d6a45dc62d117516d601885b487931a2c5324165879205925d6c0b71d112e9e40c94dc811f1764047455f9006157a2c7c3710b1d098e3af826294b30d9452c4a8fb0ba2a3a55ec7351579131e21f84c697431f94c4345f1864e17c2535c54f14d52e5e3a396b88df70d94cfd42678df6099a56cc743336511e656c99aa845f1fdc117414788f2051a5c2d75717852d1628f928e95b366d456c85e319092c9e59383eb07ba2f52593cc4d07be2eba590c68709911a5e0a5869732992c0658483eb16392bf662d83eb17c5231662c83eb17c1138696e84e09107220c25d80d902b223122bac7e3085e15d4d454afbb2ce392ca654077900a01da2b2c0cd1be9117e9df856486ab0da42a8835508bd29e640d881914f23a545ea80911a851e3e1ee83e7197d025e04b878e95eb093431a998334cd237646e987930d52bb612185a495d31d54bd749ff848627fc65f83dd18792b9e5738bd707ba2ec2573c3df07d6313a1c3c283070d230e06288c286bf0bfc1af4ac395862e841ee8bb695cb094c0db4ae18eb262821f0d7e307d20f845f34111836e04440da4adfae9a5d1a45cc685117125564aa8fd515d2450a56ecadd175a0f7c6254add87d60f745e94ad59032654c2ec8e6e87970fac629421987960864567c1590709285ed08955e828f0e0c1c4814708bd169650b85a5347230b21c3c369070d2b0e1f583df1855029e3a880a684bb097418340a7814e0c340509a6e958328145044ab981ee) (q (ReplayFast.packedGroup 6 0xe040928055069e0d2ca628789077655945678039033e599c20d83ed072a16cc31485112ea6017c1548dad004617f46fb405f9e8a479c8b491f523e208148fe4039a5ba020c0bd8407073e0e64400841508e206d427685ff0cae00e4154805f165a0c6407083211dfe3c3c78e80e7010103865968ecb1d923b1c76d80f1010100e601c8f151d9e3c0478880e317c900e659d8dcb0072459424691668073038401c84251102221443388ff0a5a4dd40e890f321ee43e425390f48a5b45548ab91530a59137602a87b109461a9c077837b0bfd0c86071888a86330c641908f5689471c3402a437785460aa4715432b89460aec6dd423184620a8c1548f6084633d1415d91dc82cf184c3f1405d80ba23a202ac05511d2017402a40ad9c4a3964bc18e3c80db08c47254055a8c60154056996b00da059c40a8377102a0cac5cd8b8916fe152c3f8992f10810dde0058c84865703b4388432397321cf459241678daa02b4387869d19d902b603680ad06ee518c0b3805519621b54036934502620c8c3be82c10656002c26e928732ae2504638432b9d02347c6f44323a68a04c4092805506ca0c940b3806d196202b440082830d0e0b04abe88af0a92185c4a092f917ee370451c8cb31a7908661918f9082cf01b436a80ad0e1e1a7414482830de201546588365100255f42a4861725f22c9c6a981670656086420b4167a68a04941f68c9d0dc638f4ae381668dc7158c37689090e7a32a44b1972119211b5603693408bfb493c7038e192aa637fa056c285015913763be92870daa31c2036d46300da1814b47806d0c0a1804352870909ba37cc20d44dd80da33cc30241cfa68a0d941cf839d0b621c24cfc406d80da518a056c38306d21f7c3ed92e109b901b603686a9015a06a6a7c85fe815b5a3c353806d8b82015403680ad100a002c2ff960d2c3e094c1948e49024a0e0414283590192041c0d48dcd0dc637020d4c15f08e220042d940ad8b82015414280ad1846396471e85ff1952329c2a5961f04a60fac65b8e48815b01b402a85fd2642203c3ed8385024a06a4c41841f07da0ca41ac8e7319460324238815e80db01b4056416787ee354c59385b73006532a056c055015a37a405b8bf71bce37346e0854b0fce0a146398939120a073a056c055050a059c7408c231c7a17fc653960d272638340568e170a3e10fc048902282cf1a9440596bd191d01560b38d1700a91b5692d8f9133be12347ec927c870f114c29e842912810156a318167070e0a1436a86a100a9108e38a928680ab108c02a880502ce1814242800b0ef633b4171877d32ae483c9438aa10e2a250456692768dab0a242118055100a059c302848500164d141b281510062045cabe86d48ef74d14192877b28051fe6018801f02a11b563be846f250e677c55044dd82e61d4426e88288c175a9c64944ddb50a014426e8b8b015651cc063894e88470154402870f0d0e059c676436b818e035c12c423580ba0daa0b3c167046a0dae1c48141034e1b5211ac05d02cf518c02a800b100a0a141448167046a0dac12997531f22108cae19a12897b2b9c57d4423857648ba1b5c28506d60ddeb0688311a520aaa1b5c111036a002c1448283100a5d4c7c88323082e1c94ae09a1286470e44d0942c18a7a57345f0423582ce0154402823504a60a2438786a705064d141b28801065655f40928131097a0fb416080ef14ee1332160c25329c614f2155c629276908d602a880502ce107c10cc70f10020a24141869d036e0e041428e89064e39e41ac4167850a015440285ff04a6587c72481312c1a0ca41ac80c102ce0a24191810701924bdc141800b0e4a1df4cfc8471046a057c10c8aa11f2d08d6215818484331df40af8aa11ced059e02a806d900a17fc35294f880ab108c036838307121f7c0b3944300aa1aba0b3c06d07120e0c1b4836b0fbe1f84970842302821abcb0084c1104e1b92036c423055601b4302848501da03541448b811a2e414c0b3819500b61c441c081510062045c10c883125f655f423799df2e0e37b210cc4850c0a4bb463e846b058225047a98c77059234fa0b3cb6b173a2ca45a3870302cd03b61b28cb880db108c15580d5051201b432b960d2c3e094c02e83291c920d6409880c1018a032406f810709fa03b43c08219033e5c349da860b285d0866425817b080e0ddcc42821907722b3c45688b116462194440823505823502076c42300da5834b0f805d04a63924098828905061c92036c05d055617fcba982890506101c21180d502f60ddc3fc824f015201b4acd80ed2b6e660406d83b910965f4c23888b3207a3e4c4a0884911250cae9a296671a0103b62ff93451002049409884bd1d1e5c244ba894080db093c2ff82890506035413e8339082a570c1ac80ed2992033406d832b09e22acc3458cbd08e225046f68de318ee01b469f4cbdb2e606123fcc1b50ff26254acd47f982220a241418725109657043be920105523e4a392c0d510021c9425e83592af65c2210cc17b080e0ddcc4283b910961df410c88b1164646b47cb888108490bde17b991c8a0b0d94400839b07fe0d9440087f88847108c28288e98712011c97486d5b0024ad2282c05d0847518c1558e910daa0aac1428ca90d4e1c3cb0697530bfe108c14482830d4e1412369c6d3115f10d496f85b28a0b) (ReplayFast.packedGroup 6 0x8d605580e70cee107c20d810706520d62108c00501ce18c49c540e781ce518a105c57f104e1ac20a6d6c3029a082a0c1c06d1bbe0a74735414d830603b67838f0481cf039cc2d800481cf0a94002823504221c3c076817d01ce05341c082830b424c043ec831d2f2a0334adb4235854a001411a881485571aa441442a5800a05f4303826bad1e08d635291ec8423001410880ed80ae0a0c22495f31529034607680d084330304066835884230844a9f8004842300140be97c10c0d081603682a31bbe3d6ccf084751eb102ae00280ab0c6254da055c005050a1d4405541659caa39ba055c38306d21f6c3f092e102fa6a14055830702ca57740e9c36b082d02ae1c18389029a1f7ca8280aa839f2a8463841178a3a148c5ba4113933a0edc54640edb18a174a073da010b05035687690f305da3ef201cc76709824f7a002c0051a2e08d4002c0e701aa03b407381cf0ef6001403280390226534a076c0ed083d044e3ae9a0d09a667b2076c00506960d3c07381cf00721d04076841b07da044c3aa876f0f52568c08b8605090a06544a098f2822f074cc93880f2b3a535c3eb8116822700e42bc98852b3d039ea3193450226073c00280390e8216c402981510052039c20c821301ea1edc3b799810726095430082048227073c00280390e82107c3d380e726720e14acf87df0e55039e1a9805302a2039c08994032b3d073e01c81cf2e3e00140e793450262050401c87410432093c11e82112c060e4a10cc005039e4d14098814100721d0420f841b04221dc410c93df1a861d7210cc08b07f6567a108c1050116034c5f09a1c839f00e400294630e820844127823d268a014c09881cf0832580c34e83930e561c641eb41cf8e821e9c082808b04d6103c0e784f084231d04056841f0836014c09887a7020a022c135959f09e20fec0e7c4b529f50356b8f8038800b0014a314083853a3d1a002c0d50ef6020c00280d52a4200e4127823d267204c4b33875d1a86073ca7d82d901ba1de4adb83f70731020e041803901aa001499c875d29c66a4a0e9d339324e535cd49875c81070354517952100724ce4029813101a60014141875d1a864f7c16c8083050a1d0c3ae83591a86032440f4111a5ba1b3ca7d400581aa0a0c144869d000a1c3c041c3671002185ca01400581aa4ce4352869d0d4e0a24142828300721c244148777000a0b1416c808301da05445288031101611bc088818503a508163de823083a708c431487bc822309f420f819527a203bc05b8b69163e2c2c5af873d07d658744434005a99215e41fc800481c73dbcb6b8f7a81ab038c088803901aa0a0c3448743030a22440e7c75d0e861a249ef97e72a5906160819a7e8223038c0c2811101da065406a841f01c600e43ae843d0e861a24b4784852b3e687c9ef835925ba041c4a080b716d22c7c5858b6116be1cf41f598ee8223107c0c2811101c600e4acf96030d121d0c5f08116835304142de80050d2a4b7a0c2c0e32d1e00e430285ff29ae5834acf86890e86045ea9693de820b1cac396808d01a5038e0718117355e1a94142828300721a243878105030a12140d488910e5506a63688230830b038c08b9aaf05120a1414180392c061c3c082825309e24d14ba98381030a4a741184185a7be15e421b86c6822f4d040718105083200e4b018283050a1a74352930f1bea1cac397850f0079041601c81032b3e039e14294530af1038e071803901ce1c3c3448cec81cf4d0407180ed1016073a071c41f2b3e00e4041870f27be0a0c2e740838e123782040d25b24a212647b640398072518a02ac0552d463cc415291c880ab47740e991b6807300e49d0805480bf00a452c405580aa1d24073803901da017c040808300aa1eec20a828901c5039e02a874900be00e40768081105203d433a8213327a135cd369ac08107020402f806500a9020602a803901061c340738419090a020207ac67527a9020e01c808300a9039e02f803900aa105407a80ed0731017e02f934481071c34302405f80aa00e40928053083e03b4a68838102a200c45c0805f022e015401c94d32afa16844e3862d3525017e19c827d0f621a9c38687070c0a11bc0ca80ef16ce2d845af8b1f16d6020c5a14039846a00e402a805f07061f7c2a9405f80be4d12056ce490835017e01c805500a6017cb338065015a1064071d5c3073102b602a803900be093c1298415015a4d7cacd40ad882a1d24c2e953529a6135ccd14065a28a041202fc3810262014c092803900aa534420f841b25ee0d4c1a5805f102a06d41c8821100ca038cba980ad292e67c428a867e815b2054ba980ad35664ed2056c0ad0a5e0612071c39504320a0c4bd4065872a0e441a5835301c601943d482aa81c70e541c883ed01ce01943ba80e328ba250453b40658dd2019445740e78f52431437440e3b1221b7421a405f80aa107c0719697033e00e407381a90f46017a0d4c7490f65039e3d7867081c717fcb478039846a518c25180392c1a17fcba980550832020611882690e0e67e201cd34500aa02040cf966708360e541f6803902621ec41558381024a29dc26680e18fc61a2c1e2408180aa03d404084150731020e4b48fee8103015425181b50bfe1eb4a7c403980aa1a9c07a87b10f4e1eb425184dd007220a202fc1a9036900e69c992dd09c6)))) (q (q (ReplayFast.packedGroup 6 0xcbc39543838a2a207a030c38318ca0e0c0304331ad865aa42468330890718f43aa81ee814b029402c447daa764f74394431986323b721aac7870f6d09e6a9d827900660d5223bc5c128da034223ac68f143e5674397445ba926044a22bc40b081a3c5c8ba847b22e510de5ca875b173d10d60e2862f0ab612e431243fb87f65eb4bda4425877e5dc2211c0c701921e120d6c045035a07da1aac69506a90fee72197971c7d0f9640b939e80c30f945d9403f807e120c1fd925508fa492a01fc03f00c2494423f924687f7122423b926887f36ae418343898fbe1f8496e8c7508dd0e1e4fd82c914890ac62cf82b0870338241c04385975e23121c1c3eb07c62fb20c3ced1030e0bba13cc46d28ca54ec06d827886ef2f4c58043558c8253ea182c0310c5612e448f42dd8da21caa166c81715a9095e45d862d23a600d2110c80715762b8c2e18ad08353567c0d441d785ba26120b2c7db0fc2088437c41398fe6075a089d9f50c410176329816509850056182830d0e8e5772002c05d000a005408995f7268a04d45254113802a54f4a318285002a4d1409a800512364d24a3189170432033406796030f06044cb47841f0d4a559a089c0c1019e1514b01808d0432200c1b28a5b0c12095c34e86a70e1e67a408980ef0dae264200ac01502721064b06800510060d94192934528c60b341cf826933f21a1c2648a50859b0014b06946306ca32e43b686a12ca104e6002880328c604e420a8285059904e600a800502720d542f9925e86ab200c1b28325268a518c5288cb9073e1a1cae041398bd618c43b6813931b220a20a6cd59029904e62f5863106a90056002801526761fec9aa880f268a0c941b285b114a232e4d368c6d073d042e25793de81c3021c08595d6802b0014192934528c600541bb880306ca24bc1c3854d0272263c070410b811a0304067810b09c50dde1b280050aaa55f212bc0210116025c12b8af2865714ec07b84e286270ddc1954213815a2aca0a8d2751a4e3e5a00ac00528c64d1419283651006005499d93552d1e294465c839f0d960a9200ac00510060d94192934528c6054421a8213002a24bccf7860914a232e49694015800a4d14192815104260d9440183830626155400a438386ca294465c86da84270d94b28813908b50546192934528c60014109892f02a2518c0029345027257cc48b4213800a200c1b28325268a518c109853d30d20e0c0be9511062604c4a3983f704d200d4010838502be02dc5468a3313922a145488a7b14e60f7caef87ed07e90e161b28005064a4d141c183130d96593a1c1c15106ca2c820a8c15100520e12112c225056a0aa48da430f92ce0aa44aa42259e5e0a747a14213842660ac0024213800a084c1a99463268a0c941b28803044a51cc1c1830f070f182465c86c514a10c3e1878726870b0d943048838870700ac0148a5930ba1bea112c80306ca1534b28813901c2033c3a4869d16421a2429f895284270014109817d064a0d94401947330ba1c9a109c419083e084c0028259018208943049345064a0d94b28813909f9089620c841f04260964060836b000a518c9a2832506ca200c1fb948107064b240ba8391044a5e521c1c803073e09a432284f32ce210d400a99dc86330c6481943698efa073ccc4928686ab1a0433d810728a20c8628385408583167cc0487be84af49dc211920e815b036c0648358812b02544b3408192824ffc05680810936123c24a8f6a83a3677cb5b96bb1a65052e4c4896708f63bbc000814b03a2419a101c96f0f1a00d20f5d53b28ca53ea0aec48d0902486a0a5d08108f6420a09ec7ff08ae16fa056c081015a12442448f8a815b3dc424b925481571c3c356407d8d8a05ca002c0ad015600141c4940b083e091403e40ad8156001409e93a2815700140a580ad015653dcbe08cf28157001405680ab123618020a5c0ab000a057412695f70c6a4e4405686050296080c0fb8d4932c20d54ab5415d8bfe05f430340ab800a02ac40a815d0d4a573a055c369000a02ac0f5863b0b12111c524814683d707ac055800507060da434b848525f6518c02b82850d52114ca859961005a14f41c384e504ae0b040ca8a7106410b064d6817884af4d14ab3800483d702ac35394628157518c055875d06d2001412b8383090a16249a28135058202040928283064a3a3c0058f9105760aa491791ff0e4a0a92055c00504ae0e0c24283690de20e14a319345064a0d9414282830d4a04d438785050da61b440778801268a00141c183692ad220a41f683f707fe16040f581f5032a02ac5b54385800a1624002836928c214f21c1c13d343102060408383091612347c843839f0e124c93e43819bda36dc2908dda86d354f400240ad848a04f405643678e921a343584321a4fa0a7e5b48b5d0a422d8a04ac095053e2552055cb6716d25e145b64005800a05f468b80aa8633125c240902a822f045c5c7851f16e1019603294d085574b74ad194fa846b12e421d40ab800a0c04055946282cb12cc06e40ed9caa08d4157816481cf3c0c6a680ec81570014055905d01cd08d67108f5c84232e6c25f8e16815702ac00280e70c620aaa055c0052a7e084400280e70c62680c2b785f701560e0411a957d054a0c6423880db01920d64acd43198efa057c0e799891cee3e5a152d35f10ad) (q (ReplayFast.packedGroup 6 0x354c357803b0e2316dc4da94ca8df723ac35645f7900a518c01c866901ee15cc30482cba8c6054c01c9a5505c61d241658fff146a425415790a88ae769543a4858b33f61f843ef83710ae61ac45de8171033206bc0d9824f0562666cccc86510f6e67c420c4199908617da07bc36d07ee500cbce8751061a540420b80f7033119a69c8803928c6002ca7c87330e921d44c0e8d530d5e19a437cc4d129951abe0ce86af158519a6401866902ea0af2374d07f340e0e6a371c1710be61b1215ec629057919a631486e88c3b094c2f98171036118461d6867684c354f4387421f94d6044a01cc3010071061610f826081635914b2988c880731b8c3b388050162061401c948b0473170452d82392ea500e640281852a7a02c437180388473091492f40398b821d9cb8f8a5b321e4bec38782390071061605886e30ece518c4028185291618362e08a5b2ea6286484945e9a53a41220c2c0b10b821b8c3b38743100a0614186949907b2296c92f9752830b2014a3186e3016217a42e087672e3e1c9452d990f25f628640c245e98b821a243b396030e861c6452d97531432162c0b886fb03610f5e6838d0319f6635c67e40b18e86573c05842398e865e643b39603061a54bca7d87610472149a058d71f28c602c42f487430ece2fac37186892c0618341a694b106160d3450c88050e1e0f5c30885ff0c121554ccf86d70da220a4d4d95148c23687c29e88050e1e187420d92ed0cd2502402d8399022e1b4491e927f24f620b46a343d787fe18441eb461db43e06dc0d9823d274e18463b084b70e5118363b387430e1902c63a195cf016112762db8d4680731d0cb8f868902c60a3c0c2930f027600e2058c743016220a20c2c7432e3e1a240b188010ece580c2c58185049e52243b081b30e52678c0fa8171096e11aa0c2c767082e06dc987804b0071058e400836d07ee500cb9387e30da2187439440b1ae3e127438380b10ece518c50c92fb321e1b8c34487430016201437c8711343e06141ac948b3436106c062872f0af20fb40e5860d0c221d540b1999b285e250c0db89b30cde2c62388c7430d125c7c38386f90ece4becc878419261e1cbc2bc80390c1a18440b186d10096666c02a449dae3e2014387849d29a51bee9c7824f0e211276b8f88050e1e1d9cc8786890e861bec3d3849d0e521854a0146fbae3e201438786890ece643cb0194630016106420f871907da0ff41fb83ff261e03742bc824f0eaa250c6a345e9aa7a1bea0b3c36d02ce500a2eacb0f0bd217545f9470196de17a4380472bb5061c9e1d69aa68e4b20143874715875a1b52388c3930f6d1c3618683d9083d1bee3b3882b07b2534237cc3f7310a061420c46e9b46e234cd1881ca8dc71d0ca7c466d8dc60f6c1f38c49140a31343368c468dc701340b086e30cda2822372cc87192e31341ed83f48dc730c41ee8cb482c3058461b412392c220fc4ad88e702451b5636a8c3d0e7e33d2006c00d19b11b2e39a873b180519ae33585dd0d951b7621e92888db7639c66f46d58e761cf461841438c6203fc03d9489256a17e40a185868da719ec2bc46c98d9219aa357c6af07d20f9c20c8bb507da5e12367c2ad11051a863508bc28d971b2c1f483e717511b2e61983eb177d1b262f486c78d8e0fa41f38b048d8f2c6c1f58b068d430fac35046af809a0fa4c3e804c8d430fa461b46978fca23bc2db88191c31132e48188e70fca23bc2db87cb016e15846468c13099637f234acddd0a3e382a33fc573022519eeadc9aa13436105a33bd9450bc66392329cb791b9e17545b445098a2e194cb5385088c1765d41d485c685af2e5c02882d681fb522407e81b08a13182c70044e78962109c40f84230a12139a338c5610c27145c2db86128ca71cf42b496a7175604b461a4641951223ba305c5170e7e182a091c93107e212840914293ab8a0a4c3644617b50a270c17246139b0a390c6468dfd168a371a15cc69b057213f22fec295023a60bc824816d29c917dea4599ad29110b2e057966f0595174e55485dd3225099e1db83b316aa2d4c1338b568b9f1abc35887490e1d0f7e1d983b716b50f2e1ef83cb17b50f7e1ee83df176916ce3148620893b686c24e45a19bf60244645459faf1e07522c0c33d24090c8e505873506450ae606580c1019a033cb2a93730571154e0e887a501dd15463f8897284f713f413d860e898f088426386ed29961fc4555453f89fa183a21cc021139a27544eb89d313761fbc5db40d98872247c0e580d9097514ee2d597170d0113ce6958da71a5613ca0a0c131028200d2297d387007d14b63a195ce86bf013c1af45178a2e37e439f8c888a2f1cf439d8c7a8a0b148cc5644f3867e319218bcb1513160c5c58644f18e066622276c66f061e263214fc29f19061cec65540c381863f5a272c15d08220cc20aed9e102ba334226ec63b0bf612b4a5b9987277607a4d13960889a768d46f844c795a22aec11081fc896b12cc28b41598dca12ecc9280d902b21882197c7d70fb20cbc24544a79c5238dc22c8dc48947386c7208ded098e39c224dc23500691266291851f18010a7e39f873d1c35045e08b829e892f11242a844958016532a249c8cb07a512461c9872a846b17ec11a448f83460e62245d7f934ca1882082c1050116034c3b5803489136994a87432f866e) (ReplayFast.packedGroup 6 0xce400587e51aa604f42838837299616dc41f857d043212f46a3457d8fe2659c7028a5f1c9d12f634388890a9a17bc233820b08a213fa24ec8c1058e0c860838320827b00e407b80551aa6518c17197f118fe00ec19c800b0b6e141ca6587f1027a1274081c00b1aa6532c3e487c70b6e1f9410c80ad020504f63f2813d0979040e0b8857d082a040c11e93e9333d15f66a9841b07da0ff41ff9331035e04943768c8d1a96508471f45078016518c07b97f1007231fc02a82e30b6e351c21cc0391aa65fc463f803b00160bb62db83390fca0464a6587f132ce04f670299b91ba5046612981710c3a17cc95b81b481ef00ec01c8805027a03dc3a8834f069a0d1c359870f29621144b4d98f106161f5c172808b023213f207bc03905da31fc07b813d28c6002c21c857d092b0db41fb987104ee1f5cb284439807203dca31813d04c209dc6a982e309a20bb463f849484ef0db41fb9565261a124a07bd463007200ec09e82770672002c1768c7f08720b8c6a980f70b6e532c86a87ef0c7a39a46f28d351cf910e61b683f72aca5404c5e930d00660eec05683cb8caa12ec3df42edb0b604f213bc25311820b1cc4281070a0e15046bf81a6827b00ec01c8805027a1d441a7834707961c3c18589d12d365f943eb989a827b00e4a31800b027a354c33686af0cd2002ca31803b0cbe00e409e9a2304ee19b440286af0c120bb40a98d5305c61d24d2a83530d624fec03d87df0fae01c45568059082a524c4d984390a7e05d433c46af80720dec63f94630cda04f417183a285db054c90791cf207643441768a348cdb19b4a31813d05c600ec19c803900161f946a986af18fe16dca6588370fde384c41f8e6914be39f2357c13d007209dca31800b0e92695435887df33f619e62688d5305c62684a65466d807609dc1bd825308360ff41ff88050b9e086438780ad0d1a4cc4cfc84308cd331fc3b5427784ee04f4a3182e30072002c4d0849c84ef10f4a31813d05c600e40058d5304ee31fc3884277827a00e46a98277321e518c50c803b05c6002c40283530696522414c8617082a667c4d086f88c2f06dc4f281ae84ef10f41bd803918fe00ec09e946305c6197c00588050e1e29e4170413d807600e44029565317a643c34685ce807700e401d8687027a09dc3a88307061a05cc76980a10c2e1124221880110f9185e400990f08a610b4214980d20fe410437744c988a21124400868711d909de01d97f1007231fc09e946300164e4420c841f07da09146a385b712860eb4026875913fd04f601d97f10d0e00e409e8751060e0c340b98ed32962014413b84490886185c83f8801019255ec37784c908d5185e16a887084ef643c2298617085a603209ec13d28c600e401d868700aa0b8cbf88c7f001620146a982770cd21acc41380b1083e047411185b70cda351caf9818a8cdb1f942db94cb0fe2659c72797c71ba519a601d813d08a2112434385f7900257cc476445f8d9e0ba21d1c00b093904f601d94630072015417197f118fe002c40287e51aa609dc2db94cb0f8e351c2c584190162107c11185ab074604f4ba08fff0e5e31e4be38c9a8747049496586ed1ffe323209ec5ab0d0e2014bf8800b28c631fc6a982e305c210f435988270b6e351c02c813d07160e440d985ff3066117a09ec805100219940e5813d0bfe08c209ec1710366071c158813c85c72b0c37383e915910b863f285b712da532c48487c70ac20eb468342778016518c01c803b2fe201543578c7f2c1a127208ec36f0239080e10180350fc2119c2df40b190024d8c98682e305c24a7c26d827701b627cc1d185ad0cf10156400836d07ee5594a01930d353e0e8a01dc03b00aa07c402a953d007202c202ac039100a01542b9c751060e60743b78751060e5d543868367340d15ae1b7829880ab00e4c0e805528c6002c2b5857318fe15f66a9876a8ae715ac02a80390e920ab6156841e8ad700e42b58c7f28c60154005981d0d5e12722b5d05d0075015602a803b2c1a107401c8c7f28c6002cc0e80f6883b18acade4055807200ec4028054834f17e455740558e92583420c841f049e668c20e856b00aa06640d38c450b9d0156a69857106ce67e402a45718ae21a6c2be942f036515ae0d194d30ad615dc38b87df0b9d10763eb839529a6173c2be94890aee06ca1aad9571281029e2a6950910b6029a156c36b25da4e3c1aa4261abfa1cc42a685eb014f0ab404d814e8077201401d841d04c2029a20ec039007654f4058cc7f0cd2090ca31800b0fca01a46a980b112b6258441f88ef035b090c33689fe835706ac0d642cb803a00bcc8783f2807700e4402803b0ea20c1c18682cb07971c3c359805134dd0b2ed2a975503430fdcd0340f79aa613441e586e7299500ee402981d00762014c0e866901ee17fc16588050cd203dc2ff841d0b9e1f743ef87d70e2e106420f83910342015220ec039100a19a407b85ff28c628643a48199036610641c8805481ef19a401c9463100a03dc2fb8751060e1dbc3a883070ae610723b7c70f0d6663c430b441db4aa10741b582e48ed71f941e580b10dce4ec2388c5b71136532a1e5c72f0e2223d41e58add03b2148cc90472f928a16dc656472d82e206cc98d804b318d17de40280390cd203dc2fb803b8e1e00e463f94630016106420f93630b56))) (q (ReplayFast.packedGroup 6 0x65040968bdd087e2f7a047c2b90072518ca75800b05820f0c0478c7f0b6e0be43e187ef1c26379460f8e3913de39a217ccc7f10120d9ca65895b09962802047c00b28c600e415c82c1011e0be21e1c805302d023e0b888030e920b0415c808f02061ac2047c03928c6002c21e89a1011d0b0615c803928c6002c1bd82c1100605c415e42c18c160b042688c7f29d60d9e404895b29961a5c621995286a7201403f43218dc6173a17cc4d129d6201438e99c9319e268440b83f4811f2014a75871d3392633c40b808e85df182c15642b9900a00e4a31995d05f20ae43b3843d0d121d0c01c9463001611f4c8786892c061d0c3bb82ef100605c49a887e106da544cd5099c1078615e2177c80505dd0c5e1d68c2c85f35c7c39282b90ece10f434487430072518c005880534aa1ddcccf82efaea60ab2176c03928c667da166c6892c9d0b0630584d11012258441f895b120653ac33887cb0a12532a15cc8052e3e0dec38742ad900a6724ce5859f319d08ae2a782e92902044a105c7dd0e9a415202ec8e5075e0172081c7dd148103a64c38316814f31fc17188ee80fb281c39a873b2ee2386203bc6b1137e01c202ec7350e762dca02ac685174d00e601d85c1100a015402e953d00fa00e43a8834d0d6652240f88238807300ec2e0805500ba2014a9e807d0072002c63f80770c72029c4d598c508ee200ca848451089204dc22184fd0ae901de40280772fbe296cbf08245159501f64a683211269017602a803b0072518c402807d0ea20d3c1a686b329625224074860d0c3a01744e8870f07ee040a074c8f700fb00ec2e0803901d201f424a820a81371534224809b043311442248c6884172abca93953f0856220a0f4c54d21aa22240b899ef0d8a1124105407d807200ec0f4946301d21704308817100fa1b14c3041e981d20154318803b0b82518c82e82191a5202b41038681045610541cc90492e22216c97840e98076518c3959463007619ac01c85d300aa0ce42e0800b100a03a4bef9753059a5f840b886c5043e01dc3a4835303d1087e3ac82f881d300eca3180550232016e1d685c680ab015402d81f10c7200ec2e08805014e4e444d598c508ee54242288449026e31a2053c13f048a69340d6405b80aa00e4402805b0ea20c1c2b9951901161a1c4008507151d016e02a803b0b8200e4a31880500b603a44d598c50a9a0ae4053821f104e0ab215cc6870992082a10fc54d014e1c3c41389df0d5a69c4228809b057103a607481898482149a074c05b0076518c01c80550b82087c16098150baa1c04048873f1346354c318853b0cae1b2420387e505da13242c38125004e4e8c41280b105de062443d8ed103c607840748be485db016c01d9463007201542e0821f058260542ea87010122354c318853b001620143f282ed0ca61df438789df203a40fc21e87912c850bb682e8054858357f4398876d04c2053c01484c8843f18c4a01854f2e22216cbff40a18a9e18ac10f405b807200ec2e080550b165834c0e807d00b60284343880101b3153c315867f10f9028640285c10e1e277c050882714d62f52050c70f13be112435686fb0fba05a431580d880fb2224c048aae80b71d24bf8841d0832107c12799a300b652242b894d280b75fc43a483670d6267e43ee8aad2cce160a02ac03b100a01543a8830d00b64e44bcc80a1256a08e202dc0550076518c402805b11ee296a02dc751061a52642e0960d2ea618340b8807c80ab201401c803b00aa518c3f2805b2fbe5d1423c8d3906c66064a1041e98d625224306405b8076518cb06872a80ab0db41fb805514b65404ba940558b82583450884848077015402d81f10075059e38786fa80bb1d441a3830b0c3a1c3cbf2403b900a015402e805b007600e40b341ad8c72612a0b3d53d015a08640a488c302ce1124359956b2a7a086405688c302ce153c224816f0b6a052427e86390afe0b04d2985cf100268cc12181ad2902186ca16841a835b07ccaa5841504561c2a0b3c149088628dc1e5405d80aa016c31c953700b903de1d6804c80bb015401d953d1a52016c24e94630016351cb95863d144625e202dc80500aa54f401d803901ee1d441a683470d665224c8792fb2ab6059cd428087014254bc229842d035a07a4304853d00ba661c7b1805b022e07b67c382b5239907a61228616835b07b40f4862482cf6aa402a410380e25a6a07bc0552a7a00e463f803b0672518c00580f702ce16dc0818d4682cf090c6a989ff142e21cc3f6804d07ce1b92081c03900aa03dc1218d53001600ec19c953d18fe1f9441b94cb0b6e040c41f857c81ef00ec40280552a7a34a431a824d0d025cac0b380f700760154a9e8d2935525cac31e9463001657441f68979142e10e207bc80500aa54f401c8c7f0076518c00582190e1e0b2cc5e95651aa603dc0d685b7299613440818d46835b285cc9981ac81ef00ec40280552a7a34a431a824d0d025cac07b81678c8e181207bc03b100a0154a9e8d292e5618f401c82190e1e0b2cc5e95651aa631fca31800b2ba20fb44bc8a1705d9015601d80f70d0e01541a681732962059c30ec7510616022c34381731002141ebbb84bd889223b20b3c0550ea203dc343817300760d34a58830b068e200401c990f05ca04f60b3882880ab03dc01d803900aa518c17197f118fe) (q (ReplayFast.packedGroup 6 0xc162a78304864300c42ac42638e86098a08ec69302390c1e22589da86071fd446c43018e764e5217cc73b2c2d0bb6286874a85bf1cd456542d781922472165c68711d507762e481dc833b27fc0ce42b98ffe2152033c32900cd098e06d8bce8487269461040e5a5d203920efc7f503bd07c63f9826282ff18ac321952682e70cfc40e4123ac5e5bd4174407d8c72153c46181c50225004e00980450d0e05cc03e803900260114a3189a5100a633c3a89a4932ba1a1c0b9843d001667242ee82ad2c8a05c44ad896317d6240c4948569024a06cc0d785f30446640c38e40ed8446185a047c6cb180901f63439777089217da022d4630072004c02285072fe21c54d248805001601f404785e30ba21c74ce584c90ed9023e2d2835280fb004c02288010d0e0db443e4063abe6153ca9f8441132d011601c9463100a0114cae405dac9e155418340458072004ca318805319e017443489a52fe21c5402286870016018c2e0860b0786090c0b882470d6222dc55840638fda1274553806305b5017601c8013008a5fc4a31800b0ece090c21e99c9134a1c5440298cf055a1244b228303154e048caf5404580265fc401c9463001653ac0228c7f3392692c4028869103267243f294cb12e21f1c482807c808b00e4a3194eb00265fc40058767087a672438a83010e2a53ac4028045078601fa022c171100217cc2dc401380ba004c0f882ed0752004c02e93330072518c00588050e1e5c7c434881901e629940474013802600e4a3183b5002605fc01c9463100a182c19083c2802700e4a31880532ba05fc02e8805002654f43a886b280270ea4a31803902fe1d9c23e800b100a6724434870f0a0e173c40c82cb0fbe67ec17c99cb0a96303c40286b300ba518c01c85070e1e173c3eb810302d20fcc09d8827048e07dc02287df33f6672c0ad83570ece21a4005877d0aa218f447c8adb00260b7c14c80ec8487182c18183c282ff01745f7946300720ae423e843d00ba002c1d4817f14ca090c1e182d729961fbc2488d7d19fd05fe0bf860b076a0c0e12383e082ff0ef42d282d708fa10f40bf824707c20c0a205c4c1144d0f86c8785f302e2497c0d8804b351600b44f343b588720ed21ded90f06da1f021d4d53d00b90c0e17c94ca8603182c24842b9900a0174a9e8a6882ff0ed40bf849085270a4c4df421f9c02387470a8db5306a383a10ece432d4e397a02ec03928c6201402e995c82ff201450786d50e765fb202ec05d0072518c10e821f060205fc15c42d7ae920ea452642b9a8c6002c0f482f906ce0ae2160c3ad199d087e01c821d0602518c02e82d70016132c160821f02fe2fa45c383e108ee5dec181851f0ebe1a14c4e8abd0c7a12843df42c1902e20641de421f82fe0be43f2883712d624cc41f929305820ea4026996f043e33a42e88d12843f087c2059548858365b41608d5d1ac616346b044cb80720874a31830102fe017416b82f900160ae6404895b12b224dc94982b9093b532c2db88192fba5c2a180c21d100a29a210ec05d0072518c00581e9093a0c0410e832e811f201443499cb0e3a023c5e8432f95be0d9c6a984ca843b0c04a31803900ba07a424e836705f21d2400588052c061d9c22884493396110c404895925261c74344854f0c5621f419798cf117a1d542bc95c504390d9e94583a90ced0c06402805d03d21274180803928c6002c168863d10d2672c38e98cf1032173494a83670ebe0f8437c430186020172283c3b3075a280a265c2f929960d9e17c88051012258443498cf12660ecc1b3449da0ba017223eca830691116e3f887ef158d0f2eaef8a9c8433580c3b388cd04310ef672d85d11bd50d9e39b86bf09390d46a9f82e90b2a181a1a4da2f158a31820f4c5ef03d10b5e31895bd04c10b062e88d8d1b1235b426583bc843b0e640b6845a81570eb4669408f8e6e269202ed4630072672402e99cb0a962014305800b319e59144ad890300fb0ecc160405d811e0b5ca318039001620143f2805d15be354c10e817f11de256c03e83c30a0e02ac2ee83b480fb16dcb29807d1c7108763a89a55069211f410e83510795017616b808f0072518c005880506da11f402e8367076a02ac1e14367a8c600e416b880506da11f4005805d0bba0d9c283c08f0072518c40280ab2d690d9ea3183c282ff23941d4817f176236820bfc73b0e6a35c202ec36d02fe01742db991700fb16dc24883670fde643202ec7e511ca281c1d4965312b62564949805d2a020fb403e8da1357a35ca02ec8e500ba5fb20bfcbe907c211dcbbd817f2ada5e12248c7e505de256c40487c3321511f6d2a99fb32b90bbe481864085af20145348767087a023c16b86892c061d4401c946300162014d2a995d08fa0bbc0b2c77733f6667cce0816529ca124216bc2d70ecd132e6c6873b1ad912766c587371ad912561d68d1281571d4437180aa88ef5edcbbe4307871a16fa15ec8030c520af44ab8834843b26fc401810300e20874d0393bd060d0f2ea5881728573208c5f4977b15be28541f0408f811e00e4a3183b50872023c01c9463001653ac15c83cb18fe20142db97ea8797023c15c803928c653ac005880506f60ed450797eb102e0f2c2f385d90bc20ea459b44398bba5ad21e5c7ed299657fc39b873f30fd0be63f887ef11aa314a160c5610ac6) (ReplayFast.packedGroup 6 0x15540e9822c8d7f0cfcaf0417582ea167434d848f80b213f222fc1f928361e543b3845e874f106c2b5841884e74d04247841a810709cc1d380828d271a4c35f4561887a206437395c7136231fc2b087f3089e241c480827b12664a4c14686c12b565dc49978af90c7e395a40cc7e70fd233ec0268cfd1a0633fc0fd8cda8dcf354cae483fb8dce0fecaf1467f8fc219fa1f8c3fb1bfa0fc47184815888e113c2214795a6825a3c34d856d8ffa11442b684490f290a8e3be884b240639dc1518f9728161f2a405cb830762360a0d4da1f035116a62ad85a90c5a689c30f48079d0a38f472c8da30f0a39b23ffcb77076235d23fdcd37112e368a3edcc65193232bc64a878519151f6663283b116511f366d383b117391f2e3be884b2465162e4e5858a8f930e9463247c1984604b471e47bb9c6e04b460e42f5967a6a8cc5942c3b5522cf20cbc949111e0cfc443879f05ea50a4a2d8851032e0b0a3dcd14f30e9170e40b87cd1cea39847228c290b861ed23d9cc8b025a2eca3d7d3eb08311eb64009071253a20f217ec36d05fa55941fb88012b8a124a3d4cd2d07562e723d3cce707562daa3d2cd1b07562e423d1c3ab173a6404594472b8e560eac1d28b4c8f230eac1d28b4a8f1b0ec459844af9022067c2574785aaa6103499b44af86ca12bc671477b9b3234723bcccdf074a357a117c5b9045e333a3bacd8d074a343a3b7ccdd074a35723b6cd07074a36123b5ccdb074a356a3a6ccfb074a35e23a5cd95074a34623a2ccfd074a35ea398cd2f074a36a2397cd03074a3602395ccc907622cca365c71107622ce2245c10301b2035c24586ca8e532cd41d88cca8e4b662c5a083b119ad1be6c6e83ab074a1be45a4471b902e148cbe397252a651c465a983ab199d153667283a51ac9062e2a68441031505e6cff935f2b6e0e7406b817886ef2d245ab8b1d16b60ddc381870d8a460cfcbae470b8e160ec41d28b1a8e175f5c61645e58bca175c5a647018e020ec41d28b368e0333341d58b508df3172c5a745b18b620ec41d28b068b632c241d58bb8842f16c4013c02733f25e8ccff4027873a0e6c10b80268dcf1fcc3fa8e228dcb2fd46e48cdf1a760ca46de46e18c7e30d236ac7fd005e0a6433246cf865a0924357c0110d5d1b2e3fe88c7073106368b1818d213115ae3fe836b25da4fac00893a713960e741cc93230ad51b26c2083cd003a0a6435e46bfa1220aec77346bd87fe05dc1cc4693855e0ad47754273874e3cca0e9c27303a508b6349822c8d5f106431280ad27d1035648a82a901a91a868b082a91e251a5e0139678845b1af41168f228d270abc14e82b51e7516762ce942e8d0328d415a8ed083a70a64cfc81d2884b10943604679a29e0f741fb94f70ce361d45e5466db03e200c13b41dd967e2f2c0ee8d108cd70dc4d3c421582ee085414895128c472e0c7178227182106f6258862d29ea188c3ec87dd0fc258cc0de839c8b2f1fd42cb46698c024d02329c4a1025d1896cc898ea8bd71924255829a84c317ac2c482608a6b25244be853489bb1ff43ee87e10f710616b19818502250f4e3fb85dc85d30ba42a7862b29be04dc01a84ad09ba1efc312999307a6689c271464baa7601722d9d0490b65190e3ad83e48b6766341cc96331ec616ca320cdd1175a37a231dc6290c921c6c55b461d8b8a63ba306c36d07ee6ab4c42460b96f633041f48bd887bb182c61f83dd1981182e1f383db18a117f62a588da8b37205c2cd45f79c4636fc71c852303bd179e40b9a4e8bc321b445e422f924625f42e741fb845e07ea2eec54b308a07f22ecc7f30eb620dc46f95e28bab205c3ad95e68b8f360c71785c71b89174e2eb87f308b218fc84b45cf8c7e233c41945358eb614d22e4c4b1025d171e4e08c108b7f205cab0422f925a08ba2dcc5d70a9618fc9a34535989e5dc216bc53505ae1eda2cfc16d0dc1044e315811287030e047388cbf1bd9086ea7a842701f64cac43f821b0cb116362698e7e8227153c08945878e8a53d425883828b070e04a99457d80164e44a7b83ed07fa0ffc6a3810732a225e22bacb4116362cac1ee85b68ae71a842db8d1c8ae32d0436385b68acf0eb41db8b1a8ab35d2c59b972f166114ee1a280dd0f6e0ff419a999e820f041c06e853506b1149e68e8d131986206c5e84511852a4d42284cc570ace17f209fc631048e04fc536883a89d70edc1d68b3889d3208483f9a6289bf1664146992c820321749c2810109d5070673e8e650382394207ec0fd03650b061d982c089970d9401480cb0aca4502264c0dd09ea22fa257d35f073d12763f687f10766364217ec3f705f91246400982f07361bbc0b68a46891305d424497a0890705b447d444581b60cdcbc6410b8c6e042c22284af05f613a223ec4050521070e7218e271c5a070631f88332982198a069c1c10c961d8204ec7450962192432592d5013a03745e387dd01a6070c995438387061ca223bc46b254e1444b9543d38c76137cc3341c18e8a12c421381c10ec2207a0e0c63b096207043114375819210820e2c1c50c5e0f4c1ba96408873250c241897882ff17ac635864702fd0fce6b68d7715a635aa1f0c3ad165d0f0e1d68cee877b18f41f243b5875a345208cc1192c190ea61d68852857b520ca9d82bc86a70eb4516432986c61ed20b0cc4902c1))))) (q (q (q (ReplayFast.packedGroup 6 0x70ca998eab0a7a3f643a7862d1d4e295c745847b05de1db213dc52304921c0c1d28343188218fc65d41fb93da148c13487030a461e241ab81fb0b4a53ac64088dd0f560fb409c41fb8a46070c0fd8d9084d753ac2968a6483f7148c0e18d9f08b207ec19f85051b4a0aac753426998b2316c6338c5f0c7e5a020f8c63f03e109261d28c3484570b24906421f8fce1fa466d40938126655c355420b8fee280474186850bb9047e3fa863f03be19840f883ed124a26c451589110d12047c10d41f18cc25554bdf41c3902e562c2ea93992a6618fc2088d88830b260c48889250b9d05265d2813780221ff409b9355276e1c040e087130e1655344de872502922994381873d0e190526aa687fd0d12593c34487430e161f841b6812f0b4a1a243a181c1137a1c4c39e8725102e161ca9686f10a0904de33487fd276e0044aa68185043e18e438086f9137a1c4c291870b06ae1ff409b820b045607c43a7856d101e14f437886a5029201e4124863d0f7e53540e142498e7a0cfc65d41f18ffa55340c28639041607c4115c87d0fc20dbc2bf885b1569082e4cd820a83e31ff42b686b102f24d643f081f0826f52e409b96c50b69087e3fe8689043e114425e421f8e861a2410f87fd0ece4d6411384dd078a4152113c2690eed087e3fe802f0eee199210ec6f50ba906163fe93b700221c0400894eb0e4a16c44de88170e161cf40c2935503821c4c10089c12f8e089c1bb42018e26298c1d285e483831f9c3954185802216c44de872529d6061410094a7038208a411385bf16a5080600889bd030a0d5c0a9825b0f7a18048449179067e28d20c2c7fd030a153c100810330a508063fe862b030a153c24541f78a9e18ac3a1868910fa0c140f8c16b0885079e51a873d025507063f387e9170a3322008d7c100210366347929d05b90046aa6801080931b946008c171816377c21f851f1ed5004606c81e700225a3c35386a50d3a162c9ac93410ffa1834b14933b0b821bc40fb83ed26be0ff4ace89850092107c056821306b2195407c85930976573c63f881926b211bca5c817b05c6072cb89830f0c4e15240f881c11bbe0cc40718dc300460804a1c8c0917fe0c0c5fe40498092069437f41f19aa6073c0f88bfb1b8e236c67441f7883600469a087fd0c1a0914171968f2e82088c99d935908de1a9c352869d2c5209f42e086f1054a09cc43583ed07fa00441b7882903ae354c40c862d0a7a31fc10281cf0dca07c46dc80c31bdd07c635c95e283cf0364b4786f1268207e49d094b90d3a1a9435381e7083e106c15289cb2b3e02b410983ed07fa261406e80f90b2631fc8f686012b1a1674b3c866f0396045c1878b15163204e458941e7ad1e036435295cf2d1e03649a0826b0c020a9411186a70d4a4d649d081f90b821bc41d3836b25da15acace93e32fa61b2423685790b2612ec1028313039e379c6eb80c31b650366aa680d88387057415782bb1cd50536cfc8391003a00bc51040d9a6821704b4786f10ffa0364196814d267658a4306824500d2574429680ad042616f41f683fd08e219541ac933101f25184ae796790d4604940e18175044a020c0e9865d00da37546518dd9084a37720e1c81901d615240e0cc7f1aa6070450b88ef0dda25241f88e428383354c0e0819d1582070c09c41c18dda0fea0a6c0d92d1e4d043fe814d0c0214b43be81c10836107c1fe80ad28f2084c1ac80f928c2079c2aa95cf2cf203ac34c97f50b3a11b425d822503a6045c03683ab097e33620f3c7fd0e4259e20e0c0d9029a5a3c296877d2682180419686f12e8209240e080ad04260d6c9f490490732168c2d3946118fe18bcae7861f0c421a8c25081e7044a045c1d5804d03a601b467481f119c1074e14e82a90629070e0b081d90a4606720e0c0d904924d040a6968f0c020cb43fe841907fa0374ae784c30ca21a6432541758d420a7415a8f14829b036419693410ffa17b431c8175015a51e410986cf08e2106c1fe835901f207dc34b88290af615bc3a780eb044a045c0a683ab0db633920bad3410c7217b40fc832d083e1e5411540d9a6821ff406c933b2c52162c30681c1015a19540e183fd00224cc40ba81d3020606bc36a8a31177a209c3a784bb0535074e06c933b0ffa58a49a0860d0b16070405681c307da5a3c1fe821300224cc41ac80f902ea4d8c17185c10de20e340cf81690722524c13d8225012a016434d844f285e15242b08c2709322fea0bac68902e9070e20d8273049e4fa20e0d3410ffa0364306858b2c524cecb4785c10de2106420f83ed07fa088c12781a32e82037408186d5039605d411699f901d600742a4984103a631fc40c8d5305c625c44b6896b120a24a494981c1043e38740e1821d087e37ba10fc837107e25b449483f12b926424be38fd71b7107066a9881905c625ac9498837107e25b4494897112561b9c19181c303821fccad5821f087e073a191d77106461d64aa49935157d0c8e0268c1b11b638ca0e9c4ab0c5a1d3cd1496c882eb1d0c3b380bd321e075a06cd68f2682170437887fd03f234341d382e307fa0ffc9f180dd03a615aca3c80f901b218040a98175020619bcc19907903961554d5080eb0af20c8c04a8b0b16322c5438d8b1081b30e9c1ff81f926821ff42f68185020603620e9d3410ffa107cba0845f0c02) (q (ReplayFast.packedGroup 6 0x2ecc3d98ca719420524c5389ef19050526401855502e21c5c1b087692a7a1ee431681992c9a09f431e837f1142611a097c8030aaa05c4081876904f204bcc5b95228243004404d953d01f60eac3dc985b051a07bc2aa880303162c5c30489fd02a62e0c5ca827f0642425437e816126b24e8413790d116ee3bd401a86a70c5a0aec02798770f6242a207dc09b01f62004c2e87070d0e5fc402b8a0d26b213fc14a85fa81f700441d5809b01f654f43dc8749038a09fc2e19329075604847308e1f1cfe391428e843f0dfa134c0f2412184061fa40a48aa3153e37ec0908e10838b32bc4fc89f7191632540908ca0826f611c1df983481f7616c04dc7e900a6004474387a919565fdc40b83e704fe026c401855502e21da46aa8363021a071431782450cf604dc34380fb19523a04164942104924a6a07dc0fb27be0a7c25084a2826f200c7438e7b026e217cb2487f319520ef20e2ce410bae32ac1f387e9184a5dd40b087a112fe386c455843d104a02d4654410d8c56099204dce5d0b9632ac1f387a91d0e1fa4086809b108a0712146c7490b82296c18d81712fe21b1413dc3210d622ef407e419982e2200c13581032a7a1d243588199089e205422385910a0267ec9a88aeb07fe053401784ef049e1054c208bbd0a761edc34985130f660df476882eb057612048e2426b8e926174bf88263889e205435380b90515086639c804c840738a460a81611c0507a634485c882c31cfc4f741498b961cfc28e85e6826f155440187430d12161cb27829f06da194c251410daea61fa47438cab1cba0434720881707ce13544c1896d117a04dc654410d8fd23a1c6558e5d07ce026e1c0829f0bcd01f62f7831b03d101ae1e485950219014e008870300fa0eb4029871d186e1cf403585c10cee5d14a9f8063013501ae68e85730b6e6aa40b04053829201f42f183ad07660edc38180110432098c2f185230fca1c0c029873d067e1e7c4a5895d2f222024b2287690f86285c28240538bc6148c3c48c4118661fb498196450c7a18fc4b08963186a238c494880302e215543339523044611540c2833b093e30e421e843f00d61a1c2208c310c2e60cc101805317ad0866cae85670e7a15d4d548570829301f42f18523075a0ecc1db8703002208640a48263b19e09ac18b873d174105262f1803b083a052453a873d260a1b846204219b2ba159c6a3803b0e7a648459c41c59896086440081fa837b2ddc1d58cf680fb1c0c008807d2ee606f468d8c9904fe0f9c73a8817067e1cf473a929b11de0b144a499350eaa1d642bc8e6c837b01f400885230f1206f4399873d053e32a46578c8b02de12c43448ad927be098c387880102c656740978bd70aaa10f4a778c94837b06f438185232ee61e240e284f3320e5d74c6741c5838a0f748a79aa90ce10716bb98703038a141440b81ef058634c413f85c2838b148c3818caf08f2205c2f3958b2bce09ec64a82230eaa1d6440087690aaa1b4c65341bd8e06148cbb9878932ba296c304818b0e7a0cfc3cf8cbb1292254431e89290cce088c0de8505051a6ad41ee8bcb07ee07120dec1ef31660b0c75e81bd0a79062e61f83ab165101f6381807d00221e9438e8d1b0fd2326419f83e70a9e18ac39e87890b1639d440b82a32a66062c220957d0702265c174836d0cfd0a8e3c482190b0501f638187890022148c03e995d06ae13ccc83816f0e7a084c3878801053a14f462581fb8a9e07ea14eceab1d51084e7578ead2a6505be3e48c3e80fb0044315821304ca1e2400882130b16153c089807d088255f44cb837106da05bc0e5407d8a461c0c3c4870f04320a7c29e8ec31d8209ec1ee914f00fa19c213dc7030a0a32bc0e18ca084331c3c2258c4b04f60432109c54f0a461c0c3c4829d100607ec0f78219195219b426d828d07ba30fccdf833f0a0a3a8c1098ea4853b153c30395272a7e5a6403193a30a7a1c3c1aa428d8fd21e8a13dc75d278a0a8a134c00b0872086c07d83ed0bd109960c595bc8077153c400868703f6541401d424987da0ce4147421f895a16a210ec7f10fde391a0fdd8553119077e14682648293178c3f2852314ea5e44982896112c6257431e883f12521e5c3cf86670eaa0ce4111841707da0ff41fb814912e2285cc9081df1a150616b228961107e06149bb41ef967a62cc1b682cc8387148c10e41858eb60fb4b96879c8293354c2bc81ef2b3a011209bc755023f1a2421340118022047c09b954d0a9904debe0811f016e004416d8149043e04dc1d28ce9185e338439e86f70bb104de05b8d6918aa358439e86f70eb6070a08fc011023e04dcaa6874a826f004408f813702925534be08249267607ec3978731074a1dd40c28d208493004409b811f02925534be0817b1b52366c6c08cd314c22974090933b1b1904862eb8120830b13540c285b8824318fc26a85b92d02260c48789110a4a146c45e8833120624943b295590cc604b49b5411f8022047c3bd97c102921d143f388172bd60924090873d11de1c0c1d285351a29092640b8d9318ba1c0c3ad873d0387572cc9a411f826e4cec0a4852300221e24be081fb03861cf41348249074a047c62041fb8bae172c3a641c38f120d5c0fd827b0e060f8c1a085230f1262fc4a4894712a24a4c4948667081a070c3f387e907ae17da0e1c5230f12) (ReplayFast.packedGroup 6 0x1fa405b8ded0e7a0cfc41b929b107e0b141648de90d1215e43aa99350de2662415c80f6813700ec04d80b904e21fc400585cd1012256494980bd10660fb431f94bc817b0eb467440b9875a337204dc03b016e00446ed8c7715162a1c6738dd10fd209fc1f3809b0f1204846f1970f2a7a37c45fc863f01a237a4c2d9753017a02e439f8db681a31d7c39c83e4817318fc1f292eb2732602c3aa87630eca07fc078857903024f6204dc03b002231dc67383e704fe1fa46e88ddb016e37b419f873d11de4a6c41b897d058a2274ab28d3f112e37a42bc8755117a37c2029c4d101a220244ac929300a60c44674405380a60ebc6728cdd31ae3382029cb6116d2635c5b2403b8022014c04d800b007602e409b953d02c6043414680ed075a013461b87390ae503b6029809b007602e4008871d026e058c08687690e9203b20b1c053013600ec05c800b024208741da8611101225844998163075a013468e98351a11058e04d803b0c22014c05c8121043a54f4005880930b6256c48183ad19fa34240ea9923087a02d41e14137875a5e6a05cc3ad1a31028621f897e8077026c2f1800b002200ec09b80b9319e351c3b48a17021a058c6a980a129960b843f7843d30ba0e5a0b1c0b9013600ec09b8d47021a00443a498cf0ed203b60d5812e817304dc01d809b0bc6002c00888170fda59144ad890301726574a9e94eb01da21a408699c907ea1ce409ec3b3062d03b6008809b2a7a6574401868901da0db4d2898612a021f8c19999c901ee152438395b7149d03b646686890e9205c40d5807d04f22ef40b2801d00661644280946933825d6205cc09b0016178cb22895b102e04dc01d88030fca04f4c0f953d05c623bc4d0803b013604f440b87e50016178cb22895b1006607c09b80112a7a0b8c0b188ef017205c43a487ed04d6040c31688bb09525934c19844f0c7a2ef4358810101da151a0b1c8032a7a026c0b181fb0089058e401981f05c6026c3f28191017223ba09ec1370076200c3a08689027a00ec09b80112a7a1d04401809b02c606ac13c819d008a04bcd0686a733da18249d080ef0aa6140c2bc85553542227a0d5c7070f5906764018741033315540f44163900607da09bc09b00a604dc055c3b3015504de04d800b0bc6014c0cc964512b6205c150803b0fca1da40b1813711de0eb410c8c3c83330eb4697413780a6026c01d82a10ed2058c09b85e300161f9440b96450292256c38a88ee82c71e3c1d68c3c82931d0c34381711006064407b80d9038e07a209bc053013600ec15081711006178c00587e500221c3c4dc807d0206594c4ad80f7033a044c50088ee822705c440181030e661c5437d82630d5503de3a1971f15b21d74131952c8077026c2f1800b002200ec09084d1101225844ac89332526243407b98cf33960b0441984590c7e0fb426f86c281ef026c00585e300760484268880912c654f43a480f7022601140a481371052500cab283f70832185417b83f706da1d24344822709265ea4540413785c604da0a4c14931b61cfc1d68cf8829324a41d685330c7e1354c548cea826f16dc1d68526822727a401d40a18142636a07bd85b007502e62b380a18e7203da01dc09b0bc6002c029801105420ecc055858b01421a1c01d85ff01721d0c0898045026e54b456c41378a7a1d0c343880102c60444353847503ea03bc287940b007902e650080b8822718b43a786870016659c40484270962086c3b08ad90a9221fc0b182690536536c72140b98bc6659c4048963033a532c05c8ca48077014c04d80a10bc60ecc01d80aa8143014c04d800b076602ac15080110e1e044c2c580a0822704dc3a1868915b212c4a9640a180d618ac0898045297207ecc2a93c92aca02840e58a7d035609140d681af06be0e54147406b80d61a3451f41378bc6659c40489630332067409b81491a5d06667288e3509aa39f20a4c5e30fca04dc72f8e43194a082a09bc5e332ce20244b185b7017302e4ae384d5192502e639c8e3b194a135472b409b8022026c0298e710e92326468d8e752a7a306409b80b91cce1c74c2d87a504fe38bc1468769025a353c5be88a7115224ec484812f0ac639b43e787390ebe57d205cc0110e92617438397f100ae09b414580b90f4904de04d801100a639c4a9e8c191932346c726871d04fe616c71797530a9604b43da856306c6242c6a7887b280662140dc886e8137004404d80531a5a54f46988c3f17960fac40b874930b634140b0932919ed0486400985d0e0e5fc45068057234d03ee3fa8136813700441d2809b0e9254f43dc812132ba05bcc678a99102e03ec401855502e204346c18161048618b413581030e2e205463186b13582013ca1198768243026c3a480fb0aaa048438397f104da55f2090c011013654f43dc80fb30b60a342aa88030e9204840b8876902061c5cc198361177a04bc26d814904fe066461499bd1d0a391439c812d06fe423c4538919113a3ba415d82f0833309fc401855502e21c5c1b081ef2a7a1ee43f48199314e23bc4b8897d114a0dfc3dd87c1308e56ec31e83ed0d75066613f880302e2040c3a4953d30662ef42aa87170ed207bc3dc87e90c5a20540cc964d020218f40d782230cc6584c491873911461f043d08d508293004404d874901f654f43dc985b024204bc0f78caf1916))) (q (ReplayFast.packedGroup 6 0x3b4cc48722800300340048119001a18a400680370002002409083d5033201040338d29015a0ce414f97730b16094cc428b3d02f619e42038657276a19f42e0863d00da015c09287731462067c3b3846b02b219042a48a1d0662039c1ac80df27e6043c4b686ed10f230442d081e080db55c499881a50e09015e090863d053e02e4bb99885167a05ec40081af00da09f49ac846b00de015c3a186a5127d015ebb98b3d106e20fc34388010d56015c378967b0ddd01be6558c25103a386a02bc6870d561bc4bb98b3d0242524c41b889d11de056c35a80d9071e55f42a480570c82052c5d98197184901b6c428687100201643b380b1083604741c6860e80cf048469482530172162cc42867925f62864c87948b15ca170431481cb0cfa18f421e829f167a06bc0ad80570a92247cabe80670a520e3c04a40678f8e1f3cbb98c15182217745e54057aee62cf44b695c9122638a42cb8e4480830034b06800980820004006817f00125fc4c2e935900ae20c42294009801a01040bf80372ee6003c40b86790072002419c88310f521e9c38195330a3e06f2004c41f001a01040bf8153006e27f40c5825500f6066400487a90f4e0cfc0378eea80830004090800d006e19e4036863101e200043438801008202bc4e580ad1a5203543a1802500ce19f4176854f152e21f2033c25500ce4fa41cc40d5939618c42a7887d03f605ac2c786b2815f003401b867900da00040208123001e107c00681890c6203c401b818b0d0e200412a807b2aa21d0c01280b103f6205c7688187167e2c5c5ce8b77056a1fa40b94041900207ec49e4001801a000408c804100020034057960d0696031407583bb020e010400680012c1a02bc1a580c501d60eec31480d481d709d414c40d584a619f4b0686490689031616385f90286167c08340af808202a61e0800c8083003400083d5006e010412980a92c1a02bc1ac40a984a61c3cb0680ff01521dcc20d814d086102a633c8253310a0a7c38780b92c1a03fcbb98b3d02ca02a40d78827292617c418740b98cbe107a054c0c908e219e4bb98253310a2cf414f8165025e583469480ff0cfa06bc31e94931312129c2c6811332be190a027c0a90036013c2094041801a00dc33c800104a662141ea80410c66162c2f580dd015f0ff420d40418c665dcc3e9863d02c632a442580f732be0f92000c00d0082098405c800101aa621401b80af018a0dd2057c15300f600243379493015e1e9c1d5806f12ce2f2a06ac8b50c9e19342104001801a09840a9803713fa062c12a83c10b56002400083ab306e33da05cc00d008202e4c4282bc817300dc00686790316003c02082612ee600e44fe883104aa00240a985ab0002205c0b283ab012233da020c037001a19e4020837b00db27f40078817031600e40368b3f173a09fc19f80b880db003c40b83ab03ba3412020c00d0c62534c036800d0c6200dc20d83fd07fe1c3c18381230f521e9c381841f015a16f4083933108e20dcc0af8151008206fc21b818f046501b6006863129a6003431880f1006e062c3d4833f00da21d43d4870f0f4e1c0c41487430f9501b612a86310f5201ec38787a7060e1c0c20c80ad0b7a20a42388743109634a40a84037801a101c3fe96972c1e5a3c0fc81bb2f82553409381cd0c6a09349c894f7065a02b42de947907fa573c0c880dd020e51843a186990d461a9407c964b0b6a4d8c0129a6703e6055430c803701d605d40e9806d039e042406a8f4a824f00340cc81272d2e06ec0a9968f0de25534be081f92c1e1ff420f8339139602b4a3c865f1a52106c23883ed07fa53e439988270e861a64351867d004a1b5431e866f039606740958b1902962db20cecb1502962da2095c80d0e461d645c9412783320034b4b81f905c64d04b4786f12a9a5f040dd960f04820954ba085ab0ce61abc9c58153045a1a4cae2812b146a079c09385af0d020cfc40b875b1d4241820ccc831001900ee69888171a5a3354691803b320e339cc688ef10a69044e6f18ca10226384460e88f3120d0646aba94d508de10cc30f4181a9aa3f64cab8a1282cb2fe460e8c251852301c37a875b057d058e3a7868909cd052667b8d451c22320c70b8363117100260048b28825f37b46558e5d1a5a309473d97751c36390422c8091087e000450c90208227378c7298e373246384207bc84b2ee62cf47438df11a62398473f8e451aae3a142c6970f0dea152c1b186850fa903c6414874304ed03b66f68cab1cba39ec6aa8e8108b208aa068d71f109500265bb815313fa02bc0048b1681730f9c3f48825253622ac16287a12aca2d1a05bc6032dc2054c4fe90cf2ab227143119088813709fc194403b987e1cf469640398f521cf40c54011854e2e32007cd3107562e7a006c03b0022010c04d8803001e1f9400583b707c21da40ec80bd007254f40868749051a59142db895b075a2eec617800d15da06640264039802200ec021800f076e0f8404d8769017a00e451c871502921c3c0894039801e00ec008804301360edc1f0876903b2002c2db85c1063600e453783ad2e89003e008803b0086026c05b8c7719ce1e9c3f4827f07ce1da469f836301721d24086953d051a37145fc800f025a10f41bf985d1156209439c812f1bd102e6008803b0086026c3d387691a7e31dc67383e704fe) (q (ReplayFast.packedGroup 6 0x54f40128001008e2014c6794eb027a269439f99cb0016201402185d10b6d011e0548045804a0004011800d008a091c079800b100a633c40b99cb3392152c02185d1027a02ac39e87f11082532c09296590b49011601294eb000202acce588050086174409e873d001601fa012c023001a04640008047008a003401280232a7a015c3b994b904a66214b06940b09060d140e5863a80af58341a580c4808f00341e0802580460034000800b0b16009431a8589272253dc2e080ad07da0ff403681072e5620a4a30863d008a25e49ac86a50d5202f423b815e804b00340118253310a0b8c000800b07aa016c0cc87150b6e12543f894cb1036166c50d820880470004cfb8001001a008c2c485c10af9008e006862929a600040238d470fda205c2b3800b001a0a8439e8199004a05fc0114047876e1b1a012c013297200942e0820f0751009631480f105c6159c150873d0745008ed41872729950006000800d0046583c635995c8047008c000800d004a5a5ca9e990702de633cce689cf102e1cf4023813f04865dcccca896d1212648c0214047801a0094b4b800100461d3ca9e804710021a1c02b83c92a326b04c4994b904da02fa02bc00d004a5a5c00080232a7a18d4123804700ae14c429c84f3139e633c0b7873d0086673428c806310d21d3c3fa83570de21e7c4a488991a4a65c41f6863d0f5665f40338bd704fa4d6408087fb254e115a033c44f102a1a9c284840a80c71a1c069811e80af000400680252d2e6734011953d008e1a1c400816f139e1cf4c6787f509e6028c5e4844309fe183c14a9893038e0e6c378816d088a015c202824b0d0e047c088930b28561b4440a849080af633c31e809d10d21d643cc9307105d011e021874f02de273c39e98cf339a1fd440b84f3320e1c3c0c0806b2ee6665402385190b8a54cc1bc98d0808f1c3c02184f306ae011c2588ad8808f1df442587cb244e11fc916402580460004006995d0e4a1c2c3fe880f2a9a1bc43848357137a1c4c004873d0072011c28c851f004a00de01b87910f19011e3ad87f30f8a1e5c1f6894b0b6624ac0ef40398e520eac1d28b4e804b65743fe880f0de255344de8709001200e431e80252c9500e63ad873d2f7e260441f9934804b65743fe80a300f2203c384874f030255344de80090eb61cf438986f104760cfc3cc815d128e205434d92930fc60094bb883ed052100de3c88cc680470004a75800d00465a5c0b798cf18de205c01b80390be60c6cbf8804306ae13cc4e7804f008e090a027d7f102e21d3c5eb9519089e20549a882950dae191201cc037024200dc000800d00465a5cc67881718de05bca75835709e6273c01c82430086011e048873d0d0e147c02397171d1a2074cdc964304fa1bc45494047a0320a74b17973b19e100e6000800d00465a5c0b789cf0e7a13cc1ab99cd006e1a1cc67881729d618cc3a7804300722f5cd6081010de2011c28c879f12923bc4cca85f900c5011e270815c807310f4225861d332900de0068001004600dc40185f302e20c6c03e810300721d2413d404193c603f201cc00d0002008c01b81711006040c03e85f306365a5cc67835709e6273c01d803924be06c4023811502ad00ee0b8874f02cd00de000800d00465a5c01b837b319e657c40b8c6f02de53ac1ab84f3139e1cf401d85190082090cb8b80911d1a23bca99881d12921bc413e80d10f3501060b789cf0e7a13cc1ab99cd29d61d3c021870f00d65dcccca85c506f26344109403b89e60d5c01d8243139e010c387851f245500ee0b789cf0e7a6734c67995f102e53ac3a781db0e1e17042fc9773332a0de401d4037800200340119697006e01043a486748083003400080232d2e00dc128823f339a31bc0b783c10b56090c04880412c22519c9f483992092068c96d819b008611c418c97110b8a6652020d69718de02443a48223339a1edc02195a30082665421f804f0a9621da027ca3d025a0cf46888d2308b2405a020d5350e921edc128823f0c6217e410380e505ae154c32c80dd08a211242c786a7066a63044b2403782de53ac1ab84f3139e1cf4021870f006e14643818212807305bc39e8223102e31bca7585ab0486024474688ef12da207443c81e306fa335469182b70a6900de0b789cf0e7a13cc1ab8251319e205c63780430e1e00dc2d5824301221c0c80e4037808631bca75874f00d6013c0499773332a4b1421e948912da250448485c125fa2b5c6884023a9d66574392870b0ffa203c0dd954d102e1bc4384872b137a1cf477889490d7e002638883a50d9500060068657080e00dc00081cd0c6a09342c4939129ee0cb4c4285c106720fb41fe81072c9618f4323800902f654f42fc80ad06b201b407c95cf2cf22bd40f994610dbe1ccc3a18125027606e430d861926c613f401c88012afa1104cbf838b051650c423086f102ea08940598881108e22c41dc8023195639046f68d551c3609fc05040238082008c28f82a9353a224c801404191fa387a01cc63d01ee657caba884b029203b415987230a3e6622004c00d00024e4419694f707fa041c01b800f049a592c31e94f707fa0fb49c88339310a0cb42c486352a7a181401c8359028603e4ae7967903e61a5ca3086df0e8615ec30d93630422002440081fb0db227ac3d440098c7a55d4387884b02be) (ReplayFast.packedGroup 6 0xdb4a3440478886014a01ec03b0d16040c34e8169034a067c05280348077111c40a844f00a500e63a88ba50e1e0274d3880350b2a05a4165801b132a1aaa01bc1af0b0a004600199c10731003e007800d2f826572007c00d00121c042d889bd0e26003c0e08201014600dc392873b0dea205c3ad81c31382030c1f489f0801f003400489bd0e261c04291995d26aa00e437c81f10e4900360008751001a01941a78707001e0a0403d888d17d65714116400f80020034baa80650e0e0d3ca68954d0ea267e400780a903421a2438c850b00ce004452d86090461004600084d90019003e032975507ee0ffc1fe834f29a21d4427794c7001e093c03383932ec6068444686a70c5a505a007d2ed04b20f3404f882b0d061a9c195400d800201fc051800f0022028c006807f000200ec34397c10ea200f43598287008e2174001940b06120094ccf81a1006a119c11a40478d0e5f043a880470aae119c518843b2a464c6c30b850d047a093c27a825d109e1172023c2870d0e176a01ec7690ea2286401e828700a2011cd42403da5f61da4be0880308a613042ab84672a46015c353831f127e1454a23803c80af4bec26086872f821d441fc8beb0c2e08f412783d90cb2021201dc07f00221a1cbe080a3001a200c00087510c1200ec35982870bb600c42ab84672c6e16ec21d850d02ee50bc3bf84f50dde105c42c80568077182452d880300021d4497d80af050e1a9ca3980352a16119c375838f0b750046051807f0002003c051800d100601fc000875100ee0094008933b02e2667c38780ad0206071cd37952d00f2055c35584292a2a0e0c0d080a9355606ba008c00d00021d440518077004a200cc4d86bd039614f403f805d002202dc01a86ab0aae1c3c9a0803b0efa02e40d080a900fa0ac432884b4807700d401d8423093612e4204401182a6200c3a88077313614f414380ad0d621d9c008934102061df45e281a10b4e01d405480b30306073c0c680bd02520df466d40bd9df6064c84640b38a7a045c112405d8ea201dc012880331361af40e5853d2cea017400f85570d1610a421580b30e1e296c304952301020e0c1b440b3ad1e1a9c05980b98f5e106a02ec8030ea201dcc4d86bd08a60a1c05680512d1e0c34d42869b09ea4fac0f5865100ba106a05bc7dd0d16028200bc6870ab9003603f800101460034007d90f00f500360518001001a5f04343880100fe1d44ba985ff001e018c00f8a31016e1acc35588f1002e626c05c885d270a502c063830905ca044411a40b9801a200403f97c10bfe1a1c05197530002003c0318a31016e06dc2ad806708ca12cc21d4017803e005a05bc801085203f405786a72d0a0e3c21740af8a7a1d440098beb015d018e000875100c604545de40638a7a00043a88063050e1acc009804b015f0e040f64063806a114c0b488f10d65003e2ff9753080e054c031800f00166a0c1508d472c8a25844b1883f12520edc29e81170ab203a409690c8802f200400b40a9882a015a03bd5c50532031c1a3825c802301ec3a88076801b004403f80010ea20b9c006801f0d1628c405497530bfe1c3c1e486ab2d36006ca85952d015e2954a05942f082d02be29e870f02f6185c04083d9331240ec7c8927d124e49da054c07f001a28c434580310066004400087510ffa5a3c9a0860d014602bc1dd8273039602cc35380a90ffa4d0430680310776072c13980b729aa55d42198626816f007c01985fb285e10ec0d784b300cd02ce345801f00661d441fc86b1034210ac21680b18706189a057c2a5137d02a6ba095d8801b004403f80010ea2003438780a9015a114c3e88078815b1c3cc788751050e1accb8f86ad137e01443eb989b178902a638798f10bfe5d4c3a8808302d21bec00d80a933f2327c0da8415046102a61528398810763c401a82870825006e47886fa801b11bc008807f00021d443fe968f26821bc430680a300f2007414389bf04e6003450c801a801b0fb43a889bf0a7a1d9c3588819350a040c42e815b044a354c29e8183023602a404188f50d2a37246d88301001902a66e78dd911a237ba041c52131ce2fc46d797011b71006e3fe93410c1a006c3a8801d050e26fc1dd81cb04e614f4b47805100961a6c5e2830b061a0d3420a840f096e0e0c0418225061e05d432e8bf50932305a03cc44308a601e2051c753000101e603d8053806a05a43f599f90739004603f80010ea218043de80a32682007c387807901260f24029800f80c65b84301977302a60bf400882f5001e182c4fe863f016e433c48089090a864a4c4b690c9117a1e2c3d440a382a618043de846f26821c3c4bb805313fa434485e8ef5090e6622029d3410e1e018c00582a109d6351c02989410a46562407a81848143200c22186cd006902763a8828708a21aca04ac0e309021234924407f981a000203ec41b083e0ffc27a407b8ea21a3414086b080db1f74bbb831c80cf08f412784c880c704dc3d2405795720972023c74700ae107c20d834d07fe011a02bc747047a093c023c761099212dca514045aee654cc022958b082228f2022c6910b8e3902020ca1d08f900ee3a38104804b200c33540238c7e03ea006c7f510665dc4aa48e62800300340008805004600942f9817106361b8c009804f14de0c843a7803b0d6254f40204025808a)))) (q (q (ReplayFast.packedGroup 6 0xdc41b6971311e2014c30b92b500066704ccf4011801a001caa6800f32ba04340b8880302060004008801d006612a2008c171100667ec01d87e106da011450c80770c2e2174a44948b018e670400a95b7333d003e00680072a9a005c38e803f001e00e4008880130ba1c1c34398cf087a18fc3fa85e115d2425a008c0072a9a003c006803f0086005c00880390a961c74c6785b909aa243c48889631306240c492934f0b9e28f42b1400f800e000400797f130ba1a1c14082870035003e00680072a9a004401f80430e3a00043a898cf001e00bc1409ab7133e007a007c00d000e553438e8017319e18fc00887f70086116401f995d0002003c5f382430a3a618cb49892512420fb448892930b32611c0ad886905a60e6200bd9cb3399003e000806d001a001caa6803f0086657438e8751319e003cd38806b0b2a005c1438035008e05a43eb89c70aee012c03b8036802f0044cae86fb003e05a44cf400f800e553400698cf0002004401f80430e3a1bc400b801f050e1a743538025009600c4434800f0c7a0b42025d3b332b9009600680072a9a1c74021803f0022633c3788001002e007c353869d050e00940188869065e003c31f99cc80630aac24d402580620d4200fc2430026673431f986301f6249443488e10dba1d9a00bd8cf007e010ccae8751189618dc22582870cb604cc2ca810b10d2003c31e82d104ad003e3af80fb252a6732003c00706de0004c78800d001e005ccae85110e1d005e401836f31e20a043a88709052663041cf839b05aa0b3c0bb8404801f0004003836f050200bc006800f10020a5408e99ff073e0e6c16a82cf02da1012007c001000e63c438787fd00f60dbc34680a310fa643a003c0071002003c0068001003e05c401298a30e3a005c29e810d0486010c0288045943203f200bc801314605c4027844d11e228c400b4025801a007c00785f500ba090c38e804b0086148c2f797730b8205c40038687100200043a898cf102e011435986ab050e00942ab8062804b13e401a84430b220094b388488808b1cecbb98751008a5464a85828708a6018e233980d2a2a2b7c31e82f8808b10f437886a700265f3c022405d800e1a1c0009779003e005c0188557301a095a02cc68700025de422385da80a365e401cd9c93329007e03f800710020144c51800d007e010c38e8687001e00043a8805d048614f4031801f00721bc4a8c86ab141a000c040403980961cecc67852300b200e421f976080bb0034003880100a2628c03f8687001e00043a8805d2a321aac50683c90006020c0b480ba80bb633c40b871d0096010c2919773007e1bc402c805d10d21cd43ac95e72f9e2b84ce5405d887a02d202cd8cf055a6734a77999480a301fc00397c10bfd01263c197c8807f010c38e83670b96673201cc04b0a462e84ce6863f0bce34d43f49976803711244384011858267f46ce4007801e003400087510072001c401817133f6040c3f0837106da2ef456f80110e3a010c387977300961bec355801b0a460a1c01d85c10142090c29e84290e76545431e93990f863b0c74e93050dea1eecc684011b3f60db41b887e102e222542fa885d0e5a23c40084007800200340078039000e5d4c2ff804b00861c3c3a88093007e0124b8280510a5e1aca028d4891086108c04b404b8156273a024c0431282074429e84d7258500fe06380db0a8a00fca448940800f1ff4003881080231d443b38bc4800f1ff4008836d007a0e7c00887fd06da000401e972708020034007800702d206940cf853f050e016404c835d045900f6ae299f907a10046006800f0ffa014c003800100721d4401e81030d620a1c0238a31035e00449c2403d801a2b7c00787fd00a617040038001007200f429e875102d206940cf80490096014414382fb05fe1c7c27e80c7019221fcce086ab130a11c43788d5300ea019c40c82050ef21dac3b7805d00ca41f431f8ce880a30004006800f007a001c024804b02d205b43fe87510d621d9c3ef84fd00e21ba404c93bd04b9012e3a895c50532031c193825c8093524c007819f034a05a40068adf0ffa014c2e08007000200e401e853d0ea2012c0288d5300f209f414384fd0d561bc440c853f07120c3c5d1808f11de243c1d28049177e2eec5e6822f178101e624786b080a3012ca49800f033e06940b4800d0ffa014c003803d0a7a00043a8868905561d9c14381a9061e01d2025c00f02d21ff4000838f14760a1c29f4007807a1ff4000800d001e00e43a88a19000e204c3538beb036e257c6154007800200340078039007a4bec3fe8751000e0db4295947305260144025839f2e4e21ac185815b2b5a01e2003c001001a003c01c803d143201dc00381af13525222003c00d001e01dc0008039007a4bec0ad81a5292601f404294b100a2001c43f88d6810b1ff40008751101e1a9c5e2407d800200340078039007a4bec3a8868905a601f4028807880fb13042fd80b080f32864143830f174605d41d2840d177e2f345e188d1178101de26281a3053211a201ed341007a5a3a03acba309ca0832033c06709ca1532033c2051ac9019602b805d045221348d0879322f501766b18d5b1ac2357466287350d0a0f4a01ec00f0ffa000401e9779008e01741b6860e80bb00c4bbc825680af02547c44053898a068c14c839f0732) (q (ReplayFast.packedGroup 6 0x28a456889dd1576026c4fd4015abe60002007c0010112500c00496032296008404680152d2e094cafb81a7001e0d4c00b801d003f1ccc94b8010803b116c010805b1012256cbb988ee802f251416f9742802b000400a95f300320304067802101960334b2a8221002d006e7a88afe802f1c3c95a85ff3429005600080092c06033406780cb01825954046808700325a3c5d292b50a8a00343a88ed3187609cc20a86a707da138c0088bef0182033c2a28019256a032c0669655010e00a40448157002a0c3c4e44015811a021c27180cf0196195401684730042022402b814b0d6e276424c813913c1003e014801902ae033c0668787010e02245148b031576217c7f289dc8017021c04495d5003200a4016802b14860bccbb9800b13ea452c010855504ae16ec05385c112b616dcb298af0801727d45778a4515ee2c0c4fd885f00a90026000802d00120074043801900560304065800b2c56689400780150aca0d9440084cb16421a1cabe9521008266a400b801b0c6a1294a3185ad26e6580c06780cd2a7a1e0cb8486a70d4a19d407783b315190076000800b0012003c1b2880109962c8402f401b84be296c8c2401793320edc5334015af82003e1b28001019e033406580c1005259542b283a08013002c00085370ffa4edc00580010a6e5534b0180cf019a032c06080190f0259549b98009137a003cb0787010a8a1c4c29180150eae26bc1d5804c802b47ec1548f8c801f002c00085370182033c06580cd2caa595c31284dd0006614c202400b8002002cbe08005001d002e00280010016003e00783b7075a264a007c9b7075628a2005c00f0002030400c9373019e032c06696550112500cb018087005a00acaa6968f2682583c0068751350a1a7435380e1099e002a008d5df07961cdc579400b8002032c005859d0171003606080cf019a032cb2a801900560032007c0010182033c06580cd2caa02340449657038e6b3c007400d86b20032007c001019e032c06080cd2caa595c1cc801926e600ac005946f082a3b4c006c28b0459002e060801926e6032c04380290112053c12c84ec8003003400580010d0e269a006c0010016518c1928283016e118a005c00106ca002cabe84cd28c5002e005953d001e0004005800d028e4d241ef826706ca4d249a29463026a05e43eb843528c61d0c113828300364d1409a81d701ae67ac98783370af1003e005953d0002002c9a4946306ca4d1409a81790ffa246c242800100164d24a318365268a04d40bc87fd001a006c48d84f306ae18149d0870f006e3d8491799573312121c911400b8002006c0078011024a005c0028025002a002c2688027003a1d2400f82091012256c4818fef29f20ecc1f98d5d18b62f8c6c38afd02c1007e1c283b310c616dc6c2401d800a009c268870f1012008c4ad843d12061d7463f83b3003a0824ca9401d803a007c7f78afc804720244ad8961120620fc2b483850c2500761c28517003d0056000800500360054007827d002e0074011837b0e1e0d5c279875d0f961df442598b333123ac4381806e8047007400a86a929f1007600080150512004400d8017001e0014012801d026213f4141814100c204942ff9753006600d44e386f10062629c40398b3005e00ec011869103fa10fc70140239c6e391471480231c5d00be0178d82806313f4018403589e600e2019c125000a006c3ed97530bfe0074030828905060d9421e86a732ae1aa4a96842d00660cf401c8035007a100c01d803f314e62cc3488e37094e1bf4936403f824a00ec2ff97530fb60cf401c93df29f60b643b886550c4e55cc1cc966700e64614aa080808077376c6f88dd10f0a371201ac061167a00d4cf698a70d2100e629e838106ae48a200ed73b0ff2121430293a10fb211bc00e87fe804b0004002801500220a0c00b8145092e00e41ef802520ba1c3c3ae826680730514002801b004a417401bc70f06ae13cc3e6875d09e21f2a012c1450c0e54fa007c0110002005400b801b28360094007813117c21c3c1e08001002a0a0c008801b002e506c012800f0282111c3a78365006e22ea007c00b000a04941b28cb9090a18149d083df2c8a256c481803907820d5c387800e8073096c1d98195169a3fbc5a740258002005c00880150506506c3a7801b06ca0094098814117c2111c38788bb078200de01e8403043d00be6b38d971b3a363c6d5933d0b710096002812506ca32e430293a1005e0f04012401d803a0ec45b58b8d172a2c5c22c80912055007600e8b591b3a6a446c740359c6e39147178e291822671c3f988608067359c6c18d971b3a363c2e98daa805f096c405819517222e7c5c6878516b1009e1d99974804b1c3c242835709e61f34278922e803f1274a65401d8392359a00dc28528c5005e00080110ffa005c1b28217095e518a00bc7fd06ca05f49a280270506518a00ad463000100469a28000801f48bc15d8f90801b001400040038fae040a000c00311ee0002001c00117de000a003c3db0e35000e0008751001a001caa6995d001e05c400897f130ba1c1c3438297050e603c086855f0006005450c950b2a5a114c0d799d308ce60341ec9469042a13a41e740158022003c00380012fe20a0402c985c80230034003954d32ba003c0b88803020600043a8810d002201ec35899fb050e) (ReplayFast.packedGroup 4 0x258441f8017075a289200bc0210eb21e7c54d851f14fd001e0108a4514522bfc5718b03000e2a32007c0010032030495a8119002a5dcc0b880892806580c8a580210052055c30b81b30446170400b83530fda59144ad801b001e3b4c0088339299625144399742801f000400c802902320224a01800e8037452c17989f511dd005e3058aff15c6006cbe38a8c8017000400480030026002cafb801d2c06007c12997c10112500c010802306a6005c2db83ad0de5008e06780cd0f0600a400c8157010e02245148af715fe27745818abb0eb23f9200ec013019e03044c78541058d004e00c802b228a475a005c001019e032c32a960700065f04000801504425dcc04494032c06452c010800b06a659144ad80130022029c2db8ed3128a5d0c19c8872802700a400c800f8056095a005ca2915a2277400d85fd1575000e00480010112500c06780cd01960304046802d003200acb2a800f100605c408c999f0006071caf984fb296e18bc00591450516177a005d603005200640ab933b0182006495a800b035e1054769400f8002580c0449403010e0064045802b001e4514aa6828b003a57dcafc8013154a29145148af713ba27ec04882c904fe3fea00ec001228a0054aa696030112500ca9e822105e6008400e83530b6e0eb4aed401d948a))) (q (ReplayFast.packedGroup 3 0x548400493492c561a7cd1296032296159427b8021018200a400c802b256a005411085ff0c2e461412b81250692131a005c0071002000400180cf019a4c8c11b96030091001e00080cf0196195400180050aca0334060808d011259548248626800b0014001c0090006002c000933b000d002e001800100165534003400d870e2bda005c0030002033c066802d2c06001c23580490002000c06080cd00324ad4045800d0ea25792003c5072c59000e00480032f82002c08c80152ee6000400996030112500c01080cf019a032c060808700324ad40079627048a0f1c11c9407002255a403483ed0672001c1a996451286) (q (ReplayFast.packedGroup 2 0x1e0008003000a548400480072d2e1594b01962b001a003c1b28021011a022400a800b004e3404abe815b0a9218a4c958550801f0ecc529400db44a022c5338b03148a27ec00683ef0b01002e0018001018200140038565019e0334065808d011259548249ace800f000c1b2800700020014005957d0a92) (ReplayFast.packedGroup 0 0x80090006001400385652a21)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40439 : (runProg 6 (evenMask 217) (s40439,get4 s40439 0) p40439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h84 h91 h94 h100 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u91 Z3059 91) 121),Z6957,(R u1 Z4 1)⟩,⟨(R u7 Z714 7),Z4262,Z7629,(R u7 Z714 7)⟩,⟨(R u91 Z1590 91),Z5005,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2290 u100 100),Z5722,(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3471,Z7074,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 Z897 114),(R Z4501 u100 100),Z7847,(R u114 Z897 114)⟩,⟨Z1825,Z5265,Z1825,Z1825⟩,⟨(R Z2506 u128 128),Z5869,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z3707,Z7240,(R u71 Z367 71)⟩,⟨Z1115,(R Z4730 u127 127),Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z5378,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u20 Z2684 20),Z6751,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z551,Z3884,Z7454,Z551⟩,⟨Z1322,Z4865,Z1322,Z1322⟩,⟨(R Z2185 u122 122),Z5614,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2874,Z6869,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u62 Z3190 62),Z7009,(R u65 Z24 65)⟩,⟨(R u71 Z751 71),Z4302,Z7713,(R u71 Z751 71)⟩,⟨Z1659,Z5051,Z1659,Z1659⟩,⟨(R (R u109 Z2344 109) u125 125),Z5754,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩⟩,⟨⟨Z290,Z3563,Z7119,Z290⟩,⟨(R u20 Z974 20),Z4546,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨(R u114 Z2596 114),Z6357,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u65 Z431 65),Z3758,Z7272,(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),Z4774,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z5409,Z2044,Z2044⟩,⟨Z2757,Z6791,Z2757,Z2757⟩⟩,⟨⟨Z577,Z4014,Z7480,Z577⟩,⟨(R (R u91 Z1392 91) u92 92),Z4921,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2221,Z5647,Z2221,Z2221⟩,⟨Z2905,Z6888,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z7037,(R u1 Z41 1)⟩,⟨Z794,Z4408,Z7792,Z794⟩,⟨Z1725,(R Z5207 u127 127),Z1725,Z1725⟩,⟨Z2409,Z5786,Z2409,Z2409⟩⟩,⟨⟨(R u71 Z318 71),Z3610,Z7156,(R u71 Z318 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4594,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1928,Z5338,Z1928,Z1928⟩,⟨Z2635,Z6681,Z2635,Z2635⟩⟩,⟨⟨Z480,Z3823,Z7293,Z480⟩,⟨Z1197,(R Z4798 u127 127),Z1197,Z1197⟩,⟨(R Z2079 u100 100),(R (R Z5531 u100 100) u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z2800 126),Z6812,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4068,Z7508,(R u109 Z629 109)⟩,⟨Z1461,Z4943,Z1461,Z1461⟩,⟨Z2242,(R Z5668 u100 100),Z2242,Z2242⟩,⟨(R u57 Z2937 57),Z6906,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,Z7056,(R u7 (R u1 Z101 1) 7)⟩,⟨Z810,Z4459,Z7818,Z810⟩,⟨Z1790,Z5243,Z1790,Z1790⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5816 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3654,Z7194,(R u7 Z335 7)⟩,⟨Z1073,Z4666,Z1073,Z1073⟩,⟨Z1971,(R Z5358 u100 100),Z1971,Z1971⟩,⟨Z2658,Z6731,Z2658,Z2658⟩⟩,⟨⟨Z515,Z3862,Z7398,Z515⟩,⟨Z1235,(R Z4840 u100 100),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R Z5593 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2839,Z6835,Z2839,Z2839⟩⟩,⟨⟨(R Z677 u46 46),(R Z4120 u127 127),Z7587,(R Z677 u46 46)⟩,⟨(R u62 Z1513 62),Z4981,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2258,(R Z5699 u100 100),Z2258,Z2258⟩,⟨(R u121 Z2963 121),Z6928,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3092 u64 64),Z6973,(R u1 Z12 1)⟩,⟨(R u7 Z722 7),Z4274,Z7639,(R u7 Z722 7)⟩,⟨(R u28 Z1607 28),(R Z5011 u127 127),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2294 u100 100),Z5736,(R Z2294 u100 100),(R Z2294 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3501,Z7078,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u114 Z910 114),(R Z4506 u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1829,Z5274,Z1829,Z1829⟩,⟨(R u121 (R u114 Z2538 114) 121),Z5959,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨Z386,Z3713,Z7244,Z386⟩,⟨(R Z1126 u94 94),Z4738,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),Z5383,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u114 Z2694 114),Z6760,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z555,Z3974,Z7460,Z555⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4872,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2189,Z5620,Z2189,Z2189⟩,⟨Z2878,Z6875,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7017,(R u65 Z28 65)⟩,⟨Z774,Z4308,Z7723,Z774⟩,⟨(R u65 Z1689 65),(R Z5056 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5759,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨Z294,Z3569,Z7124,Z294⟩,⟨(R u28 (R u20 Z978 20) 28),Z4554,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z1897 u45 45),(R Z5309 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u114 Z2605 114),Z6513,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z453,Z3762,Z7276,Z453⟩,⟨(R u71 Z1163 71),Z4782,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z5413,Z2052,Z2052⟩,⟨(R Z2766 u125 125),Z6798,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z585,Z4023,Z7484,Z585⟩,⟨(R u28 Z1407 28),Z4927,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2225,(R Z5651 u127 127),Z2225,Z2225⟩,⟨Z2914,Z6893,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z7041,(R u65 Z64 65)⟩,⟨Z798,(R Z4420 u127 127),Z7800,Z798⟩,⟨(R u114 Z1746 114),Z5228,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u109 Z2429 109),Z5798,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u71 Z322 71),Z3615,Z7163,(R u71 Z322 71)⟩,⟨Z1032,Z4608,Z1032,Z1032⟩,⟨(R Z1948 u46 46),Z5342,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2642,Z6715,Z2642,Z2642⟩⟩,⟨⟨Z484,Z3827,Z7300,Z484⟩,⟨Z1212,(R Z4826 u100 100),Z1212,Z1212⟩,⟨Z2083,Z5549,Z2083,Z2083⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6816,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4076 u100 100),Z7518,(R u109 Z644 109)⟩,⟨Z1484,Z4949,Z1484,Z1484⟩,⟨Z2246,(R Z5673 u100 100),Z2246,Z2246⟩,⟨(R u57 Z2941 57),Z6912,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,Z7061,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),(R Z4466 u127 127),Z7825,(R u65 Z840 65)⟩,⟨Z1808,(R Z5247 u100 100),Z1808,Z1808⟩,⟨Z2484,(R Z5846 u127 127),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z339 7),Z3663,Z7200,(R u7 Z339 7)⟩,⟨Z1077,Z4698,Z1077,Z1077⟩,⟨Z1975,(R (R Z5362 u100 100) u127 127),Z1975,Z1975⟩,⟨Z2662,Z6736,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z522 91),Z3868,Z7419,(R u91 Z522 91)⟩,⟨(R u121 Z1270 121),(R Z4846 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),(R (R Z5597 u100 100) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2849,Z6857,Z2849,Z2849⟩⟩,⟨⟨Z683,(R Z4206 u100 100),Z7613,Z683⟩,⟨(R u62 Z1519 62),Z4987,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2262,(R Z5703 u100 100),Z2262,Z2262⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6935,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3120 u92 92) u122 122) u128 128),Z6981,(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z4286,Z7684,(R u71 Z736 71)⟩,⟨(R u28 Z1623 28),Z5019,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u109 Z2326 109),Z5745,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3522,Z7084,Z267⟩,⟨(R Z943 u27 27),(R (R Z4512 u100 100) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1833,Z5281,Z1833,Z1833⟩,⟨(R u121 Z2547 121),Z6085,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3719,Z7260,(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),Z4744,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5388,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2719,Z6766,Z2719,Z2719⟩⟩,⟨⟨(R u28 Z562 28),Z3986,Z7465,(R u28 Z562 28)⟩,⟨(R u91 Z1384 91),Z4887,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2207,(R Z5624 u127 127),Z2207,Z2207⟩,⟨Z2888,Z6879,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3233 u64 64),Z7022,(R u65 Z32 65)⟩,⟨Z781,(R Z4374 u100 100),Z7729,Z781⟩,⟨(R u65 Z1698 65),Z5197,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),(R Z5773 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z298,Z3583,Z7140,Z298⟩,⟨(R u20 Z982 20),Z4572,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u109 Z1905 109),Z5327,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6529,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z469,Z3787,Z7282,Z469⟩,⟨(R u71 Z1171 71),Z4788,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R Z5417 u127 127),Z2058,Z2058⟩,⟨(R Z2771 u125 125),Z6802,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z595 u92 92),Z4038,Z7490,(R Z595 u92 92)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z4934,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2233,(R Z5656 u100 100),Z2233,Z2233⟩,⟨Z2923,Z6897,Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,Z7048,(R u65 Z68 65)⟩,⟨Z802,Z4434,Z7808,Z802⟩,⟨(R u114 Z1758 114),Z5233,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u109 Z2438 109),Z5808,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u71 Z327 71),Z3635,Z7168,(R u71 Z327 71)⟩,⟨Z1051,Z4616,Z1051,Z1051⟩,⟨Z1954,Z5348,Z1954,Z1954⟩,⟨Z2646,Z6719,Z2646,Z2646⟩⟩,⟨⟨Z488,Z3831,Z7306,Z488⟩,⟨Z1224,Z4831,Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z5582,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6822,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z654,Z4088,Z7567,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),Z4972,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2250,(R Z5678 u100 100),Z2250,Z2250⟩,⟨(R u57 Z2946 57),Z6917,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨Z163,Z3445,Z7065,Z163⟩,⟨(R u65 Z849 65),(R Z4474 u100 100),Z7830,(R u65 Z849 65)⟩,⟨(R Z1816 u100 100),(R Z5253 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2491,Z5850,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z343 7),Z3674,Z7204,(R u7 Z343 7)⟩,⟨Z1098,(R Z4708 u127 127),Z1098,Z1098⟩,⟨(R u7 Z1984 7),Z5368,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2666,Z6742,Z2666,Z2666⟩⟩,⟨⟨(R u91 Z529 91),Z3876,Z7435,(R u91 Z529 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4852,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2167,Z5604,Z2167,Z2167⟩,⟨Z2854,Z6861,Z2854,Z2854⟩⟩,⟨⟨(R Z701 u94 94),Z4228,Z7619,(R Z701 u94 94)⟩,⟨(R Z1574 u27 27),(R Z4991 u100 100),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2274,(R (R Z5707 u100 100) u127 127),Z2274,Z2274⟩,⟨(R u57 Z3021 57),Z6941,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 (R u57 Z3129 57) 62),Z6987,(R u65 Z20 65)⟩,⟨(R u71 Z745 71),Z4297,Z7704,(R u71 Z745 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5040,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2334 109),(R Z5749 u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨Z285,Z3528,Z7094,Z285⟩,⟨(R Z966 u84 84),Z4536,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1837,Z5296,Z1837,Z1837⟩,⟨(R u114 Z2587 114),Z6143,(R u114 Z2587 114),(R u114 Z2587 114)⟩⟩,⟨⟨(R u65 Z424 65),Z3754,Z7266,(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z4750 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5400,Z2030,Z2030⟩,⟨Z2741,Z6785,Z2741,Z2741⟩⟩,⟨⟨(R u28 Z566 28),Z4000,Z7472,(R u28 Z566 28)⟩,⟨(R (R u91 Z1388 91) u92 92),Z4898,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2214,(R Z5637 u127 127),Z2214,Z2214⟩,⟨(R Z2900 u64 64),Z6884,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,Z7030,(R u1 Z36 1)⟩,⟨Z787,Z4386,Z7778,Z787⟩,⟨(R u65 Z1704 65),Z5203,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),(R Z5782 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3594,Z7151,(R u7 Z312 7)⟩,⟨(R u20 Z986 20),Z4582,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u109 Z1914 109),Z5333,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2620,Z6655,Z2620,Z2620⟩⟩,⟨⟨Z476,Z3805,Z7286,Z476⟩,⟨Z1182,Z4794,Z1182,Z1182⟩,⟨Z2071,(R Z5522 u100 100),Z2071,Z2071⟩,⟨(R u62 Z2781 62),Z6806,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z599,(R Z4046 u127 127),Z7498,Z599⟩,⟨(R u28 (R Z1417 u27 27) 28),Z4939,(R u28 (R Z1417 u27 27) 28),(R u28 (R Z1417 u27 27) 28)⟩,⟨Z2238,(R (R Z5662 u100 100) u127 127),Z2238,Z2238⟩,⟨(R Z2929 u128 128),Z6902,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3384,Z7052,Z87⟩,⟨Z806,Z4444,Z7812,Z806⟩,⟨Z1773,Z5237,Z1773,Z1773⟩,⟨Z2459,Z5812,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z331 71),Z3647,Z7183,(R u71 Z331 71)⟩,⟨Z1064,Z4656,Z1064,Z1064⟩,⟨Z1962,(R Z5352 u100 100),Z1962,Z1962⟩,⟨Z2652,Z6725,Z2652,Z2652⟩⟩,⟨⟨Z492,Z3858,Z7346,Z492⟩,⟨(R Z1231 u84 84),Z4836,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5587 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2827,Z6831,Z2827,Z2827⟩⟩,⟨⟨Z666,Z4112,Z7582,Z666⟩,⟨(R u62 Z1504 62),Z4977,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2254,(R Z5690 u100 100),Z2254,Z2254⟩,⟨(R u121 Z2956 121),Z6924,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3456,Z7069,(R (R Z191 u84 84) u100 100)⟩,⟨(R u65 Z856 65),(R Z4486 u100 100),Z7839,(R u65 Z856 65)⟩,⟨Z1821,(R (R Z5257 u100 100) u127 127),Z1821,Z1821⟩,⟨(R Z2501 u128 128),Z5864,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z3690,Z7226,(R u71 Z363 71)⟩,⟨Z1106,(R Z4720 u127 127),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R Z5372 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2674,Z6746,Z2674,Z2674⟩⟩,⟨⟨Z541,Z3880,Z7440,Z541⟩,⟨(R u28 Z1291 28),Z4859,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2175,Z5608,Z2175,Z2175⟩,⟨Z2863,Z6865,Z2863,Z2863⟩⟩,⟨⟨Z705,Z4247,Z7625,Z705⟩,⟨Z1581,(R Z5000 u100 100),Z1581,Z1581⟩,⟨Z2281,Z5714,Z2281,Z2281⟩,⟨(R u121 Z3046 121),Z6945,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u91 Z3060 91) 121),Z6963,(R u1 Z5 1)⟩,⟨(R u7 Z716 7),Z4264,Z7632,(R u7 Z716 7)⟩,⟨(R u91 Z1591 91),Z5008,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2291,Z5723,Z2291,Z2291⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3472,Z7075,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u114 Z899 114),(R Z4502 u100 100),Z7848,(R u114 Z899 114)⟩,⟨Z1826,Z5266,Z1826,Z1826⟩,⟨Z2507,(R Z5870 u127 127),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z368 71),Z3708,Z7241,(R u71 Z368 71)⟩,⟨Z1118,(R Z4732 u127 127),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z5379,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u20 Z2685 20),Z6756,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u28 Z552 28),Z3885,Z7456,(R u28 Z552 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z4866,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z5615,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2875 u127 127),Z6870,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u62 Z3192 62),Z7011,(R u65 Z25 65)⟩,⟨Z758,Z4303,Z7714,Z758⟩,⟨(R u1 Z1663 1),Z5052,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5756,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩⟩,⟨⟨Z291,Z3564,Z7120,Z291⟩,⟨(R u28 (R u20 Z975 20) 28),Z4547,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z1893 u45 45),(R Z5306 u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u114 Z2598 114),Z6449,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z436,Z3759,Z7273,Z436⟩,⟨(R u7 Z1149 7),Z4775,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z5410,Z2047,Z2047⟩,⟨Z2758,Z6793,Z2758,Z2758⟩⟩,⟨⟨Z579,Z4016,Z7481,Z579⟩,⟨(R u91 Z1393 91),Z4923,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2222,Z5648,Z2222,Z2222⟩,⟨Z2908,Z6889,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3341,Z7038,(R u1 Z42 1)⟩,⟨Z795,Z4412,Z7793,Z795⟩,⟨(R Z1735 u50 50),Z5222,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2423 u45 45),(R Z5787 u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u71 Z319 71),Z3611,Z7157,(R u71 Z319 71)⟩,⟨(R u20 Z993 20),Z4595,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1931,(R Z5339 u127 127),Z1931,Z1931⟩,⟨Z2637,Z6683,Z2637,Z2637⟩⟩,⟨⟨Z481,Z3824,Z7294,Z481⟩,⟨(R u20 Z1200 20),(R Z4814 u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2080,Z5538,Z2080,Z2080⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6813,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4070,Z7510,(R u109 Z632 109)⟩,⟨Z1469,Z4945,Z1469,Z1469⟩,⟨Z2243,(R Z5669 u100 100),Z2243,Z2243⟩,⟨(R u57 Z2938 57),Z6909,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,Z7057,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),Z4460,Z7822,(R u1 Z814 1)⟩,⟨Z1791,Z5244,Z1791,Z1791⟩,⟨(R (R Z2477 u46 46) u64 64),Z5843,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3656,Z7195,(R u7 Z336 7)⟩,⟨Z1074,Z4668,Z1074,Z1074⟩,⟨Z1972,(R Z5359 u100 100),Z1972,Z1972⟩,⟨Z2659,Z6732,Z2659,Z2659⟩⟩,⟨⟨(R Z517 u27 27),Z3863,Z7410,(R Z517 u27 27)⟩,⟨(R u57 Z1242 57),(R Z4842 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),(R Z5594 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2842,Z6837,Z2842,Z2842⟩⟩,⟨⟨(R Z678 u46 46),Z4192,Z7605,(R Z678 u46 46)⟩,⟨(R u62 Z1515 62),Z4982,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2259,(R Z5700 u100 100),Z2259,Z2259⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6932,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3105,Z6976,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z4276,Z7641,(R u7 Z723 7)⟩,⟨(R u28 Z1611 28),Z5014,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u109 Z2322 109),(R Z5737 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3503,Z7080,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z911 u84 84),(R Z4507 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1830,Z5275,Z1830,Z1830⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5987,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z387,Z3715,Z7246,Z387⟩,⟨(R Z1127 u94 94),(R Z4739 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),Z5385,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2697,Z6761,Z2697,Z2697⟩⟩,⟨⟨(R u28 Z556 28),Z3975,Z7461,(R u28 Z556 28)⟩,⟨(R u91 Z1378 91),Z4873,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2190,Z5621,Z2190,Z2190⟩,⟨Z2881,Z6876,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3228,Z7018,(R u65 Z29 65)⟩,⟨Z777,(R Z4310 u127 127),Z7725,Z777⟩,⟨(R u65 Z1692 65),Z5194,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5770,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨Z295,Z3570,Z7125,Z295⟩,⟨(R u28 (R u20 Z979 20) 28),Z4556,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u109 Z1899 109),Z5310,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6515,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z456,Z3763,Z7277,Z456⟩,⟨(R u71 Z1165 71),Z4785,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,(R Z5414 u127 127),Z2053,Z2053⟩,⟨(R Z2767 u125 125),Z6799,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z587,Z4024,Z7485,Z587⟩,⟨(R u28 (R u20 Z1408 20) 28),Z4928,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2226,(R Z5652 u127 127),Z2226,Z2226⟩,⟨Z2916,Z6894,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z7042,(R u65 Z65 65)⟩,⟨Z799,(R Z4422 u100 100),Z7801,Z799⟩,⟨(R u114 Z1755 114),Z5230,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u109 Z2431 109),Z5799,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u71 Z324 71),Z3619,Z7165,(R u71 Z324 71)⟩,⟨Z1044,Z4610,Z1044,Z1044⟩,⟨(R Z1950 u46 46),Z5343,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2643,Z6716,Z2643,Z2643⟩⟩,⟨⟨Z485,Z3828,Z7301,Z485⟩,⟨Z1217,Z4827,Z1217,Z1217⟩,⟨(R u57 Z2086 57),(R Z5550 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2812 126),Z6817,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z646,Z4082,Z7520,Z646⟩,⟨Z1485,Z4950,Z1485,Z1485⟩,⟨Z2247,(R Z5675 u100 100),Z2247,Z2247⟩,⟨(R u57 Z2943 57),Z6913,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨Z141,Z3428,Z7062,Z141⟩,⟨(R u65 Z843 65),(R Z4468 u127 127),Z7826,(R u65 Z843 65)⟩,⟨(R Z1813 u100 100),(R Z5248 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2485,Z5847,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z340 7),Z3665,Z7201,(R u7 Z340 7)⟩,⟨Z1079,Z4700,Z1079,Z1079⟩,⟨Z1976,Z5363,Z1976,Z1976⟩,⟨Z2663,Z6737,Z2663,Z2663⟩⟩,⟨⟨Z523,Z3873,Z7423,Z523⟩,⟨(R u121 Z1271 121),(R Z4847 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2163,Z5598,Z2163,Z2163⟩,⟨Z2850,Z6858,Z2850,Z2850⟩⟩,⟨⟨Z691,(R Z4208 u100 100),Z7614,Z691⟩,⟨(R u62 Z1520 62),Z4988,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2269,(R (R Z5704 u100 100) u127 127),Z2269,Z2269⟩,⟨Z3018,Z6938,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3121 u92 92) u122 122),Z6983,(R u1 Z17 1)⟩,⟨(R u71 Z739 71),Z4288,Z7698,(R u71 Z739 71)⟩,⟨(R Z1630 u64 64),(R Z5020 u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u109 Z2328 109),(R Z5746 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z268,Z3524,Z7088,Z268⟩,⟨(R u91 Z954 91),Z4518,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1834,Z5282,Z1834,Z1834⟩,⟨(R u121 Z2548 121),Z6087,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3722,Z7261,(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z4746,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z5389 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2729,Z6779,Z2729,Z2729⟩⟩,⟨⟨(R u28 Z563 28),Z3988,Z7467,(R u28 Z563 28)⟩,⟨(R u91 Z1385 91),Z4894,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2208,Z5633,Z2208,Z2208⟩,⟨Z2894,Z6880,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3234 u64 64),Z7027,(R u65 Z33 65)⟩,⟨Z782,(R Z4376 u100 100),Z7732,Z782⟩,⟨(R u65 Z1700 65),Z5198,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),Z5779,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3585,Z7145,(R u7 Z304 7)⟩,⟨(R u20 Z983 20),Z4576,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u109 Z1908 109),(R Z5328 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6583,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z470,Z3789,Z7283,Z470⟩,⟨(R u71 Z1172 71),Z4789,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,(R Z5509 u100 100),Z2059,Z2059⟩,⟨Z2772,Z6803,Z2772,Z2772⟩⟩,⟨⟨(R Z596 u92 92),Z4040,Z7495,(R Z596 u92 92)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z4935,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2234,(R Z5659 u100 100),Z2234,Z2234⟩,⟨(R Z2925 u128 128),Z6898,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,Z7049,(R u65 Z69 65)⟩,⟨Z803,Z4436,Z7809,Z803⟩,⟨(R Z1760 u100 100),(R Z5234 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u109 Z2440 109),Z5809,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u71 Z328 71),Z3642,Z7169,(R u71 Z328 71)⟩,⟨Z1053,(R Z4618 u127 127),Z1053,Z1053⟩,⟨Z1955,Z5349,Z1955,Z1955⟩,⟨Z2647,Z6720,Z2647,Z2647⟩⟩,⟨⟨Z489,Z3833,Z7324,Z489⟩,⟨Z1228,Z4833,Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R Z5583 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2818 126),Z6825,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z657,Z4096,Z7571,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z4974,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2251,(R (R Z5679 u100 100) u127 127),Z2251,Z2251⟩,⟨(R u57 Z2947 57),Z6918,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3449,Z7066,(R Z188 u84 84)⟩,⟨(R u65 Z851 65),(R Z4476 u100 100),Z7831,(R u65 Z851 65)⟩,⟨Z1817,(R Z5254 u100 100),Z1817,Z1817⟩,⟨Z2493,(R Z5851 u127 127),Z2493,Z2493⟩⟩,⟨⟨(R u7 Z344 7),Z3675,Z7215,(R u7 Z344 7)⟩,⟨Z1101,Z4712,Z1101,Z1101⟩,⟨(R u7 Z1986 7),Z5369,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2671,Z6743,Z2671,Z2671⟩⟩,⟨⟨(R u91 Z531 91),Z3877,Z7436,(R u91 Z531 91)⟩,⟨(R u121 Z1279 121),Z4855,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2169,Z5605,Z2169,Z2169⟩,⟨Z2855,Z6862,Z2855,Z2855⟩⟩,⟨⟨(R Z702 u94 94),Z4240,Z7621,(R Z702 u94 94)⟩,⟨Z1577,(R Z4993 u100 100),Z1577,Z1577⟩,⟨Z2275,Z5710,Z2275,Z2275⟩,⟨(R u57 Z3029 57),Z6942,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 (R u57 Z3131 57) 62),Z6988,(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z4298,Z7705,(R u71 Z746 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5047,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2336 109),Z5750,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨Z287,Z3530,Z7100,Z287⟩,⟨(R u20 Z971 20),Z4540,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1838,(R Z5297 u127 127),Z1838,Z1838⟩,⟨(R u114 Z2589 114),Z6147,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3755,Z7267,(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),Z4768,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,Z5401,Z2035,Z2035⟩,⟨Z2743,Z6786,Z2743,Z2743⟩⟩,⟨⟨Z573,(R Z4002 u100 100),Z7473,Z573⟩,⟨(R (R u91 Z1389 91) u92 92),Z4899,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2217,Z5644,Z2217,Z2217⟩,⟨(R Z2902 u64 64),Z6885,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z7032,(R u1 Z38 1)⟩,⟨Z788,Z4388,Z7780,Z788⟩,⟨Z1706,Z5204,Z1706,Z1706⟩,⟨(R u126 Z2394 126),Z5783,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3596,Z7153,(R u7 Z314 7)⟩,⟨(R u28 (R u20 Z987 20) 28),Z4584,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1920,Z5335,Z1920,Z1920⟩,⟨Z2623,Z6673,Z2623,Z2623⟩⟩,⟨⟨Z477,Z3806,Z7287,Z477⟩,⟨(R u20 Z1189 20),Z4795,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2072,(R Z5525 u100 100),Z2072,Z2072⟩,⟨(R u62 Z2786 62),Z6807,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z620,Z4056,Z7499,Z620⟩,⟨Z1447,(R Z4940 u100 100),Z1447,Z1447⟩,⟨Z2239,(R Z5663 u100 100),Z2239,Z2239⟩,⟨(R Z2930 u128 128),Z6903,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,Z7053,(R u7 (R u1 Z89 1) 7)⟩,⟨Z807,Z4456,Z7813,Z807⟩,⟨Z1787,Z5238,Z1787,Z1787⟩,⟨Z2461,(R Z5813 u127 127),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z332 71),Z3649,Z7187,(R u71 Z332 71)⟩,⟨Z1067,Z4660,Z1067,Z1067⟩,⟨Z1963,(R Z5353 u100 100),Z1963,Z1963⟩,⟨Z2655,Z6726,Z2655,Z2655⟩⟩,⟨⟨Z493,Z3859,Z7378,Z493⟩,⟨Z1232,(R Z4837 u127 127),Z1232,Z1232⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5588 u100 100),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2830,Z6832,Z2830,Z2830⟩⟩,⟨⟨Z669,Z4114,Z7583,Z669⟩,⟨(R u62 Z1507 62),(R Z4978 u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2255,(R Z5691 u100 100),Z2255,Z2255⟩,⟨(R u121 Z2957 121),Z6925,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3458,Z7070,(R (R Z192 u84 84) u100 100)⟩,⟨Z859,(R Z4488 u100 100),Z7843,Z859⟩,⟨Z1822,Z5258,Z1822,Z1822⟩,⟨(R Z2503 u128 128),Z5866,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z3691,Z7227,(R u71 Z364 71)⟩,⟨Z1108,Z4722,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5373,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u20 Z2675 20),Z6747,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z546,Z3881,Z7441,Z546⟩,⟨(R u28 Z1300 28),Z4861,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2177,Z5610,Z2177,Z2177⟩,⟨Z2864,Z6866,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z707 7),Z4248,Z7626,(R u7 Z707 7)⟩,⟨Z1582,(R (R Z5001 u100 100) u127 127),Z1582,Z1582⟩,⟨Z2284,Z5715,Z2284,Z2284⟩,⟨(R u121 Z3047 121),Z6947,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3071,Z6966,(R u1 Z6 1)⟩,⟨(R u7 Z719 7),(R Z4266 u100 100),Z7634,(R u7 Z719 7)⟩,⟨(R Z1603 u127 127),Z5009,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2292 u100 100),(R Z5724 u127 127),(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3475,Z7076,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u114 Z908 114),(R Z4504 u100 100),Z7849,(R u114 Z908 114)⟩,⟨Z1827,Z5270,Z1827,Z1827⟩,⟨(R u57 Z2518 57),(R Z5871 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z369 71),Z3710,Z7242,(R u71 Z369 71)⟩,⟨(R Z1123 u94 94),Z4734,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),Z5380,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u20 Z2686 20),Z6757,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z553,Z3886,Z7457,Z553⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z4867 u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),(R Z5616 u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2876 u127 127),Z6872,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7012,(R u65 Z26 65)⟩,⟨Z770,Z4304,Z7716,Z770⟩,⟨(R u1 Z1666 1),Z5054,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5757,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨Z292,Z3566,Z7121,Z292⟩,⟨(R u20 Z976 20),Z4548,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1894,Z5307,Z1894,Z1894⟩,⟨(R u114 Z2599 114),Z6473,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z440,Z3760,Z7274,Z440⟩,⟨(R u71 Z1158 71),Z4780,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R Z5411 u127 127),Z2048,Z2048⟩,⟨Z2761,Z6794,Z2761,Z2761⟩⟩,⟨⟨Z581,Z4021,Z7482,Z581⟩,⟨(R u28 (R u20 Z1405 20) 28),Z4924,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2223,(R Z5649 u127 127),Z2223,Z2223⟩,⟨Z2910,Z6890,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7039,(R u65 Z62 65)⟩,⟨Z796,Z4416,Z7798,Z796⟩,⟨Z1743,(R Z5223 u100 100),Z1743,Z1743⟩,⟨(R Z2427 u45 45),(R Z5788 u127 127),(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨(R u71 Z320 71),Z3612,Z7158,(R u71 Z320 71)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨Z1937,(R Z5340 u100 100),Z1937,Z1937⟩,⟨Z2638,Z6713,Z2638,Z2638⟩⟩,⟨⟨Z482,Z3825,Z7295,Z482⟩,⟨Z1206,Z4817,Z1206,Z1206⟩,⟨(R Z2081 u100 100),Z5540,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z2806 126),Z6814,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u109 Z635 109),Z4072,Z7515,(R u109 Z635 109)⟩,⟨Z1470,Z4947,Z1470,Z1470⟩,⟨Z2244,(R Z5670 u100 100),Z2244,Z2244⟩,⟨(R u57 Z2939 57),Z6910,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3422,Z7059,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),Z4462,Z7823,(R u1 Z823 1)⟩,⟨Z1803,Z5245,Z1803,Z1803⟩,⟨(R (R Z2478 u46 46) u64 64),Z5844,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3658,Z7197,(R u7 Z337 7)⟩,⟨Z1075,(R Z4670 u127 127),Z1075,Z1075⟩,⟨Z1973,(R Z5360 u100 100),Z1973,Z1973⟩,⟨Z2660,Z6733,Z2660,Z2660⟩⟩,⟨⟨(R Z518 u27 27),Z3864,Z7415,(R Z518 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4844 u100 100),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2160,(R Z5595 u100 100),Z2160,Z2160⟩,⟨Z2843,Z6838,Z2843,Z2843⟩⟩,⟨⟨Z679,Z4200,Z7607,Z679⟩,⟨(R u62 Z1516 62),Z4984,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2260,(R (R Z5701 u100 100) u127 127),Z2260,Z2260⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6933,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3118 u122 122) u128 128),Z6978,(R u1 Z14 1)⟩,⟨(R u7 Z725 7),Z4278,Z7672,(R u7 Z725 7)⟩,⟨(R u28 Z1612 28),Z5016,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u109 Z2323 109),Z5743,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3505,Z7081,(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,(R Z4508 u100 100),Z917,Z917⟩,⟨Z1831,(R Z5276 u127 127),Z1831,Z1831⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6057,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3716,Z7247,(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),Z4740,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),Z5386,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u114 Z2703 114),Z6763,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u28 Z558 28),Z3976,Z7463,(R u28 Z558 28)⟩,⟨(R u91 Z1379 91),Z4874,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2194,Z5622,Z2194,Z2194⟩,⟨Z2884,Z6877,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3231,Z7020,(R u65 Z30 65)⟩,⟨Z779,(R Z4312 u127 127),Z7726,Z779⟩,⟨(R u65 Z1694 65),Z5195,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5771,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨Z296,Z3581,Z7126,Z296⟩,⟨(R u20 Z980 20),Z4562,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u109 Z1902 109),(R Z5311 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6525,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z459,Z3784,Z7278,Z459⟩,⟨(R u71 Z1167 71),Z4786,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,Z5415,Z2054,Z2054⟩,⟨(R Z2769 u125 125),Z6800,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z590,Z4030,Z7488,Z590⟩,⟨(R u28 (R u20 Z1409 20) 28),Z4932,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2230,(R Z5653 u100 100),Z2230,Z2230⟩,⟨Z2917,Z6895,Z2917,Z2917⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,Z7045,(R u65 Z66 65)⟩,⟨Z800,Z4428,Z7802,Z800⟩,⟨Z1756,Z5231,Z1756,Z1756⟩,⟨Z2432,Z5800,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z325 71),Z3620,Z7166,(R u71 Z325 71)⟩,⟨Z1046,Z4612,Z1046,Z1046⟩,⟨Z1951,Z5345,Z1951,Z1951⟩,⟨Z2644,Z6717,Z2644,Z2644⟩⟩,⟨⟨Z486,Z3829,Z7302,Z486⟩,⟨Z1222,Z4828,Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z5557,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2813 126),Z6818,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z652,Z4084,Z7557,Z652⟩,⟨Z1487,(R Z4951 u127 127),Z1487,Z1487⟩,⟨Z2248,(R Z5676 u100 100),Z2248,Z2248⟩,⟨(R u57 Z2944 57),Z6915,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3430,Z7063,(R u20 Z160 20)⟩,⟨(R u65 Z845 65),(R Z4469 u100 100),Z7828,(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),(R Z5249 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2487,Z5848,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z341 7),Z3670,Z7202,(R u7 Z341 7)⟩,⟨Z1082,Z4702,Z1082,Z1082⟩,⟨Z1977,Z5364,Z1977,Z1977⟩,⟨Z2664,Z6740,Z2664,Z2664⟩⟩,⟨⟨(R u91 Z525 91),Z3874,Z7428,(R u91 Z525 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4848 u100 100) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2164,Z5599,Z2164,Z2164⟩,⟨Z2851,Z6859,Z2851,Z2851⟩⟩,⟨⟨Z696,Z4216,Z7615,Z696⟩,⟨Z1553,Z4989,Z1553,Z1553⟩,⟨Z2271,(R Z5705 u100 100),Z2271,Z2271⟩,⟨(R u57 Z3019 57),Z6939,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3123 u92 92) u122 122) u128 128),Z6984,(R u1 Z18 1)⟩,⟨(R u71 Z740 71),Z4294,Z7700,(R u71 Z740 71)⟩,⟨Z1640,Z5027,Z1640,Z1640⟩,⟨(R u109 Z2330 109),Z5747,(R u109 Z2330 109),(R u109 Z2330 109)⟩⟩,⟨⟨Z269,Z3525,Z7091,Z269⟩,⟨(R u91 Z958 91),Z4520,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1835,Z5283,Z1835,Z1835⟩,⟨(R u121 Z2550 121),Z6095,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3750,Z7264,(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),Z4748,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z5398,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2735,Z6780,Z2735,Z2735⟩⟩,⟨⟨Z564,Z3996,Z7469,Z564⟩,⟨(R u91 Z1386 91),Z4896,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2210,Z5635,Z2210,Z2210⟩,⟨Z2897,Z6881,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3235 u64 64),Z7028,(R u65 Z34 65)⟩,⟨Z783,Z4380,Z7769,Z783⟩,⟨(R u65 Z1701 65),Z5199,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),Z5780,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3589,Z7147,(R u7 Z305 7)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4578,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1909,Z5329,Z1909,Z1909⟩,⟨Z2613,Z6611,Z2613,Z2613⟩⟩,⟨⟨Z472,Z3801,Z7284,Z472⟩,⟨(R u71 Z1174 71),Z4790,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,Z5517,Z2064,Z2064⟩,⟨(R u62 Z2774 62),Z6804,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z597 u92 92),Z4042,Z7496,(R Z597 u92 92)⟩,⟨(R u28 Z1413 28),(R Z4936 u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2236,(R Z5660 u100 100),Z2236,Z2236⟩,⟨(R Z2926 u128 128),Z6899,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,Z7050,(R u65 Z70 65)⟩,⟨Z804,Z4441,Z7810,Z804⟩,⟨Z1765,(R Z5235 u100 100),Z1765,Z1765⟩,⟨(R Z2452 u127 127),(R Z5810 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3644,Z7170,(R u71 Z329 71)⟩,⟨Z1054,(R Z4619 u127 127),Z1054,Z1054⟩,⟨Z1957,Z5350,Z1957,Z1957⟩,⟨Z2648,Z6723,Z2648,Z2648⟩⟩,⟨⟨Z490,Z3839,Z7326,Z490⟩,⟨(R Z1229 u84 84),Z4834,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5584,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2825,Z6827,Z2825,Z2825⟩⟩,⟨⟨Z663,Z4104,Z7576,Z663⟩,⟨(R (R Z1497 u94 94) u125 125),Z4975,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2252,(R Z5688 u100 100),Z2252,Z2252⟩,⟨(R u57 Z2948 57),Z6919,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3452,Z7067,(R Z189 u100 100)⟩,⟨(R u65 Z853 65),(R Z4478 u100 100),Z7832,(R u65 Z853 65)⟩,⟨Z1819,(R Z5255 u100 100),Z1819,Z1819⟩,⟨Z2495,(R Z5852 u127 127),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z361 71),Z3677,Z7221,(R u71 Z361 71)⟩,⟨Z1102,Z4714,Z1102,Z1102⟩,⟨(R u7 Z1987 7),Z5370,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2672,Z6744,Z2672,Z2672⟩⟩,⟨⟨(R u91 Z535 91),Z3878,Z7437,(R u91 Z535 91)⟩,⟨(R u121 Z1280 121),Z4856,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z5606,Z2171,Z2171⟩,⟨Z2857,Z6863,Z2857,Z2857⟩⟩,⟨⟨(R Z703 u94 94),Z4244,Z7623,(R Z703 u94 94)⟩,⟨(R Z1578 u27 27),(R Z4995 u100 100),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2278,Z5712,Z2278,Z2278⟩,⟨(R u57 Z3030 57),Z6943,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 Z3181 62),Z6990,(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z4299,Z7707,(R u71 Z748 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5049,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u109 Z2339 109),(R Z5751 u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨Z288,Z3531,Z7107,Z288⟩,⟨(R u28 (R u20 Z972 20) 28),Z4544,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1839,Z5303,Z1839,Z1839⟩,⟨(R u114 Z2590 114),Z6151,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3756,Z7268,(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),Z4771,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z5402 u127 127),Z2041,Z2041⟩,⟨Z2744,Z6788,Z2744,Z2744⟩⟩,⟨⟨Z574,(R Z4004 u100 100),Z7477,Z574⟩,⟨(R (R u91 Z1390 91) u92 92),Z4901,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2219,Z5645,Z2219,Z2219⟩,⟨(R Z2903 u64 64),Z6886,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,Z7033,(R u1 Z39 1)⟩,⟨Z790,Z4396,Z7787,Z790⟩,⟨Z1712,Z5205,Z1712,Z1712⟩,⟨Z2401,Z5784,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z316 7),Z3606,Z7154,(R u7 Z316 7)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z4586 u127 127),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1924,Z5336,Z1924,Z1924⟩,⟨Z2632,Z6675,Z2632,Z2632⟩⟩,⟨⟨Z478,Z3808,Z7288,Z478⟩,⟨(R u20 Z1193 20),Z4796,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2077 u100 100),(R Z5528 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 Z2787 62),Z6810,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z621 u45 45),Z4058,Z7500,(R Z621 u45 45)⟩,⟨Z1449,Z4941,Z1449,Z1449⟩,⟨Z2240,(R Z5665 u100 100),Z2240,Z2240⟩,⟨(R u57 Z2933 57),Z6904,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,Z7054,(R u7 (R u1 Z99 1) 7)⟩,⟨Z808,Z4457,Z7814,Z808⟩,⟨Z1788,Z5240,Z1788,Z1788⟩,⟨Z2463,Z5814,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z333 71),Z3651,Z7189,(R u71 Z333 71)⟩,⟨Z1070,Z4662,Z1070,Z1070⟩,⟨Z1968,(R Z5354 u100 100),Z1968,Z1968⟩,⟨Z2656,Z6727,Z2656,Z2656⟩⟩,⟨⟨Z500,Z3860,Z7382,Z500⟩,⟨(R Z1233 u84 84),(R Z4838 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5589 u100 100),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2834,Z6833,Z2834,Z2834⟩⟩,⟨⟨(R Z674 u46 46),Z4116,Z7584,(R Z674 u46 46)⟩,⟨(R u62 Z1509 62),(R Z4979 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2256,(R (R Z5692 u100 100) u127 127),Z2256,Z2256⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3469,Z7071,(R (R Z193 u84 84) u100 100)⟩,⟨Z864,(R Z4496 u100 100),Z7844,Z864⟩,⟨Z1823,Z5263,Z1823,Z1823⟩,⟨(R Z2504 u128 128),(R Z5867 u127 127),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z3692,Z7237,(R u71 Z365 71)⟩,⟨Z1109,Z4723,Z1109,Z1109⟩,⟨(R u7 Z1995 7),Z5375,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u20 Z2676 20),Z6748,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z547,Z3882,Z7443,Z547⟩,⟨(R u28 Z1302 28),Z4863,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2180,Z5612,Z2180,Z2180⟩,⟨(R Z2872 u127 127),Z6867,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4252 u127 127),Z7627,(R u7 Z710 7)⟩,⟨(R u91 Z1584 91),Z5002,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2287,(R Z5716 u127 127),Z2287,Z2287⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6954,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u28 Z3091 28),Z6971,(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z4270,Z7636,(R u7 Z720 7)⟩,⟨Z1606,Z5010,Z1606,Z1606⟩,⟨(R Z2293 u100 100),Z5734,(R Z2293 u100 100),(R Z2293 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3500,Z7077,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u114 Z909 114),(R Z4505 u100 100),Z7851,(R u114 Z909 114)⟩,⟨Z1828,Z5273,Z1828,Z1828⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5872 u127 127),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3712,Z7243,(R u71 Z370 71)⟩,⟨(R Z1124 u94 94),Z4735,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5381 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u114 Z2693 114),Z6759,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u28 Z554 28),Z3973,Z7459,(R u28 Z554 28)⟩,⟨(R (R Z1339 u94 94) u122 122),Z4869,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z5618,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2877 u127 127),Z6874,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3207 126),Z7015,(R u65 Z27 65)⟩,⟨Z771,Z4306,Z7717,Z771⟩,⟨(R u1 Z1672 1),(R Z5055 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5758,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨Z293,Z3568,Z7123,Z293⟩,⟨(R u20 Z977 20),(R Z4552 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1895 u45 45),Z5308,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u114 Z2602 114),Z6507,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z452,Z3761,Z7275,Z452⟩,⟨(R u71 Z1161 71),Z4781,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2049,Z5412,Z2049,Z2049⟩,⟨Z2764,Z6795,Z2764,Z2764⟩⟩,⟨⟨Z583,Z4022,Z7483,Z583⟩,⟨(R u28 Z1406 28),(R Z4925 u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2224,Z5650,Z2224,Z2224⟩,⟨Z2911,Z6892,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,Z7040,(R u65 Z63 65)⟩,⟨Z797,(R Z4418 u127 127),Z7799,Z797⟩,⟨(R u114 Z1744 114),Z5224,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u109 Z2428 109),Z5797,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u71 Z321 71),Z3613,Z7161,(R u71 Z321 71)⟩,⟨Z1025,Z4604,Z1025,Z1025⟩,⟨(R Z1945 u46 46),Z5341,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2640,Z6714,Z2640,Z2640⟩⟩,⟨⟨Z483,Z3826,Z7299,Z483⟩,⟨Z1210,Z4824,Z1210,Z1210⟩,⟨(R Z2082 u100 100),Z5544,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z2807 126),Z6815,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4074 u100 100),Z7517,(R u109 Z641 109)⟩,⟨Z1472,Z4948,Z1472,Z1472⟩,⟨Z2245,(R (R Z5671 u100 100) u127 127),Z2245,Z2245⟩,⟨(R u57 Z2940 57),Z6911,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,Z7060,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z828 1),Z4464,Z7824,(R u1 Z828 1)⟩,⟨Z1805,(R Z5246 u127 127),Z1805,Z1805⟩,⟨(R (R Z2480 u46 46) u64 64),Z5845,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3661,Z7198,(R u7 Z338 7)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨Z1974,(R Z5361 u100 100),Z1974,Z1974⟩,⟨Z2661,Z6734,Z2661,Z2661⟩⟩,⟨⟨(R Z519 u27 27),Z3866,Z7418,(R Z519 u27 27)⟩,⟨(R u121 Z1268 121),(R Z4845 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),(R Z5596 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2848,Z6856,Z2848,Z2848⟩⟩,⟨⟨Z680,Z4204,Z7608,Z680⟩,⟨(R u62 Z1518 62),Z4986,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2261,(R Z5702 u100 100),Z2261,Z2261⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6934,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3119 u92 92) u122 122) u128 128),Z6980,(R u1 Z15 1)⟩,⟨(R u71 Z733 71),Z4280,Z7683,(R u71 Z733 71)⟩,⟨Z1614,Z5018,Z1614,Z1614⟩,⟨(R u109 Z2325 109),Z5744,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z247,Z3509,Z7083,Z247⟩,⟨(R u20 Z921 20),(R (R Z4510 u100 100) u127 127),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1832,Z5280,Z1832,Z1832⟩,⟨(R u121 Z2544 121),Z6083,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3718,Z7257,(R u1 Z398 1)⟩,⟨Z1129,Z4742,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5387,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6764,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u28 Z560 28),Z3984,Z7464,(R u28 Z560 28)⟩,⟨(R u91 Z1381 91),Z4886,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2198,Z5623,Z2198,Z2198⟩,⟨Z2885,Z6878,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3232 u64 64),Z7021,(R u65 Z31 65)⟩,⟨Z780,Z4372,Z7728,Z780⟩,⟨(R u65 Z1695 65),(R Z5196 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5772,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨Z297,Z3582,Z7127,Z297⟩,⟨(R u28 (R u20 Z981 20) 28),Z4564,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1903,(R Z5312 u127 127),Z1903,Z1903⟩,⟨(R (R u114 Z2610 114) u122 122),Z6527,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z466,Z3786,Z7281,Z466⟩,⟨(R u71 Z1169 71),(R Z4787 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,(R Z5416 u127 127),Z2055,Z2055⟩,⟨(R Z2770 u125 125),Z6801,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z593 u92 92),Z4036,Z7489,(R Z593 u92 92)⟩,⟨(R u28 Z1410 28),Z4933,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2232,(R Z5654 u100 100),Z2232,Z2232⟩,⟨Z2920,Z6896,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,Z7046,(R u65 Z67 65)⟩,⟨Z801,Z4432,Z7804,Z801⟩,⟨(R u114 Z1757 114),Z5232,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2434,(R Z5801 u127 127),Z2434,Z2434⟩⟩,⟨⟨(R u71 Z326 71),Z3632,Z7167,(R u71 Z326 71)⟩,⟨Z1050,Z4614,Z1050,Z1050⟩,⟨Z1953,Z5347,Z1953,Z1953⟩,⟨Z2645,Z6718,Z2645,Z2645⟩⟩,⟨⟨Z487,Z3830,Z7303,Z487⟩,⟨Z1223,Z4829,Z1223,Z1223⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5570,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6821,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z653,Z4086,Z7562,Z653⟩,⟨Z1490,Z4966,Z1490,Z1490⟩,⟨Z2249,(R Z5677 u100 100),Z2249,Z2249⟩,⟨(R u57 Z2945 57),Z6916,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3443,Z7064,(R u20 Z161 20)⟩,⟨(R u65 Z847 65),(R Z4470 u100 100),Z7829,(R u65 Z847 65)⟩,⟨(R Z1815 u100 100),(R Z5251 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2489,(R Z5849 u127 127),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z342 7),Z3672,Z7203,(R u7 Z342 7)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5366,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2665,Z6741,Z2665,Z2665⟩⟩,⟨⟨Z526,Z3875,Z7433,Z526⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4850,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2166,Z5603,Z2166,Z2166⟩,⟨Z2852,Z6860,Z2852,Z2852⟩⟩,⟨⟨(R Z699 u94 94),Z4220,Z7617,(R Z699 u94 94)⟩,⟨Z1557,(R Z4990 u127 127),Z1557,Z1557⟩,⟨Z2272,(R (R Z5706 u100 100) u127 127),Z2272,Z2272⟩,⟨(R u57 Z3020 57),Z6940,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R u57 Z3125 57) 62),Z6985,(R u65 Z19 65)⟩,⟨(R u71 Z742 71),Z4296,Z7701,(R u71 Z742 71)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5039,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u109 Z2332 109),Z5748,(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨Z270,Z3527,Z7092,Z270⟩,⟨(R u91 Z961 91),Z4528,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1836,Z5294,Z1836,Z1836⟩,⟨(R u121 Z2551 121),Z6097,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3753,Z7265,(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),Z4749,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,Z5399,Z2024,Z2024⟩,⟨Z2740,Z6782,Z2740,Z2740⟩⟩,⟨⟨(R u28 Z565 28),Z3998,Z7470,(R u28 Z565 28)⟩,⟨(R u91 Z1387 91),(R Z4897 u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2212,Z5636,Z2212,Z2212⟩,⟨(R Z2899 u64 64),Z6883,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3321,Z7029,Z35⟩,⟨Z784,Z4384,Z7777,Z784⟩,⟨(R u65 Z1703 65),Z5201,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),Z5781,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3591,Z7149,(R u7 Z309 7)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4580,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u109 Z1911 109),Z5330,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2619,Z6635,Z2619,Z2619⟩⟩,⟨⟨Z473,Z3803,Z7285,Z473⟩,⟨(R u71 Z1175 71),Z4792,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,Z5519,Z2070,Z2070⟩,⟨(R u62 Z2780 62),Z6805,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z598 u92 92),Z4044,Z7497,(R Z598 u92 92)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z4938,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2237,(R Z5661 u100 100),Z2237,Z2237⟩,⟨(R Z2928 u128 128),Z6900,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,Z7051,(R u65 Z71 65)⟩,⟨Z805,Z4442,Z7811,Z805⟩,⟨Z1770,Z5236,Z1770,Z1770⟩,⟨Z2454,Z5811,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z330 71),Z3645,Z7175,(R u71 Z330 71)⟩,⟨Z1058,Z4654,Z1058,Z1058⟩,⟨Z1961,(R Z5351 u127 127),Z1961,Z1961⟩,⟨Z2649,Z6724,Z2649,Z2649⟩⟩,⟨⟨Z491,Z3854,Z7327,Z491⟩,⟨(R Z1230 u84 84),Z4835,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5586 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2826,Z6828,Z2826,Z2826⟩⟩,⟨⟨Z664,Z4108,Z7577,Z664⟩,⟨(R (R Z1498 u94 94) u125 125),Z4976,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2253,(R Z5689 u100 100),Z2253,Z2253⟩,⟨(R u121 Z2955 121),Z6920,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3454,Z7068,(R (R Z190 u84 84) u100 100)⟩,⟨(R u65 Z854 65),(R Z4480 u100 100),Z7838,(R u65 Z854 65)⟩,⟨Z1820,(R Z5256 u100 100),Z1820,Z1820⟩,⟨Z2498,Z5863,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z362 71),Z3689,Z7222,(R u71 Z362 71)⟩,⟨Z1103,Z4716,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5371,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u20 Z2673 20),Z6745,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u91 Z538 91),Z3879,Z7439,(R u91 Z538 91)⟩,⟨Z1288,Z4857,Z1288,Z1288⟩,⟨Z2173,(R Z5607 u127 127),Z2173,Z2173⟩,⟨Z2858,Z6864,Z2858,Z2858⟩⟩,⟨⟨(R Z704 u94 94),Z4245,Z7624,(R Z704 u94 94)⟩,⟨(R u91 Z1580 91),(R Z4998 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2280,Z5713,Z2280,Z2280⟩,⟨(R u57 Z3032 57),Z6944,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z3188 62),Z6991,(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z4300,Z7708,(R u71 Z749 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5050 u127 127),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5752 u127 127),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩⟩,⟨⟨Z289,Z3550,Z7117,Z289⟩,⟨(R u20 Z973 20),Z4545,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1843,Z5304,Z1843,Z1843⟩,⟨(R u114 Z2593 114),Z6331,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3757,Z7271,(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z4772 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z5408,Z2042,Z2042⟩,⟨Z2745,Z6789,Z2745,Z2745⟩⟩,⟨⟨Z576,Z4010,Z7479,Z576⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z4903 u127 127),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2220,(R Z5646 u127 127),Z2220,Z2220⟩,⟨(R Z2904 u64 64),Z6887,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z7036,(R u1 Z40 1)⟩,⟨Z791,Z4404,Z7790,Z791⟩,⟨Z1723,Z5206,Z1723,Z1723⟩,⟨Z2407,(R Z5785 u127 127),Z2407,Z2407⟩⟩,⟨⟨(R u7 Z317 7),Z3609,Z7155,(R u7 Z317 7)⟩,⟨(R u20 Z989 20),(R Z4588 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1925,Z5337,Z1925,Z1925⟩,⟨Z2634,Z6679,Z2634,Z2634⟩⟩,⟨⟨Z479,Z3809,Z7289,Z479⟩,⟨(R u20 Z1195 20),Z4797,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2078 u100 100),(R Z5530 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 Z2792 62),Z6811,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z625 u45 45),Z4060,Z7507,(R Z625 u45 45)⟩,⟨Z1458,Z4942,Z1458,Z1458⟩,⟨Z2241,(R Z5667 u100 100),Z2241,Z2241⟩,⟨(R u57 Z2935 57),Z6905,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,Z7055,(R u7 (R u1 Z100 1) 7)⟩,⟨Z809,Z4458,Z7817,Z809⟩,⟨Z1789,Z5242,Z1789,Z1789⟩,⟨Z2472,(R Z5815 u127 127),Z2472,Z2472⟩⟩,⟨⟨Z334,Z3653,Z7191,Z334⟩,⟨Z1072,Z4664,Z1072,Z1072⟩,⟨Z1969,(R Z5356 u100 100),Z1969,Z1969⟩,⟨Z2657,Z6729,Z2657,Z2657⟩⟩,⟨⟨(R Z514 u27 27),Z3861,Z7388,(R Z514 u27 27)⟩,⟨(R Z1234 u84 84),(R Z4839 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2136,(R Z5591 u100 100),Z2136,Z2136⟩,⟨Z2836,Z6834,Z2836,Z2836⟩⟩,⟨⟨(R Z675 u46 46),(R Z4118 u127 127),Z7586,(R Z675 u46 46)⟩,⟨(R u62 Z1510 62),Z4980,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2257,(R Z5698 u100 100),Z2257,Z2257⟩,⟨(R u121 Z2962 121),Z6927,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3470,Z7073,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z875 20),(R Z4500 u100 100),Z7845,(R u20 Z875 20)⟩,⟨Z1824,Z5264,Z1824,Z1824⟩,⟨(R Z2505 u128 128),(R Z5868 u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z3696,Z7239,(R u71 Z366 71)⟩,⟨Z1114,Z4724,Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5377,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2683,Z6749,Z2683,Z2683⟩⟩,⟨⟨(R u28 Z549 28),Z3883,Z7453,(R u28 Z549 28)⟩,⟨Z1313,Z4864,Z1313,Z1313⟩,⟨(R Z2183 u122 122),Z5613,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2873 u127 127),Z6868,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4260,Z7628,(R u7 Z713 7)⟩,⟨(R u91 Z1585 91),Z5003,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2289 u100 100),Z5721,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z3058 121),Z6955,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40439 ok40439)
