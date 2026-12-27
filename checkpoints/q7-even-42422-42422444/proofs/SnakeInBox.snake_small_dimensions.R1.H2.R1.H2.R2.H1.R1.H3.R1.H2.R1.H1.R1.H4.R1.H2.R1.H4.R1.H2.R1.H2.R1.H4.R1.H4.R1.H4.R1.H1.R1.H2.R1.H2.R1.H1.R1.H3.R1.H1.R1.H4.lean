import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s9232 : Store4 := (node (node (node (node (node (lf 548899) (lf 9076870068535266394278) (lf 548899) (lf 548899)) (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (node (lf 12819325099) (lf 12080578612) (lf 12819325099) (lf 12819325099)) (node (lf 1080978823360118928) (lf 130856380121176) (lf 1080978823360118928) (lf 1080978823360118928))) (node (node (lf 581639) (lf 129207784521898) (lf 581639) (lf 581639)) (node (lf 125905424130211) (lf 3457393) (lf 125905424130211) (lf 125905424130211)) (node (lf 860289795624386718) (lf 15436562534) (lf 860289795624386718) (lf 860289795624386718)) (lf 53332287348821)) (node (node (lf 1187857) (lf 132507124957392) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 123155503644696) (lf 24741897609229) (lf 24741897609229)) (node (lf 954875284410613892) (lf 123159664394326) (lf 954875284410613892) (lf 954875284410613892)) (lf 122060489244826)) (node (node (lf 14429905049) (lf 140204243140798) (lf 14429905049) (lf 14429905049)) (node (lf 12282405043) (lf 131952938975276) (lf 12282405043) (lf 12282405043)) (node (lf 1495237412451287052) (lf 118757188632596) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 123709958062240))) (node (node (node (lf 1597573) (lf 66527500755045) (lf 1597573) (lf 1597573)) (node (lf 725166411895472272) (lf 3391829) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105015911211163) (lf 12483739702) (lf 105015911211163) (lf 105015911211163)) (lf 14698602707)) (node (node (lf 1155211) (lf 1648378493358686254) (lf 1155211) (lf 1155211)) (node (lf 8412526040113556504708) (lf 3408249) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235326147) (lf 2080954) (lf 15235326147) (lf 15235326147)) (lf 53332287332377)) (node (node (lf 1220755) (lf 1859763) (lf 1220755) (lf 1220755)) (node (lf 7449600047) (lf 125354795368476) (lf 7449600047) (lf 7449600047)) (node (lf 12027736546106338197510) (lf 126459138850916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1826911)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 99517749035156) (lf 8264961099116549947444) (lf 99517749035156) (lf 99517749035156)) (node (lf 7449747535) (lf 118758262374436) (lf 7449747535) (lf 7449747535)) (lf 15772475619))) (node (node (node (lf 1089541) (lf 128108608659625) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 3408225) (lf 11476983971) (lf 11476983971)) (node (lf 1532077) (lf 12214796342) (lf 1532077) (lf 1532077)) (lf 186922882998340)) (node (node (lf 42334217805837) (lf 140203907735759) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035923583082487970) (lf 3506553) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 55531042086981) (lf 125358016593996) (lf 55531042086981) (lf 55531042086981)) (lf 123709622509721)) (node (node (lf 46732801187861) (lf 17114783959) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 6715425583125804515368) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 15436021862) (lf 1663051) (lf 1663051)) (lf 140202699612375)) (node (node (lf 6862900449933387776138) (lf 3244303) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623157) (lf 116560312827956) (lf 8120623157) (lf 8120623157)) (node (lf 16040730831) (lf 114362363281476) (lf 16040730831) (lf 16040730831)) (lf 195720049893444))) (node (node (node (lf 11074183301) (lf 131407411765419) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 3391845) (lf 1351717) (lf 1351717)) (node (lf 1432179319744348190) (lf 14228602964) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 117112082825364)) (node (node (lf 1302673) (lf 1974385) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 1523851) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111747289221) (lf 123159530176596) (lf 117111747289221) (lf 117111747289221)) (lf 123159866671256)) (node (node (lf 117108257235077) (lf 140204310388959) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 1080966176425508904) (lf 16040583343) (lf 16040583343)) (node (lf 8634004080183119200394) (lf 90169349013516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 53332689952801)) (node (node (lf 1279039888305635340) (lf 3227943) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 434201) (lf 125356405981236) (lf 434201) (lf 434201)) (node (lf 1712209) (lf 118760812511306) (lf 1712209) (lf 1712209)) (lf 125909249589412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9076870067985174806694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 3293511) (lf 14966579355) (lf 14966579355)) (node (lf 12819325083) (lf 17047126068) (lf 12819325083) (lf 12819325083)) (node (lf 1080987069898653840) (lf 127558247841886) (lf 1080987069898653840) (lf 1080987069898653840))) (node (node (lf 106507) (lf 1071985919098699946) (lf 106507) (lf 106507)) (node (lf 125905692598437) (lf 3506545) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 1917114) (lf 4765294659) (lf 4765294659)) (lf 66526426882133)) (node (node (lf 14027071633) (lf 132507124957360) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 10201530392) (lf 4228243499) (lf 4228243499)) (node (lf 1026932878448541828) (lf 14362280022) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 122060489179290)) (node (node (lf 100066162573458) (lf 140203706269886) (lf 100066162573458) (lf 100066162573458)) (node (lf 12550856883) (lf 11543707692) (lf 12550856883) (lf 12550856883)) (node (lf 114912724082885) (lf 118757591285786) (lf 114912724082885) (lf 114912724082885)) (lf 15504023779))) (node (node (node (lf 1597587) (lf 66528037642343) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 3490133) (lf 2617548835) (lf 2617548835)) (node (lf 102816351084699) (lf 1080966177365033014) (lf 102816351084699) (lf 102816351084699)) (lf 14698569923)) (node (node (lf 1269899) (lf 132507192090855) (lf 1269899) (lf 1269899)) (node (lf 88859811084653856798556166) (lf 3424633) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 1080990366889279590) (lf 13624729795) (lf 13624729795)) (lf 66526426865689)) (node (node (lf 10403094675) (lf 1728691) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 126454307012636) (lf 11879702699) (lf 11879702699)) (node (lf 117661570228418) (lf 131956697071716) (lf 117661570228418) (lf 117661570228418)) (lf 123710025195727)) (node (node (lf 1270031589404983306) (lf 3514795) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1499191) (lf 819754096281436212) (lf 1499191) (lf 1499191)) (node (lf 7449731143) (lf 118758396592166) (lf 7449731143) (lf 7449731143)) (lf 15504007331))) (node (node (node (lf 2483134469) (lf 132506789388457) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 3440993) (lf 15235080355) (lf 15235080355)) (node (lf 1532061) (lf 918834387595395126) (lf 1532061) (lf 1532061)) (lf 186922882998292)) (node (node (lf 80999653353768227677749252) (lf 140203773485287) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981531652258) (lf 3219847) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747289283) (lf 126457528238156) (lf 117111747289283) (lf 117111747289283)) (lf 123709622493337)) (node (node (lf 99516071190675) (lf 17114783927) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 810740299956912168) (lf 12819226795) (lf 12819226795)) (node (lf 120410282221763) (lf 1917048) (lf 120410282221763) (lf 120410282221763)) (lf 140202699612367)) (node (node (lf 18143888236565) (lf 3260687) (lf 18143888236565) (lf 18143888236565)) (node (lf 450601) (lf 117659824472116) (lf 450601) (lf 450601)) (node (lf 13893198023) (lf 118760409858116) (lf 13893198023) (lf 13893198023)) (lf 195720049893412))) (node (node (node (lf 13221666949) (lf 130857656139978) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 3211631) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866551) (lf 1786042) (lf 140200551866551) (lf 140200551866551)) (lf 188022797303895)) (node (node (lf 1695889) (lf 1657386792662138960) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 98966247473176) (lf 129205167055019) (lf 129205167055019)) (node (lf 125907840311429) (lf 125358553464916) (lf 125907840311429) (lf 125907840311429)) (lf 122610245066955)) (node (node (lf 117110136316053) (lf 140203773386943) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703085) (lf 12483657772) (lf 7583703085) (lf 7583703085)) (node (lf 44535388921869) (lf 118756651761676) (lf 44535388921869) (lf 44535388921869)) (lf 1585320401457315872)) (node (node (lf 4228112411) (lf 3309863) (lf 4228112411) (lf 4228112411)) (node (lf 991285) (lf 126455917625396) (lf 991285) (lf 991285)) (node (lf 62128917192781) (lf 118761215164496) (lf 62128917192781) (lf 62128917192781)) (lf 127558718357668)))) (node (node (node (node (lf 1204357) (lf 1908841) (lf 1204357) (lf 1204357)) (node (lf 14966841503) (lf 3391821) (lf 14966841503) (lf 14966841503)) (node (lf 12550824107) (lf 918833288083767348) (lf 12550824107) (lf 12550824107)) (node (lf 14698586323) (lf 7674539165976971395084) (lf 14698586323) (lf 14698586323))) (node (node (lf 221195) (lf 1957999) (lf 221195) (lf 221195)) (node (lf 125906229469349) (lf 3252619) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 16107651184) (lf 13624713411) (lf 13624713411)) (lf 66526963769431)) (node (node (lf 14027202705) (lf 2023651) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 12483526684) (lf 7449468971) (lf 7449468971)) (node (lf 1026937276495052932) (lf 1785976) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 120410617757850)) (node (node (lf 117659959279762) (lf 1148553160883421374) (lf 117659959279762) (lf 117659959279762)) (node (lf 12550824099) (lf 100067638165556) (lf 12550824099) (lf 12550824099)) (node (lf 114362968260804) (lf 114359947362336) (lf 114362968260804) (lf 114362968260804)) (lf 15772459235))) (node (node (node (lf 1597603) (lf 66528037642341) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 3359063) (lf 2885984291) (lf 2885984291)) (node (lf 855786745484361882) (lf 123157516910646) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698569875)) (node (node (lf 1400971) (lf 140203907735787) (lf 1400971) (lf 1400971)) (node (lf 127005875314855) (lf 3449251) (lf 127005875314855) (lf 127005875314855)) (node (lf 8338874188302428700867) (lf 131957100331120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66526963769369)) (node (node (lf 1269907) (lf 135255098540210) (lf 1269907) (lf 1269907)) (node (lf 12819243183) (lf 131951865233436) (lf 12819243183) (lf 12819243183)) (node (lf 126457663250626) (lf 15301804132) (lf 126457663250626) (lf 126457663250626)) (lf 140202833862875)) (node (node (lf 120409073901723) (lf 3293453) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974220161190) (lf 12483723316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14027448523) (lf 118758665027626) (lf 14027448523) (lf 14027448523)) (lf 15772442819))) (node (node (node (lf 4630683653) (lf 131957033582820) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 3490145) (lf 12013887651) (lf 12013887651)) (node (lf 1482925) (lf 1008906380142968886) (lf 1482925) (lf 1482925)) (lf 118761551708356)) (node (node (lf 7527046286980775231620) (lf 140203773485231) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (node (lf 125908377182403) (lf 13691191372) (lf 125908377182403) (lf 125908377182403)) (lf 123159866687700)) (node (node (lf 117108257235091) (lf 16577781943) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 819747499211669544) (lf 16040452267) (lf 16040452267)) (node (lf 129207314784459) (lf 16107110512) (lf 129207314784459) (lf 129207314784459)) (lf 140202699612319)) (node (node (lf 15944730714125) (lf 3277083) (lf 15944730714125) (lf 15944730714125)) (node (lf 991287) (lf 14631206964) (lf 991287) (lf 991287)) (node (lf 16040714443) (lf 127556503011396) (lf 16040714443) (lf 16040714443)) (lf 127558718603460))) (node (node (node (lf 13221798021) (lf 130857656139946) (lf 13221798021) (lf 13221798021)) (node (lf 55528894308389) (lf 3244399) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866527) (lf 15033909344) (lf 140200551866527) (lf 140200551866527)) (lf 9076798002144061571270)) (node (node (lf 1695903) (lf 1657386792662138928) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 12483493912) (lf 129205167022243) (lf 129205167022243)) (node (lf 125908377182341) (lf 126458065109076) (lf 125908377182341) (lf 125908377182341)) (lf 122610245001371)) (node (node (lf 7822230220957683957892) (lf 140204243271902) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 125355869110316) (lf 132503030849705) (lf 132503030849705)) (node (lf 44535388872717) (lf 127552744914956) (lf 44535388872717) (lf 44535388872717)) (lf 1585320401054597152)) (node (node (lf 12819112095) (lf 3309867) (lf 12819112095) (lf 12819112095)) (node (lf 991273) (lf 15704948788) (lf 991273) (lf 991273)) (node (lf 1080987069898670284) (lf 127557308317776) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 61029808136231)))) (node (node (node (node (lf 1335429) (lf 62129454243941) (lf 1335429) (lf 1335429)) (node (lf 6509830173) (lf 3490125) (lf 6509830173) (lf 6509830173)) (node (lf 12550758555) (lf 1008905280631341108) (lf 12550758555) (lf 12550758555)) (lf 14295916739)) (node (node (lf 352267) (lf 1648379043718479918) (lf 352267) (lf 352267)) (node (lf 125905424130181) (lf 3375481) (lf 125905424130181) (lf 125905424130181)) (node (lf 14161584323) (lf 1523832) (lf 14161584323) (lf 14161584323)) (lf 66526963769429)) (node (node (lf 1812111379) (lf 2023635) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 112160655638556) (lf 7449468967) (lf 7449468967)) (node (lf 1026937276964839556) (lf 15033368672) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 999919527894007962)) (node (node (lf 14563942553) (lf 3195139) (lf 14563942553) (lf 14563942553)) (node (lf 12550824083) (lf 7527091336166825705524) (lf 12550824083) (lf 12550824083)) (node (lf 114362968260748) (lf 127554087092256) (lf 114362968260748) (lf 114362968260748)) (lf 15369789603))) (node (node (node (lf 873787397950750852) (lf 132506789404901) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (node (lf 1532085) (lf 131953610063926) (lf 1532085) (lf 1532085)) (lf 1744981)) (node (node (lf 1663115) (lf 140203907735783) (lf 1663115) (lf 1663115)) (node (lf 819750800968704162) (lf 3473785) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1613893) (lf 131953878564976) (lf 1613893) (lf 1613893)) (lf 119311441764505)) (node (node (lf 1220629) (lf 17114783975) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 10469965852) (lf 16040468655) (lf 16040468655)) (node (lf 126458200178887) (lf 131956831289446) (lf 126458200178887) (lf 126458200178887)) (lf 140202833862871)) (node (node (lf 120409073868947) (lf 3211535) (lf 120409073868947) (lf 120409073868947)) (node (lf 450613) (lf 112162266251316) (lf 450613) (lf 450613)) (node (lf 14966989007) (lf 118760007204926) (lf 14966989007) (lf 14966989007)) (lf 15772442787))) (node (node (node (lf 13221601413) (lf 131957033582760) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 3514795) (lf 15235113123) (lf 15235113123)) (node (lf 1482909) (lf 13691732044) (lf 1482909) (lf 1482909)) (lf 118761551708308)) (node (node (lf 81605370723245044590002182) (lf 8855513644349823500462) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 3383707) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 125908377247941) (lf 117661971955796) (lf 125908377247941) (lf 125908377247941)) (lf 119311374647448)) (node (node (lf 117108525703317) (lf 206716307046488) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 12483625000) (lf 12819226791) (lf 12819226791)) (node (lf 129207314768067) (lf 2080888) (lf 129207314768067) (lf 129207314768067)) (lf 1843297)) (node (node (lf 18143888187405) (lf 3391773) (lf 18143888187405) (lf 18143888187405)) (node (lf 434217) (lf 123157382692916) (lf 434217) (lf 434217)) (node (lf 14966972615) (lf 118760544075846) (lf 14966972615) (lf 14966972615)) (lf 127558718603428))) (node (node (node (lf 319495) (lf 130857655943338) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 3285391) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833759) (lf 15302344804) (lf 140200551833759) (lf 140200551833759)) (lf 1777753)) (node (node (lf 927837191354318986) (lf 1657386792259289136) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 6862972516324592599178) (lf 116558433779736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026937276964839618) (lf 14228062292) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 122060489244874)) (node (node (lf 12282175635) (lf 140204243271870) (lf 12282175635) (lf 12282175635)) (node (lf 132503030800529) (lf 126455380754476) (lf 132503030800529) (lf 132503030800529)) (node (lf 1495239061920104516) (lf 114359142055956) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 123709958062288)) (node (node (lf 1302683) (lf 3277119) (lf 1302683) (lf 1302683)) (node (lf 991257) (lf 131953475846196) (lf 991257) (lf 991257)) (node (lf 1008921229322190992) (lf 127557845188696) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9076870068535266394310)))))
set_option maxRecDepth 524288 in
private def p9232 : Prog := (q (ReplayFast.packedGroup 6 0xae4005831d039a09741938225046608b40218321064a067c10581a5022a0abc16d826901b5002e00581a7064d002e01182ed064e03f407a82d70612045c08a82c505b6021c01e8325001604d40528321052a082c027807680170c9418f820d001500f618480e105ae0c8c18d8329057208e41168121028e014c12e811f063e072406e80ad02f9002e1628087031e0c8c18d8325007a0554005808d02f205140b2408d83ba050411f403d863e075c0c78317007a00ec004813106e1008e07d83268027004c060808d004609b405b4095849a042c04a403d862e05ec1924027848609040f282850436009c01e4149849a06340c5800e808709840f0804303bd00d601a814882df07b40f7805482cf07b40ab8222811302fc04481e082a7079c0b741298396059a03ec22d0251015602a8059001d010e021807c8017054c005406d83aa01b20a3c1d30461020e0a38083051101f60b8807c82cf02fc0c081de828b051400b816681af035c059416d83a2062414540ad840a090c196830b05b20cbc10480ad065505a617c82ef02620bc2067c0cf02fd02ae18880ef0601024e0f680ab0126003a0acc155019905260bd823a824308b412f40af851e02bc10d40538426014a05cc0b9044103b600781ef017a03660aa82208157092412280ec80fb036403e408f811e030c0558354807305a40648270806707f4019402782c600e2000c1fd02d60a0413c80330002009a041c163010501760d181208037006c02e4135814a06b2035c27500d502460c481c680e3078c0ff820304220242017c24f03d5002e005818b038a01c40df402d805a00bc13f412983a209da078c0fb05e503a60f4823304390346003827a8147028c0fb4085845e083c042824080ff07a403f40bf83be010c0f0408b82d6022c0918148808b0bfc18780f106a900f60f2803d0089025604a80be815f04a40a1408382da0562038c08300e1007600e800f026a03a2048c09101a202ba0d6c1e3035907060e681c08397072c10c81be83cf03d407d82e681d300740544053814a04740fd81f701d204a400d8053001d02b6056825503d208020d6c21103ed06a600e80628343079410e4197845a087203bc07704ad05260fe8149004d0216146822f0326083c0428242830f06cc0cb40cf856e0682065c135030e066203fc22b0439018e01781a8807b032c067821c807300e401e404d80fe013403141a9824a003a096c24b049204b20d1c1a9057e06b419c412182420cfa07bc0fb01de0c42079c1a301ee03ca0d1c0fb034504b609682ba835703ec181417f85620c1a0b7c2ab060900f601e817e828305bc15140db81b608f2006c007001a0502090c121058506a60d381ab0581068e07a80fd05a105d60f380a103f104860d4834681f3048418080f9058503de07780f6827f068c09f8175067d068e19c834703460d0215dc0e501ce003a07bc0f705a905660928158856f03ec15841db810e076a06fc0df05f907ae0f5824c856b03d41724079806201e208ec1e7014207da00cc185003a00640cc406d80da04740e0824704c1040e131825d048e040c0e042b382260b3a06fc0fb06a5037606f80dd007d0ac60778314855b082412b42ab81de0c4a152c18d00de0702150c11b04a60982079c2d301e60baa11bc251049908660b681de82fb076c0be8256809700bc0ca8197024a012a0d2c20b04ad068607a82e882eb069419b413f834e06841a1401f85ca03d41804003803e000a061c209027d02de06180b6806b00d415140d582ea035410c8236833b09440c481d10339081e0e88290824303ec07f82ba80a30be419d8051059102ae103820d06a1023e1a681210691009e0fe80aa8007009c0478002853f055410d40ab818e02aa14cc25304bd07c60f882a8851b08bc135c24f04b907d60fb81f5003a0a7a0f9c1b3052d070e00b80288327093c146402b805e00ac0e681c282ef00bc01581850389053e017802d019901de135819280e701dc03983848163095c154829903e5025e06880910161025604a8097049901f603e803e827f08341a74121841608241a5410982ee053a069c173027d0206040810901a60482148c1890381099e1338290828f06140ca413f82560532004c13f0012051a14fc12502810a5e0c2819683e30a640f8429581c203a2149c15503890a3e0f2821a851705540df4289830a06fa143c1e503ed01e60438078846308c412e41cf84a2073c130428583ca07d2066c22d043d02160668085008901260248064824f049c0a2427f83ca088213dc00d028509de128825c824f04a4093824c829309ec019406b804a01aa019c0210291008e01180328157007c055415f82f6057a139c2b50509099e15a827682df0a5c14a4035852e0a1a001c2b304ce000a014c029006905660178158817f00b405f4071805601c20a5c12b0295012e025800e806f09cc01b4045808a05bc01f427d853e09fa137c003006e09bc13340b7804e02da136c27d051e09b2135c26b05150a0e15a828884f30a9413c427184e200da140c2a5050109ee13d828f050509d614f827484df0acc137426984d20a82146c22f04bd09ae13582b083070adc146416582aa05920bec2ab055a0a4a01dc17d0076060a002c005001605020a5c17302950e1e127821483f702940fd4299856a0a6211fc0db047d) (q (ReplayFast.packedGroup 6 0xc0f28001000a006403e813e800b00040cf800303ca003c026800b004e04fc0c4825103a2067401180d304fe024405c802e8003000c01681e5001e01340038001045a02140cb807d051e0a7c0da814b03ea0e041bb8205042605ac04b836b018e07f41148351067a0a7412b8281055200cc14181230321000600181e5009a002c000824f04660a3c0d0802303a206ec0a5824d01c601c2000c0050012002c0268003002200541b781d102120ddc01081d503a6001c01681e5001e0a3c0d08381053e06f40fa80bd017603240b5803b06c6085c01f837b004a01ec05a8041007200dc000827d06d6046407580b2800b013400881d1021200240038003005a079400582590222005c00280d9027602f40828148800b01340e981d5005a08d401f80410016043c089801506de003c01d837b000a006c00681c306c20d6c00e81bd01aa06a41b1836d06d201d4009401d8016044c13f8379020e056c1b18075058d005e01681e5050a07e410b80a1014e052415d81570259005612d810103410046004800303ca013400580110312067411b80d3038e042c13f401180160134152806d05420192004c007001e01340da825103a200a2003c00303ca003c026800b039a0064089806d05420a94013801703620192001c03d001e0074026800703a204fc0da81d5000600ac116801f05320122003c01d001e0134018819f027e0624128819d006a034c0df4003803a003c0268003033e017409f818904a207441038061033a06fc0958173029a08cc074808104c9000e00e800f009a002c01881d1036a0d8402281110006064c080807e800708b41c0814f047201340ea81d303a2003c005810906ee05ac00a80070022012c066836d032e05640de80c5049200240868363044e0dcc08d80d7008e0a6c091800306d5012e0b580210176041c080803f06c60dbc020802500f6011c064806b006d0056007800b021e044c028822d0702013400a8249048a07bc093812101520dcc08d804f01ae0da40b4836b013a022a00ac22d070205ac010800f0016043c0898051029e01340cb829f017a02ec0838101001202a401f836306de0dcc1b48041004a01ec02380c9002a05a4091809b04dd0116007801d036a00ac01ec24f0466007c12f4031809a002c0298031045a040a018c01d001e01340118030806b08cc00f82648063023c10a802b070606d40dc816d00c200ec033837d06ce0764067402b811e08541bf4029803e0982013c1cd0056091c1458128803b01340e6800b054201b4152801f039e019200cc1cd045a098c0808196802f073401e8088801f00d40268185005206640978297033e05dc0058043001e007400b81110032009c01880550266049402581130512071402282cb039201a419981db04ce01e202ac143052601bc076404b801601340c28177005206640218017004e0074007818702660494025822d015d00c616e804505bd009e12781e90466093407280e70576018c0b3810b038900660058019021e0c0200cc04d002e010c0c28177001603bc188801f04a6038c02f80930499005e007804d005206140cc800b021e04e400c80170222009c19a8301069a0b8c04f835900620aca013c00b021e003c01380fb05f1012e198803b011e08541a5817b06f9009e005804d021e010c0c28029033204bc14b819f01f6011417d81e9004d0116156820903e1009e07d800b009a043c0c2824f049a038c15a401d805201340c2818700160d1c08780fb05ed003e0218029009a06140c3819902ee002c0f280cb027a0aec1268253001e0d1c07a830c801f003c005804d0052043c0c2804303ca05dc0cc813d01960aec1268113049e094c09b8187052e067c0258257040a03cc0f382870146047400e81c300de0a9412c8067004e00ec022820b02f60b2c1af807306c9012e005804d02ee00a402180cb030a066409e81e505760934129810f0155003e014804d030a061c043804b0686003c1a3404b801601340bb80290086032c0c28199027a079415d824d04a6043c0c380cf00160134014810f010e03c4007c2a703060aa4139804d02ee06140148199027a002c0658043052e067c02580bd001e0a940e4819a8097002c02681770052010c0658185033204f40f282bb049a094c0878113026e04bc13f819702a204440a9815f02c20b8401882cc8087002c1a9810f01f60bf2014c029006b014c07c402f81760252014c04d001601640148185039a06cc05f81c10056072c0ca828903be012c122808302c6060405e8196805301340bb805b01be05bc0c2800b0052071408382208053002c026811102ee016c06f816f00ae01640c2815102aa055c0148055057600bc05e824d032e0874129803b044a010c03b8205042e05d409780ab008a033c0f3803502bd01de02d811d01e5010e129805b070e0344047835d06ea0df40ae815280570734015804300ed021e0d7829680ef073412e4053821e002a027c1550202087a00fc00b023603dc087801e809b0d1400580fb021e0bd201ec1b7009a0a42011c23304d5002e00582bd01fe0c9a005c329009e008c17683230636002c18c818500b607cc14b831d033e0c9c07e80f505ae0c2408b80e1052a0b141268099014a021c0f4831f007a030c058400b8652002c027c253061203d4193400b80460bb4191831b0652) (ReplayFast.packedGroup 0 0x20d5c02981aa8003010c007804d0016)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9232 : (runProg 5 (evenMask 217) (s9232,get4 s9232 0) p9232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h61 h64 h75 h94 h96 h100 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s9232 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z2661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),Z3645,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u94 Z1475 94),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2079 u100 100),(R u61 Z6699 61),(R Z2079 u100 100),(R Z2079 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2770 u118 118) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3829,Z894,Z894⟩,⟨(R Z1600 u96 96),(R (R (R Z5527 u29 29) u36 36) u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2243⟩,⟨⟨Z334,(R (R Z2925 u118 118) u128 128),Z334,Z334⟩,⟨Z1082,(R (R Z4842 u36 36) u100 100),Z1082,Z1082⟩,⟨(R Z1760 u100 100),(R (R Z5673 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2344 u110 110) u125 125)⟩,⟨⟨(R u75 Z529 75),(R (R Z3260 u125 125) u128 128),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u121 Z1265 121),(R (R Z5255 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6155 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z805 u96 96),Z3708,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1487,(R (R (R Z5419 u29 29) u36 36) u100 100),Z1487,Z1487⟩,(R u121 Z2121 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z2851 u53 53) u63 63),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z915,Z3859,Z915,Z915⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5531 u29 29) u36 36) u63 63) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2255⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R u121 Z2962 121),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u7 Z1149 7),(R (R Z4996 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1788 u36 36),(R (R Z5693 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2401⟩,⟨⟨Z599,Z3335,Z599,Z599⟩,⟨(R (R Z1338 u92 92) u122 122),Z5320,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u7 Z1987 7),(R u61 Z6387 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2544 121)⟩⟩,⟨⟨⟨Z35,Z2696,Z35,Z35⟩,⟨(R u65 Z849 65),Z3759,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R (R Z5452 u36 36) u100 100) u124 124),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨⟨Z267,Z2859,Z267,Z267⟩,⟨(R Z966 u67 67),Z3863,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1729,(R (R Z5657 u36 36) u100 100),Z1729,Z1729⟩,Z2275⟩,⟨⟨Z459,(R u121 Z3056 121),Z459,Z459⟩,⟨(R u71 Z1167 71),Z5073,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1871,(R (R (R Z5700 u36 36) u100 100) u124 124),Z1871,Z1871⟩,Z2439⟩,⟨⟨Z646,Z3385,Z646,Z646⟩,⟨(R u28 Z1398 28),(R (R Z5353 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u71 Z2013 71),(R u61 Z6611 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,Z3776,Z864,Z864⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R (R Z5522 u29 29) u36 36) u100 100),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R (R Z2187 u110 110) u122 122)⟩,⟨⟨(R u71 Z320 71),Z2878,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,(R (R (R Z4376 u29 29) u36 36) u100 100),Z1058,Z1058⟩,⟨Z1756,(R (R Z5665 u36 36) u100 100),Z1756,Z1756⟩,(R (R Z2294 u100 100) u124 124)⟩,⟨⟨Z481,Z3254,Z481,Z481⟩,⟨(R u71 Z1175 71),(R Z5112 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1920,(R u61 Z6047 61),Z1920,Z1920⟩,Z2463⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z3501,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5357 u36 36) u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2030,(R u61 Z6659 61),Z2030,Z2030⟩,(R (R Z2611 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z746 71),Z3649,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u94 Z1476 94),(R (R (R Z5362 u36 36) u63 63) u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2082 u100 100),(R u61 Z6703 61),(R Z2082 u100 100),(R Z2082 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z2771 u125 125),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z903,Z3831,Z903,Z903⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5528 u29 29) u36 36) u53 53) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2245⟩,⟨⟨(R u71 Z369 71),(R (R Z2926 u118 118) u128 128),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4847 u36 36) u100 100) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1761 u100 100),(R (R (R Z5678 u36 36) u100 100) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2345 u110 110) u125 125)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z3261 u125 125) u128 128),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u121 Z1274 121),(R (R (R Z5256 u36 36) u100 100) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1951,(R u61 Z6279 61),Z1951,Z1951⟩,(R u121 Z2535 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z3713,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1490,(R Z5428 u29 29),Z1490,Z1490⟩,(R u121 Z2126 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2852,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z940,Z3860,Z940,Z940⟩,⟨(R u65 Z1698 65),(R Z5578 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2258⟩,⟨⟨(R u65 Z418 65),(R u121 Z2963 121),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R (R Z4997 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5695 u36 36) u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2429⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z3337,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1341,(R Z5325 u124 124),Z1341,Z1341⟩,⟨(R u7 Z1996 7),(R u61 Z6435 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2548 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2705,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z3760,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5462 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨⟨Z268,Z2862,Z268,Z268⟩,⟨(R Z969 u67 67),Z3868,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1743,(R (R Z5658 u36 36) u100 100),Z1743,Z1743⟩,Z2281⟩,⟨⟨Z469,(R u121 Z3057 121),Z469,Z469⟩,⟨(R u71 Z1169 71),(R Z5086 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1902,(R (R (R (R Z5703 u36 36) u53 53) u100 100) u124 124),Z1902,Z1902⟩,Z2441⟩,⟨⟨Z653,Z3386,Z653,Z653⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5354 u36 36) u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u71 Z2016 71),(R u61 Z6615 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2766 u118 118) u125 125),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,Z3820,Z873,Z873⟩,⟨Z1592,(R (R (R (R Z5524 u29 29) u36 36) u45 45) u100 100),Z1592,Z1592⟩,(R (R (R Z2212 u11 11) u41 41) u59 59)⟩,⟨⟨(R u71 Z322 71),(R (R Z2899 u54 54) u64 64),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,(R (R Z4787 u36 36) u100 100),Z1064,Z1064⟩,⟨Z1757,(R (R Z5666 u36 36) u100 100),Z1757,Z1757⟩,Z2332⟩,⟨⟨Z482,Z3257,Z482,Z482⟩,⟨(R u32 Z1197 32),(R (R (R Z5223 u29 29) u36 36) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1928,(R u61 Z6087 61),Z1928,Z1928⟩,(R (R Z2477 u46 46) u64 64)⟩,⟨⟨(R u7 Z719 7),Z3505,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5358 u36 36) u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2044,(R u61 Z6675 61),Z2044,Z2044⟩,(R (R Z2612 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),Z3672,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u94 Z1478 94),(R Z5371 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u121 Z2115 121),Z6927,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z905,Z3854,Z905,Z905⟩,⟨(R u65 Z1692 65),(R (R (R Z5529 u29 29) u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2248⟩,⟨⟨(R u71 Z370 71),(R u121 Z2955 121),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4967 u29 29) u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5685 u36 36) u45 45) u100 100) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2346 u110 110) u125 125)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z3263 u125 125),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u121 Z1279 121),(R (R Z5315 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1971 u110 110) u118 118),(R u61 Z6331 61),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2538 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2677,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z3716,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1499 u125 125),(R (R Z5447 u36 36) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2128 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2853,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z952,Z3861,Z952,Z952⟩,⟨Z1706,(R (R Z5581 u29 29) u53 53),Z1706,Z1706⟩,Z2261⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R u121 Z2964 121) u122 122) u125 125),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u71 Z1163 71),(R (R Z4999 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R (R Z5696 u36 36) u100 100) u124 124),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2430⟩,⟨⟨Z641,Z3378,Z641,Z641⟩,⟨(R Z1389 u92 92),(R (R (R Z5328 u29 29) u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u71 Z2007 71),(R u61 Z6479 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2550 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2713 u100 100) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z3762,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5492 u124 124),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R Z2183 u110 110) u122 122)⟩,⟨⟨Z298,Z2866,Z298,Z298⟩,⟨Z970,Z3875,Z970,Z970⟩,⟨Z1746,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1746,Z1746⟩,(R (R Z2289 u100 100) u124 124)⟩,⟨⟨Z470,(R u121 Z3059 121),Z470,Z470⟩,⟨(R u71 Z1171 71),(R Z5100 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1905,(R (R (R Z5705 u36 36) u100 100) u124 124),Z1905,Z1905⟩,Z2443⟩,⟨⟨Z657,Z3446,Z657,Z657⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R (R Z5355 u36 36) u45 45) u100 100),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u71 Z2019 71),(R u61 Z6623 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2767 u118 118) u125 125),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z879,Z3821,Z879,Z879⟩,⟨Z1595,(R (R (R Z5525 u29 29) u36 36) u100 100),Z1595,Z1595⟩,Z2236⟩,⟨⟨(R u71 Z331 71),(R (R Z2900 u54 54) u64 64),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,(R (R (R Z4814 u29 29) u36 36) u100 100),Z1067,Z1067⟩,⟨Z1758,(R (R Z5667 u36 36) u100 100),Z1758,Z1758⟩,Z2336⟩,⟨⟨Z491,(R (R Z3258 u125 125) u128 128),Z491,Z491⟩,⟨Z1215,(R (R Z5252 u36 36) u100 100),Z1215,Z1215⟩,⟨Z1937,(R u61 Z6095 61),Z1937,Z1937⟩,(R (R Z2480 u46 46) u64 64)⟩,⟨⟨(R u71 Z739 71),Z3524,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R (R Z5359 u36 36) u53 53) u100 100),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2077 u100 100),(R u61 Z6683 61),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2667,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z774 32),Z3677,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u94 Z1481 94),(R Z5401 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u121 Z2117 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z2849 u53 53) u63 63),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z906,Z3858,Z906,Z906⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5530 u29 29) u36 36) u100 100) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2254⟩,⟨⟨(R u1 Z392 1),(R u121 Z2956 121),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z4991 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1764 u100 100),(R (R (R Z5691 u36 36) u100 100) u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2347 u125 125)⟩,⟨⟨(R u75 Z579 75),Z3319,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u121 Z1280 121),Z5316,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1974 u110 110) u118 118),(R u61 Z6343 61),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2542 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z2693,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z823 1),Z3756,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5451 u36 36) u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2136⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2856,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z964 u67 67),Z3862,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1712,(R (R Z5584 u29 29) u124 124),Z1712,Z1712⟩,Z2272⟩,⟨⟨Z440,(R u121 Z3055 121),Z440,Z440⟩,⟨(R u71 Z1165 71),(R (R (R Z5000 u36 36) u100 100) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5699 u36 36) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2433⟩,⟨⟨Z644,Z3384,Z644,Z644⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5352 u36 36) u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u71 Z2012 71),(R u61 Z6587 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2551 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2717 u100 100) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z3763,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R (R Z5521 u29 29) u36 36) u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R Z2185 u110 110) u122 122)⟩,⟨⟨(R u7 Z317 7),Z2874,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1044 u29 29),Z3881,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1755,(R (R Z5663 u36 36) u100 100),Z1755,Z1755⟩,(R (R Z2292 u100 100) u124 124)⟩,⟨⟨Z479,(R (R (R Z3092 u58 58) u59 59) u64 64),Z479,Z479⟩,⟨(R u71 Z1172 71),(R (R (R Z5103 u29 29) u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1914,(R (R (R (R Z5707 u36 36) u63 63) u100 100) u124 124),Z1914,Z1914⟩,Z2454⟩,⟨⟨Z663,Z3452,Z663,Z663⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5356 u36 36) u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u71 Z2021 71),(R u61 Z6639 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2769 u118 118) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3823,Z882,Z882⟩,⟨Z1598,(R (R (R Z5526 u29 29) u36 36) u100 100),Z1598,Z1598⟩,Z2242⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z2904 u54 54) u64 64),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1070,(R (R Z4839 u36 36) u100 100),Z1070,Z1070⟩,⟨(R Z1759 u100 100),(R (R (R Z5670 u36 36) u100 100) u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2342 u110 110) u125 125)⟩,⟨⟨(R u75 Z522 75),(R (R Z3259 u125 125) u128 128),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1227,(R (R Z5253 u36 36) u100 100),Z1227,Z1227⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z6151 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2501 u110 110) u128 128)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z3610,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5360 u36 36) u100 100),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2078 u100 100),(R u61 Z6695 61),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2660⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9232 ok9232)
