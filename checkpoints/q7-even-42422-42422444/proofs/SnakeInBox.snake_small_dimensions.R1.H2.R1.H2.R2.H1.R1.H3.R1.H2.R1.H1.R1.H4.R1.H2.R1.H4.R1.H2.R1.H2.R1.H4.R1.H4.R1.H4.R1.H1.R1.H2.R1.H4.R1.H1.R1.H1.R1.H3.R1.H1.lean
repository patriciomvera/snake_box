import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s41477 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17248952545) (lf 7674755343157132083220) (lf 155653)) (node (lf 125906229436549) (lf 9150611964845915668504) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638143173) (lf 9150638997438796218412) (lf 15638143173) (lf 15638143173)) (node (lf 15504007331) (lf 1130488177992351752) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3309867) (lf 8191327230915257237530) (lf 253969)) (node (lf 1062946280693858444) (lf 8265060165114212745244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 7896161326730020814902) (lf 5302214727) (lf 5302214727)) (node (lf 1621361844068098150) (lf 1130494776270176282) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 117110136348821) (lf 3473755) (lf 8560289168072744091736) (lf 117110136348821)) (node (lf 1499191) (lf 1474612) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 8265123241897275113548) (lf 122610110881991) (lf 122610110881991)) (node (lf 131407411994799) (lf 1130514570298343492) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119859250946194) (lf 85772107743256) (lf 119859250946194) (lf 119859250946194)) (node (lf 5570601027) (lf 131956831289446) (lf 5570601027) (lf 5570601027)) (node (lf 9224362949183415074970) (lf 125358687682646) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9224480056518695862450) (lf 8191291192222633558024) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 6272631657866327261206) (lf 1409359877)) (node (lf 126455515504802) (lf 119857237147676) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979623499) (lf 102266661453876) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307766132901) (lf 1130525561388253192) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731940489) (lf 3359035) (lf 7969786166841337839658) (lf 9731940489)) (node (lf 11745452199) (lf 9150548916650155622428) (lf 11745452199) (lf 11745452199)) (node (lf 16174948557) (lf 8855446061760190873654) (lf 16174948557) (lf 16174948557)) (node (lf 58830516477995) (lf 1130512369127571492) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 100615582834835) (lf 3457381) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 123157785346106) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 8855473095452583051340) (lf 1777753) (lf 1777753)) (node (lf 62129454063665) (lf 1103500669920936016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832345237) (lf 128653061865496) (lf 14832345237) (lf 14832345237)) (node (lf 55531042021443) (lf 98967589650476) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853149) (lf 8634112174264247173210) (lf 14832853149) (lf 14832853149)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 7305703369191469744150) (lf 11074183301)) (node (lf 129205167038635) (lf 94568469331996) (lf 129205167038635) (lf 129205167038635)) (node (lf 128657491845314) (lf 9150548929844295155764) (lf 128657491845314) (lf 128657491845314)) (node (lf 65428391780423) (lf 1103489670241091596) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 12013707411) (lf 3162439) (lf 8560262124484747264048) (lf 12013707411)) (node (lf 16174686383) (lf 126454307012636) (lf 16174686383) (lf 16174686383)) (node (lf 14698586323) (lf 8634031091878768312378) (lf 14698586323) (lf 14698586323)) (node (lf 7584194667) (lf 1130500274902138922) (lf 7584194667) (lf 7584194667))) (node (node (lf 1677893641) (lf 3211631) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550600218) (lf 123159530176596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272279) (lf 8412724220483030745172) (lf 15101272279) (lf 15101272279)) (node (lf 8892402629997261095088) (lf 1130534363252768862) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15100747921) (lf 7896026202248525037592) (lf 15100747921) (lf 15100747921)) (node (lf 15369674949) (lf 7822338316140471222316) (lf 15369674949) (lf 15369674949)) (node (lf 12913148743045081579550) (lf 131956428636256) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1153058410315284712) (lf 7969786150348663422988) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 42334217805837) (lf 3391773) (lf 7674737329858134196246) (lf 42334217805837)) (node (lf 33538124849165) (lf 8264961085922410414108) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 9150620987438333214772) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805726941351) (lf 1130525562193559572) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 8781650085962545086532) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 126455380754476) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785989) (lf 126456320278586) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175177901) (lf 1130522265537675312) (lf 16175177901) (lf 16175177901))) (node (node (lf 50029725442067) (lf 3375481) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732412989545260630046) (lf 125358956118106) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909905947) (lf 9150639019429028773972) (lf 52232909905947) (lf 52232909905947)) (node (lf 111830139851395718072385586) (lf 8781316786604770230280) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013854883) (lf 8634031073187070640152) (lf 12013854883) (lf 12013854883)) (node (lf 15503909063) (lf 117659287601196) (lf 15503909063) (lf 15503909063)) (node (lf 15101321433) (lf 136355146301546) (lf 15101321433) (lf 15101321433)) (node (lf 892989) (lf 7305649324896429572116) (lf 892989) (lf 892989))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 8191327227616722354196) (lf 548883)) (node (lf 1026919682161262724) (lf 9150638986443679940632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564335753) (lf 136350985551916) (lf 14564335753) (lf 14564335753)) (node (lf 1876069) (lf 1103478674856214536) (lf 1876069) (lf 1876069))) (node (node (lf 647199) (lf 3178801) (lf 7969786163542802956324) (lf 647199)) (node (lf 4228259887) (lf 9150503880653881835548) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 8634031089679745056822) (lf 7449731143) (lf 7449731143)) (node (lf 15638257893) (lf 1103489671180615706) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822230220957885309074) (lf 3277151) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307680295) (lf 117659958689846) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 9150566957436944203852) (lf 122609976631447) (lf 122609976631447)) (node (lf 131957436268718) (lf 1130534361507938372) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 33537051025421) (lf 85772107743256) (lf 33537051025421) (lf 33537051025421)) (node (lf 13356277955) (lf 1917034) (lf 13356277955) (lf 13356277955)) (node (lf 6241869909) (lf 126458199326806) (lf 6241869909) (lf 6241869909)) (node (lf 958549) (lf 5534689831825006821388) (lf 958549) (lf 958549)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 7010510428015306260502) (lf 2483134469)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 12175328513094859710530) (lf 8412634130898297126964) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 9003074085041039229092) (lf 666609718516678668) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1187977) (lf 3522875) (lf 8560262121186212380714) (lf 1187977)) (node (lf 16040452263) (lf 8412724189696705167388) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 125356540198966) (lf 132505178579089) (lf 132505178579089)) (node (lf 109412288167125515646877738) (lf 1044925281758674980) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 100065759912082) (lf 3457383) (lf 100065759912082) (lf 100065759912082)) (node (lf 3691421721) (lf 131953878499386) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769431) (lf 128656551526476) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192107241) (lf 1130531063778312272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4228112411) (lf 6715389545532692463640) (lf 4228112411) (lf 4228112411)) (node (lf 11953868503918561476612) (lf 8264961094718503436332) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14832804045) (lf 128657491050586) (lf 14832804045) (lf 14832804045)) (node (lf 16577781975) (lf 6272568601973985820684) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1122313) (lf 3277077) (lf 8560081966206000955414) (lf 1122313)) (node (lf 837765199746654370) (lf 7896017197248293535772) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 42336231399437) (lf 9150566944242804670516) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118798886) (lf 1103500665357533196) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161207443) (lf 3293511) (lf 7674737351848366751806) (lf 14161207443)) (node (lf 16174686353) (lf 9150666010240467468316) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 9150548933142830039098) (lf 14430134467) (lf 14430134467)) (node (lf 7584194661) (lf 1130514568553513002) (lf 7584194661) (lf 7584194661))) (node (node (lf 10268893333) (lf 3309935) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 131955623329876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 9150593983432754987092) (lf 15101272277) (lf 15101272277)) (node (lf 974965) (lf 6272523563778688778248) (lf 974965) (lf 974965))) (node (node (lf 1335331) (lf 9150404799263056248856) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 8633995055385167888428) (lf 117111747289221) (lf 117111747289221)) (node (lf 15034212570) (lf 8855491123045232099428) (lf 15034212570) (lf 15034212570)) (node (lf 2056315) (lf 6124994653782087483412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9887797121271134814221) (lf 3424547) (lf 8560199059796312801302) (lf 9887797121271134814221)) (node (lf 97318390292645) (lf 9150404801462079504412) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 128654940913716) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394278) (lf 1130494776001740822) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108257235091) (lf 3375445) (lf 8781587036667273412678) (lf 117108257235091)) (node (lf 12550824083) (lf 100067638165556) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 9150666026733141884986) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8855504637150434525356) (lf 1103512762401538096) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819325111) (lf 125359358771296) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 136353669906516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007251) (lf 7674521149379438624776) (lf 2007251) (lf 2007251))) (node (node (lf 8338730055520019054755) (lf 8412679151501408124952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564253893) (lf 119858310889516) (lf 14564253893) (lf 14564253893)) (node (lf 1859683) (lf 138000118751274) (lf 1859683) (lf 1859683)) (node (lf 2056429) (lf 8191120062033862934548) (lf 2056429) (lf 2056429))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 6125012669280108625942) (lf 1335429)) (node (lf 1324087980348203042) (lf 136349643374616) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 972891882010476680) (lf 7822257255745224917044) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731139018789) (lf 1103490769484300296) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1425552) (lf 3391797) (lf 8191210143922015158310) (lf 1425552)) (node (lf 7449468971) (lf 8265096193911231774748) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 8486466144289054965814) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905372803301) (lf 1130517866014703642) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 128655075131446) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 8855446073854818779212) (lf 135804653068439) (lf 135804653068439)) (node (lf 62129856946257) (lf 1103509465343000646) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127663780156267462668) (lf 102264782405656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624729795) (lf 6862999537914772619308) (lf 13624729795) (lf 13624729795)) (node (lf 6510321741) (lf 9150666042126304673878) (lf 6510321741) (lf 6510321741)) (node (lf 2007253) (lf 6272559594774731063308) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 8781397859094644441110) (lf 4630814725)) (node (lf 10994520702001000833058) (lf 6715389547731715719196) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 129206375243971) (lf 8043735278220454035508) (lf 129206375243971) (lf 129206375243971)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455))) (node (node (lf 1712273) (lf 3309887) (lf 8560145030894435418160) (lf 1712273)) (node (lf 62125695688749) (lf 9150593952646429409308) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353681) (lf 128655075131446) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411765419) (lf 1130507971215212582) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117659959222418) (lf 3342697) (lf 117659959222418) (lf 117659959222418)) (node (lf 171531867439128) (lf 119860458373196) (lf 171531867439128) (lf 171531867439128)) (node (lf 53332287332377) (lf 8634040113371674230868) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507191877809) (lf 1044953869060997208) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375858207) (lf 8855211858086892765208) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 100067101294636) (lf 14295802051) (lf 14295802051)) (node (lf 1826911) (lf 8634103170363527299168) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 7453160222693544607756) (lf 2039929) (lf 2039929)))) (node (node (node (lf 145137145552900) (lf 3277079) (lf 7674701301061115166742) (lf 145137145552900)) (node (lf 1053944579064422562) (lf 8633886960198017777692) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100344827939109294114947140) (lf 9150593965840568942644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407277777095) (lf 1130485979774369812) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220629) (lf 3244363) (lf 8191291221909447508030) (lf 1220629)) (node (lf 3959857203) (lf 100067101294636) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 8412724206189379584058) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7315693613) (lf 1130534359763107882) (lf 7315693613) (lf 7315693613))) (node (node (lf 119307280507017) (lf 3441009) (lf 119307280507017) (lf 119307280507017)) (node (lf 9224227823600260169882) (lf 123159664394326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762026649) (lf 8855464092651374805076) (lf 136903762026649) (lf 136903762026649)) (node (lf 974947) (lf 7674476113383164837896) (lf 974947) (lf 974947))) (node (node (lf 3422871587) (lf 8264979098121896673304) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 7896161321232462676012) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 131956697071716) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056427) (lf 7674521155976508391444) (lf 2056427) (lf 2056427)))) (node (node (node (lf 112710479093893) (lf 3227943) (lf 8781587010278994346006) (lf 112710479093893)) (node (lf 97318390243469) (lf 8412553052910864777244) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 8043618185729653817398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870067985174806694) (lf 1130512368188047382) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 86321931657349) (lf 3490133) (lf 8781695123058330501190) (lf 86321931657349)) (node (lf 4094074917) (lf 117659824472116) (lf 4094074917) (lf 4094074917)) (node (lf 52232775721031) (lf 8265096220299510841420) (lf 52232775721031) (lf 52232775721031)) (node (lf 61030076833871) (lf 1130517868430622782) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564849) (lf 136354475212896) (lf 1564849) (lf 1564849)) (node (lf 121510733373595) (lf 8412724221582542372950) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023635) (lf 6493992579054663139336) (lf 2023635) (lf 2023635))) (node (node (lf 55528894275589) (lf 8634058094784834912280) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638077639) (lf 8634103141776224976940) (lf 15638077639) (lf 15638077639)) (node (lf 7181459523) (lf 134704134053968) (lf 7181459523) (lf 7181459523)) (node (lf 2105565) (lf 8191147083631627206676) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 7969687076654419230742) (lf 1597603)) (node (lf 100617059360931) (lf 102265050841116) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044953874766004360) (lf 8486340042399976734772) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 107598678058756990325784612) (lf 1130517864806744072) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5435957261) (lf 3522869) (lf 8781587019075087368230) (lf 5435957261)) (node (lf 11879702699) (lf 8855392004271011168284) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 8634058111277509328950) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1117024664621465828) (lf 1130534358689366042) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10256777031044749778962) (lf 3539297) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 135802505322647) (lf 112162668904506) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 8855464088253328293964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856716849) (lf 1130525565817438282) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832345243) (lf 119856968712216) (lf 14832345243) (lf 14832345243)) (node (lf 15235375299) (lf 8412526040109193527340) (lf 15235375299) (lf 15235375299)) (node (lf 6241755165) (lf 8634085152666482901082) (lf 6241755165) (lf 6241755165)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 8560054944608236683286) (lf 13221568645)) (node (lf 102816082665643) (lf 8486276978811053899804) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860459299010) (lf 9150539922645040398388) (lf 119860459299010) (lf 119860459299010)) (node (lf 65427989127207) (lf 1130494775330652172) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1812111379) (lf 3178821) (lf 8560181059691454447664) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 8855464061865049227292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 112162668904506) (lf 6107603027) (lf 6107603027)) (node (lf 9224444023324234301610) (lf 1130517866820010022) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48929945346069) (lf 3457387) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576115739) (lf 131955086458956) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622509781) (lf 8265123246295321624660) (lf 123709622509781) (lf 123709622509781)) (node (lf 132506789224625) (lf 1130534362850115672) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1286289) (lf 9150395792063801491480) (lf 1286289) (lf 1286289)) (node (lf 125908377182403) (lf 8633913990591875072044) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690001951) (lf 8855491120846208843872) (lf 53332690001951) (lf 53332690001951)) (node (lf 13872496543863466164312) (lf 8781325796003048243212) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 83572548509828) (lf 3244315) (lf 8781505945485701529622) (lf 83572548509828)) (node (lf 26941055131661) (lf 6863008536317934354460) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 8855464075059188760628) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526599) (lf 1130500273425743892) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46731190542357) (lf 3391821) (lf 8781650082664010203198) (lf 46731190542357)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 8855464078357723643962) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906726093) (lf 1130514568956166192) (lf 15906726093) (lf 15906726093))) (node (node (lf 972861642219094152) (lf 3391859) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 131955757547606) (lf 4094074925) (lf 4094074925)) (node (lf 9150593986187843240088) (lf 8855473099850629562452) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1007667) (lf 7010429355525432049672) (lf 1007667) (lf 1007667))) (node (node (lf 11476967587) (lf 8855355973274968883224) (lf 11476967587) (lf 11476967587)) (node (lf 1468229559387799623) (lf 8855392013067104190508) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1585320401457348688) (lf 131956831289446) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1007709) (lf 8191048004439824875540) (lf 1007709) (lf 1007709)))) (node (node (node (lf 918820095555379332) (lf 3162411) (lf 8560289131788860375062) (lf 918820095555379332)) (node (lf 792728653582860428) (lf 9150422815860589019164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 7822338321638029361206) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642343) (lf 1130525562327777302) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108257235077) (lf 3277145) (lf 8560262142076933308496) (lf 117108257235077)) (node (lf 134152566751396) (lf 126455917625396) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232641372183) (lf 9150539935839179931724) (lf 52232641372183) (lf 52232641372183)) (node (lf 13503516619794991923246) (lf 1130534361105285182) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102265051635858) (lf 3473789) (lf 102265051635858) (lf 102265051635858)) (node (lf 17181425840) (lf 131956697071716) (lf 17181425840) (lf 17181425840)) (node (lf 120410684874907) (lf 123159664394326) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056371) (lf 8781505937789120135176) (lf 2056371) (lf 2056371))) (node (node (lf 125906229436579) (lf 8412724187497681911832) (lf 125906229436579) (lf 125906229436579)) (node (lf 15637995657) (lf 8634112148975479734316) (lf 15637995657) (lf 15637995657)) (node (lf 15369789635) (lf 1130484879457419272) (lf 15369789635) (lf 15369789635)) (node (lf 1153058959936815324) (lf 8560145015501272629268) (lf 1153058959936815324) (lf 1153058959936815324)))))) (node (node (node (node (node (lf 286725) (lf 2105585) (lf 8191291198819703324692) (lf 286725)) (node (lf 810742502000967812) (lf 125354526933016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564237449) (lf 128654404042796) (lf 14564237449) (lf 14564237449)) (node (lf 15772442819) (lf 1130493675550572552) (lf 15772442819) (lf 15772442819))) (node (node (lf 385041) (lf 3375405) (lf 8781650062872800903194) (lf 385041)) (node (lf 1433647) (lf 8412634117704157593628) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8043735279319965663286) (lf 6375989323) (lf 6375989323)) (node (lf 1621361844068098148) (lf 1130496975293464602) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 117110136283269) (lf 3490139) (lf 8781650096957661364312) (lf 117110136283269)) (node (lf 4228309031) (lf 102266795671606) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881943) (lf 8412697194487219961932) (lf 122610110881943) (lf 122610110881943)) (node (lf 131957436268774) (lf 1130517868833275972) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956382669815962) (lf 8634112172065223917654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2007157) (lf 8781587002582412951560) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 6493992586751244533782) (lf 2483101701)) (node (lf 126456052375714) (lf 123155772080156) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979639883) (lf 7822338320538517733428) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108474179749) (lf 1103509461182251016) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187981) (lf 3391803) (lf 8560181056392919564330) (lf 1187981)) (node (lf 12819226795) (lf 117658213859356) (lf 12819226795) (lf 12819226795)) (node (lf 14027432081) (lf 123157516910646) (lf 14027432081) (lf 14027432081)) (node (lf 109412288176133265261609034) (lf 1130514568150859812) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 118207768879251) (lf 3506533) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107986125593821334) (lf 125356808634426) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 126457528238156) (lf 53332287348821) (lf 53332287348821)) (node (lf 13577312605488510992464) (lf 1130522267685158992) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832345229) (lf 131951596797976) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 6863008545114027376684) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 126458467762266) (lf 15101305045) (lf 15101305045)) (node (lf 16712130791) (lf 8559955859918876213260) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221666949) (lf 3326223) (lf 7674638250666331865110) (lf 13221666949)) (node (lf 102816082649251) (lf 6862999529118679597084) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 117659824472116) (lf 1679437) (lf 1679437)) (node (lf 65428391780391) (lf 1130512367516958732) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 14161191059) (lf 3211591) (lf 8781623053369664536624) (lf 14161191059)) (node (lf 11879686289) (lf 8855491083462813499420) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 9150539925943575281722) (lf 14295916739) (lf 14295916739)) (node (lf 7315742821) (lf 1130507971483648042) (lf 7315742821) (lf 7315742821))) (node (node (lf 48929945329673) (lf 3244399) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178115550791936065562) (lf 125358553464916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 8486511196778003169364) (lf 16711885015) (lf 16711885015)) (node (lf 9445818464107209818288) (lf 1130534363923857512) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1843353) (lf 8043600154838469885976) (lf 1843353) (lf 1843353)) (node (lf 14295801989) (lf 8043699245025388494892) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195735) (lf 136354475212896) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153058410315284696) (lf 8191327223218675843084) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 9887652997286160605188) (lf 3440925) (lf 8560181045397803286550) (lf 9887652997286160605188)) (node (lf 90673421238059478307651620) (lf 8412535038512355262492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871749) (lf 126455917625396) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407143297191) (lf 1130534358286712852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980732527781374738436) (lf 3244369) (lf 7969930297422576746566) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 128654404042796) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 8855491099955487916090) (lf 121510599237781) (lf 121510599237781)) (node (lf 15906676941) (lf 1130525564072607792) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432179320012783646) (lf 128657491050586) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 52232909840411) (lf 128657088397396) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023669) (lf 6124994647185017716744) (lf 2023669) (lf 2023669))) (node (node (lf 15235080355) (lf 9150539907251877609496) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 8634058105779951190060) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321425) (lf 136355548954736) (lf 15101321425) (lf 15101321425)) (node (lf 761917) (lf 8781388850795878055956) (lf 761917) (lf 761917))))) (node (node (node (node (lf 548899) (lf 3195139) (lf 8560262109091584475156) (lf 548899)) (node (lf 8412526040113556504708) (lf 128653061865496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077577) (lf 8633895980591412068404) (lf 15638077577) (lf 15638077577)) (node (lf 59930430972003) (lf 1130500272620437512) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 647215) (lf 3211569) (lf 8781442903887011250214) (lf 647215)) (node (lf 7449485359) (lf 112160655638556) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8855392018564662329398) (lf 7449862223) (lf 7449862223)) (node (lf 136905372803303) (lf 1130511268944838682) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7822230218758660702340) (lf 3293535) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 123157516910646) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 119860458373196) (lf 118211661586583) (lf 118211661586583)) (node (lf 131957436235950) (lf 1130514570432561222) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 33537050976269) (lf 94568200896536) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624713411) (lf 136355548954736) (lf 13624713411) (lf 13624713411)) (node (lf 6241869901) (lf 8855491115348650704982) (lf 6241869901) (lf 6241869901)) (node (lf 958517) (lf 5682263784414951669772) (lf 958517) (lf 958517)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 7674593214670058078230) (lf 4630618117)) (node (lf 58826892337187) (lf 136349911810076) (lf 58826892337187) (lf 58826892337187)) (node (lf 12175328519692063703115) (lf 8633995059783214399540) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9003056068993060733092) (lf 1103463281961631756) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879456905) (lf 3162431) (lf 8781623050071129653290) (lf 11879456905)) (node (lf 16040583343) (lf 8486511165991677591580) (lf 16040583343) (lf 16040583343)) (node (lf 16175079633) (lf 8634112154473037873206) (lf 16175079633) (lf 16175079633)) (node (lf 131407546245323) (lf 1130534359360454692) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 117657945956498) (lf 3178857) (lf 117657945956498) (lf 117657945956498)) (node (lf 8120623157) (lf 1523770) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348761) (lf 9150666036628746534988) (lf 53332287348761) (lf 53332287348761)) (node (lf 132507192074449) (lf 1103512764549021776) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6375596059) (lf 7527046284777389129752) (lf 6375596059) (lf 6375596059)) (node (lf 11953940561512599404548) (lf 8412535047308448284716) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 14832803997) (lf 131956025983066) (lf 14832803997) (lf 14832803997)) (node (lf 16577781943) (lf 6493929530858903093260) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1188963496839159812) (lf 3162391) (lf 8781442895090918227990) (lf 1188963496839159812)) (node (lf 1053937981860438178) (lf 8264952078723155656732) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 59928820162629) (lf 119858847760436) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608643271) (lf 1130525561656688652) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 12013756563) (lf 3342663) (lf 8560181067388035842110) (lf 12013756563)) (node (lf 1080961229026328720) (lf 131951865233436) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 117660227125306) (lf 14430134419) (lf 14430134419)) (node (lf 7584194637) (lf 1130517867088445482) (lf 7584194637) (lf 7584194637))) (node (node (lf 84122774184073) (lf 3342703) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078618) (lf 136353669906516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136904298930389) (lf 123159530176596) (lf 136904298930389) (lf 136904298930389)) (node (lf 958563) (lf 6493884492663606050824) (lf 958563) (lf 958563))) (node (node (lf 2617548835) (lf 100065759117336) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 8855355984270085161004) (lf 125907840311429) (lf 125907840311429)) (node (lf 15034212566) (lf 9150639028225121796196) (lf 15034212566) (lf 15034212566)) (node (lf 1007723) (lf 6493929535256949604372) (lf 1007723) (lf 1007723)))) (node (node (node (lf 95118293082253) (lf 3227941) (lf 7969930271034297679894) (lf 95118293082253)) (node (lf 97318390292621) (lf 100066027552796) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 9150666023434607001652) (lf 121510062301325) (lf 121510062301325)) (node (lf 8781695141208057757862) (lf 1130496975025029142) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 99516339626131) (lf 3391829) (lf 8781623065464292442182) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 102266661453876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 131953878499386) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999))) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325103) (lf 126458870415456) (lf 12819325103) (lf 12819325103)) (node (lf 104576584816600607743361050) (lf 8855419057754612645974) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007219) (lf 7969669054559328321544) (lf 2007219) (lf 2007219))) (node (node (lf 1351717) (lf 8634040080386325397528) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 8412724198492798189612) (lf 15637995717) (lf 15637995717)) (node (lf 6913040483) (lf 138001460928574) (lf 6913040483) (lf 6913040483)) (node (lf 2056413) (lf 8560054943508725055508) (lf 2056413) (lf 2056413))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 6493947550754970746902) (lf 1597573)) (node (lf 1324114368627269666) (lf 94568469331996) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1044949476048404616) (lf 7896044232040197341236) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 59930162274341) (lf 1130512367248523272) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1187857) (lf 3424565) (lf 7674737338654227218470) (lf 1187857)) (node (lf 4228243495) (lf 8412670146501176623132) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 9150548930943806783542) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145189) (lf 1130522264061280282) (lf 16175145189) (lf 16175145189))) (node (node (lf 30238650343447) (lf 3440993) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 131953610063926) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 9150593979034708475980) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129856946225) (lf 1130534361642156102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10478164998020038557708) (lf 112160387203096) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14161600707) (lf 7527082324569524437036) (lf 14161600707) (lf 14161600707)) (node (lf 6510321693) (lf 131955757547606) (lf 6510321693) (lf 6510321693)) (node (lf 2007221) (lf 6493920523659648335884) (lf 2007221) (lf 2007221)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 6494019608349008805910) (lf 9463472261)) (node (lf 10994736874783114616866) (lf 7527046286976412385308) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 129207314784459) (lf 8412670159695316156468) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273482279) (lf 1130488178260787212) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14027202705) (lf 3326271) (lf 8191237171017337569328) (lf 14027202705)) (node (lf 62125695672337) (lf 123155772080156) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898653840) (lf 131953610063926) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 129207851638955) (lf 1130511269750145062) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1253401) (lf 3359083) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 8855401042256591503444) (lf 66526426865689) (lf 66526426865689)) (node (lf 132507057856721) (lf 1130531064315183192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537345169) (lf 9150359763266782461976) (lf 10537345169) (lf 10537345169)) (node (lf 15369543875) (lf 7527109346167288709164) (lf 15369543875) (lf 15369543875)) (node (lf 53332690034775) (lf 125359358771296) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121147497) (lf 7674521151578461880332) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 145137145610249) (lf 3293463) (lf 7969849206241004863510) (lf 145137145610249)) (node (lf 1417261) (lf 8855247889082935050268) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 123157382692916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 1130493676355878932) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46731190509587) (lf 3260747) (lf 8560226103384309628990) (lf 46731190509587)) (node (lf 3959873587) (lf 102266124582956) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 8634085135074296856634) (lf 1744981) (lf 1744981)) (node (lf 7315497005) (lf 1130507971886301232) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268876937) (lf 3457393) (lf 10268876937) (lf 10268876937)) (node (lf 4094124085) (lf 125358687682646) (lf 4094124085) (lf 4094124085)) (node (lf 16711950553) (lf 9150611997831264501844) (lf 16711950553) (lf 16711950553)) (node (lf 974931) (lf 5534689829625983565832) (lf 974931) (lf 974931))) (node (node (lf 6644097059) (lf 8633913979596758794264) (lf 6644097059) (lf 6644097059)) (node (lf 1468220762757849154) (lf 8265096202707324796972) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 53332555800657) (lf 136354743648356) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056411) (lf 7969669061156398088212) (lf 2056411) (lf 2056411)))) (node (node (node (lf 112711552835717) (lf 3260711) (lf 8191327228716233981974) (lf 112711552835717)) (node (lf 130304007577765) (lf 8486340029205837201436) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 8486340043499488362550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908841) (lf 1130514567211335702) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 3359063) (lf 8560226109981379395658) (lf 99516339658901)) (node (lf 4094074901) (lf 119858847760436) (lf 4094074901) (lf 4094074901)) (node (lf 52232775720983) (lf 8412670172889455689804) (lf 52232775720983) (lf 52232775720983)) (node (lf 110620845065368920025317422) (lf 1130522266477199422) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248542897) (lf 1835104) (lf 17248542897) (lf 17248542897)) (node (lf 122610245066955) (lf 8634085150467459645526) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023603) (lf 7231862342004387381256) (lf 2023603) (lf 2023603))) (node (node (lf 10773132750418740527108) (lf 8855419023669752184856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027382921) (lf 8855464070661142249516) (lf 14027382921) (lf 14027382921)) (node (lf 7181459491) (lf 138003608412254) (lf 7181459491) (lf 7181459491)) (node (lf 2007277) (lf 8560081965106489327636) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 106663500726404) (lf 3350935) (lf 8191048005539336503318) (lf 106663500726404)) (node (lf 127005875298467) (lf 112160655638556) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8633913994989921583156) (lf 1663051) (lf 1663051)) (node (lf 107598678076771388835266596) (lf 1103500665089097736) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473609) (lf 3178809) (lf 8191327237512327004198) (lf 3288473609)) (node (lf 11879702695) (lf 9150539909450900865052) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473473078771728) (lf 9150566945342316298294) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1925227) (lf 1130496975964553252) (lf 1925227) (lf 1925227))) (node (node (lf 10256777044238889312274) (lf 3375461) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 135801968320663) (lf 116560715481146) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 9150611993433217990732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129722695761) (lf 1103509465611436106) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86322065875085) (lf 123155503644696) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 8486313016404165951532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 8781415873493153955862) (lf 10000375941)) (node (lf 129204361732267) (lf 8633850931400998748188) (lf 129204361732267) (lf 129204361732267)) (node (lf 128656552321218) (lf 116560312827956) (lf 128656552321218) (lf 128656552321218)) (node (lf 57731273252903) (lf 1130496974353940492) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 3195205) (lf 8781541988576371720240) (lf 1812127763)) (node (lf 1369155862660497424) (lf 9150611967044938924060) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6107619411) (lf 7896161328929044070458) (lf 6107619411) (lf 6107619411)) (node (lf 9224435015574619766954) (lf 1130522264866586662) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1677910025) (lf 3506539) (lf 1677910025) (lf 1677910025)) (node (lf 34638576050203) (lf 1671244) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 8412697198885266473044) (lf 14564384981) (lf 14564384981)) (node (lf 141303419117745) (lf 1103509466953613406) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 15100780689) (lf 98966247473176) (lf 15100780689) (lf 15100780689)) (node (lf 14295867589) (lf 8855274919476792344620) (lf 14295867589) (lf 14295867589)) (node (lf 105784551419033653416149022) (lf 9150639026026098540640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 136905775456473) (lf 7453178237092054122508) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1155085) (lf 3277083) (lf 7453367393773962166294) (lf 1155085)) (node (lf 59926672416811) (lf 7527091322972686172188) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301387) (lf 9150611980239078457396) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143526567) (lf 1130507970007253012) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46732801155093) (lf 3457357) (lf 8781695118660283990078) (lf 46732801155093)) (node (lf 12550840499) (lf 119858310889516) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 9150611983537613340730) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906726061) (lf 1103496269726875696) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 136353804124246) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 9150621005030519259220) (lf 1794139) (lf 1794139)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091))) (node (node (lf 12013838499) (lf 112160387203096) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504854511682) (lf 116559775957036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1585320401323098192) (lf 136354877866086) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1007677) (lf 6125057704176870785044) (lf 1007677) (lf 1007677)))) (node (node (node (lf 918828891648401540) (lf 3195179) (lf 8781650060673777647638) (lf 918828891648401540)) (node (lf 1062946280693907620) (lf 102265050841116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 8412634131997808754742) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642341) (lf 1130531059885998102) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136316053) (lf 3359067) (lf 8781623070961850581072) (lf 117110136316053)) (node (lf 134152566751380) (lf 128654940913716) (lf 134152566751380) (lf 134152566751380)) (node (lf 103367511432038939215151174) (lf 116561923440716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192090855) (lf 1103490773510832196) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 119857237680274) (lf 3506557) (lf 119857237680274) (lf 119857237680274)) (node (lf 1597507) (lf 136354743648356) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029675210) (lf 8486529212276024311894) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1859795) (lf 7453367386077380771848) (lf 1859795) (lf 1859795))) (node (node (lf 99517413499013) (lf 8634085116382599184408) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335813) (lf 8855473077860397006892) (lf 14564335813) (lf 14564335813)) (node (lf 15369789603) (lf 1103464381204840456) (lf 15369789603) (lf 15369789603)) (node (lf 17249018097) (lf 7453367392674450538516) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 548869) (lf 2105569) (lf 8560226080294565445652) (lf 548869)) (node (lf 1026919682631049378) (lf 9150620972045170425880) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15637979273) (lf 9150666019036560490540) (lf 15637979273) (lf 15637979273)) (node (lf 15772442787) (lf 1130494775062216712) (lf 15772442787) (lf 15772442787))) (node (node (lf 647185) (lf 3457325) (lf 8191102056431446442020) (lf 647185)) (node (lf 3288719403) (lf 8633995046589074866204) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8265096208204882935862) (lf 7449731147) (lf 7449731147)) (node (lf 132506789404901) (lf 1130500273828397082) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 6641530511650192507012) (lf 3539291) (lf 8781695132953935151192) (lf 6641530511650192507012)) (node (lf 4228309015) (lf 112162400469046) (lf 4228309015) (lf 4228309015)) (node (lf 119311441649815) (lf 8634058123372137234508) (lf 119311441649815) (lf 119311441649815)) (node (lf 1080995317913796782) (lf 1130525565414785092) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15944730714125) (lf 8633778871607937433624) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 1884262) (lf 5570617411) (lf 5570617411)) (node (lf 1810525) (lf 8855473100950141190230) (lf 1810525) (lf 1810525)) (node (lf 991349) (lf 8191327221019652587528) (lf 991349) (lf 991349)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 8191093041535610290198) (lf 4630585349)) (node (lf 126456052433063) (lf 125354795368476) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979607107) (lf 8043699249423435006004) (lf 58829979607107) (lf 58829979607107)) (node (lf 130307497435301) (lf 1130531058946473992) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456909) (lf 3440955) (lf 8560199070791429079082) (lf 11879456909)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 8634103147273783115830) (lf 132506252353741) (lf 132506252353741)) (node (lf 109412288176133265261609002) (lf 1103500666968145956) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 118209782161559) (lf 3539301) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220062870) (lf 126456320278586) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882133) (lf 8855491109851092566092) (lf 66526426882133) (lf 66526426882133)) (node (lf 13577312605488510992432) (lf 1130525566220091472) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 990878240020267148) (lf 136349643374616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412128261) (lf 7527091331768779194412) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305037) (lf 8855491117547673960538) (lf 15101305037) (lf 15101305037)) (node (lf 16712130775) (lf 8781316788803793485836) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 7969786155846221561878) (lf 13221798021)) (node (lf 129205167055019) (lf 7527082315773431414812) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 8412697181293080428596) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029808136231) (lf 1130514566540247052) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 3227975) (lf 8781650074967428808752) (lf 10403111059)) (node (lf 16174686381) (lf 9150638988642703196188) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 116560715481146) (lf 14295916691) (lf 14295916691)) (node (lf 7315742797) (lf 1130511270018580522) (lf 7315742797) (lf 7315742797))) (node (node (lf 5972893717) (lf 3260783) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276715) (lf 126458065109076) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 8634085149367948017748) (lf 14564384921) (lf 14564384921)) (node (lf 9445818464106941382832) (lf 5460866824533992112136) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1843345) (lf 8264961083723387158552) (lf 1843345) (lf 1843345)) (node (lf 15369543813) (lf 8265060173910305767468) (lf 15369543813) (lf 15369543813)) (node (lf 123160269373654) (lf 9150621013826612281444) (lf 123160269373654) (lf 123160269373654)) (node (lf 1121531563521933528) (lf 8781650055176219508748) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 9887797112474236461060) (lf 3490077) (lf 8781541974282720559126) (lf 9887797112474236461060)) (node (lf 90673421238057828838834188) (lf 8633895967397272535068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 8855491096656953032756) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805189808295) (lf 1130488178931875862) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 86321931657363) (lf 3293521) (lf 8191291226307494019142) (lf 86321931657363)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 9150639005135377612858) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15906676909) (lf 1103509463866605616) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (node (lf 1432179319744348190) (lf 131956025983066) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 50033349713947) (lf 9150666041026793046100) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056437) (lf 7010438362724686807048) (lf 2056437) (lf 2056437))) (node (node (lf 12013887651) (lf 116558433779736) (lf 12013887651) (lf 12013887651)) (node (lf 126458200121538) (lf 8855419034664868462636) (lf 126458200121538) (lf 126458200121538)) (node (lf 15101305049) (lf 137998105485324) (lf 15101305049) (lf 15101305049)) (node (lf 14020074998952721350716) (lf 6494019607249497178132) (lf 14020074998952721350716) (lf 14020074998952721350716))))) (node (node (node (node (lf 1161964990027153412) (lf 3219847) (lf 8781623037976501747732) (lf 1161964990027153412)) (node (lf 1026919682631049348) (lf 9150666008041444212760) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15638143113) (lf 9150404814656219037748) (lf 15638143113) (lf 15638143113)) (node (lf 57731139264581) (lf 1130507969201946632) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1216014783430770704) (lf 3244337) (lf 7305766428382346068006) (lf 1216014783430770704)) (node (lf 3154468903) (lf 7896161312436369653788) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 9150539923744552026166) (lf 1712209) (lf 1712209)) (node (lf 16175145191) (lf 1130512368456482842) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65425170161703) (lf 125356540198966) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 8412724216084984234060) (lf 135804653068487) (lf 135804653068487)) (node (lf 131407344877742) (lf 1130517868967493702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10478164998020038606868) (lf 98966247473176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14161584323) (lf 1966192) (lf 14161584323) (lf 14161584323)) (node (lf 6241869853) (lf 9150639020528540401750) (lf 6241869853) (lf 6241869853)) (node (lf 2040053) (lf 6051198665889813790732) (lf 2040053) (lf 2040053)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 7969741119849947774998) (lf 2483200005)) (node (lf 58827831877675) (lf 1277980) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328519692063694914) (lf 9150503893848021368884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9003074083391570215076) (lf 666609718919331852) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14026940553) (lf 3244351) (lf 8781650071668893925418) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 8634085118581622439964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 126456051843126) (lf 15101206673) (lf 15101206673)) (node (lf 131407411962059) (lf 1130496976098770982) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 963870386017198226) (lf 3211625) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120623129) (lf 116561923440716) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882073) (lf 136353133035596) (lf 66526426882073) (lf 66526426882073)) (node (lf 132507192074417) (lf 1130534362313244752) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4228112407) (lf 7822194189957278826520) (lf 4228112407) (lf 4228112407)) (node (lf 11953940565910645915652) (lf 8633895976193365557292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 14832738461) (lf 136354072559706) (lf 14832738461) (lf 14832738461)) (node (lf 16577650871) (lf 7010438364923710062604) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1188963496839159812) (lf 3211543) (lf 7231979443291280621590) (lf 1188963496839159812)) (node (lf 1053944579064430763) (lf 8412526031313100505116) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535388872717) (lf 8412724202890844700724) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608643239) (lf 1103509461450686476) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14161240211) (lf 3162443) (lf 8781541996272953114686) (lf 14161240211)) (node (lf 1466419) (lf 136349911810076) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8634058113476532584506) (lf 14698569923) (lf 14698569923)) (node (lf 7584194605) (lf 1130522265135022122) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268893321) (lf 3375473) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998013082) (lf 1736788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885013) (lf 8486529211176512684116) (lf 16711885013) (lf 16711885013)) (node (lf 958547) (lf 7231754255613330292744) (lf 958547) (lf 958547))) (node (node (lf 2885984291) (lf 7822257240352062128152) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 9150503889449974857772) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967062742) (lf 128658162139236) (lf 14967062742) (lf 14967062742)) (node (lf 1007707) (lf 7010438369321756573716) (lf 1007707) (lf 1007707)))) (node (node (node (lf 112710479126669) (lf 3162407) (lf 8191291199919214952470) (lf 112710479126669)) (node (lf 95119232770189) (lf 7822257242551085383708) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 131953475846196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076843046387410583718) (lf 1130500273559961622) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670547) (lf 3424597) (lf 8560289158177139441734) (lf 117108525670547)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 136351925076026) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856929895) (lf 1130512370872401982) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10404369013426366930962) (lf 3187075) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819292335) (lf 128657893703776) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350219) (lf 9150566962934502342742) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056439) (lf 8781325793804024987656) (lf 2056439) (lf 2056439))) (node (node (lf 29140078338083) (lf 9150548914451132366872) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277897) (lf 8634085127377715462188) (lf 13356277897) (lf 13356277897)) (node (lf 7181475939) (lf 138001997799494) (lf 7181475939) (lf 7181475939)) (node (lf 2105589) (lf 8781415872393642328084) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 7010456384819777716246) (lf 1335443)) (node (lf 1324114369164197927) (lf 98966515908636) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1044953874094915720) (lf 8264979113515059462196) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 107598678076773038304280644) (lf 1130514566271811592) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1140957193) (lf 3473717) (lf 8191246172719034187814) (lf 1140957193)) (node (lf 7449468967) (lf 8486457122796149047324) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 117659958689846) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712016101) (lf 1130525562596212762) (lf 16712016101) (lf 16712016101))) (node (node (lf 47832447000599) (lf 3490145) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 136351656640566) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 123158993305676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856913489) (lf 1130517869235929162) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (node (lf 15235342531) (lf 7822230229749414133804) (lf 15235342531) (lf 15235342531)) (node (lf 6241820749) (lf 136353804124246) (lf 6241820749) (lf 6241820749)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 7674611229068567592982) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 7822194192156302082076) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 129207314768067) (lf 8634031088580233429044) (lf 129207314768067) (lf 129207314768067)) (node (lf 61029942616135) (lf 738667312957390860) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1204243) (lf 3350935) (lf 7969885249331675054128) (lf 1204243)) (node (lf 1369121227842879504) (lf 8486529180390187106332) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 136351656640566) (lf 1728595) (lf 1728595)) (node (lf 9224444023324234498250) (lf 1130512369261789222) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 13745439023113) (lf 3391851) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399003) (lf 125358016593996) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769369) (lf 9150548947436481200212) (lf 66526963769369) (lf 66526963769369)) (node (lf 132507057660081) (lf 1071975466422616152) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286297) (lf 94568200896536) (lf 1286297) (lf 1286297)) (node (lf 117111747289283) (lf 7822257251347178405932) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690034767) (lf 9150621011627589025888) (lf 53332690034767) (lf 53332690034767)) (node (lf 8121147481) (lf 7969669056758351577100) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 10268778629) (lf 3326231) (lf 8191210135125922136086) (lf 10268778629)) (node (lf 26941055131685) (lf 9150395794262824747036) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 8486529193584326639668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805324288199) (lf 1130494775867523092) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 46732801122323) (lf 3342667) (lf 8560262132181328658494) (lf 46732801122323)) (node (lf 3691405347) (lf 112161729380396) (lf 3691405347) (lf 3691405347)) (node (lf 46734814781461) (lf 9150593969139103825978) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177963) (lf 1103490772168654896) (lf 16175177963) (lf 16175177963))) (node (node (lf 14563877013) (lf 3482023) (lf 14563877013) (lf 14563877013)) (node (lf 4094124077) (lf 126458199326806) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 125358553464916) (lf 15101272217) (lf 15101272217)) (node (lf 1007715) (lf 6051198663690790535176) (lf 1007715) (lf 1007715))) (node (node (lf 87650737709102135901454371) (lf 9150422813661565763608) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1468229558850871362) (lf 8412670155297269645356) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 12986944728738600517712) (lf 8855491124144743727206) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056379) (lf 8559964871516177481748) (lf 2056379) (lf 2056379)))) (node (node (node (lf 112711552966797) (lf 3309863) (lf 8560262110191096102934) (lf 112711552966797)) (node (lf 130304007577741) (lf 8633913981795782049820) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 8633913996089433210934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243941) (lf 1130517865746268182) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117108525703317) (lf 3408215) (lf 8191327257303536304202) (lf 117108525703317)) (node (lf 3557072917) (lf 123157382692916) (lf 3557072917) (lf 3557072917)) (node (lf 48934106488855) (lf 8634031101774372962380) (lf 48934106488855) (lf 48934106488855)) (node (lf 13503521126143666798638) (lf 1130525565012131902) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105535) (lf 126459138850916) (lf 2105535) (lf 2105535)) (node (lf 122610245066907) (lf 8855446079352376918102) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056419) (lf 7010510420318724866056) (lf 2056419) (lf 2056419))) (node (node (lf 99517413499043) (lf 9150566928849641881624) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638143175) (lf 9150611975841031946284) (lf 15638143175) (lf 15638143175)) (node (lf 15504023779) (lf 134705744666728) (lf 15504023779) (lf 15504023779)) (node (lf 2007261) (lf 8781442893991406600212) (lf 2007261) (lf 2007261))))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 8559982887014198624278) (lf 1089541)) (node (lf 127005875364007) (lf 116558702215196) (lf 127005875364007) (lf 127005875364007)) (node (lf 50032947060803) (lf 8855274923874838855732) (lf 50032947060803) (lf 50032947060803)) (node (lf 107598678076773038304034852) (lf 1130522262853320712) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 5435957257) (lf 3227961) (lf 8560289140584953397286) (lf 5435957257)) (node (lf 12819243183) (lf 116558702215196) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078755344) (lf 119858981978166) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 61030211084331) (lf 1130500274499485732) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10256777044239291973655) (lf 3391845) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 855784546461073558) (lf 117660227125306) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061472918) (lf 125358016593996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129722695729) (lf 1130531063375659082) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121506572230805) (lf 125354526933016) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 8633886968994110799916) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 123159932829786) (lf 14832853205) (lf 14832853205)) (node (lf 7986798679) (lf 7674512144379207122956) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 7010555464011580047382) (lf 11074117765)) (node (lf 102815948431523) (lf 8855211860285916020764) (lf 102815948431523) (lf 102815948431523)) (node (lf 128657491853515) (lf 8265105214304626065460) (lf 128657491853515) (lf 128657491853515)) (node (lf 61029808365639) (lf 1130500272888872972) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10134659219) (lf 3227973) (lf 8560199074089963962416) (lf 10134659219)) (node (lf 11879702701) (lf 125354795368476) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 8265096210403906191418) (lf 6107586579) (lf 6107586579)) (node (lf 9224444022773874507946) (lf 1130525563401519142) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 48929945346057) (lf 3539307) (lf 48929945346057) (lf 48929945346057)) (node (lf 32439015923739) (lf 117661971955796) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043093) (lf 8634058127770183745620) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445818464107210014928) (lf 1130531064717836382) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1843357) (lf 7527091320773662916632) (lf 1843357) (lf 1843357)) (node (lf 15369609413) (lf 9150422824656682041388) (lf 15369609413) (lf 15369609413)) (node (lf 12913153249393756454942) (lf 128657893703776) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 141303956185305) (lf 7969732107153134878732) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 24740152582149) (lf 3293467) (lf 7674728322658879438870) (lf 24740152582149)) (node (lf 24741897609229) (lf 7822239228152575868956) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 125356405981236) (lf 130306155323595) (lf 130306155323595)) (node (lf 127008828350631) (lf 1130512368053829652) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46731190509573) (lf 3490125) (lf 8191291225207982391364) (lf 46731190509573)) (node (lf 12148170915) (lf 123156845821996) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726246480931749908) (lf 125356808634426) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177957) (lf 1130517867491098672) (lf 16175177957) (lf 16175177957))) (node (node (lf 32437673631771) (lf 3506547) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 1753174) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189211) (lf 126458065109076) (lf 52233044189211) (lf 52233044189211)) (node (lf 811059) (lf 7674512142180183867400) (lf 811059) (lf 811059))) (node (node (lf 15235063971) (lf 7896161310237346398232) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 8265105209906579554348) (lf 14430036163) (lf 14430036163)) (node (lf 15101321437) (lf 9150666053121420951658) (lf 15101321437) (lf 15101321437)) (node (lf 958525) (lf 6272631656766815633428) (lf 958525) (lf 958525)))) (node (node (node (lf 918828892453732493) (lf 3244331) (lf 8781695096670051434518) (lf 918828892453732493)) (node (lf 1062946280693907596) (lf 7822338307344378200092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 8633995060882726027318) (lf 6376005711) (lf 6376005711)) (node (lf 1621357445551800420) (lf 1130534358420930582) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626117) (lf 3391835) (lf 8781650092559614853200) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 131953475846196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 8634040108973627719756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192090799) (lf 1130512371275055172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119859250954395) (lf 3539325) (lf 119859250954395) (lf 119859250954395)) (node (lf 4765294659) (lf 1867876) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956933029675162) (lf 8634103164865969160278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1859763) (lf 7674728314962298044424) (lf 1859763) (lf 1859763))) (node (node (lf 125906229502117) (lf 9150593950447406153752) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077637) (lf 126455380754476) (lf 15638077637) (lf 15638077637)) (node (lf 15772475619) (lf 1130485978969063432) (lf 15772475619) (lf 15772475619)) (node (lf 17249018081) (lf 7674728321559367811092) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 286739) (lf 3162371) (lf 8781587009179482718228) (lf 286739)) (node (lf 1026915284114751620) (lf 8855491081263790243864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143185) (lf 131952938975276) (lf 15638143185) (lf 15638143185)) (node (lf 8634112179769926238370) (lf 1130496974085505032) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385055) (lf 3522861) (lf 7969759141945038684196) (lf 385055)) (node (lf 3288719399) (lf 8855355975473992138780) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 8412670160794827784246) (lf 6375989319) (lf 6375989319)) (node (lf 136904835916005) (lf 1130507970409906202) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 8781695136252470034526) (lf 7822122132367603810436)) (node (lf 3691307031) (lf 116560447045686) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 8855419052257054507084) (lf 122609976631495) (lf 122609976631495)) (node (lf 1080995317913796782) (lf 1103509465208782916) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 33537051025429) (lf 9150287705672744402968) (lf 33537051025429) (lf 33537051025429)) (node (lf 6644359235) (lf 131957099724906) (lf 6644359235) (lf 6644359235)) (node (lf 6510321755) (lf 9150621006130030886998) (lf 6510321755) (lf 6510321755)) (node (lf 958565) (lf 8781650052977196253192) (lf 958565) (lf 958565)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 6272640665065582018582) (lf 1409392645)) (node (lf 1035927981531652258) (lf 126454307012636) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175256455500821782594) (lf 8265060178308352278580) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 9003074085041039229124) (lf 1130534357481406472) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14026940557) (lf 3506491) (lf 8191327239711350259754) (lf 14026940557)) (node (lf 12819226791) (lf 119857237147676) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 8855464076158700388406) (lf 123709085556881) (lf 123709085556881)) (node (lf 109412288176133265261412394) (lf 1103509463061299236) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118209782145171) (lf 3359079) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 128655343566906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 9150639015030982262860) (lf 48934106603545) (lf 48934106603545)) (node (lf 13577312604388730732592) (lf 1103509466014089296) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080595991) (lf 1245208) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 7822239236948668891180) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101304989) (lf 9150639022727563657306) (lf 15101304989) (lf 15101304989)) (node (lf 16712130743) (lf 6051207673089068548108) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7231862348606289805445) (lf 3195157) (lf 8191147084731138834454) (lf 7231862348606289805445)) (node (lf 129205167022243) (lf 7822230220953321111580) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 8634058110177997701172) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798918) (lf 1130517865075179532) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013723795) (lf 3260743) (lf 7674728344649111994430) (lf 12013723795)) (node (lf 132503030833297) (lf 128653330300956) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 8265105217603160948794) (lf 14698602707) (lf 14698602707)) (node (lf 7315742765) (lf 1130512369530224682) (lf 7315742765) (lf 7315742765))) (node (node (lf 5972893705) (lf 3285391) (lf 5972893705) (lf 5972893705)) (node (lf 105015911211163) (lf 128657088397396) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043033) (lf 8855446078252865290324) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445818463007429755056) (lf 6051162634893771505672) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 123155772539024) (lf 8633895965198249279512) (lf 123155772539024) (lf 123155772539024)) (node (lf 125908377247941) (lf 8412634126500250615852) (lf 125908377247941) (lf 125908377247941)) (node (lf 123160269373654) (lf 126459138850916) (lf 123160269373654) (lf 123160269373654)) (node (lf 1153058410180968664) (lf 6051207677487115059220) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 9887797121270329483268) (lf 3522845) (lf 7674755344256643710998) (lf 9887797121270329483268)) (node (lf 90673421238059478307602444) (lf 8855256896282189807644) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 9150639001836842729524) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266394310) (lf 1130493676490096662) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516071190675) (lf 3342673) (lf 8560226107782356140102) (lf 99516071190675)) (node (lf 12550824099) (lf 1409068) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 128655343566906) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15906480301) (lf 1130531061630828592) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 1785946) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825608357357961290) (lf 131955623329876) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007267) (lf 7305586267904576503816) (lf 2007267) (lf 2007267))) (node (node (lf 15235113123) (lf 8265105198911463276568) (lf 15235113123) (lf 15235113123)) (node (lf 14027382981) (lf 9150566939844758159404) (lf 14027382981) (lf 14027382981)) (node (lf 9445746397716005191888) (lf 134700107522068) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2105595) (lf 7674611227969055965204) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 8781650059574266019860) (lf 1204357)) (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (node (lf 1044953874766020804) (lf 100067638165556) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 59930430971973) (lf 1103489669972656136) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1433745) (lf 3309873) (lf 7969849215037097885734) (lf 1433745)) (node (lf 4228243499) (lf 8043735265026314502172) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 116560447045686) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712016103) (lf 1130514567479771162) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957885309060) (lf 3342687) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642841255) (lf 126456051843126) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 8634085144969901506636) (lf 122609976533143) (lf 122609976533143)) (node (lf 1974385) (lf 1130525565549002822) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020038606860) (lf 100065759117336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15235326147) (lf 2031736) (lf 15235326147) (lf 15235326147)) (node (lf 6510321749) (lf 128657222615126) (lf 6510321749) (lf 6510321749)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 8191102048734865047574) (lf 4630683653)) (node (lf 32438747488291) (lf 6641602571436743295004) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410282221763) (lf 112162266251316) (lf 120410282221763) (lf 120410282221763)) (node (lf 9003074085041038983332) (lf 1130484879725854732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1450129) (lf 3277119) (lf 8191210149419573297200) (lf 1450129)) (node (lf 1450033) (lf 8855446047466539712540) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 8855491097756464660534) (lf 16174948497) (lf 16174948497)) (node (lf 131407411962027) (lf 1130500274633703462) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117659959230615) (lf 3309929) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120606745) (lf 117661435084876) (lf 8120606745) (lf 8120606745)) (node (lf 66526963769429) (lf 8265105231896812109908) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303419363537) (lf 1103509466550960216) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6375596055) (lf 7895981166252251250712) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 9150404810258172526636) (lf 13758931139) (lf 13758931139)) (node (lf 8265136760400524181660) (lf 8486529217773582450784) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1117028512710705334) (lf 7231799293808627335180) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 145136608681988) (lf 3227927) (lf 7305766419586253045782) (lf 145136608681988)) (node (lf 1053944578930204834) (lf 8486313007608072929308) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 51132458639373) (lf 8634085131775761973300) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805726957799) (lf 1130534357749841932) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7748434236364146507923) (lf 3195211) (lf 8560199081786545356862) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 119859250413626) (lf 14698569875) (lf 14698569875)) (node (lf 7315693645) (lf 1130525563669954602) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 3408241) (lf 14563877015) (lf 14563877015)) (node (lf 1126002723126591642) (lf 119861129461846) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368537) (lf 8634103163766457532500) (lf 14564368537) (lf 14564368537)) (node (lf 1007735) (lf 7453115184498247565320) (lf 1007735) (lf 1007735))) (node (node (lf 2886000675) (lf 8043618169236979400728) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 112161729380396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 9150666049822886068324) (lf 1843297) (lf 1843297)) (node (lf 1007675) (lf 7305586274501646270484) (lf 1007675) (lf 1007675)))) (node (node (node (lf 112711552868493) (lf 3211559) (lf 8560226081394077073430) (lf 112711552868493)) (node (lf 130303739125925) (lf 8264979100320919928860) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 136351522422836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 1130507970141470742) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 3473749) (lf 8781650087062056714310) (lf 117110136283283)) (node (lf 3557187605) (lf 116560312827956) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 8043735291414593568844) (lf 1761367) (lf 1761367)) (node (lf 62129856929871) (lf 1130514569895690302) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10404369013426501148690) (lf 3219847) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105015844192430) (lf 131956428636256) (lf 105015844192430) (lf 105015844192430)) (node (lf 121510733439179) (lf 119861129461846) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023651) (lf 6272631650169745866760) (lf 2023651) (lf 2023651))) (node (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335815) (lf 123156845821996) (lf 14564335815) (lf 14564335815)) (node (lf 7181492323) (lf 138002266234954) (lf 7181492323) (lf 7181492323)) (node (lf 2105581) (lf 7674638249566820237332) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 1597587) (lf 3293443) (lf 7674539171474529533974) (lf 1597587)) (node (lf 10847144912193109418018) (lf 100066027552796) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1044953874766020744) (lf 8412553066105004310580) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 107598678076773038304280612) (lf 1103496267042521096) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288473613) (lf 3506485) (lf 8560226090190170095654) (lf 3288473613)) (node (lf 7449600047) (lf 8634031075386093895708) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540220432) (lf 8265123229802647207990) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712081641) (lf 1130531060154433562) (lf 16712081641) (lf 16712081641))) (node (node (lf 10256632915856673923090) (lf 3514795) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 135802505322663) (lf 1490998) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 8634103159368411021388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129856913457) (lf 1130522267282505802) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537361549) (lf 117657945423896) (lf 10537361549) (lf 10537361549)) (node (lf 14161633475) (lf 8264952087519248678956) (lf 14161633475) (lf 14161633475)) (node (lf 6241820701) (lf 8412724223781565628506) (lf 6241820701) (lf 6241820701)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 7969759134248457289750) (lf 11074084997)) (node (lf 96218878664867) (lf 8412490002516081475612) (lf 96218878664867) (lf 96218878664867)) (node (lf 1053962173263995074) (lf 8855392017465150701620) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61029942616103) (lf 1130493675819008012) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1543675923) (lf 3547567) (lf 8191246178216592326704) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8634103132980131954716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 8855355991966666555450) (lf 5839167571) (lf 5839167571)) (node (lf 9224444023324234498218) (lf 1130514568285077542) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1677910037) (lf 3441003) (lf 1677910037) (lf 1677910037)) (node (lf 33539064422427) (lf 128656551526476) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691792317210438565912) (lf 117661971955796) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141303419314385) (lf 1103512765085892696) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15100780697) (lf 8633886957998994522136) (lf 15100780697) (lf 15100780697)) (node (lf 125907840311491) (lf 8486340038001930223660) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034719) (lf 126458870415456) (lf 53332690034719) (lf 53332690034719)) (node (lf 8121032793) (lf 8559964867118130970636) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 10268844169) (lf 3195163) (lf 8560145016600784257046) (lf 10268844169)) (node (lf 33538393350187) (lf 98966515908636) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939109294114897932) (lf 8634103146174271488052) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608413863) (lf 1130496974890811412) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 29139004497941) (lf 3375437) (lf 8781623061066245931070) (lf 29139004497941)) (node (lf 3691405331) (lf 116559775957036) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 123157785346106) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906726117) (lf 1130512369932877872) (lf 15906726117) (lf 15906726117))) (node (node (lf 14563877001) (lf 3359091) (lf 14563877001) (lf 14563877001)) (node (lf 4094124061) (lf 128657222615126) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 8634112170965712289876) (lf 16711884953) (lf 16711884953)) (node (lf 1007699) (lf 6124985639985762959368) (lf 1007699) (lf 1007699))) (node (node (lf 11208532131) (lf 8633995044390051610648) (lf 11208532131) (lf 11208532131)) (node (lf 1468229559387742274) (lf 8634031084182186917932) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1585320401457348696) (lf 128658296356966) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1007725) (lf 8781325800401094754324) (lf 1007725) (lf 1007725)))) (node (node (node (lf 774704907479523460) (lf 3326247) (lf 8781623039076013375510) (lf 774704907479523460)) (node (lf 130303739076749) (lf 8855274910680699322396) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 102266795671606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500755045) (lf 1130522263792844822) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190661) (lf 3424599) (lf 8191327260602071187536) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 125356405981236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65427317907527) (lf 8855392030659290234956) (lf 65427317907527) (lf 65427317907527)) (node (lf 13503521126143398363182) (lf 1130531062570352702) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120409073868947) (lf 3441021) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105521) (lf 128658162139236) (lf 2105521) (lf 2105521)) (node (lf 122610245001371) (lf 9150593984532266614870) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056403) (lf 6494019600652427411464) (lf 2056403) (lf 2056403))) (node (node (lf 125905692565667) (lf 119856968712216) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253833) (lf 125355869110316) (lf 14564253833) (lf 14564253833)) (node (lf 15772459235) (lf 1130480481410842632) (lf 15772459235) (lf 15772459235)) (node (lf 1941725) (lf 7674701299961603538964) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 8781343815899115896854) (lf 872488965)) (node (lf 100067236438178) (lf 117658213859356) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829040083011) (lf 9150422829054728552500) (lf 58829040083011) (lf 58829040083011)) (node (lf 125909316706469) (lf 1103503963624030216) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436219409) (lf 3277113) (lf 8781650069469870669862) (lf 5436219409)) (node (lf 16040468655) (lf 8265105201110486532124) (lf 16040468655) (lf 16040468655)) (node (lf 15101206733) (lf 8634085132875273601078) (lf 15101206733) (lf 15101206733)) (node (lf 61030076604459) (lf 1103489671851704356) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10256777044239291965458) (lf 3424613) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1107989974220161190) (lf 119859250413626) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 8634112166567665778764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129722499121) (lf 1130534361910591562) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537312397) (lf 126454038577176) (lf 10537312397) (lf 10537312397)) (node (lf 46734412128323) (lf 9150395803058917769260) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832853197) (lf 125358956118106) (lf 14832853197) (lf 14832853197)) (node (lf 7986798647) (lf 7969660049559096819724) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13221601413) (lf 3260687) (lf 7231916392896497319958) (lf 13221601413)) (node (lf 129204227498147) (lf 9150359765465805717532) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173263995074) (lf 8634040095779488186420) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61029808365607) (lf 1130507969470382092) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10403094675) (lf 3293509) (lf 8191327243009885143088) (lf 10403094675)) (node (lf 132503030849709) (lf 8855473069064303984668) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 8412670162993851039802) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 1130534359494672422) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 3162479) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 119860995244116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441764505) (lf 119860995244116) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445818464107210014896) (lf 1071978764957499486) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253521) (lf 7822239225953552613400) (lf 1253521) (lf 1253521)) (node (lf 13758931077) (lf 102266124582956) (lf 13758931077) (lf 13758931077)) (node (lf 12913153249393488019486) (lf 9150666047623862812768) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 9445854497302812360920) (lf 7969759128750899150860) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 42333143932933) (lf 3375389) (lf 8781532967083465801750) (lf 42333143932933)) (node (lf 26941055082509) (lf 7896026204447548293148) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8634112153373526245428) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941383) (lf 1130514567077117972) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46732801187861) (lf 3178833) (lf 8781587035567761784900) (lf 46732801187861)) (node (lf 12148170899) (lf 125355869110316) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 8634112156672061128762) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175177933) (lf 1103500667773452336) (lf 16175177933) (lf 16175177933))) (node (node (lf 50029859676187) (lf 3252619) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 8855491114249139077204) (lf 51133398212635) (lf 51133398212635)) (node (lf 679987) (lf 7969660047360073564168) (lf 679987) (lf 679987))) (node (node (lf 11476983971) (lf 8265096191712208519192) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 9150548925446248644652) (lf 15503777987) (lf 15503777987)) (node (lf 123710025179345) (lf 131957099724906) (lf 123710025179345) (lf 123710025179345)) (node (lf 893021) (lf 6493992585651732906004) (lf 893021) (lf 893021)))) (node (node (node (lf 918828892453707908) (lf 3260715) (lf 8191210137324945391642) (lf 918828892453707908)) (node (lf 1062944631225090188) (lf 8043699236229295472668) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 112162400469046) (lf 7449747535) (lf 7449747535)) (node (lf 1621361843598311524) (lf 1130493676758532122) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 117108525670533) (lf 3440987) (lf 8781695128555888640080) (lf 117108525670533)) (node (lf 134152566636692) (lf 136351522422836) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441748119) (lf 117661435084876) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192058031) (lf 1103492972534120516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 981886983818403986) (lf 3383707) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033730115) (lf 128658296356966) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956933029609626) (lf 8855464093750886432854) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1728691) (lf 7674755336560062316552) (lf 1728691) (lf 1728691))) (node (node (lf 125905692565637) (lf 123155503644696) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027366537) (lf 8855491092258906521644) (lf 14027366537) (lf 14027366537)) (node (lf 15504007363) (lf 1103466580228128776) (lf 15504007363) (lf 15504007363)) (node (lf 2105593) (lf 8560181044298291658772) (lf 2105593) (lf 2105593)))))))
set_option maxRecDepth 524288 in
private def p41477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8428bcc96d10d945260b5837102d93d0e4b7885682db1fa43ea87d104fa0a04151816c856705ac3f487d50fa2023c16180a304fa0a040b6c1d904a105ae9058ed115ce0dc477582591c9e028c9058ed106e23bac57382591c9e0954755803d00ee067c73181971d3205b40c1816a82db00f4099814100b2389a0b5cae724163b441b88eeb04b2393c12a8eab007a01dc0cf8e6300f60a143e980b9056605b473e81a72442045c426884f101a204442b883d02d602344e791e91e3e27ce7a089f188f248120b6c2b315ce482c76883711dd6096472782551d5600f403b807b08860a143f587e90fa605b44e78f1f0ac63d0489f8f2d08da27c427789f30a1e3c4a4f9c47907060f4c4608809104a237c24b872100a63d0c2028e2693e31f4c0de85c4939f110c3e987d12302119422f8f131e123cb423d837d08563d042e485cd0b9e13bc8a448d392da2302215c47b0356023441c883d1012204446f88c5092a16cc1e9416d9dd60964727819f1cc602e414282551d5600f43e987d102da3c7c8c0846508be3c4c796847b08563d040d59222902b25bc41d442b8fa21f4c8c085c9036e17848ec416d9dd60964727819f1cc602e422182850fa61f444f98f2d08f2488c8fb8f410856234c40a885b02da08b40da89f088571f543e9842b084e08b41c189cf1e2606dc8bc522382d6487e42b880d240f20ec04649f388861f4c89f84691e823c248f481ab243d0ace1b88eeb15ce1f4c9038f1f013e3cb489f8f412446158c73e87e90fce1f4c77582b3013e026c7968e270816053439f89f2a44b0db4048520795ce482c76887d30fa20dc4775843d04b2027c90352238b620204573920b1da21f4c3e887770eda04448ed9221022e2134406885702d205ac11685631e3e4604789851f09f2363a910c7d506020c1c1b782a71d7d487e1bf816b084e216c4a388d2a407480c420521d8faa1f4c0be521b817a04a290cc1170422485e428894710e5485608b804b2427212c908c96d1049483e4b78846a41b25fc4ab520b8faa1f448fd520988be10f2903cf2d08be393a8edc0b50176476a902d13f1e59480e1089201903221d28ffc2a7064524d64ba8934a3fb21d40468819108147d63ea87d323e947ee151824c841b44fc7a04205840a004410651f9839e08428fbc7d50fa606bc0d58e7d1d3247d60628180a3e70ad404691f1911247be4b68838a3db1f4c3e8809f056a22244048839011a11e423d91e6a3d700ec03b51e98fa61f44243848323cf3c4c8c08f1ea3cb023c1b751e3854e47860eb821ea3bf0a9c4a9c1d70441207e40f8952a3bb004c00c8202a3b7474474c51d38fd61ddc3b291d2a3b3127c20891d7815201628eac48d08d9474e1e084e4a3a31f543e98180a39f1eb409282e3064147363c883bb0b5213928e5c1e103c61e023e1c54d0f8547263c6854d0d1e1efa410c82112d5471e0928322a38b01b423b51c382c60632448c9751121470607991b38f260b6417d45d98fca17648d98972a37f05641fc851aa37b1e9c8d751a38f1a1fec8d151bba2ce006a8dcc5d70f1212dc48988ed09b546de079878d05b60bea8dac6970e7946ce4ba8910a2d31e4425f853f0b5603d427348938fca45a444951b18f4a150c8d7c7ff235b1e343e1495b92b61d828d5c86311db259c47651a98f1a1a2c3d187c0a34f240c48b88a6a34b23a447dc97f11f5468e34587bea3431e3434b87bea33f1d8447f896712b5467647488f392fe23ca8cdc9671125466616482c10121181e00a80170c0d208e0f382a5049520763d0852b022a13f225ec7750ece44ca1c0c2a3049100c63f2897112ee208c40e88fb124e247c2b386150c2e1d4c1c080310c92072c25e51978542092a8cac5a90dc60f1c23644bd897212f41d4800d117225b440351938db2167c219846ca32325944b38912a31f1e3c31387f709c946360ed81d9069d462e1a5834f03b24626151824aa30f143c28380cea30b02ac02c5183872210e28c0c39108810be63c982f8a2ff052405e8104a2fb0adc8bdc86d12da22221a7c7d5069d45e628785c6a2ef0a2415c8363111222ae4b688aaa2eb231c8b9c94710a1195632586550f0145c616d82f8a2df1b248b6c7870c3a45ae3f2891f22d3259c4bb516783b607743c051658fa211028b1c7a50b89458639e874722bf0a7c048515d818613428adc76f0ef614623e3c7ff0f8d45663d187c4893311e424c5157815205340e3490792da241a8aac14922a702f408351518b4a11da8a7c5530f8d45363c687c6a2971f443ea8ce6a2930f4c24a9147918245164b688dea287039c0fa801a8a3b0a7c38545178a3a1dc428b51419c2a158c71045dd838e20142ee87f8a27b0e2c89e513f8bc6172289ec459087144ee26484cb0efe1da417c9139840207e400d51378dce44d63bb8769226716b43fc51318b161f3421086c5225f159c896c7e511f644ae4bf8970a2530a94126512783be0922892c963123b25d448e51238fca22144aa8978a2431ddc3b486e7223f16943fc511d8f9a162c210856aa237198c88651198b0e15a288bc4ad01214456066817aa2271dec3b8866d0cce35d6154821e9a6734cc6a385251ae934ce294852f1a65444626184c50035443e3638b86a21b077c1508226a217161c3e685b30976159a884c6cb0b2211423dcc7850f71) (q (ReplayFast.packedGroup 6 0x243442e527da4fa023297dc1d904054be6046849b228a20e297bc29f0e79211e42380e0a5eb0ecc89c52f38fa21f54134824ea5e30104977c1d704054bb604a8063009a4bae94d8834a5d3161c25d85b30ad14b9e2d98db28287050c09e8e50a5cb0a6412852e38fa21f5496e48a392ea228a940c0a504e24a02970c3711d094b7e93a92aca5bb077c1508250a5b70a6c10f52d98fca258c4ba8972a5af147c0a78514a3df47bc02652d587060f4a969c7310e114b4637586709043208447852cf8536478247ec97511f925964b38964a59b210404652cb9d0e47d473748eb92ea23aa964c23510fa21ec4af896f10e2222c9358631258f0aec3878702a58b3bbc2428ef8a5871f443ea824f002a4742960c025009d4afe3f3837882ff1f4c3ea817ea57b1f4c3ea801f004238fc72d817f817e066c0bf51eb814647aa95dc7d105561cac3844847908e25bc41352b99d061a7c7475221815248828a0d1411c014ade3e987e70fd21f4489f87470e114ad614282871d594ace001804ea42306bc9085299890e120c94c5279814249e2958c0bf23a14abe3468746902b023440a887a9d3725b443c4e379d3638dc71d52ad81420162955c5df0a354aa63e987d11d924604763416b8fa245240b58b88a54f0a8c3ea87d1049a094c8a452a58fa61f4421e8e430886007c03252a3839e191410b52a1811a492c8fc529f92be21c294ec135022d3a6e12f82591d354a6e4af8828a5333adc8c08eb4a52f0234926811ea52b1f4c27784f90b9a3af2450c97f1141489e1838caa9c871f4c3e89181087a390c22f8f0c901308cc43c8809244d48de43d9237056d38de12a8e36a527008402552918faa1de43b6832306dd4a3e75b86451e15495692a8066a51b25bc419528b8faa1f4c6d58ceb045a05949225289860247e2943c7d30fa23a04747864523023a32895c7610fca44ac4ab52859e1a48d479252838c2e48363b0920d12354a0601e8076a4ff25bc43d524ba49621c28beceb71c2a49ac04d917ca4fb20e44b68830a4f700fc03d5279806601da93bc7d519c149d63f58033006a069291dc48509123c2a40dc8cb011a206c421481990da21d44048819104a232491d5273907a0232408c08d107220f44048811104a231491dd23b009d49c604683d5107a49be4af88c4a4db21d448688c8a4d7073c109526987060f52904c7d30fa24822933c38309f20f6a91ac7d32469499632283d4a4c70054128525d8546094291ac50f0b9948be76c91811dad394e09d9222936348d40b6920b054e05743ea87790eca26c47608e3b0516025c1b78301062a39ac931926524ba48bc8e8921d032a394c007801505f6097c1018e9aa4bb49840468e07107a02a4408925d109e045a932c7d308fe122c765913f1d9d498e05a80bb23a23a0a92ec133026e016401a8e569d3b3a348c08e8e93633a740ae8291246a05b415387e90fce1f543e8836f06020c5492e8e311362095471b81d724c61d0c7238719170e08b459452638fd21f4c3ba8765227e392c24581af24c237dc01b840b07fe189c1035261813604ec0468839107a20244088825109e491e0258001022d26c614889b1248e391c92fc0b10121491e04f847f248d4916922808c93631fa43f387d3034e06bc7198e4b243a065489f81b51c5e1d0c72381370e3226c292ec25915cd496e0da80589ca71de43b291d1243a06540078015030606d417d820324b6394c09b898aa4b7025c014925780c60ad492ac833246f25bc4454e9d82ba0a4491a816d054e1f543bc87651c7a0dbc18083151cda495c7718ae70916097492a8e9d1d0a075c8e8921d032a003c91b52579cda0a443e9913f1dba026423f92571d0a48c405d808d107a2044427811f022e13bc09f85c50bc23b8292bd21d032a06d472c8137134d49560d780bb24aa495a92cc153006a016292bc1af023e045c27c84f302763b5c77083f71c1549564278811107a0234929c09301214926924808ca4a3257c427524f8d1a1cfa926c84f2497257c41e5249907e45cc08b5247811a1c64922c84124870ae4920c819111d48fe91e8e95035e399291ec1a7035639e291dc00507a948e634f8e72a46f0bec1015235854e48ce0518090a4633a140d38e6ca45f3a0c0d38e6aa3d7067c8f5480d901a233c214522992da212a911c04b243302348f7d1ef1049484627c811e90b7251c42d42b38fa22e220b5c7d5045a2caa0aec15d06e23baa0aec15d056605ac3f482af240b09ec8edc2a30121452614391f282bb48148a4816b04e23bac8ed8e2704da3b4475f81cf2446094c0ae51eda42221b20aec09b0306487474c82850fa648a44048879046205748f691f31e5a47a410651dba29205ac1368ed11d7e073c9118183243a3a6401e82b304e23bac14280590266053473e91db060e069c90c522d834e045a911d22305664892915c197243948a604d922791120ad2911d14902d609c477592231c4e026c1368ed1050a094c3ea836f054e3afc0e782b511122234404881110da20a410883071cfa489c09480bd1cc600840a0804aa44f04cc0a4804b0042398a911d149007a0acc3e987770eda481475f922300b205340da8157038639f479c85c9060e3d0428c84f314bd488e8a4803d240a0acc3bc876d064648860a68058a40b0acc8fbc2a70121476618082b522f6) (ReplayFast.packedGroup 6 0xdc43f387e90e8e194c94852b58ac606ac3e987e70fd21f44384870d270210f49c2844108863b2c954837b23324de43a38ec10ca64ad29c0c7d10faa3bbc78a8ec9013a11f4971824d1d6e0b149538ed8a6bf497c9af537d8fa61f449c053778fd21f443ea824d04a202440ec9386a6bf06ac3f587d30fd21f44117828f26be460421e844101221c24221837b0716024c3878477014a4ddc7868ed708fa47c29bbc1ab090e4de48f88edca6bf158c0d587d11e2a027423e808d107220f44b6895f11be231443887090e1a1c3c318935f1e164c5c9358eb6a6bf11f404e849b0b660f62990c3d3009a13bc8a4c133025508be2b181ab045e4e149bb92a8845f3c5423e933282cf05940b3914926420aac1178ef4a64339e43e887d5045e3bd41b7830126420dc49718ee31d9e026c09d8285248e2434447870926731c3c15d514982c605949be9149091a4d7c141829f05560a949a08ec326723b4c04a801f04b249f4031535fa2921f4c3e8870926be4e069c5843ca6bf45243e8870d0c621c24398937d0ac6059c0b28eef1db2026c94892e3262e3b2478582852543121c4085149a6fa1fac3e987e90fa2452421e844108860dec1c5847700b64a8414182ab26824de49ad52a18fd21f449c89149a6fa158c0b381650faa4d7c7778f1505560dbc23e830125220dc49718ed91d920a14930416782ca1f443ea8167045e3bd4155836f06020c5475e91490e121c3438787310c624e34771514985561f541b783010fd61f4c3f487d11e4a027495091491e314a86792847927024a8476753819e4a11e495392bb86e23b8a117c7e90fa21f5419d8ecf25c60a94126938504a23af478c81c903b20a4c11793891e4908be3e8809d08f24e020b3c7d30fa21f542b1937d02ce4d6c155836f06020c5411792bb0e121c348c0870f0e6218c475b8ed9271b026c1439324845f4df40b3935b0556158c0b287eb0fa61fa43e8822f106a452621e844101220e2c0518476906b3c5423e938e845f059c9be856302ca45249ac847d270a3c520b3d37d0ac6059c0b181650fa61f441e88487271a4e4c24692bb26823bbc04a801f087a1104221837b00ca20d4419895f12de203c41d800d045e023295dc7750eda1f443ea82ab25760dbc38683150cd94e4e0b2856326fa0f44243938d0fd61f4c3f487d1271e10f4220844306f60e2c23b805b27260a0c155937926814e4e3f487d102ca158c243938f27231f4c21e87eb08820e2c23b87e70e12024438692af814a4aba9c7c7d51dde3c54155809d06de0c0418a8eb725430a349505203a40602329c6c7d30fa245249bd8ec91d8610f41558709271712a404851498fd61f4c3f487d1229210f49c284411d860e2c155923308ed45263e887d51d923bbc78a82a325c6093404e8eb704a645249c1c3711db14df62b181650fd21f443ea833b26fa4d6497182a5049a09440e481d9270a4e0c9c4c70901221cc49c3c0a705014e163ea87d1054a094400c87d308814e0e3e88f151d6e027423e829327031c349bfc63123f94df619d856302c605943e987d107a2121c9bb848d01624dec764936b087a025400f809108860194141927ca6ef121c2b187eb0fa61fa43e89333087a1104221801906f60e2c23b937701464de404882a51d954cce3e887d51d923c5497182a5013a4cca9bdc7750eda1f4497182a50e121c34395866ca6f3027421553778fa21f541418289012209440528ec0a667094475b81d905263a8e751808d00464cca9bac3ef0a314dce3e88709262e3b5c3988f0ca6e33d0427c8e7ca6df392c9048f24a6db393c9048f2ca6833bd47788e3f0ac64d029b5cecf1c763b2c2b192091d914da676087311d954d9e19d816ea6cb1f4c3ea833b199d4d8e421808ca6c30cec3e887d526914d7e73c85631ce54d769ae828f05223bb498b8ef8a6bb4b8c7618ec7262e4c4a8f3c7d30fa2479a9adc7d30fa23bb477a91810ac63bba9acd2a90ac63b3a9abc08d107e251c4578362a6ab110c21e5353888612529a8c135023113de27b912aa5730acc95c8e98a69f1a7c216534d866a44aa989c28f26254d2e94d88e2a6931a7c67353178fa24c5a9a3c28f06760024005816f084a08d291dd23b1e26120478f5345907202329a1c82912be223415d5341a4123bba99fd31905123b0a99ece832677073c8fe4e9d8fa61f4424184871d3947c604691f105753b9e77386511dad4ce63e987d10906121c77791811dd94cde99b8295052e3ac299bcebf05263be299ac08d266720e44b68825009d4cc63e98ec90ac6368a997c30d061244aa8fed1fd04254cb61ea88c92657243443a8212a6530cec1b1532782764852985d30b01194c9610a9323a2f60aea4acc97512b21d82990d2911de94c7e011804aa63b4a6c4465219a432014a98dc6310e194c6614782851da54c5e331870c82ff007c0108e3902fe395298ac02500994a663e987d125314c4e14b8ed0a6234b8c3f387e90e1e1cfc3318ec71dae3bb4147809b05754c3e3188220a42b491c48688750422001c0019214a48f20b44299246a3d3122c8f4524ba4960852986c08d06ca4c2e41f9309928e22ba39cc73905954c1e769830b1cd94c163ea829d06dd22064868880a6070a7c38652f383b24bca980c503025522f64af88bc919722d446552ff8fa21f54135824ca5fb))) (q (ReplayFast.packedGroup 6 0x1f443e9843d08861f240b18339066a01a49528e391bca38f4322830c8c871fac3f387e90fa21f5423b874300ea190c0b18ce719c21bb467546438fa2190a6f4d2c11e1113de0b387d30fa208bc220837b087a110c141815f26b23b449bc84f7012a4daa117c15f24a608bc97193590aba158497191e903564c4c046883f128e22bc6f48363a5c64c4c1b14de9a5c647a40d59313011a21044868949107e251c457883d12be23147688de90f920ce419a83090c620894180836486131be418486f6845f057c1af93370fa21f4c0b391e903561f54046883912da20c411784f71d4709446ebc0190881273e00f80668c872b2c56386ed158113de0af91e903560d7c99b808d108224344a4883d12be23143b687d10fa6059c8c087750ce215742b087c90faa4d646f48ead0c8a375c67086f706720cd4184c6c107aa0f641c384f6845f1f4c3e887d51da2093412882530032076421f8eab0886273c01180671c9d059e2b1815f23d206ac11781671d923a8c77782a7053a0c243214ea38ac6059c764822f0506057c8f481ab06763a8c14d8ed901364d5a751c56302ce3b2419d8eb706060d7c3bc876d0faa0c7c63b4167845e0a0c0af856323d206ac15192e305323bbc75b8ed90136023441f8947115e059c31fc30306cd059e0af91e9035608bc141856305323b6404d92e31d6e3c7c1518eef02ce37bc2ae85610f920ce419a830d0c6e4a3c1f88f1c861b0234420890d129220f44af887123fa085437b81d3061a1c4c895430981364e0a117c15f0ac63c7c1178ec9052247a40d587d50612023404d8ed906e23bbc19d8b2a8613057c2b18f1f045e3b2414887d5107a257c43883091dde0dbc18091f925423ada184c83f128e22bc184422f82be158c78f91e903563a8c04d80951db24bfc722416782be158c2ae856123d206ac78a809d045e0a0c046883f128e22bc31f8ec902ce3bbc153829d0c873adc0b58ed882cf158c78a8f1f0fce1fa43ea833b02ce0a6c91e41678ac6059c78f463fa3d206ac78a809d05060234420890d12923c7c6f787c90fce1fa43ea82a325c60a647778eb70e863b6438c86f519d61bdc9228339066a190c31f86c7225508be2b18f15013a057c78f91e903563a8c7648291011a20f441f895f128e21c4457822f25123bbc950c37113614a2678a8f1f0fce1fa43ea833b012202bc91ec7431db21c64675422f85221f5475b822f1dde3c16944836e9d471f443ea92e304a23adc0ec82951d450c2678f822f852206ac9944167867606ac14883670ac60c0c75b415f8fa61f440b3822f02be460421e938508823c3c2218ecf06f60e2c782802506123c949048e4b012a45ec141829f05523b8c75e8259039e08c4027929b10f945ee3e886a1a6fa1c22184c09d08f60c2414182ab1dea06a499a430988f602743e887090e1a1c3c3188497228e0f520afc22f02ce1f4478c815f06120a0c14f82a905560a947718ebd1dea3b3c04d81cf03521a84787917b08464b228bdc08d107225b41f3882525823c12350c7d1090247f4318863b0e061cac79e4309a4be057a12dc09b090220420afc22f1e32157c2b28df302ce1f243e88f25013a11e40af8283053e0aa415582a51dc63af477a8ecf039e06a48fe808d0c6220ec41e870312de257c387887b10e2491411a91f904b6095c350932e82bf08bc78c8f2508f202743e887d50e121c3c0af8ecf0612021c0d4923d1dea0dbc1b88301062a3b8c75e8835857645ec8fc43098fa21c34318822f1e3211e404e88351dea0c244478f0f262e3af4146933a911f11e493448358fa21c343188479013a0a3c046883b107a25bc4af885710f62314438934707aa3c3c98b926b1d79057e3e887090e1e08bc792809d02ce1fa43ea92e3049a094475e825303b202441638ee305020a1c922806b02be2862184cf1908f20274462895f107a023414292ba845f1f4c3e881ab0ac620d4141829f05520aac117830926b63bbc7698eb10882026c950837b24e23bdc318872b0e050c26117848d106a0a94154829f050615742b085630356059c3e987d10612460421e920908820dec319863909421f44381863124e2223c75a5271890e49c231cc09b012a38f2319c56303564dac9548095003e121c99a4309854a0aa414f82830f9237bc7648ed91d6e026c0e7888f0e563c749508f0b07ce3c04012804f104a25b4436887924d6084411886390c660c2412d825722554a8604d84870c762042447c1cf0fa21c0c318821310e2257c4568362845f20d415582830ac61f4c3e8822f26b63bbc778843d0882110c1bd9378845f20d4154829f050615742b085630356059c3e987d1045e223c8c0843d0882110c1bd838b254218c4381870f256a3b747868f030136121c0129334a56b06ac04e847d255f023441c896d11be125a950c1ab255e3b74786809b25414abe0d5809d08fa4de499d8eb4911f1f243e88def1e2a3b6475b809d08fa073c04691fd107220ec41e863112da25bc4af8703111221ec438870f056e08d410886c704ae17bc99748358ac606ac3e888350e121c3438787310c624ddc9be8ec91db2026c14282bb111a223c4af890d10e22104935808d1d6e121c98b8f0a906b1fac3e987e70fd21f44384870d106a10f4220838b01224abc23b48358fa21c34384935f256a158c0d58eef106a) (q (ReplayFast.packedGroup 6 0xc180830b07b6012c739830989de0c22408c08d107a257c46286408f870a640b34765852e06a4046883d12be23143e98ec91d5a1f0c76392350eca39aa3e1c7d3070619142ae83da86c7018c1b187d31e3e27c476892e31d7e0d7c99b81a90fa6023441e895f118a190478992351cfa1d962e680bb061613bc94b4641870615963e983d30abb13bc2e6436383521f4c3e885c90b9e157497182a9262e1c2476385650e1e0d8c46088c512da257c46f883d0936023414493688abb1f4c2e681a9061a15842ae8565246a14042af8ead1d9a39ac31fc13d0c670c2c90a45658aca3c2c763847926f63c322b2c3d1090211ec764937b1e29158614482931d5d157618681a90fa2023441e895f118a21c41b185611d8e1574152931a8ac31f4c2e684ef035248d42af8ead02be39aa2afc7e70fd21f4415287090e1a19449bb87468abb1f443ea8eb51d8e0a9412881c904250d8e3e985cd09de4b541e88ec926f64cca186c29f02cf02bc048415f817601a6185929680c71f4c3ba876d0fa21f540af80691e82018c8c08f0f02ce15741b18ef5061a05941b889b11d7a19c43228b24861b3d0418682910912073c32291fc86c715740d4833b06c5157604a809d26dd13de3f387e90faa123438c874319d50d8e3e887d323023d0478784890522023441c896d104a20f44af88c510e213dc41f8947115e0d8a27bcf4105223c3c2448ebd039e191410b83d507b20c04185800509de39e40268309826604ba0b3c15f00d23d043e887d300c6460478784891d9e4b8c75e82950c8a13dc1848ef50352059a27bc0691d9e026c92982991dc5059e3e887d323022044787406382be01a47a08f1900c6026c04a8ee31c960dc477a833702cd1076338833d8c8a337a19bc29925fd018e0af80691e823c640318ef506123b3c34f82b2861b4a8475e43098fa21f5497182a324163af4128836f04a60a540e48301042221b44b68889056a4aea031c15f00d23d0403192e302cf4d84767406382be01a47a0848503520a5c046883b12de21ec75e80631d9e1a7c19d81cf0469018e0348ebd02be3d0424281a9052e02342af85651be6018c77181670e321c4c38b8f251e7a0c241f88f0e861312140d48297011a20f44af8871118a1dd43b687c907a20e0c322867123fa0f6c10a927703a2074c3d0934c82cf0a5c8f84063907625bc405883912da20c403487d10faa0a6497f824d04a2392c12981c9003e273c031841d02c20032034c15f00d20c343198167012a0274950934082cf01a40af8167061a18cc19a829123d206ac3e987d1011a20e441e884112da257c486883111be23144a4830913623b4c9ad83370c7e4d0219bc719066e1bd2184c15f23d206ac0348167061a18cc19a8291011a20f44af88c5107225b446f829b045e0c2431e87d10fa646043ea8ce709ee0cde3e987d1066e1bb43e143378fa61f4471c4309853608bc0d582910aba158419e8337061218f61b88ef086131f443e9918109ee023441c896d11be20f44af88c50fa61f4418486410c7a1d943e1c49b092e16cc22183d306f610fa3b2c7650eda1f243f387d10dda1c4489587850f1237843e18d628613023441e895f118a210448689490f920c241b88dea9d57070c66b4e3d8946024271cc3d507b20dec2d99353087d18fe12c9355139d0ce6011804e861b01a40b383390c6618fc04d8095013a4d0414e830c8c7f057c0b38069067218cc19a87d30fa211041c5837b050646048f481ab011a20e441e896d12be2094462863f053a38e4938864525823aca31fc15f066a4d6c9328eb08c670cec3ea8b2a8673059c19c86330136025404e934106e20c32319c06902be0ce419a82910fa21f4c0b3918123d206ac046883d12be21c431f8e391c7a497c3194e3da3d206ac19a8291011a20f44af88711c7a19149354e3d8fce1fa42468743066a0a443e88eaf0e324a2c6ef4e399d6a05ac76b463f82be47a40348339066a1db43e887d302ce46043ba86710faa18fc67084f71bcb1914321463f83560a44046855d0ac20cf419b86430c7e13da321c3711d6118fe420890d129220f44af8871118a0a443e487d5039e191418482171bd60c041b7463385221f5475c8ef1039e19141b78301042d13de1b88eec8673057c3b687d10fa6059c8c087750ce201a40d587d506760a3c27b8ce119ce1bb4675937d0c66027419c4633a3d24d5a27bc4f7012a02749b644f79d7e0a3c8f4808d107e251c457863e845f02cc048406982be01a411792e325423b0a117c15f00d20cd48f481ab045e13dc14182a305324d6c7588ed30c8a026c40844f7845e059c3e987d10faa3a8a19cceb90c8a3c3219ac15d1df108be0af8ed11d5a0a549ac81670fa61f4421e844108860dec9bc863280d3059c0af91e903561f4c3f487d1045e0a0c21e844108860064009837b071601a4971829b26b23b147609379004a026c9b5808d00b620e413e896d106222e403383ab1c6e1824103406982ce1f4c3e8822f0882006414187d509ee0a64127806901360274186c63924123b72034c25302be1db43e887d302ce46043ba867108820e2c00b843d0aba15848f481ab0faa1ddc0468839107e25b44a38825115e37a4321848d241201a4673836719c20c043768ceb094a335c2d98ccb0a3e14540a7812880d3023441c896d1062) (ReplayFast.packedGroup 6 0x3bba4f8c7d1118223244b6890d11be21d424d82130e1e18c438146438c8622be057864090f711ec3e887090e1a1c3c318887a8c8700c403186430c7b1f4c89f863c8acb12241e887d30b9a13bc2b2837b070621e494783d890f31f4c8b2456589121592321c03107a20ce419a8de500c61f4c2e684ef0b92173c01883d106720cd443c843709121db43ba86710c8649da43dc3d9228e126a21bc48907a21f4c3e88839107a25b44af88df118a12541e983d908860dec21b928e90f300c41e88339066a12243e980630b92173c2e684ef07060f4c46088c512da257c46f883d092a10848a5864382ca023414a864290af3b5c3a187191719107641e895f118a20e44b688df0fa60e0c44783d30c8a13bc75785c50e3221021b1d2770c8a13dc757416185160a54757403180c61f4c01880930136025404e838506c60cec0b086411c8644fc20e476586161a7c63a441d86be16c43bc876d0fa21f5478a92850d3a3ae4193830b061a31d434f8f2c82c3018c0188095013a107404d838506c60cec04980490fa61f441e885c90c820584904843d08ca178420846418536024220ec7d3227e391a0b0c3d10fa60ce489f8f151e5a1a7c0b043858fa644fc76e43638fa644fc72383371d950ce63ba876d0fa21d920b0c3d10eea1db43e887d5083a3ae2018c0630fa61f4419c828f06760d8c20d91810b9205843208031070a215c414c7e70fd21f44246847f23ce126615488ae80631f4c3e8806308820e2c8c08efd1bda17242e7837b087a110c20d85b10f923ad443d86eb061a3b5c24c81cf004a013c4128827105225b44b7895f10da21e445d88e3042608d411883a9075612742f786c704ae162433a803090f71f443e991810836479c23f84988c8305843e9806306c6172419c87e70fd21f44244847b0c8221ec154838522f622be6f9870890f71f4c3e884410716172421e849f051e3ae47818025009e20944b6886d115d19063e987d100c6172421e849f1e5905863e9806306c617242e785cd09de1f44220838b06f610f4221918106720a3c0d4808d107220f44b6895f1062237c462884f07a63bf4012816113e20e1476b84951c86096403343858fa61f44220838b087a1fa414d822f012202948a8416186c61f4c3e8806308820e2c8c085c9087a110c1bd85cd09de0ce414781a9011a20e44b688df107a257c46283d31dfa009441d896f101620c42e781cf001a058424a92a486c70ce419d80630fa60d8c1c2887b1e1648d46f48def1e3e11fc3204def85524c5a6f4ce7306be1de43b687d51d6e0c9c4e9c30b18ed21ee031833906c60e1419d847908461f4c2e485cd0b621f4c3e887d510ae14040e1913f13a61a7409e8f2290af1f4c24cd13f1e190e163e9848108f619021b1c339051e06a403187d3011a20f44af884f06c60e149b08f0b246a39cc2e680bb09de140408c813d1e2d0e161b18339051e06a4046883d12be213c41c896d11be22241af80630fa61734277838510ae27c424c815f1e1648d473948578fa617242e787d105521c2438688570ca64c421c2c7d30b9a13bc78983850a0202ec08c813d1e71215e14d82af0fa24dcc384870f093512663e980630b92173c2e684ef06720a3c0d4808d107a257c427883b12de21ec41c896d11be0cec2d887d113e2073c11a842102be0e149bf87030e1e1264255869da50a39d21c2cf13246a39f20afc1a902bd0d8e19c828f0352023441e895f118a20ec4b7833b00c616c43e987c906c64d846f785cd09de0f4c43d88570012002c1c28169046a08c42c6835d0d3a44ba408d28f26750d8e3f387e90fa220446f483631e3e0aa4384925f1be71c3432987469bd30ce414781a9011a20f44af887106c63adc457c30323f1204619c828f0352023441c896d11be018c3e987d110220a6c1b18f1f0e12497c2e4870f1e2a21062e7849a90230f443ba876d0fa20d8c78f8765853e1c24386872d0cd90d8e19c828f0352023441e895f118a20ec4b7887b10ae018c9a38564867306a403187d30fa21f5419c841b230210f4220844300320e2c1b18765270a0944127829904a620448f38ed71dfa11fc0128e4324aa2102408c48908f63c249b68de9004a4bac03347658fa61f442e4843d08364aa423d849f1d950d8e3e985cd09de1f44220838b06f600648c0835f0faa0d8c971938504a24cdc14c808d107220f44b6895f104a23146f483d3115e3ad21b1c7d30b92173c3e8844106f610f4221841b2552159446088c512da257c46f883d092a0234765828322f64c4a19cc0630fa60d8c19c847f090a190689f8f1486730d8c14b81a900c61f4c046883d12be2314427833925c63b243208ec7246a39ac2e680bb09de140408c813d1d990ce61b180630eca1f0c408806303520a5c046883d12be213c19c89f18fa63ad491a8e690b9a02ec2778501023204f475d4339852e023441e895f109e20e44b6888906be1f4c3e887d50b9a13bc45792350a0227c419c8deb849e094c15a4339907a257c438883912da20940e481d904220c2c19c8e6693e34c1c7708e6d027a0472457c83d12be21c441c896d1112209414b87d10faa3b5c4208253049e00540e481d904223a84180830b263e39c4099812890830a5c15a4811852e06a4046883d12be21c4462883912da20941e888111d6e4a3c10982150016)))) (q (q (ReplayFast.packedGroup 6 0x391a12dc0e300621f4c3e88e851d1e0a244f8849905521c34318825b227e3bca4f8c3830902038c0188e850512026c740841d054a3a0c0e78f0b0fa617242e785cd09de00c41e989f1227e3a42785c0311d0210741528e83039e1204144809b0fa23bcc04691fd107218c44b6870311124ce220ec3d108393c06180821e9df34c6499f8ec09c8f395c7358161826a4a4a071c03105661f4c3e887d51e1e038c74383350302005c0b0869f108b1104777416181c63be414c8ec281c722bc01887d30fa21f540b080e3230213de2208e8d002e0602071c1611e1e4cdc15987d30ef21db43ea84f723ea48740c08167064e060c05a80bf0532391c2e684ef1de23c4c34f8eb71e1639cc72f81cf0a020c2c01081351e2e046c425885112da251c422887301c6085c26b86371e020fac78e4f13a3ea3b2473581ad1c653bc673e8ed11d7e06b4185916510a2251c43991f89c8f0a643e987d5030202fc05a91f500620acc7798ded1c664aa475b8e731cbe073c185813518ee045c11688511762251c15f887319661bb410b4e338fa61f540c080bf016a47d415984850d3e3ab472b8e6b026a0c2c08b8851128e20fc0468095245638ea6f6c0311de61f4c3ea8181017e02d48fa8f4122ca47a44288947107e3bc404644f78f86479a0b0cf0f266e00c43e987d10faa05842e684ef09ee106c2208019002e0dec8e88e991d024a1c24483db1192243443a92e5006249ac74144f78fa605842e684ef0b920f4478793370eda1ddc6f691f509ed37b61e8923b00623a647408e8f23ce19141c192f307b639fc46481cb26550586787933700621f4c3e88ef302c2106c220801706f6474474c928709120f54462895f107a023404a8e47241238ca0b0c76d1e1e1dd41e88671266e0acc3bc8777247605846f691f502ce0c9c28f82991e463c4c34f928f1e3245ec7394f138fa61f540c080b523ea00c47798e7d26e23afc18592971de3025479c4ded80623a446f691e682c33c3c1e8923b00623bcc99b82b30fa61de43b687d5013a3bc48fa818102ce0c9c05a80bf05323c8c789808d107a257c462884f02c2459427c92389de302741e8923b00623a647408e8f0c8a3bc28f3c031257145ee27c8d889e471db43ba83d10ce23c9479151659cfa398c79e8ebea297060400a832125b5451e0d68e7d1ce644be34f8e6a9e7b0c2c94e4f39a456393a789c3d10eda1dd43388f411d7a39e43228f129e4b3b443228eac9e473ab47358f13861632b2787c7d1053e46643844f0d89f24d42784c2931d59391e0188095013a391c9158e909e070f4c77ec8d310493be601887d30fa21f547438ec324c60602779c1ad036239e48fa8e949de3206c4474ee7855602426d0ceb1066a1f4c3ba876d0fa219c477686451b413b8e7a188c2841b1f4c1064ee1849e094c9224edd811a20e44b688890fa24dfc9634ed786760c2c6384ec58fa61f449174ebb84a647ca24cc7e70fd21f4424c4eb99dc613e47364eb391960f4a750c5cd09ee1722733c383269d392e0d481ab1de9390e925808c9c730a348fc4df38fa20a7c9694ded816637926f4c8c3119f25bc4674de585320242421c303042d1a76046883912da2094027800323f9190e3e887d5049a18f616380908acb02bc0e34385807e01e2018c03106c71f4c5b3416187a20f4c1ec837b070621e49478f1e80c7053c095403180c600c40b0809b013a10dc1b8838482c3018c3e881610c7a190c1538565136105860b083630fa6018c2d888431bca18f489f87d30fa23ae476e8f0d0d3a46040d38f15090a05ac9538eca8c7b058403180310c79379642186eb06c600c43e987d11dda37948c092c4908705841b1806300620cd431e864310ae3ae476e82871085215e3e9913e8c87018c018843702c30d8c3e980630b921734018816110ae0cd423f8de913623b4c14586429bd3058414d83710062018c3e985cd0b920d8c0b08857066a11fc9ae864290af1db43ea8777055237bc776836f062a13de2a0851a82c312341b187d300c617242e785cd09de00c43f387e90faa13dc19a847f1bca0dc43a1816110ae48d46f487191bda05945944ded8e3211fc97c4de982b63abc9188e6d01760c1c94b4857891a1f9c3f488569bcb4cdc321487b811a493408c44f7891a0d8c03187e70fd21f4427b887b05061c2438687470ce6194477382871d6921ee031803109ee12341b187d30fa2210c7768643230211e477748438fce1fa43e887d505560dbc384870d06021c3c3a386310ce6194477393251d69190e1b180630fa617340188eed246a14047378ef3034e04f490c44f78fa617343e88339053e0f84386436380c600c4321836309ee210c4d884369087018c3e882a90acb1c3432992b689ef0d8c321803100c61f4c27b8335091215940b088c512be20f40468165227e1db41e887750ce23ae43229276886f1f4c21b44f786c60f4401880630fa610741558437a27e3bc220ec7750eda1f44384870d0d1a19b21b1c6430fa6018c2e485cf0b9a13bc018847b06c64b8c20e833513623b0c76982910e32126c47388b5108602340b284f6883b0aa443d436388f6190c3e980630b92173c2e684ef0062379419a816106c60594046841d086d0d8e3b683d10eea19c41b14de588f621ec14182ab054a3b0c75881cf13e20f4c1bd838310f2) (q (ReplayFast.packedGroup 6 0x26c071803125c105ae07187790eda1f540b5828306de05fc8fa832282ff038c0188e81050e4b820b5c0e30fa61f443ea817f0302005492e816b0286038c15980490faa1a840ae855f0912121437886ef25522cac116917c8d4305fc21bc0e323ea0aac948416b8566050c071817f086e0a8c155855f02ba023441c896d104a27c434f816b1d6d10de8fa929101c505fe0a180311d0a3a3c740817f090611e474a88571d2105fe01880e30faa0234953883d23ce3a0c4af82ab10e23c120a1c37101c700c43e987d10faa050c7438181002e2114018814325963a1c3e987d5030202fc72d8135016a00540718639056605fc75892e31d863be434f833505521a8421b81af1dea1cae89f8498886f10dc04646a1890237bc7764437907a257c4278f01022d05fe018814325963a1c3e987d5030202fc72d8135243a060c0718639257a4a4c413896f106605fc0d78ef5086e48ac71f84f7888e01920bfc0e302863b4c01892cb1d0e1f4c3ea8181017e396c09a8639252620944b6884b10720a1c05a808d0232120c27785cd1de9050e07180310fa61f440a1918102fe4b8c77c856109ee02040448ef30b9a172443c843d1c8e13bc1bd844323ea3a147468e990bc60f4c74888c1228a20a227bc7d10fa6460401887d509ee1f443e987d50d42107439548298e32125a395c0310fa63a147328e9901361224046883d12be231443c837b07a613bc27c85cd1d291a8601891f51d0a3a6404d8489011a20e441e896d12be20944628879002e0dec1c58e8b004a4c822b0c7d105521a8424c417f8fa21f4c0a19181006205fc04080891de6173443c8e4709de0dec1c591f51d163a340128f03009d05fe07185610fa21f4c0a19181083600c43ea817f1d8a3a3475a809b23ea060405f8e5c82ff038c0a187d10fa61f540bf841d8302083600b844082ff15840b0841b00623a647428e81250e122404d869c82c31f443e9918100624e1443c8017071647447458e851d1a3a0474180250136013c412896d107221b4046926b08f618c431d8e910e061cac74b4143856605fc0a192e323ce47d48a3817f02864b8c8f387d30faa060405f80e30c7247d4989841d02c239cc72f8021026a47bc046882923d23c5489f8f1882c305fc0a192e323ce1f4c3ea8181017e038c31c91f5262605840468483090a27ca0b0c2b325c6204441c896d104a083434f81611cad083641c896d104a05847314143883a05fc07180310fd61f4c3f387e90faa4cdc6f591f5243a060405f820d035a3bcc7368e7d1ce239cc2e685c9227e48ac28081b70e8639d42398e311cee1c64223814313b10836071817f083a4cdc6f587d30faa060405f863923ea3c5c0bf933701c610746f58ded1c66120c2428479041a3cb2719d2c30fa61f540c080bf016a18e48fa808d107a257c4278ebb1cda396479e8eae9bdb1f4c3ea8181017e02d48fa8e331de137ae0188e9923ce3a147478e8d1d0212146f581ad1de648d47324deb813600c415987d10faa023441c883d12da257c412888910e237ac732830b1c86084437681c91dc137ae04d87d10faa37b400a8dea9bdb00c46f6931f009639fc00e802503b2006c1c48e8a9bdb04cc09483010c7f4acc108441d82fe038c159841d25c6479c8fa8639228e479c989863f0fa647d41e8883b8eda1ddc750463fa3ce1f4c3ea8181017e02d48fa83d124760acc31f808d107a257c427881110761a7c9b893511cc520ee72b8f0d1d9d20468978e7c8c7f39cc72f8f19026a13e443d455f9db23b0434f8eea883b0f440bf80e3266e10748fa8e4701c605fc99b841d0fa61db48fa83d10eee3a840bf933701c610748fa86390fa61f540c080b5017e0f4491d808d107a257c4278f0b02fe038c99b841d23ea1f4c3ea8181016a1de43b683270c720f4491d855f0c7e3aec961463fa60e39b475c92968abf10748fa863907a248ec41d8f23102237b220ec3d10eda1dd4338923b00621f4c3f387e91d323a147408645083a3bcc89f87431d221c646ec441d8c8a00c4742809b04b70c0c721417f81c6107412d80e300621f4c3ea855f23ea48740c08639030602fc74982a502fe06b47798e471cda394473585cd0a0200849158e771c62050c12c92ec82ff1f4c0bf85c901c6096c2af81bd243905fe071825b0abe47d431c87d30faa060405f85610c7e05fc7348e551d7a04d494c92228c7f038c12d855f23ea18e43e987d5030202fc74982a5002e158431f8e5d1cf239847894e798fa21c0c3b687e70fd21ddc1f2851907ea0fbc3a34e61839e18c49bf926b090621d473c8e61121a0c2c09a92469d2715843f387e90fa21c34384809101621d1c3288eb51c8e39767388f0f1cb918fe72b8f0f1cd5157e2b080310fa63a147468e810136157c2e6850f0a02399474981ad0c7d157e0188e8d0abe3a0c0e78e8501363bcc74a8e9d1db9096e071825b083b1264154925e84b70f4412d91f51c8e038c31c87d30faa060405f8561083a0a9441d8f179d6e3c4e7398e5f1e1f0c2c09a92149c8f00c43e9876d0eee3a847794639a45618e241dc383090215843e987d5030202fc05a91f5011a20e441d883d12da25bc4af88251016213c43889f11c8e3c2e7348e55252a4d42723c7d30faa060405f80b523ea073c00680211ca20c2c8fc49f18fa61f540c080bf23ea) (ReplayFast.packedGroup 6 0x1f1a314c78f0c510bf63c982fc8d6f1f4435b434b8faa0d2a3dfc78d0f7d139e3c884e68afb1f4c2be46bb8fa21aea2bfc7d30afd16063e985808af71f4c2bd46278f1e189a317c78f0c5d18ae3c7862a8c5b1e3c31644ed8f2213b2274c79109d113963c884e489d71e4427546b98fa21ae235ec7d10d791ad63e886b485f71e4c17d42ff8f260bfa3e0c78d0f811f163c687c486a31f541a8434d8faa0d321a4c7d50691160e3e98582918b106c2b048c18f46468a458c79322e100c60188e26915b00c471048858062387243ac0311c3121c60188e1490db00c470948578062382a428c0311c0d213e0188e04909700c46fe4849806237da423c0311c1921160188e2490130a14404483f8292486a41ec603003520ee4aa88849073201488f48338a861e943df455f829a157a40ad30b06cd204648688b08ecb026c99345bd852616f2395d2fd10e91a863f883788c870c1c90a45bd83520cec8fc836710e2257c456456186e2017221bc8b511a9109601b9184884700d421b42b3894211b202ec7e706f20acc02e91f50fa61de43b687d52295107600b83ce856701743e987d50302005415987d10faa4b92159c7d30faa01740c0800f243a02bc8fa87790eda0c9c01882b324b63832159c7d30faa0604007921d032a02bc91582b323ea496c01887eb0fa61fa47028e151bfa37e4703830b0d3e06d409b8e27138637cc210847313790ce605f801a80bb4afc457805c866f0e0c21343358242033a0bfc1d7040d05861f0851a82bf205411a40e3854a1c32046c83f0119017695f803100ba0a642b0805d053200c4071833d1c19038e0af87d500ba1f4414c824d04a60cdc97981a9045e0cf40188e150062389c24280e282bf01743e882990c861c22071c0311c0a38647018df7052600a4223809924fa019a02ec7750eda1f443ea805d01c64ae40d481a71c963bbc7588ec3066a39bc91a869f0ce23bb46d0864502ca337a071c15f1d0e06b477980e31cc9057e0d481a71c9639bc071d2350671017607187790eda0584193817f257216f420e805d1dde3ac419a8e6f0d3e0c1c05d81cf006238341e887d30fa232649ad85cd09de047c428894710e6085c31b83f91ded01763bc876d064e1f5419d805d1d6e274c739405d8ef21db419380e306761a84055805d06061caa02ec33b0fa61f443ea8c7118ea108c2b188110d3e109405d8ebf1e82073c2e684ef02be047c428884f128e257c409887f10b200341188169003a0174129818300ee393a20ec5bd02fe1de43b68161064e1dd43e88671083a3bbc7588eed066a39bc322869f244d10763b6817f0eea19c42de92b90ef2058419387d50676107475b8e731e3e4a3c1858c72883b16f40bf92b902c210743e9883a8e570c1473446a180621f443ea8e051bfa1d9471345bd82fe4ae43bc876d02c20c9c07180310fa6381c7618ec91d5a39ac768830b090a16f41e886a10b9a13bc0af83f30fa617240188e070fd61fa476580991c761cac1f6846c8e5700cc0558079036e4b7a350c7d326b232722dec7750eda3b1c3388f25195905fe018829f02fe158619e8e0082ff0a7c0b087d30fa205fc19c870d0ac20f842e64561853e0cf43bc876d064e00c43e987d51c0a37f470691411dad0cf6055809082c3058418692b9067a05343bc876d0ac1107619d87d10faa4d2420e8f40867b00c43e987750eda1f443ea8e051c1a3854713833b0d3e33348a092350ce20cf47094561863e157e094800f244110762b1936482c3038c01887d31c0e3b240bf8ed1090a053420e808d02c200c47038e830fd61f9c767855f244249d41f983f70bce455a20ecec91da212143e9883d107e257c4a388c51212158420e8ece8ac300c4703814d1d923b442428e830fa6158c2af85bd0b8227dc29583f71d99058689f81611d95157e3ba876d1d8e19c47929330886f052c02c441da46a173476384ef07063c941ed417f8062381c0b5c0ab22bd058604c8e3b028700cc95640e381c60a3c1468eb081c73c24761403181c60dc40a180310ac2038a0a1c03101c6050c15388328287038c01887d5054e0dbc18a92e302c21f4c91f91e706e21caa018c7d30fa21f540bf841d02fe038c01887d30fa21f540a18e8305463a8a0a1c14300623a1474087d10fa605fc8c08e8d083605840448081010e038c0b5815d250e2064935416b82c2020404380e30fa21f540b5417f81c61f4c3e887d502fe060400a925d0fa61f540bf8181001e00540a180e3056610dc0ae855f245605b45738e3704060bb4350869f04b23912350c7d30faa060405a921d03064ac48fa81610102395c4f88e6b004204d44234639928e21220bfc14302c2020404380e300621f443ea8e811d0a05fc90582a304a2094c1b781c923b105fe01881610102021c07187d10faa479c741816b85560dbc18088350e1e1c220b0c0e302d605fc0b081430ac315844d8417f82fe038a0b0c16b0fa61f443ea841d02d6050c3e887d32302038c0188e811d1a3a14143816102ba122432292a7267905fe0bf83710c7105ae071816b054e4b8c350883301c600c4741828525c11a86071816b054e1a84419d21d0de306e404846a181c605ac3ea82a706de0c5418092e300623a3c8f38e6502863a1493084811bde3a320b5c0e30ef21db40b5817f23ea18e4191930482ff))) (q (ReplayFast.packedGroup 6 0x1f1c33991d71d5633748e888eea3af1e9466551d192424722816c305205947262f586169d5712dc29184da8fbb1f6c1ab8eaa8fb71dcc8d091a302aa1f1c3398a7b0ee603ec8d08a9d0ee60be48d087a70f4a1e54551835503d612dc5208a6b03fa0b4c55e87e10fba1f6c8d4c5eb2505468e3d1877323460d5c8d491a1158146a61a98c62a3471e8c67051a181e60bea8c7c0fb05f5462e2d184e4a30b1fec3e0517d898e15f2087c0bf02f10426087800f021145ee4308910a2e313948b2c77b0c4d456626091cca29f1304272514b8ffe1fe28a3c6d50ff1451605384b2a287247c49b51418ff61fe289fc6dd0e8d44be3be862ca23f23c44b951198f4a46b2884c5870bad42be2ce84c109cd41fe1dd84eaa03723ac48e86150eb6136280ac6930c4d3d0616d82fc9d9b01d47664f3d85b60bea79cc3c709d53cb636386a792ba24cc3534f258f5a147a791c7ad06413c7e1e08f1d897e13a278cc3c109d93c5e40285e69e2b23b426c4f1392ae24e43544f0f897e139a441c93311053c362a484e49e170f1c3164f0986d23c163d6812506413c0e4028ef98f261fe277bc5210bcd3bd640087f89de717dc35a4ef18b3e10cc2bd4eef8b423baa776c9110ba93bae0ba857c9dc30f048c74edd91fe3b6647684da9daf200c3fc4ed381fe13aa768c5fb0bf2006a767c93312b93b3623b848d0bb53b2e260857a8c7b0afc31e4ec98ec61fe2763c7690ff13a662c48e989d8b040417e4ec381be0642760c5490bcd3afe1a188a110bd3af612086b69d77257416888a106853ae696c87b89d6f09041a44eb585b60d22758c2d106853abe08082fe9d5b259449b4ea18bda1aa274ec8050ff13a6625c856a9d2f003c1014e958b3e1602749c43d08820e2c8a84e919d26069c7484e939d2640540d7907e9d2706b40d481b120353a460d581a920a93a3e0d881af20793a3685781ad208d3a2e1ea8e759dfa013a2bac5071cea15d40dd85c69d0f1e4c3c782089d0b0094741c09b009d3a062fe86b49cff00941ea8efd009939f601980789cf303140bc4e778dce11d273ac575222939ce18281169ce3032c16d81789cdf1e048b3801b0bf2082a736c1ad0616045a735c623079e10042ce84e69cd3131c2cd85c30af5399605f819502f1398e102820705ba0bea730c099005611340334e5f8f6e1a0263ac255039a31d272ec2930352480a43ec28d039e0cec185887c907b181441e465f8cb2197c3c04275815e47ac0cf803b04ea09c403c8e250b521e447254e5b8b561fe272cc30b13b10e561ca83930f01057e147833b02bd11ae23581a300f121f643e82349caf1dbc3e04e5585b20be2728d1790e75393e41788e70935392e1bb87f89c8f1b6435d4e45806e488271fc00f00b138ee2fb86269c6f0a7c39682ca8e770c0c71c47358e761cd43fc4e338b521fe2718c2fb0411389e14e822e86e70dcc3fc4e25820e043c06082f89c4314ec25f91cc9c3b0df41e94e19806e475a70ac8b510ed384e05e81309c1b47b4028402d805a0bd40704e0b80160f52703c2870c6e1c5c3794e058daa1aea4e9c30713a5019622680648e6f16a427347338e6e1ccc3fc427784ee1fe2700c91726c620944658e009c07459c1034e01809e00141e94dfd842621bc43b88bb119624c41d683d70a4a19fa6fcc2ab0e15204e8c682028c7318e44094df787120f926f9c33306dd37be277863107c937b68b3820a92f74804416805290fb25ec43e4deb8e320aea6d0c37d07a9337e2558746993312843a34c75850a48dc1194c73a53e238a638c6d90ff127ce36d827c871f09541c749f1856a25d4446438f839a20221c6c38f071a1e024bfc04b2426274a435c3750ff107ce0f9886b10f925f6054925892f74a7c71c43258266014a18ec31d0ee60c924bcd26d07a90cc63db833092ef4c244ec4975a536013a41ac287106925c607b914292df027424a45c1891617024b6c48324cd259e40191a892bf1f548c5495b88f60f524aac78d229d1a9e3e586a68d531f2c35446a58f961a92351c7cb0d45159e3e685668c331e1c30c461b8f0e186a4a5c49122110bde3c582f689bf1e2426f44dd8f12137226dc78909b50cfe3e7833e8ad71f342b545698f9a15a24a4c7cd22310d0e3e7834286831f3c1a044d98f12136230ec7870c3918563c386148c2f1e1c30b48338f1a20ca4a3c96712b507564b381d491ef259c47b491f92ce247a49fc97512e123664ba88d890c325d4430480f92be203a44ec95f113921ae4af886a922f25b49a2480792da201a466c96d127d22de4b688cc915322dc4544899916e2262443c8b7110d219e45b8866922b245c48a4903922e240a478c91711e1237648b88dc90cb245c432493992aa24e2494c9551251236e4aa88da92432554490481792fe205a499c97f1265249e4bf8926916b22d44a54931916a24c2487c8b5121d239e45a88e6921b24344a4492f921a24ba484c947121123e64a388f8913f251c44f480b92de202a45dc96f11751f964be87e492e725ec3f2497192e61f924aec9710fc9255e4bc87e490d325dc3f2476192ba1d8240bc9570ec1075643481d4801b205c006481390260032407c80f0019202e405800c900f201c00649d9867606a4147836093a702ec91649c38f9a4ba24dec7a3239126c63fd91a091ab1e348ac47c78f1a) (q (ReplayFast.packedGroup 6 0x11ae051846a92ab1ff44aa4ef38dae3bca9c7c64d271d208e3578822a24f0a8489353eba7d64fe403d53fb887a10ec260838b09d53bae21e843b00320e5c775824ea7f3004c21d53f78c8a20629fac75b0ad54fce3fb93f182ea4fbe2be93ed8efe0d3a760c7f70fde3b029f5c08f0496006421d53e9854a02429f3c4910ba94f963f28867031d01f6051807ca7c71e2c3e7835312ad4f860ba93a6a7bf0b8418f53dd8a7613929edc4e50ee21efa9ecc6730f814f5e2a28516a7ab0a6c11253d3802a003c10453d183ae088a9e7c5f70dae18a29e6c09b10314f2e3bf8322a5df00dc97753c986fa0f5a9e3c0a700f93a2e15286b10e0d20667458818a78b072c1084745839e1d129e1c0410219332e5518357199529fe2c48a7ea7830e8c91853bfa77e4f0436586c91a2d4f069df8dc90d9e34929dfc6c10d8a1b0c68c53bd97ae1b346af4a7f8b2e165453f53bb86b60d745cf53b98b46139a9dbc79d0f32376a7a9c1451ea54ed63d585f50ccd4ece28385cca763028477353af811602241089217023939f60508e7ca75b28cc51b83a314694eae13486232753076410353a7898215f28e1c58d23854e96300801aa747316c1a98cdaa743272c4dd832b14214e7e4018742a73b0d3c1b7519783be465a12dc29304b54e6e0f287810d6609429ccc5770b914e5e36c860308621ad29caca13144a07bc50a53938cd6199c18d87a902614e46120827aa71f1dbc3b387750ef6472c7e9c29b04413d7e7af813b1fa54e36293852b0a5a352240dc4f10356206c70e53898d9e18529a7c645269d4e1e0cb8078a70b162425c84d8a42b48542ed53838bbe156c2e353818df619aa935c57702f53dfe3d683269ec3189c3bd84ea9eaf3d5c3228f609ea30a3493548c580120f6a438c8c510e1205e7bf84491ea1074e2c4929283a3074c0e8881692c3205c4b0537f8bda1b0c30b537d8bea18a29bdc77b0ede146a337c803262d19ae337876f0cd53ce625f85a91e714de621986b4a6ef1b9c03a8476a6e707bc368861ca6e31b7c36a843a9d17002c0018e8aa6df1b74313536d804a01341d588bb104d4dae2cf8ef8a6d31b943fc519d8f4a4b12883c695041143b625b84d89cff0df473f509d8b1e467284ad0ed213a425431a909ea1db441c876863721dd441e31d8645220d4d963d392c4a25f1b940fe912f05f14d862fa866ca33b12dc9af919d10394d7e06d8eaaa6bb15c421c535b80b2004410f53598d621acc3335355850e47f2321c13b0c85206640c8212a6a70944170834aa6a3072c9a7c295042525d64ba88e2a69b11e42228427075222f446853498cae254a9a3c08f0e194d162329341871610e299fd1cb043d4cf62b1816e86cf06c414b83668177069c05d811ea66f06b405b81371ce54cce1cc8780a6630524095532f8aee460a3a2c28d042d1d063a087ef0e894cae064850b02614ca60d6811ea64f1ab4992c39908754c86114841b0d794c6e4ab89390d454c6649c8900a62f1f543fc53138f2e1ee2988c4bf26171eb43c0530787ca1052982c54d23991c162f6861482bb1f440ae82ab0e094bfe3ad84d50c354bf62198474a57f17d495f52f991ba248a979c5f704761ada975c95711b6115a974c7ad0a294b8616f80ef05f94b7e37685ef0d454b66373807504f94b4e1d983c500351076007841ca59700fc03f52c981a20bfa963c7a3258b1ffc3e052c38ffe15448d652c183de098a95fc6890c4d42463cf85ef22553ece2f5878722553ebe8488fb3088a3eba848c4470892417282ad055060e424295ed2150bad4aee2a19118a573154c8d647618ec24ade47884d8a56b1b743fc52b38b5a11ca958c54f09cd4ab63be82f8a553248444a52a781a20692952c7a902c13c3e2d185391e1d4a763f2886703214a662f68616a52b14c4949c4b909b54a4625b852709b54a3e4ab881f0e454a2e4ab89210c293b3e76786a4939f007c02692eb139d208641084daa51314bc943c4b9250b3b644345283a23e13628d7c7850f72258c8aac91d127e1d5430b45478f4a151c8d74e4b8542077c11044e1815e49f40eb92db0f560a6c10382cb04061b7434285f50c4e0dc416c8e4b0f020bec19084e10342455293ec29b12a507960f281e70f0149de3f687e705ce1e040f3834ea4eb442c29485b324e323f448885d6a4cf0a14966526589020e0c1ed8de90859498e2f085caa4b702cc2595259890a0e0c32283daa4ab19141ec524d887611042cf917ca4970a4c0d89272a48f17442df523f868e05e291ec29904d20764124523b802e47d48888106a4731b248e4523787ba006a91ac4c71dd548c62f6861aa45f111c2228f96827b3e7c09e8f88a45b02c40518f9c9ceb11ec73a83d8a45701040854fbb88423eea913c663044d486634f8428a42b24544b952098db21ada901c045003547e60e6825d046147d62ff91f38f561e028f8c08f0e1147be16186e700de09f28f4c285039a095411951e7891218d41ea51d9868e0e028ebc36905c20d228d1cafd15fe19ec57b47db8fb61dcc17d91a323ae0d6c0da8a7aa3af1f6c3b982fb184146e62ab87c68fb706d48dc87db23a30d6c53d47dba3721f6c61051b98fb6468e1a98357036a295a3eec7e30a4646e23edc7db06ba0d5c5df91a301f61dcc17c87db06ae1f7466281eb01a21f8c3f081fd02aa) (ReplayFast.packedGroup 6 0x319e3c58db119a6322c6dc4a6f86a60d6c537485f86b6317a1a1c26b02b608a46268f151a9e0d0c61d94170942358ca0a8d6686870d0c6a78e791e2a11642bc815b10be12843ff8ca523a208a46338cbf194e3afc3608aca997f1e242978523154233246c8835b0d823aea633cac706b6319c653c48d01be45ea652d3750ede189c1f884070a2d319e290852f0a46363428b915b07e2189a62fc7cb1e25217e1a18d4f2736476c96e8f1508b208a420d940509424afc42f8ab7183b30841ab8a56956f1e246368a718d82255c49c92df18c5217e73c815b18364ffc6328c5f0ffe319c29787970cf21ee44b188a328110d0e6a7939b23b63c542bc841b02b608a42508cbf25ba39e40ad8229183a0d0c8e887cb0f124b7473c815b0452246442f80df0ffe2adc3608ebb10d2255c66d88ed127214bc53884da956f373c195831d194d0d0e1a188a586a60d6c53a43438f1239e40ad8ab701be1ffc6e5852f114a504c3648342914b0cac18e8ca48687372467182d1068622948cd88ed05ee184c26f4c1d8f12501462c94290ffe503c9fe852f14a6501c2f6867b0d5224dc4b287b90f2a1e649ba8cca94a7294c1ab8c1ca81f1f944ab88a91272503aa14d4050f12306c9ff87e5115250261a182d3063a302a6a7cf150946504265fcce90f16505c6a7940912323aec65f4f15a852167c23b83bd1e2950c64b187b894e31d6c354485f90be3aec5384ab794ea2adc6458ac2a81b0a943a051d186a6474278ad40d1e2a50c2a1ac32b28670cbc4c74dcb99ca372c75d543184a20a64a17c209050150b66198c3528571e1c48c5429847a167c23b83bd077e08241bb8280989b3134a0f54278656298aa12c2a50e7d508e1628378a83f4e6c8ed941ea2f7176c8bd818ca6eb4dd428f542191e23aaaa0fd39b283b37941bc541b87e250663388698a81b003c0bc539b811e094478ac01502f13b0e1958c8893bb14a44ee4ebf8f165072645c6c91d75313e54d832b14b931361358a678b3e10bc0bb823d2822006c25183bf08ed217e36086c315711c6e78a893684d715e40ad859f085e1f4c114841b00b609b4135846508be01cc03791db0e3650343f694111cf23134316877d0ede4e6c150832718a6299c559835b19160d6c761885f11423ac466b4a6794ce3512626ca7b0f163afc3c58a67189a2aa453786c3283531363e5835b1d864a7442f86c311423ac46684a7b982a3134525940514f6313a75fd417197a35046a286c31d75299e5568cd306b63afa38dd1db04d609b42bc815b0fa608a438d8a671cf250643c7862d0ff21df43b7939b05420c9c61d94171916507aa0ac6c12829322e40187ff282a1b04645832b1ac9507e64487ff06563582a0cc15b0452106c674940d282e200c6a794092829505e1a9835b14d950563c58ebb198950368ed8378a8131b043618d509a9f1e2c6af8cc11a9e1b24a0d4ce99866291c6088c35280a29ee3c386c30bda0d5c7894a6782ee08f400d49198f961b0ca0a471b84da016c2bc815b0fa608a448c878f0c5e18b43fc86730efa1dbca04940d1cf24e6c15182a1064e1e2440187ff0e361f2c533929d283a0d4c53d4a678fc21b046748a6706562b22674c0df1d86218c42f896511da2284755941709b61d4c3af87b9068633a2a0bc5210a5e14646c8471ba8321c6c532832b15891c6e3f08ec310be228438d8eb119c9503631681e702ee006aa04c1e70ede1df42f486730f1e15e43e982290836006c0bb80c52736476c15088030ffe5024a02878918de14bca0687b912c624d449f86a927fd502663486c118d92466135805b02b608a4a049417002a05dc062825123b60a941508789123250643e5929d06f21ffca0e831d06a629e41958a58a83b3aec53d54198f12506453a941b86a63aeaa0cc78906b6504e75d8ce692334e7c3f089190d821b0c55c8ebf19b124669cf83790ffe372ca09871b8a5e1f8406f8ec310c6217c433896511da228448c84db0bb61d4c3af87b906861c6c6715417a82205e2a0ac5ed1e253aee3e78ebaa8272adc3648ac2a82308e40484ebf81be0b4475f8190a53b1e241ad80df2539372e6ee86c91b95502e1528708a81309ac02d815b0452106ca05801502ee031406591db04a20a841bc880318b250143c487ff18de14bca06941123461ee44b18935281224faa08d40514a24ffc9f2540f8d521d742f68343182d50363cd8795064e303aa05c01b046e0242a04c6a90bda501e60b8357149950163e787cb1835500e297852318811a9e3e586a6a803245449d53ff98360d5c52853fd94aa0d5c60f53c18f9631a292bc52f0a6226e262cd25718ae1b0462c52578d921b0c6324e6b808a39aa0afc1a902bd025e04b92569037121c40d534d86fe4d326f5c09f1bd5491e23e92469ceb027473a4765850e1d9241ac09b10694e4636193c0a3870d5c8e1535f8db64e429adc58f26bd4cf614d935aa52b162494a531183564cf297ec59f25f949563c893108133122492a406581320192747c29d02cd1ce605987389ce706b47394e8d9d1e3a3266fc80119bd326636f8c989ccf120473345c183621702951c29125454bb600f92ec9e1b168c78653e18b3a4f829d5c04527554dde2d69376a5e71b6c97952318d8648c296fc6c125bd48e633a9238a44f0aa49134eab8b1e3aaa91ac5a12469))))) (q (q (q (ReplayFast.packedGroup 6 0x8e46e580971d2608f4114841b26a61e2c66d8d671ad22d1c3e586c112ba317c69f88fb0eb615ac0ad832b195e323a92bc4cb0035336e9a9878b1b963a4c38f878f0faa08a420d8cdb171a2e243e586c1127e21a462f896311da17a43a8875b24ae20e442fc52f250e217a9bac6792625336e3c582290836378c6f087cb0d8221a462f8acd233623b42f4875b0eba037c66d53539876106c1148dcb1d261c7c6268c6f27821e3c3ea8c69107229c2943c3bd257d29c663686c114e224fc4348c5f18a617d44b188ed0ea21d6c29792578f721364339839d0c4d46961909121818a05ea6c8c75f09b5336e17b84dd03d60e743164ca5897224dc49d88ed1206469238fce931b96025c8c0822908363294402871e91d319ec392471f845232942d287d522421fe43c1876b0ec6495c38f8cdb1b221b043b1878326a623a49438aa709721b042d28abd0bda1aa424f89370bce23b42aa898909b54a1e2d292869db3246455e48e98f960d6c06f88e918be3b6443453538f0636e477bc35b1599336e114939b159532be1b4935291d31484292851519b51c7e6b191210e3e2b1c1ad80df1b521f3425c85a51b9a1b2443488ed093e3bdc26d471f9b4a1c7c6ee84b926ea136c47488fb1d32056c195834b06d232ba9bac5210a4a14546c55257994a31646348f13187631b452b8c6f0b4a317492b92878a42127c2f34ca5a6ea1e2c9438ca51b2336449d1c35b153932963c593a3194a4ff61ad8ab2a7471e2c9d186c127fa2b342978aa709722af42f689190d52500e49b940191da0bcc26d53fd8f961e2c1ad80df1b72317c434852f1db31d6c76c53a395961e2c9cdc35b12323742943cd631b7a377c563878b06b6037c9cd8de10a5e36a43e69286a7371b246e65375989a31646348f131876314c6368c6f0a5e317452b92578bda19ec35489371276259447689030f72312c3a991a59d32061c26d514b8d0e17d456151418bd619d4364928aa26f447c26e510786b62b0242fc78b1b6e370455985ef0d82217a84ec935129e1c8a803c78b154e368c1ad8f258bde317a772c687258d3b362d9909c9d271ffc04b878d0faa1fe4233845b1d252b0e3d186668e3f2b0c06f8d5e8e271c7c38990069d273a4c1618de49d7f0d6c5164e9388820e2c8c082811d260de48ed80a908253a4e2208013047a441a4c4c0df01b626226e5c0970c9d3396265878099ab12e474c91a509b1330e2f68ebf0c2932fe05e832298cf132c0938f2494f7027c95749d58f1a45024e6c4a51d25193e11c87d510060b14220839707320e2c13589cd0fea116c9cf874713a20d143c0864f01c527464019422939b4e2c23b426b80de024204bc09704d5228e29784de812f32fc53d80750b3e10bc3e9822908363aec92b81bd037206d404b8de522961e2c14082371b96056c0b9801b03fe011467288a31b220d4c4e6832f1985228e75d83791146319c1a98cd5065e2742451c9d50a5e3b3448888a31dca0d4c7584ee5865e26424eac78b1b724e8c3f083530bda2754a0086a893ab3b34297853113a9372e03a859f0afa4dd489b4ce58fa63aec0dc8de50502452c11b81b50452056c0b9801b03fe33944d0c32f134133963c58ce506a6372a04bc59f14f601d465f809718d24dd47728c3aa6eb4dd40d24ee58fa6167c75d842f02e63b9292bc2a322953b9603a8229083606d41bb828103b2006c0ff804518b2468c57a92571d9a2444489893512ca1aa43a885ed0f72316a04bd40b0fa6167c75d92dd00ea060c2178253226a1fe425e857d0ec61e3c0b9914b050608dc14c801b0502007402291a326ee506c77280971c994dd62be81b506ee133c9158280a297094404881d905860a0275dc78d229532fe2cf81750afa1dfc65f91369b7f0b3c8484a7b9b7e167c3e98a7a9b7f10bc6df807502e63aec128801b05320a0402284a126ed45ee40183789d7f450c3544ebb83b218f631e82809b7f167c664c7d3194f05d453dc57d0ed23b5a135c59f04d615f43bd84cf199229ec61d878b282e329a6a7c6ed1ab9329e114841b1b7e36446b14a7b84d633242cf857d099e1dec3b4917d085e1f4c20d8ebb14f63afc65382291d3a47446a74a7b9d7e29ea8adc1d90c5929ee3c4859f0fa608a420d8e9d0ff21ffc6df8c5914f631bca018f1314a6501c2f6867b0d5224dc4b28f158f721e646214f139232317275fc8031d7d3aee1358cc90b3e15f4267877b0ed245f46348f130b3e1f4c74e88a510063aec6dfc42f194f329c6df801a9d77363c3c48ac71b9a36f406f94211d753c4e3b48ebf8b3e1f4c3fc4ebb99ce377c3e786c912e5373e20084769b7f07646454db99232374a6c8c9191aa9353e3c58919194a336c6a780df1579353e3e58eab1ba223c4360897299b724646c04cd3808a11da664c7d30b3e15f43b487f90efe32fe1ba834a994f0f2c650c1ff0c590d0e2508693077a104a135c26b100a0d0a163c06f058e006a626c7850f1230e2533c5f50d1218a21a1c343283d129e162939e8687167c2178177047a504400d84a700de11dc0578ca684d7056c114826b068631345338e7927364b748ed8c5314de200c3ff8cbf19421e2c3608ebb19ad32866df832b063a328265fcdbb06560c7464f4c678f16200c6528c66858f12a41638477194f01141404ca5923236ca645c3bd0c59) (q (ReplayFast.packedGroup 6 0x50f60ba81a5036e042aa1dd31b26a6246437585e9149a31542d081750ce21dc42be51438d8a17b41d18c1703de450c30d5439a2460992a17c789285d50de00b843aa85f2e7462b8c2b0da60e8ca14c06112e6237422a4eeda7f23bb400c93e587320e2c101862c9ddb006c0f381d9058d3a1e5ce8c2b0da601849f242c78d2618a2071ce871dda3a1c0718585112e10bc11e82c728215096540941f14fa1644548541f8b2616646784a818b2a163c2cb8a809d0f329c743941ea84700f403c4e8781c616143ea823d058a3b5c21d80132822028c7438280a84333d42cc8a96a5534aa417b507f8cee4c4a614c6c50d8630a2071d07f194e038ca0fc803058a09ec13e843b007a006403c808f014e129c3a3870d0d0a0822a0dc15b2539505e3759415891a504e339873ca80f1b143618a82a80b23c426f53a383d609ea927c68d0cd5469e00b869325a6189c317839903fe006a071c0e320fe469c21d4ec38bea1a143144967a5a6189a44bc4cf02ee15f2071c803058a038c4b39407112e0b14401924f1ac25014761524f8f1608a4653841b274624624b3c2c51006493c071c9670d2e038a927d40720fe329c1628897083608a4401924f280a35446f0524f8f1624643618c1706b624dc49d891f11ba493ca07ca89280a50261958a5aa80f2ddc44b823d045241fc6538d1d280e0d6c55e54078d8a1f2c3c582c5083625cc35388dd0dd6129c24684530876016c009942ea80b0da41bc4897845241fc20d93c1112e317461d87e120fe31a416282290836305c49b893b123e2374617924f87464e4422a81eb00b60a02071c0e30e7d225e1628803285a1e2444b942b18560e8c367897311ba114422a848d00b61d1c140867303d645b244bc789058a200c62b8c5526361bac92744dd912e226447887e50eae137262acc2918ae36bc62a4ac38d162b0aa01c7fb1e4b1a5c8a64daf8d8a3c926bdcdaf0a4635eaa00c59b0956179a88fd11f09bd1c6e5228a4d14920e8c60b84b70a4a1c6a661ca45149a0e8c6614f138f123c4a9ffc7a90ccd4fd63ea82e123e94c6e98d86a6a7270e4421d535398be4c6e362942b18514b962078039082d329e3ea85a1194d469e1cc838b2029464604b907f08cd45ae2928a9ea29714946b944678faa200c162827b04fa119c13b84410ed6005c0bd834ea0ff025c77650078f9617b43618ef7a2d6185a776c59f0faa3b5c8f7876b06923b661b580909da71f2c2f686c326353ac62d4845909ca130c26084409d47023c7514ead880e189a750d11109ca139c1c58e9381da006a6e5d2df1d5a4dd26dcc32b162535461958b1099d326ec1968c0e99bb175c8c887b886731394273838b0671336e2d483c91da51c7e3c2878718b50d062d48341017e41fa1a0c5a907764734275854f0209025e04b83410b5a01d438f820d030206940da922b02160a0400892e499b323f47764cafa626318a55cc01304111c7e1a080971b962ae438f832f036a269a652c1b514052ae655c87d50b5a3aec6b44c59896e251a55ccb890e3e08e43ea85ad04523aec62c8dad1572106c6f192df250e376a62cc7d50b5a3aec3c5841b1b721f8462c8ab90d5217b46e94c598faa16b475d8dac988b27d41948c9a986f132400d4c3184722ada60dcdaf0a4214946b887a90a2a145c346877b09964e4a60bc6c31d41304609293d696c7056c74c471f847208a438f87e116c631a46258c3b08362ae435485ef26a52d8e38f87e1047208a420d8c6918962d8c55c8c3a96c71aa42f68c5c957312e403a85ad083624dc49d88ed12063a640ad81a501a213741ce925f26ed2ade220838b27164dda538c1b302151c7e20d871f120a31a49e08c3b250e2ada482c5ad0faa229e3c78ed68e3f08a420d942d0f123c4c63443418e3e0d048e88c1c914b22949ff4341812e1c7c3a692dd230208a420d83410f1629c45b18c11120a229c56586c10d4e1bb4a0348a78f961e2c45386c10e961a9c62f81630dda17a4670867122961eac676832b18ed229e59481631d62229c4818e991acd24163c589190f96241476c86c10e96058c66e49059aa22ae44828cd898231e2c114841b18222d943609287200d304648c8d9e96c71c7c1a08b63158e08a420d8ce702c63ac445389031d32358a5b1c09716c529c63a684a1094d24160b18e99234e3ac2454c4dd10bf23c4491474d854a3a8a1a0c71f012e08a420d9405068222a442f8c111862291c61a8c3702c61b043a5c9050e961d3435493190ad524164ae8c5f11f64fd242fc0970e3e0d04454878f280a4b748c0822908361e2442f8c6f18d229c455b83bd0b4a17d431681d904a20a94338876d1d3922a6349844107320e2c313485fa80a4b748c0841b18d2217c55b87a30d0e4d8242fc7fb0d22217c12882992849217e0f381d90c510d06114841b19d21e2442f8f13068120e63d5831e8683316460d8c4714a220e40b1890511520d041af89d090bf1e24a02895d11f620e448c940f182e31140b18a4c9073306c6238a5102c63a6238fc0970452106c6e58e930e3e32bc41c93a3187520e63c787d519b63bdc652940110720d6c553885f0972500ca03d2871581500ea0192dea8030d6c563539ba80223fa652c7d50f1e3bdc63488391896295c629852f194a4b7c9a9d28718c53bde77b8c6e99b731b41ad8aca995f) (ReplayFast.packedGroup 6 0xd6c2cb87890b3e19bc3b4857d02b62eac36394010fc92eae1958baa9503038c796805e84c331a49e0880318ba165c3c4859f0faa106c54082611fb23b4a540c59703161b0c3c4859f08363b4c43486eb12ca379c54085210a5e314c25285e69fb31bac6e28c6e9e5b167c7754ec7a3ae0da47634f13a32e4f7a776c22923ad3bae8eb83690cde3b1e8cb876327bd379e2508a829b8b12848da4cf98ce631ee250873c989f131c28a4a838d1a1cf2540d07f18c51c1622a92f90c35137603084dc88a317b449088db12721c1422894170d450626375873c80bf06245ca8a8300be2a0452385850faa475c75d8c4e9507017c0c48a81283e20042cc8c230b0a2a0c62f8cf89507475c63d4a81972a16542cb8a45172a2a0440085970b2a16145418a8918bf1e3498b4a838b2e16548eb940880bf06245ca805f153a017c6b180e31506317a6bdc32b191d317e02f80e318bd353648f86170ce64b1268dc03d00fd317e20d8c3b0f16317a62ac45304ce123462a4cc38656321a63dc32b18f1317e3e58ab506b625cc46e87e5110e33ec5ed8d5500c207bc7698453200e099c375848d0ce63156157874080bf06245ca805f18aa2b1a460c521118131560718a8301c606245ca805f0f96295c20d8a4106b22a2c48c8abc98371dcc962491987461b143c4897310d2246446e891f08aa09749c84b958b424fc202fc0e31506038c02f8b951a2e037c1ad841b180634a40308dcd09bb1e240f783a309ba115417b88db0eb2255a5eac39726652e5620d93c1173a0d74541942e80bf038c541805e889f1fec348873c80bf017c0c480e3156a037c1ad841b172a2f5460d87f118aa113c5be4c1b97aa1f2c1ad8ab501be200c60d8c558f1230a63e58ab50fca22646968d1d18aa07bc3d393d9200d2f561ad8803156a106c5e78bf7089f1e242274b958f121f2c1ad8ab512e623c43f2889901be106c1958bd50fe215c41a782e1172a1d7c6544b95956a1e245ca4bd58f121f2c1ad8ab50fca226406f832b12e623c420d8bd50ebe475c63d8c1ba7de0184a0d475f8f1207bc80382f70ebe1edc26d4bd58f120d6c55a832b1006475c5cacbab174a113e1d1844e956b1b0ca21405f81c6017c541c43b146f006400993e4927b1b1c3628b92889f17b43e5897310d23b4c46e891f0dd61144a0a938884c7018422a426193aa4eea02fc0e30666106c789805f18b907ce255873c80bf30a4617805f03170d745d0405f87461f2c3c4897310d23b4c46e891f052211549c8806100be07340f991f88313038c20d8229286e3bb40c485850316098c1308937089e2a5a49bd43727f24fac51b444f8fbe1f8c51a8a7d152607bc60b8937127a247c4439231089e0992131c7df0fc6060c2cc941f28422f046118cf30bda305c0f78937127a247c443861704c619cc1578cde831706242c28ac30faa16542c78597156a062c5428a831a1d2b0e3c687fb262d2ad63ea8a891a262a0e0ba88010d4f3b1c2be418b883608a407193eb27f250dc77681890b0a16542c785970d4e305c49e888703161f7c3f187b11006306ca078a33055e4b02353ca83287a34320c5ca45287a309a0c4c0e3286e3bb49fc93eb0312062c13086a7152e168451bc175034a06d408546a78452106c4018c1b146a2a4c1ac942a84c3038c52385a11dd5062e0c480e3286e3bb40c58d630f16465c1149393083609820c5c41b01c608a4a1b8eed0312062a130c7cb06b650ac6798bd51b5e3cb46a686eb249d062e5ca835d2859062607194371dda465c11493930836200c0c48c1b03162b1c4018c1b04c2330c3c486a7182e50ac49b8359123e28cc9ca93908d4f501c51b8a8306b2317c3538daf0bd21bac5618ab499872a2455d9143147d24ee48f939084c3501c3c48a45145e29341d18c17126e24ec48f88dd27221154130943a8317200c60d818901c650dc77691972726062c5634c1b8b421c6e0ba93170ed215f20c5c2290836062c38d85710b425114a13942b06b2208e1958a308e371e2498b87690ec61d9c2be8175280e1c6ca158c1706b224dc9d6891f0e0a19cc33b866d14711c6ea038a3715060d646d786a725a22ad20c5c2291852062c2d0871b149a330c3398677149e19ac3d488230cd9062e61493170ed21d8c3b3857d02ea293466186730cee19b4527418981c650dc77693f927d6465c11493930faa060c0868c1b0312062c68b80df06b61e243ea8de11b9a3aec2b894451a520e8c26e8bf598062fd4658418b8452106c0c54c55979e31fc5fac1ef172f0b3c17b418b8f96037c1ad88030f122464a21897318be1a9c47885e90eb617bc37584db0a42062c2cd8b97158644646bd4b97a49e37120c5c7d51d764c5c5fa8d1b00c238aa0c4c41b278250fc3c4939308363154614841b06ba4eec5cc8b931d76305c1d1859b0ae224dc49d8b9711da237422a84510312062c7ec85d109bd315698d935312321bac2f48c551586316a60dc80304524e4c20d94411836345c06f87891bce15c4a23c32b1962511617083690695379e1ad93170ed2379c2be87e502b65006433818c9a2f345c36886cf1791345e5f886d31a2d306e06f835b04521f2c40187891232510c4b98c5f0d4e23c43ad85ef0dd6136c290852f2802306aa21c6c70d8a2f1aa20d3c11e2650fe5ce835d285d3c4e567835d1e25))) (q (ReplayFast.packedGroup 6 0x1fec3c6805f262e10f4228c5850b5a464204bc05f08a2025c4e3c43d120b06f44e342bf957a329c520409788a21d7c02f80970b1206f4553409780be10f404b9191057e2ada228c05f08a2064c228875f00be2fd45d48589118224145524ba980be2ea25fac05f0b1e2ea65fa8ba897fb12e45624bf5920a46425d4c43f0032469a228c75f00be2eac22845b586562ea225ec32b192d114640187890836224c2288b67097a374c6048359194e2fd476986730dd631ea25ec89310061e248c0841b087a32942da8ab317de12f42d68359194e19bc76986730cee1d8c37586671b6d16d62f686c310061c3c199852f0b6a0d6466488ff1202259449c907f0d4633e45fe4cc99d32056ca22894186562ec22dac52f0d8612e43e587891da650ac434895d0522259447688fb20fe136c2b38e9901aa16d42db86f702d23d0c4a04ca589721f2c3c48abd17ee36cc1ac86c70a5e21a447684db01b63292653c359194d114644988030836295c2f38c5d189631bc62985ed097214bc2288c2f0b5a19bc3b58cc911fe24044b2893920fe1a8c6318cf98dd6379a664cc4b08363a640ad8c3183720d3c8ed834a88a30e8c22888ef09b12fd66e98c090af234b25d5c75f00be0b1421e80970b12163c5528b6398624b6204bd191012e4b62460c5890b2a163c68048938b12163c6ce475f80be2d8c0c98b630ebe017c2cb878918d2037c1ad88c114c236a46e68c0317ea1f3444948c198d20d6c06f859703061e246d48dcd1182300c6f087cd0972271c3688cc91b792d8e02f81830b2e464421e48c18b2e1e246d48dcd18d234a43e684b901be1b3c1d191368ebf2c042cb818300be31548c8875f03260d6c06f87cb0b2e1e243ea841b16c61b1c434895d11da24cc2508bab0dd63b4c3518dd30eb617bc26d88c11b8d2eae401873d0ce62eac5be4b6390061e2420d8bf718123b4c75d86eb08b6504c5d5475f8306271c0c9841b06b6037c3e585970f1233e4363886912ba466c47688fb06561d7c6548d9f16c6511267cc7cb0f122fdc5f48bef0d864a22664c52f25092eae3c4900703de2eaa653c1ef200d317e051807698ab017c21e4a81a85634746d78dc6939b03644dd49c78882004c4e681c500ed064e51b844080bf064c6b1805f0dc21b7c4e3819315022a725ccc83b11b624e413384530d460abc24686eb0e812a06540835b0f961e2c02f81930dba1afc20d8d55173207bc62a86df19f531562cc806112ae3b4c803883b11b61bac3398c5497331b845ed4a81832630ea492c0ab267915e63e5892489bb08a460b419380be1b7c370841b138e064c56386df0dba1b8435f8dcd0af2300c694835b01be165c26e45798b2e4f04a1f419388361f2c2bc8a8106b22e642ca891900be1b7437086df138e2af45cc85791502017c35f8192985324bc464419380c2037c2ca83590f961e244b9886503252e6602f86e10dbe271c5cc86df15152e662bc8a8100be1b7c36e86e10fde1afc68e80df0b2e0d643e58789185225cc43488f123361d7a561d40512452a0602f86e115cd298617091d706d21e9c8cb831e8af3017c37086df138e106c5308a811586295c2ca87cb0af12b0e36f8c2e95031b7462e457986ba24620f2c7ab0faa51148eb857927f207949fa801a94c3017c3708ba0938f1fdc49b93f293071e9c18f49258b2a2462443c58f14c1179e36186c71731098672b862680bf017c5a640e38656321202fc0e300be09842cf88970bcd220e97b874690474c0c3a3406d8b3e225c0ba8b950afa1dec3bf895f069618b41e5806d23b5179e2cf87d50bcd1c6e3be895e8d4f1eac19145e7877a128434986270efa1e3c1de869308ee189c317877b0ede00f4737426184c2017c2cf80e30faa1a9c54084a51002179c38d88231306271c1ac81ef15861b4440084a5083617b4441891b124a24cc44386a30dd61cf43a182af04ce016c6e74ac58f124a0a540c6a704c2017c2cf80e30faa2a04401871b158727545624a818b3e33242cf88231306271c1ac81ef15861e2420d8ab11006163c76990070dd619cc526d1990e7d271e3ea89d5147d260e3ea89d514a9208e6648ac315751a9e130805f0d4e167c6648ac68d4f1a9c130805f0b3e038c41188010e363bac1958a6a90471a9c130805f0b3e038c664859f138e260c1ac866f0ec629c441149838b3e293429085250a6614bc54f8983098e33e45404a4d88363bac526858f15030cac5304a4d90061b0c3e5878912ae21a4769892112ca1bac83f8a8103de2932540cde7147129362508882938f33243378ec7284d1a9e130805f0b3e1a9c6648a508d4f098402f80e30b3e1f5440186a7149a106c8cc84a10bda1b0c4e387470ce64e5430b4a4d994e2932538d1d706d23c4a353c1750d4d220e2f686c32462185c1ce867308ee1cf43a3805b0dd60abc351888304cd271e48d8933182e08a45ca8a5680db01b453881a484c3017c07182611502167c4e3880318be37824e3cf2d10060cac1979199138e0de40df8ed891271b444494d919b220bda67cc7ad024a1462540c0e300be09841ad85970f12106c5408dc51da61bac4018cf89b8b167c4018c5f16f533e65d581ef19f2401a5d5cdc5181106360ad818c95031f2c071805f04c2037c1ad85970f122a045d586c310d2466c476832b0ebe2ec25d5c7cb01be) (q (ReplayFast.packedGroup 6 0x161c775cdad1d8f0cac64e4ec1a7c20ce275cd3e10b561f5475c8ebb0dc610fc00c80130a9a3a8275cd3e10672370c756c32b194534068b38202938b0cbc4e24339887a0f1c37185ab288a475c0b8890504861104009839707320ce47568d009d0f0aa43844dcf85c2373a0f2c55103c939be1b48e35a3ae1eb4789483b8f9a36a2132c78b10d2255c8cd883b05ee099402d92a69b931a3c9634d258aae23525fec68f11a92e563e68bfc88a712440308452926f0e64313406d8b422e5449b86e300d9315e3c787d50dc616b462b87f8993f37743668c0094cb29946ef4c578ffe378262ac58f0b0e34f25ffc77b0efe0e5c4af843f0dc618b25f8c0611c692f263d58a70950315346f04985930a34943698bfe94cb1b346014a5191fe23dc40e49fb871610fa4e3c3591805261636586cd1791218e47b88fe8eb3056ca2247058e0a1b343648bf08e0b37243688bfe8a3f0e642204193832631521a0c1290a3d079607a84ec8327017c3c8859d1502017c2ce84c10afa056c9f081e50f221f5420d83410ff61d6475c8a611d761afc36e89c70e0a29440c98b9d18ae4f041ae88628e0b1c14532832913091c164fd85930b3a13041ad870493f7327c19489fa938f1544a0148638f0e3a1a3acc3411cde017a38fcc030da237321a0c05f0b3a13042be815b27c207943c8841b068219bc35f86e10dba1d645288c2b03262e7438f93c106ba271a3acc7910b3a19bc37093e10eb20d6c1ac8a3a8eb336f49f08ac70b3a13042be815b0b261e442ce866f0dba1b8435f84c108361c16694878b1806373403081ef0eb20344275839d08aa1c1446d875512ad1d663c5819110c6219c8cd87e50eb20bda75cc6e1262d225e3ea889697330d640f78b9883cb017c0f287fb0a9a3c92737c4c12609366e0f78adc9a270a6c39f4d099a12162c2c38d129a13366c2c88d089caf466c3ae82f69baf0d646044dcf9e260d226e2c2cf196936fe3d586010f01366601d80a500ed340e625858718a534062d48cdb00360e2c23b8cf9833613aa652c34f23120d2a0f2c1e518ab017c62a843c94d329a42c385911a1531563c886df0b5219ba534cd150b16367244bc2e124a9119e3c28eb883cb1f2c02f8791083613042ce93e10afa056c33786bf0dc21b7436f81e508ce1c7c52a8c2d173e4eec2cc89c688cf079402f84c10b3a1e4433786df0dba1b8435f93e10f96106c3c58897147e2aec1ac81ef0bda3154233886928561a2c11482cf23ae29a262ac7910b3a2a0662a866e912f079402f859d0f2219bc36f86dd0dc21afc44b93e115012e66434868ba336247c17b868b0c352a062ce84c1083630246968dd303de166403085ed0e0a0e7427284eb0a9e4fe408241e59602017c0f293e11459079667c805f06b61e14260859d0afa1e4433786df0dba1b8435f815b112e1f2c20d8d01150207943c2841b17323322540c7910cde1b7c36e86e10d7e0d6c3c28a810452475c6528b9992820d6c3e589570bda329c03081ef0ce62e62652c7851a4632945e74d019a3a271c5fb4cf980be16743c8866f18aa017c2ce87910cde1b7c9f0845099930cac63f4c5589563b021a0c05f098216749f083410af91a1636e85f50d0a189a613c7971a452a263d48780938f25cc030886511ba271a1a0c6df07760d0425084eb007611da4e3c45503221a2e1ce80d109d5119e2338a890b222ac2233c5990b26344a228c4511a2a166455944518b22164c54541938326309c2cc8a4a832716442c98a44812f16742608045008213aa02fc0971ac6017c62a86df08a2064c2288c550dbe119c3fd809700be1f546648ebb08b6271c3458b63910633e24e3c7d50dbe3aec22d85850ff6271c3868441002e34024e3c7fb0e7a19cc4e3445198aa1b7c23387fb0f1a114498b49c78f1635546538bda889f1b74227464f8d2e4612233c05f0c9e1b7421e8467032524164e3824a8c9f025c62a8cc91ad2017c36f880308ce241404b864f0882006400b838b1a024e2c5b14d0186d60a941a4834d0ed62ea40bd4b638dbe092c8eb8cf916c631ec552809099f3200c3a38c97859202425b1c67316c5193e401864f095202441b582c106f1193e02f86df1006119c4828097273e1cf416086730c9e1614337876314e20cac641cc830b0e3212327c64f16c70cac64b464fa3ae375c12544678dbe2d8c327846696c70b145b14cc9812e30ea652c677194d325e3c58c87194e2e9a253c6e1094d31ee63d85870b1a2a4263dcd390b262a3a5fac2e106a12eae368893e956f4adc49142bf8b2e0afa552c5ad238929062c485951a05025e04b805f0dbe10f251bcc7f1b7e348a3afc359128106261958ca8812f017c04b81890ebe1fec3c68ac7175210f20c4c75f012e06240de8ac68313025c3af805f175606243c78a37087e200c5d48ac6938f17ec8ad4189a302106c0c48803138d1836306912a938f271c3c48da91b9a31a46018de11b7a2b1c3e684b906b21b442979135175225cc3b188f11206136c88580db1b1e4b5c50541899a2e271c6d48dcd18d2300c6f08dbd1a521f3425c83590a5e06224e3c5890b1e36620c4c3a31589025e04b875f00be2adc0c989c70ff61e3421e8ba90312116c33742bf8b12163c552418988362af43fd8a570f12224c52082bf06b219cc0c48ed297531f548994ab7812e) (ReplayFast.packedGroup 6 0x46145ce51a79d3230bc2108c68929312e44a45191834a028c03d4f7f824a3dfa69ece991a5a10846f04d39897244723a5cd3d19f634fc6b184210e9533c667885910b0e33ba678ccf10b1634e2687ccd512be18a267cc78f0bea47ca41dc7cb10752fb667c86c50d8e2f0a5e2cbed0d8a1b1c5e24bed9a1e1b4c5f64fd9a77a1b043638bd89a7b1f343e58d3c92c31e143cb85ef12c24dd25ffc6cd08cd204e5ff8cd50b5a1b8c1de862d102601c402081a497ff05d47ec85ad0dc6004c03883cb17fd3f668b28fd9077a46428cacd4b0a6a27928c8c6e30c5a4bec10182e7069145962fd85f922693f661ba8eb899b30cac58b4cd58efa17ec6524caf8f2e318a451c58f1145311e2c48cd4984b3cb41a4424383d2090c048405f80be0aca4d4c32b1351302e3cd87971959301e1b485d582560c720cdc3c10335147e2d98da50baa108448988f70a3d2bee4e185b319b1147e61f89b71816147c399c4bb103915ae2f786ed0d4914f63e687cb188d147e62385b3187d066e2d5819b09824f84272853b0b95066e0cd82db03cb040417d419b833616ac0f2852109ca1dec34a87330fde189a0f2c19b0b560794339854d0e6613943f7916483cb07942d5819b1fb2314c262853d0a9a1a5488044c5989616cc621419b8b5624140f2819b02022c020cdc5ab09d61dfc17d819a867332940d28011037201ea0cdc1e5232216ac276819b18a630942908afd15f62bcc5768c0715e1066e2d586e3098a066c313862f0efa17e42b5419b9d7216ac2628caf09ca3b0408080ff0dc6101c23684770672147c0cd87af1e1649dc1014caf8dc616ac3bd877f09863c2c2b5c95f03362ffa262c6e303ca16ac27684eb0a4212d43bd877f098613147608f0b0c4e257c339840702b611b420d913918de340c6578963189623f42b551918b561b7434986270ef617ec2fc84eb01da03fc00d51858da630aa612c5910b0e30928b1cf2d069544d6796801b226705c46524f3997ce270c5ef4f2d85ce0ba400d4c078922301a64fc7cd0f96369a603c4211b492ffe220847497cb257447d911c83cb16ac0f284c127c205d42c085cb27ba0f1c5cbc38b0875271619589c48a7b17142d58fd9079a0ee42e284bf0b56458c29e84e701da006c3c787d505ce17ec3c04a658aa24532399c54d0d2a4f6a0f2cbff03ca1ef450783c70e65283e50786c50d8e2f3a507cc030da634a23deca650d8e1b0460341e596e60f0450787bd14d22e5c6d681e513ee29841948c9c83cb16ac0f24b978f1616ac5cb852109ca13b425f80f501fe2f9464f835917c214ac4da4c9f8a42139425f877b096a1f344ae88fb1dca327c6ca911d2222056c8c686950c553b962d9852b2262276a5f2cd8f0a56282a5cbc5ab172e2f941ac8c031812301c5e78fd9092210846d28be097cb2e5c3e6878b0b56255c4b98939122a2f946b68c9f08423cb47ec8d9325be3b946c44f2d9bc6365496f91691bb628445e48329196935b63e685b32579327e6968fd919fd2f966f08ddf1a523f642488d8f0b6617525cbc7cd0f1616ac3ea86dd22862e5c6968de112ba108447d910b1b2a241625f93dc8f7b283c5ff82ed0b561f5437184750f7a24145cbc3591d763022482c5870f9a1b8c2d5847500e21e2c3ea87e512e6226448a91850b663aec6ca9135120a3ce47858cb501a207ac5cb47bd80e23ae437185ab0f7a36b2507c3c117ca327c7968d6d14d2283c1ac8c0717d22f3c24884211b4a2f848b48f25865e26d26d2c5b319b2442a507cc9f0f961e2c4348965141e36ac9ba8da317923b1a507cc9f0f963694792842122661e2c3d88a0f09224852792ccff22d20cbc4ed4da58f961e2c4ae88fb0b66270c25d913102b60caca228c7e9adb2ffc2d586e308ea01c46b68359120a25026b6c6e317fe16ac23a8f2d1b4a01c45f287cb0f160bb4434897312ca24548c28f250b6635b2792c0710dc6327c3d887d5226a24147858627141e19cc9ba84670f363c926d2c0710dc6161c6b6c9051d8d327e2d585210a5214d427284ed097e03d44f74be58782456c4d04985930a1b1436386c1179527d64fa91691ad92f8e5f18da50d8e2f925f1c6c10d9a2f8a602cc9f0d8e1b046024bcda3221b143638bcca32330043698d26988b45a46225189865227d23ded1350f7a3c2c0cd8812a30b16ac371919508ea12342ea852109ca13b43bd877f0336257c785515b8b5603d42a784ec9a0b51148eb815b232e270c9ef87ad0f56360a67ccbe30da63412399c6dd0b561e3c3ea919508ea1ccc313862f0ef61df467c895ea2871b744ea513786d24f7a89ac5ab0ef617ec2fc8e9309d51c6e313871b0c5d24162d5944523ae066c48284eb048644423dec4ed09d61ef48b25133a88a475c0ad82290e953f6625f853d09c93cb62d58f138f1e1b743374eeb87821a125ffc5c905da2ffa760c6e3250d3ae63c786e317512ffe9f08bff1d724f84604833912813ae69f08eb917ff10f42d5878f0faa1b8c1e3851f0ff2189c3de8eb109ca13b423b819b17fd3ae65c48eb91d821b1c1ac93e10f961e2c20d8f1312ae1f944ae8939113223ec796910b1dd53cb69f081930836283c96f843d0faa1b8c1e3851f0c5a07ac79282cf05ee0cac0688f391b293c963c78c95195a12fc3d48cdb1a01283e6598de31b260cb48b48a0e9e27)))) (q (q (ReplayFast.packedGroup 6 0x240649d886889bb10841d19385188e23bc0ad893909ba0d3a409c787194d1e9655a8d16872b0e541f245478f0e401a29ec5c90a310e7e62189bb181e131440e419b85524cfa06ac627008a080a036c0d502ea24041cf853d120203540cd806d073e05d466a85a10f1e1f542e587a50a8e131c3c0858105d2204a480c0d50f8f05d438d47c18dc6322a28fc4c9227107b6064812c81c3106c8ea40d596e603843d880d514a2147c07087b101aa066c5c48b67169a1ef43719287077a07b429784b90b0e1b8c2d682db0f8211b42468b850cf21bb44f089510e451f06297841b1b962e120f6c4b90b0e0b6c31c916503da18b447f895f03f2056c89a89c31d32364c20d875f89920f741cd451f971203843d880d505b61e3c28f86930dba343c4f5866e8a3f2d9c0cd88c101c21ec406a8b4d171a2cec29784210922372c6d28a3705b61e3c3ea8b5d140e2e120f6c52f13c1067616d91a081c306745b6819d18ae06746f08da90d2a038428f81ed18d1147e34a819b18aa03843af8c2b186a319424887ff14c246e441989b7187e14c428f475f8d2a066c62a82db236e358c6948ddf1416124429887ff10660be46c7895f02b62bea0cecb6716e6067475c87ff171d06760ce8b8e8217042c94a419d81c2066c34a87ff14c246e4419819d098a30ec25c8c2f1886303c4dd842113ad06763ff85870faa0b6c3e082f905f61f1c3d1895f01a214840ad819d2286201c47f890111da24e4949875e94a31a4c0f64a3785b618e48b241ed85b618e48b286dd03da0eac314817125e9283e2648780940f1ea489d878093d7067417d49e191da042c26d471b85b6257c458463981fa0ce610082fc8217034417d40e183360bb4070871b0ffe3ae431c81750b42306c6528339002200548dc810a902710ec009810b232118e631c835903360bb407087ff0e362dcc41991b910262f6a4ebca512215204e9b28be917c22ec476689b48c73066c17680e10ffe3ae4460871b16e6275c50789e10c7220ec3c5886911da24fc488895d11e61ffc75c93651b52204c3e349e182b61e2c41d895d11f61ffc4198da91386363a4ebc83b13ae066c17680e10ffe3ae4460871b16e61e2c362895d11f620cc5b3842122162d724ebc19b05da03843ff8eb911821c6c3ff8eb91a521ffc75c92c710764d9450789d706b22f3a4ebccfb1a161e2c25c8a36929b1bb46914927a32200fc0d248138a4220cc2ab8813124e12e426d80db13d6281c2d993e6924f322469889e110b312ec2d9881c902733d463e8cfd1d9a275a403c9c319fe34e469b475f99f634fc6ae8d6708424b7a3a5c3c50c551926324892712991c6e34a839e8c731b743fd86911a1e1dcc3e045b78dda36da29ec6950dc60ef438d43a5877a11b21cfc0e118de03540ba80e1288a0b560da8ce881c3204c0cd80d501c201b42d882d51b86375c0e8878b130a35a42c78de31a5a12442ec42d5833603540ba806d0b62511440980e105aa1d7c0ba94450f1626140cd8d7b0b1e14bc1cf87cb25790e7e0ba944685ab03540ba94451d5907463e58de081c305d40f6406d82ea1684036857e81ab035462580d501c231ba0ccc5f51dd9038640980d503363134629853d118231a42db852f01c230bc2108c6d092236946218dcb18c60f843d485f50d1219b474393fe81c314bc25c81830f1e1b74349866f03322bb42108c0f03da1e6c0ad91a7188e23fc1ce83a5073e23b40e8832d09b60b5c16a863901c116de0cd8c3a87571b7480a422b81b64a520f6c6930dba343c38d82e705d24b4a0e8c71b0c4e056c2f4919f223906660cc944481ab204c06a8dad1bae066c4608c9f03a20eac6f0852109721e2c5e689731206370c2918d3d02b607b469691311b8a16c46ca822b196907b664f8bcd12e6240c69e815b05c20d3c1148d2d097210848988daf0b6207b46ca43ab83a2066c460878b193e2f344b988f10972136c06d80d1172a0e744818de11b8634f40ad8b9d059a0b8469684212262442c2d88d95196a28442a2822ba12207b67618dda83a3066c6b440d5902603540e8835917d107465af81d11d8e066c46081ed096e39bc6b741ed97da14bc3c5883b12e623c426d80db036a27da0e8c19b167d03560cd881311821d2c5e281d101a9075640388b9075507461ac894106b214bc25c944502b6300c5e7939b223903565e2819b118203520b4c5f50c55035629784b90f9a1e2c0c183331e122e944b9895d10d20cac5ca8cc911e2240c1ce83a5073e136c06880db01aa46140ad8b9d059a272c5d88cb1084244c488585b10b6e32540b4854510b23b0c4078c0b03da17cc11581d103a9461625c911d19613c262978f09141e0b8425c87cd0f1625cc5ca88f112060e7426d80d1173a056c74c844524293c2650782e10a5e12e43e6878b12e62e544788903073a136c06880db173a056c4e189db1e1233fa776c3e127fd2f165e2835917dd3b0e66a868907c21ea43368515232e4fb25e2cead033623043e6878b178a25cc4818dbd097251140ad911d1a292eb63d58bac99e31b747614bd78dba18ba5d6c3e10cd91d2e0cd8d7b03362f5c4608bdb06b251140ad8eed0e9523064608cf0974b0cac5d286d30d8a2eb25d2cc7d0d8e2e925ebd1850da61b145eb518599ea1b1c5e04b9d99aa257c652862d00221fdc8c8493d927a) (q (ReplayFast.packedGroup 6 0x46844ff8bcd065a328a27ec10b05ae31440f280f0821713f440787590a6a14a44fa88930b0e042c4038be122d226d2403c78713791d6640384fd93ea224c407806d021613f48b489a089fb16ac3c884fd1806161c3e6878706b20cac4b989031b1e270c3ac8cb095f726b41968ba693530cbc4d4480793ea203c40382d702162bec8b4832f1cde4e8257dc1b513ea224c4078f250d861e1c1ac8b5d0b0e35b24fac1b50af22bec4038ce9101d271e196898c937b1edc6534893912639bc4078807137a08ac76349bd84562bca449c10b1126203c4de85291add26f6403880f0216224c03687910b5613f46258be91b5235bc0f7879912320cac33b8c9d1792368a47dc5290a5e2f42407c80705ae03c44078e6f22d232d4508832918dd203e47d82d7174a201c407944502b6161c3e687871b2a31bc4de8c08901f23ec16b88070af2271c637815b1b2a161c2ad8ba50976203a4e3c55b12be0d3c2e28d9518de302465a91970b6607bc0989085060e409247dc0f105ae201c47d822b1892271c7378c9a938f13bc19489f4845705d44af8ca5069e465c11548fb85ae03c46d68893898226da403c1e5021513f635f866f0e0913763618918874f0cb44ca42658d1a0e9a085c0f10f0a01b45a6858f0a5e0994085889310761c7c1b484dd1b52271c49f895d12c623ec83f8d0489bb1c7ca22815b23ae465c1b4852f0b1e13745f484b91cde0c7489b8be102221e5440344dd8e3e51140ad91d7232e0da4297858f0f0a017c6538c4b097239bc18e9137098a310c088879509f9017e3c2867b10762d9c5808b8d097213741ac8b3b12ba2e542d688fb073a017a449c10b1125272e1958c68913325045d0489382ea5114078871f99b22c02085c06d04ca2d3407887c702150996361871e82172f348d0810b1962090e1968a0a82172f348d0852f04ca090c45881eb25322464491879b11e2042c4e54265979a1e4c297867b04ca137459d8893171909968d0824393ee0cb464e405f8dbe128402f846d0b62106c2b340f185ae01b46e982d71b860b5c0788c08845705d41a781e70372090a078cb9d0e36099416b8ba505c20b343bf858f0f0e07446378de104560d640f781750b4216043f28901113234b417b80f101b64e82132cb9d0e360b5c5d282650455306e36f8de68457163c3c381d118de36b41ac886911da08ac0da8a1084cb163c5d281d102ea1684a22834f045231bc65a835904c9303e1f0840e98031eb48e34bed85ae370a5e6c2db234215e457d4ba58da21b0c6004b9d85ae35a257dd1d706d2465c6e787ad180d224e401889281c739bc0714a65813e1c64145924493cf19dc5b5480f993e1e1c40785ed1802369c4dec359146d203e40783591e7226f45d7480f90d225cc40789031386326a4dec80f11fd24063c387cb120124663dc912525312346299852513cd224e36f8ba8900f16cc27e456983de2b9a27ec4fd0ad10e860368db285af0b5c0368db307420b5c5b647a38f962462399c08d121216ea1d3c3e10cd50e868d883a10bda1b0c3e582d714c21c6c3c38d9d17de328c62983a706b221a42db8807065227fa2dbc8931a9515e600a9132874f328c6bc88d118a50e860ba87ff179903c62d08175085e03c4796439f8b6e370216bd1b1173a298403682d70e360e7c41d8d811b3e37345fb8c5d195212ec2d985870d8e1e2c167893f212223d46e3881d0f46280c57d92c31aa909960f782cf04c90b5e16b8787173a29843ff878d00da1f541cf883b074216ac98b86bf100e1ccc4f58a69127e21a447a8579137a201c3c687ff0b564c5c35f87870bda0e9c25d8ee51ad915e66d485ed0af11cce3998587193a0ca44fb473390761e1c49f873311ea36a44decd8f1962216450548078b562e92399c5ed0f0e1ffc49f895710d223d44908579074e12ec2d98733101e2ec44e58ca70ce62992399c81d176232cc0f79239137a32b21d3cbe1074e32522bccbe9193a0e9e0f782cf1a9a1dc434543a190761e1c53087d5084e0e844f587a50e661e1c213886912ba23ec2f683a7128e201c25c857915f644c467f45798b66158c5f0857919fd0e86213883b0f0e1c141d087339b52363c6b185b315f50e863c38427127e23d443485ed07420e9c0da873295f7148c95e49479a6e323c468c4bb101d1cce4768733097208ac4f789cb101f0b3c3d089468e6734dc647873313c9109e2c785871a7d0e862f6878710d223b41d083a70b662f8457d8ca6874f35bc64e8d3f059e1e8462c43a1874216cc4f7822b1a6d0e866b78d3f26b627da1cfc9b70efe05d461842d78f0e2e74530871b2782310c6348c0f0d860b5c6258d03097624fc47a81b5073d0b5e62187a118d217b436193c10f0e156c0ba89b7096a1dfc260834f194a30ec11481c90b1e148c562942b12ba44ac1d183a1074e24cc16b89d7101e12144688426979b06e4048836b283a0d325e2cbf706b231725cec71b17392e9696187710aa12e765738359160127ae2d689ea95f719cc8dc471b85b61c6c0ca82fa938f271c63449198842246255ac5870a5649c488547058e0a1b0436386c317e529466d589c31b2528de89689c2940f163c641455181ea154427349eb8dbe27524ebc5ed0d4926de2e58eee81e303c403881a492a3163c2c38d3a90c70eec8ad44fd90c613f249dd3190d45) (ReplayFast.packedGroup 6 0x11be23887f708dd25e63228979269d375e01b91ba97571e1c5d54dcd87c2151420b4dc58f0e45526d7c2c31b4f0af40484d718b1621a26b6c2df05f534ae2c684b901b2136c8d591c29047208c39e4d279a5637743658d269a571b043628d2a9ad70a0413f82bd04a135564ca832f15dd354640091609a9b049c1914d3d93d62e6269ccd8f1b7a16cc6d44d1782420c8a687c7710ee6033a684c0a100f534162fc83b90c4d340e3be876f064133f6330878093ab0f344ea4ce98bf607dc3144ce58bf60b1a66cc01b02e2458a66ac4c90735283e3d68a0e869b4edc1a64b9d84022e72667c2031993075c6004cc385b247d2656c6fd18b21d0a62bc5c322f9212642b8c57109126de3ea89b6994f1f3c3e58ce6993f161c6d24c9b8f9a1f3c6674c8b8df61ada644c7a919c90b1e36e82c6938b27146a585951a29320e2c78b4c98df1f4c6374c7d98fa42847e0825d211131f663e825504be3efa63ecfbd04b2421a637c9eb18b931962c785da903b05cc40e4c5d898e4c2a62cc299053e1ada501c5f70c52280c022862698af482c573825910a10196015806498ab076412740d58efa076c06a4c4d9ebe050409b8f6a988f005474b4c458716006a61fcc33160130d605b811898670cbc4d34c319816119a615c87900b9305e1cb8438981b1dfc17d4c0982560c8a5efc77b0c59147e3c78bdf0f1e2e6428f4c078f1631325f6c4d101860bea5f3c12518023c8c5f2c2a704412f86155870c974b2e946044bdf85b24c2a5e8c42f08d92f363638b8897931b4c59d4b9da27227e45ce4bc58f5627ac3c045b78dba093c57d8ef2884f109c2db4baf86462e9e0648780974b37841168cec973b03ac17d4b998f5a33925cad2ad0c512bee35d86fd049128de314877d0bf217ec17e8a0781d6006a501c5f70d764bec31449f985ba0b7c00d49d5877227524f5c2e313d513fe27f878093eb2fbc5f485b317c127ae172801a93d30aa411049d582024b8417e82dd003527162c7859119f526f63d684cb05ca1e024dbc5a71de926ce03a92b2935f049418e40f381e60bfa4d6c77f063d26a64fb85b313dd26863d389a081830304061878093430b9418f41b3836602424a3c5ad1ced240e2d0857a91eb27ac4ea85a1087122560e7815e903b133c2be434d8f2e3622035c2410db601ac76c834d01220af40cb827c900f1b6c3e885a71d3901ae03582c304f91ff63fe85250a6626ba3fecbd10a5a26b222ec45d0ff11f1e094851a8f671e646c9468b8ee646b22bcc4b9096e35aa1d0c32b15dd0b5e1f08541082907963d58668831306f402f41758ffa4ae2078d20d247101b64fc852d1ae1017e02f83a100da017c0788dcc821705d4a2240f180be01b408580f105c20b6c0c4410b83ca0da471a81e523ae465c16b8579226e1dc42d5810b180d07960f2806d01e2017c0c441e583ca0b5a16ac52905a90b5e02f806d05ae163c6aa42d785ae39bc34547a1998630ca16bc0f10f0a017c03682d70d162f34a22815b0f962fdc6c08d9f178a1b1c51b468b80be01b4078818900da017c07891a10b6b32a41968a0285af01b402f80f102ea51143e381898312317216ac53513d103fe3cc8d8081e301b402f82d71ba5017e07f805f05ae03c46e1405f81e2017c1708eac81ff03c402f82db18a503c602f80f101fe0b541708d5085ab03c416b8de0821703d495840ff80be03c416d8c6881e3017c17082cd0efe03c42da810b05aa1a2c07f916913511a2e16a810b01e2017c17082cd128217b436187cb0f0e0d641958a07194e1ecc763912b0972323a085c5b501e2017c17082cd0efe05d42d085810d16042c06887a122d216844d481ef06b20bdc44a892124620e749ee47a185c20b6c8b48ce88d17017c2da92350b6203c416a868b0a6a14bc0da89e48d1705d42d0877f0b02106c17081b503721a2c3d085d70b1e2bea3d0c911126a305c1148ed906991a2e36187cb0f0e0d6495e858f06560cbc4df45b581e2017c17082db059a1dfc4db82d50b6a226407fc5ab0bda1b0c3e580ff0b0e3b1a2dac2d500be1dfc4db80f105c20b344a085ed0d861f2c3c383591d8e161c65388690f6644ac25c894685ab017c16d82e105aa03c227ec52917c103fe3c38b9881e316d407f84fd01e2017c17082cd0efe0b5c60485ab0bda1b0c3e5878703de0d6434588690b0e31122dac05f05b60b5c63740ff89fa03c42d5805f05ce1dfc0ba8581021603fc2d5853b1d4113f62f687cb00be0b84166877f0f0e0b5c4db84fd175e2f7c5f387a10b6612ec4ac88f5103a06d44d944fd85ae1e1c02f82cd05b60b843e585ed01e21dfc4db84fd0b561b0c17482e703de0d6434588690b56161c6848c9b19b6006c1da84eb01ea462227ecc0d18821e8462485b30976256447a881d036a26e2085c5ab09d6069423293fa80bf201c737805f100e45a42da810b138a13f2403c5b509fa042c40391d7232e15e40da8c06900f06d44e245b582162fb225ec7cb0b162f92159c7a90f0208ae2ff93a481c71b7c1dd82b280bf042c6de822b00be03c427e810b1206038c25e8589100e16d225ece6f097916d673785b480bf268436180f109fa0bb408587871a962fbc2db805f194d2686078810b02ea511475684fc92072d042928d78912736fc00d480f8a66266a3acc52d13fd13f627e810b18a6))) (q (ReplayFast.packedGroup 6 0x135c05083fd1c1e0fc477d87690ec6145409987ed0fe6209441388d3241e409477f90151d1200b4720845f225a01e49e39199007a48141bc402d81721e3c3c98185005a4bb474f8253040902860a28a9f13ce35a43d0812511f2135c29081b5029a06fc09987ed0fe6388c010853718b602847268095009a20944698f1b23321cfc4ddcee706f123e63c6879116961e446bd87910f262bba29bc9e7028a35a454f87a1029a388c0108521036a04cc3c984171e4e143c04e8f3b009a174441588f9266214da3d0c0d10a4206d40df87670ec61fb43f9876902b2146c992809107da0fcc1fc89bb22c237d478384d71d4e0af491a83792762476c35b93a30f4148d678387f50f221fcc23b8e4d089a2cb2753c78f0f221e4c10292351d4d4c963b592251e092a7e0a281b5187a35a454f852f15413bf62bb85c69b3702dc08d4d69838605126a9c23906912da66cd8b68986709c410249bb87f20fcc7934145828a26ec3c68a1093771e4c61989ba957709048eb47a18f1a1e446b487910f422aec6a547a18f1e1e443c987a095771e443c98c3b153a359c64785930d920bcc1958d5309ae45b455d4d538f1a1e446a98d6088d33bf402840a1882a105c05084690709316e1f383f11e0d2aee3c7878d0f26316c06f8aba9e373c1c20b8f11016212cc81284591e3530d60d68c3495431e343c98c410f1a1e4469a80df1541354e3c7878d0f221e0c8038d52a2c31fb43f99160a5d71e343c887931872278c06b8a9a941b2a6c06d8a54940b1e3c3c68a0501b6283433a8a009aa31bfc3344c618d9e4baa4f3c6730f1e1e343f989e7187a31845ad8b530a5e19ec5a88b59038212ac6a84c618f1a1e444cb8b3d0a662d6a4f3c6730a421e3c99293750a5e14cc9cd89e7133a19ec33b89a318c2267a9cdd3250ce61e3c3c687932736037c8d18af718c219dc57c539b8ce61e3c512867b0cee28a46308a26a6632bd406f8a2293cf06dc339878f16d24cc44f353758a424c943c6879315fe036c06f89a5036a28aa9b5c4af0e8d4cc63b3876307c2199c998866ca637036c5064c618ec61d9c1f086670fda1fcc98d4a058f1a1e4c50280db18c14d6e339878f0ece1d8c3c6928707c23734333866d00ae4d4e1548090a67b1bfc92f53338dfe1cfa998c2a90365028605380a1082d4c96339878f0ece1d8c3f6878d0f221fcc5a18b4b0cf619dc5a48b4507c2199c98dc6ff012212bc3a380ab082d30f63c88b3c875300bc1d44a9f8f221e4c54f8c3d01be34ba4d4c9a913fd4c663d58326a6171b6c2fe86b6a60b09041238206a607106c7404e5b8f22396a0f0c2a723c6087c0f082f8a5fb0e5c2b98440a5f7030400d52f9821e3a5280dd01b286119c63c0867123960a9c187821ea5ef1f3c23352f585ba0be2970c6e503fa4df296fc6e50c514b662d483c709c934f669e801aa5af131c60b5079834e06ac83c508b85220a34142908aa17711ec23f90ba856b0ad498f52d5897e4b463d681250a354b1e3c887d30b3a1fe2684c7f704f900ce0198d08a58730ac1c5805c98f717f463d52c18dc618ba95ec0bf018615f295cc5ab09d54ade152925ea5670a4c10a52b1842a49b49e452ad885e0e6a4d6c77113594a9e0eb8315054e087a94cc48927ed4a561528250a52716a427652899f2e3e3c7cc848903960df44bc528796ea2dec5c5867517052dd69438b790cf22dd2943c6770cf62e02680c0371a014a0e1558708a4ef194c11042b5a63a0ad293ac54927710e3e7c98f8d071e3e4243ecf951f123e2c7c7887d1f21493e14282ba9e130c1c784523b806e082410186e50c4d48d617a8aeea463077c150821ea41b478401b808f00b1482e062812aa3f30e441f251f5840a05fc8f9c2d900820bea8eac63726a221dc498867ca38f4e3c93e862c9f7f1b5c7df51c58dc209ea8e1c4331d2946de05e812ca36b3b64a0e8eb4a35f1ea41f08670a21316cc88451ab88f2125a8d3c9f90036039c17d4cc985b233245f3519f8cf61b248c8c787235e1d443a78ef6a31303ec2a784e8a30b04048d9517d8ef64c942c04cc38f26330a8b2c7d10db23aea8adc77305f145561b68378a29f16a423b51458bfa19a28a1c4350af544d6151836e8c2f0d5c49f446b8bda248449c846b0c2d44ce3e9936aa13b42743515131808a3112896c45f228944763e783572429428614393cca12342345c38b378d962cda846c6c10d8a2ce2122c2450472017a0d1c1a30ff120a604f8828a1130c1c71c5087890e3872842c47b09ea387283fc0ad012140be1508090a04b120496a41e7849a09240f386b4a02b031493543a986fa135c1d44fc18d62502a7dfc5f70d6d3dae2ce93a69ebf0f0437292be9e7312240e589789e171ac421d4f09860a423277ac3c107553bbe1828303205d3bb62cb84de9d8f153c76349d78efa1dbc191482190421ee2235c9d703d608a413d427788d609da772c6e110060b1439f4ecd8aae46f275ec6db1d793b1e1e08e6e9d870f0495f4eb98cde0dba756c66313d13a868d982089bd7161c93a4c8b851637aa3b2c3070ec931ee36a8c8a928f01d44a345518b5615424ebc6c313ad038e2d480e2857f0afc63d474d8d621d3274cc6e31e153a5e36c92fc98af166c62b481d8b422072674c6e519d139be2ce914e9c6b02f49984de7803248ea238c7cb2121) (q (ReplayFast.packedGroup 6 0xfb47a249438cb20e2c1df83bb07c2235c5e280c90ae6134246bc1312656031c32f46339f1204f431941bb91ae3e540d481ad1f163e2480a81bb2731235e7178e2b10d51aa623d88d71286233493788df07aa20a41bd800b06fa110c3548f9691af0a2c38c809f08f61bcc34d88d707aa49bc47188290936110c2e7843b2732005c7c581a9034e3e547c482a7062a024446dc1bf0251235e7178e2b06f60df421d84411f2e167c23185771f1606a44358f948d53388c7d1828b0e3211ec9a0843b0aee15cc34d8f8b1cd606a40d38f8d1f2a3e243548f8f0c8a1bcc70a82128d531c6404f831518ea48c47c8438785161c6404f847b26c64abc47388b509361bd42c8838306fa0e1c04f847b1c5238b4362845511ae236c49989570d52095c9224e23991618d4145871908f6222446686f69c3f4d0c0274e1b839e0fe49a78f989c2f19141be848907b5384623f809d0e32393c0294ccd8f963332707c2f9236638260208106979f1b443678bce8a0f141c28691ca84bb382412e82551f5538267d38259204525b64c489e4871f0e3c7f28f9104be3f721c7ca9312da3e4c04d838e9bff144c3c04dfb93d63c8a6fac7ad0a3133363e687cf199937c69178ffc889337c480084491f3937c622684451f3525d604e89751ad135ee3c7879303ae08224e7c045079d238604a89ce901b11146b4869f101a23826b4c445235532b614a869c994304840ac4c5b813a126c9a5804c98b31bec8a24c5180120f4a4e6ceef20a926264c489cd14ad035606a820498931df4357939c8acf12e476e85669883032c0bc4c3d8daa316437e873e986711842b69340985b0ef49604c258922176a451c3a311452e7e25b852509b52bfe25c80d909b52ac61e089049543168c2a48f18953f0e74482493b88421b1449d856695370a3c9244a9384ba09647ef4a098f0e3b4a502c7730efa199a22bc06108ad28062ab87a70f89279e401913e8feb1fd44b6c96d1e8e09547a5496d84b209747b849318d0224c443b48f99f1a18447cb459b8b96166c2c048e992da3b8c98847f59e923dbc12f8f768fe71b8c313412381d2048c29f81588fdb1f2c3628599127d1e0e00b84cd02f23a523b4ca9b0b1e2ac23b1c5930b1e2a4a38ec537047a309229bc01b02ee458a215c6e5079a3282158c24126be065e13f80a500f1060e2fd81f71d3105164588f3d00824c12050c78f0f2630ca032c6c911d100b6016878d0f221e4c050853700ca051447c871d03061e0c61c89b9026e050406c8a55032e3c842068e16832f1fb43c68793037a31442498491032e386c054876306f1065e3c68793185a1fd43f9876907ea10342008e091bf63844707937708ee140c1be8b9f032e387c1588dff0afa10ac62447838a6e1c744f381b9037a02843f6837900ca0bd417986730f1e1d9c3c687910f061fcc50289e3140227f42c79007141202448ed82ab0d6d28163c6879101b62d2a4f3c78d25d6036c06f89868e3b23e429b878d0f22279c38e8d6501be06d4564471d828a151401680a10fda3c8476f87190e3a3cda3b1cf211dbe1c643b148f98a6e279c29b878d0f222d2c06f80db0fda02843f987430a6e1e3447c89870fda0de40dc8ee691f31fb405087f30e861fb438ec37908bf06fc77341458f1a14dc3c981451881019629b878d0f221e4c0328d3508be3102032c7ed01421fcc3a3878f0f1a019447c871d1b9a4a1a38ec8f90a6e0284016878f0f1a1e443c981830e3a3b6c7048021028226e450089e30cea281473a83e11da91c763c687910f261c8438e8f211be2385c2a081411372278c4fe858f153d23e629b80a1005a1fb405488f91e423b6c2a281830e2e0de47738f2a953f1e343c8878305e648544fe80db1a9123e69ad85370142060c39087151dd202a405087ed1375060e3c687910f2631ac98d8d6480cb14dc0168f2f1e4e15142a088f901520fdc2018f111e0e0df423d83d3038e230c0c1928d00ca050c72648f98f1a388c0a089a48f434c7464547639dce3cda29bc7a10ec6151429b47638f4206d40df80a1005a034429b939b153e3cbc1958763024a23e406f8a168ec71d8c3b491be953f3b7c79087ed06f21fcc3c98ee71e6e1d0c38c8afc94bf449491c47a18f2630fa050c02d0ec61dac05780a10a6e1e8452f854506e22a7ca1a8641063d2a7e3d08a9f005a028429b8a5f0f1a15145084a9f8f1a1e4406d832f1695297e79780af0f1e1e348b08a5f250d1e8629b80a1005a1e8252fc7670ec60f8418686668f431e844f3c78d0f262bfa3d0c793187e02bc3c7878d0f2615147979161234514de3c9814515e1117e06d845e828b30f40a280df132e06d450f445f8f1a27b40da8aa081430dc4050845f026600b43c787930a6e053c0a68e1b0f420bd47528c3d040a037c129827125da39223d0c79315e114de3c98af10ed61d8c190845f0f1a1e445ad832b1902037c0da8a5e88bf265c0a2cc3d0f26036c57840a1815e117a016c145153e06fc050802d08bf117c3c787670f1a024429b91990c820c348d786988a6f1e3c3b387630fda1e343f983791dce0a9c3a1941888bf1e3c3b387ed0f1a1fcc1f0869901224664656837917c21d0a016c0a1028a2a7c4f38d690f42049447c84d7029a04cc1fe8e0f0042014429089e7028a35a454f87a1024a06d40df814d11f2) (ReplayFast.packedGroup 6 0x214099830112f63e942428df31f3525ee31892b70cc63e447c7897b0e890c46042808908f611e423e847f1f323e6c7d08fa523f20c341888f929be70c0409981251be63e8471fc5e30b9537ce042808b0916121c7d28f9923f20fcc318866307ce3d147c78f97262a47b410a4c75824a0214044922d015e11ec23c847d08fe3e4c7cc8f9b1f423e9418891f898a3021404584891f4a02441528f91039e25ec1084c29871a480a492ce2f1c564c7c0258f8d003a075c012801b071a3e5a204c133028e4c047cf43f78152100c7cb83f708123e647ce837d08f610347d18c2901220a0c15282a91f223e3c0e7863b265916e61418285050e0a2c7c88f8f1f4a077c93b4387870e126a0f1c1d71f1a16e40ef83f91f46078c1f6862b11f21904462cf911f1a3e4c13c825515bd16e60f181df1f2207ac0558f9304f209541fc83ed1f4618ac47c8ade801316e47c7813f0012231c4659173105e046c08e8001010206b40258f951e8a0a9c054823120fe3b9c7d18c291f3900262dc8f8f027e23147a2809b263e2094914811b023a002404483d2918b231411886a91f4523167ce88c509123e941548c74918b38741ff8f968b7304fc143830703964f149d7887310ee45cc4658c5102350f461188f8f081a10147cf8f97050e04fc183840b1f3a421446388c922e6480408d8007042108c615781a51f4a02a415486531c9608841128953081a3e4400882e31f1a09e47cf8059244209547c484f515b23b9c78241a59cbe1bac0d28f8907a23e4c2dc8133118a3e3c1458489015210147cb8e1d1186231c93f9173124a0c0418292311f2a3e4415391e3043e3e340e482551be608c2492c11d035a47dc7ca48c5851612243228307042a21cc43b91731196231408d43d19cbe12242028f971c3a231c8b983d1026624941828e40924b04740d68e4087a310147cb84891cbe10347cf8e1d118e45cc2128f8d07a2249418083711f2a04fc0d6811c87a30f4494445b98152016405484051f2e397c2448013006e3e342dc8f8f081638747ce88c324de1c6404f927f11c6125c2218449087640bc414c69b23d23e422dcce170c8a23249009350834b387c7d2814d080a3e5c1be8e3f1cbe12247178e2b07a6231c4648909240206947c9840d084a157c7cf8f8d06021eb41b88f95052e4f147c78313271e1e042848fa10362491a0d2cfa50912397c054814d080a3e5c1be83d324de238c24685b90e32027c4148f9f093611242e785d1038e3e842e493990ada069272fc4ef1cbe38fc7c44e5f89ea397a71fc0a9029a38fc0954e5f881a3e7a726c09d009d30a63548f9f08063e5c1be81571f4a388c38a8f93084a30a2354c6a907a21484339848d081d1aa605480391cbe1aa4726847b1cd5397e01c847b1f4a18d472f8e6b87b213d49108f889cbf1c5431a88c91c9f24bc72f4e4d8c7639269a98f8e8d5302a446492010d5139061b88f949c0f027c390849a8d53024414182a505523e447c781cf0c76084a2dcce23081a3e8a1c3c48912b6223c1ec83871f3616e43548fa0985318d447c91e7185219f2495d36323fa10dc005842c8d03102c7d187170c8a12242048f9f0f6e1a0449588d322f2381a70fc40b1f39385670a888d19153856322848924de4a7c703c3d500164d3a65bc09f172f0a5494c445988b22e5a656c577087931d623d907f1f3922d62bb91808d57020431b8f5110ee22d463a869f0d563e6a63ac717050e381c23f8f9d18ea000c0e78f91054641fc70f8f4498eb1c5c31b82872646084a379c7170c6e0d1614391fd259a49140e481cf121a094c7c886f323b20e0434d83451949235631b8cac8d5702242b9848d245a1c5c31b828723b63e447a8887722f222d441286f30d364e4c22c8f971d0a0fcc7a245738e2e18dc04482871f3a388c7cc83910d5623547ca857323b63e447a8887711ce22d441486f308861a6c21d48d5836206a47d085771f151aae1c8871723061104221869b092e381c48688e48ae73e747118f9907221bac15786730e821c5c31b8089050e38bc71586ab1f16069c0d58f891f42143c2b9856d23f22354095812f001e0c045e282150bfa21dc8be88e7088620a246ac14f038223547cf90af11af34cc5c546ab8c6e02242bb8fa1035e3e2406281b9247e3e447a888770cb322d437b449d9f3a18c4143869d08f611fc23e8f991f4a3e84188c6310cc63e3c143849d24be02447ce80a91e8a19641888f9a8cb311e434e431181523d143318f8f0c6238bc71583111f2a19647c486ab06163e5c95991ed1d0919661ef83e10cb218c446b8301256645e44128053009e04cc00e812b01922f12188c3e1015219447178e2b24c617342e584190ae60704355865f062204ba5fac7651f1112763288fa30cc63e3c1438631054a1c047c881cf1ea247f443b88e707c2172c2e785e31f3a1c8423c849d1f36110c9c94943810206b47c4850f241604cc0a6887d80a63d12355c3890cc63e247178e2b1866250c21d932f0d361ac4355886b10f9250e61986631f1e19447d1830d1f260a1c7178e2b0886118c22c8f9d013e1c844358f95035a198c7c783e9071638bc7158f9517ea3e2c2bb932f0882250c3808633012202a47a24bf59f2a198c7c783e9071638bc715815b18ea143c4a188d708761bec3588f9117ea0cec65b4c758c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c00a821f052608c47d282911f224b7414b83691f2923a617280c5062a0d2a118c283002a0244474825104623e42474c2830526005c00780151c5e38ac79688e90442314632d8cfc91d3005c1998293050602d406484cf019a132c7c484411f163e6c38686310cc63e64474896f8b9a3e82487ce75099e1732149cf8f050e3e4c1498e40920f1ab49264733828e3e7a2ddc5d108fa2dec473890f092a381c2218fa323060fac2ad8f970e6616ea38acf450ba211f45bd8c511f261c547d183eb1f2e4c543998825105e241c47385bb12de156c22191828e2b2dec029847d16f620bc473849b0e1e1c5428e8fa498a33d142e8847d16f631447cb83eb1f46014c9a58e0698a33d142e8852108fa2dec246839d004a4c5477d841918b64a6c7ca87330e1e1c646288fa51d163e42399c5d116f606bc0d581b11f123e2c7ca80c5028e4c5441788e71c7e0e447478f930e660f8477dc0250ba211f462d8e118e1e1c646fc8fa48e670f940958651026638447d2464b8ba2148423e8b7b1c5e38ac93989172536237c98a896f1c7e04cc09e84430722460c2ad873309de0f9477d812f0c96003c2678bc49df717445bd92730e664a6c279931522923e2205dc29509f2191405d422f88fe08bc7ce404d96f6013272ec1cf16f60c0c72e8e391f164a7c9258c511f4206b47c480c50812014a728cf911f2a3944412473985321ce272fc6310c8a392c7c74e3f96f612347cd844908f2125270fc87722f2232c41283d5000a01426fed15f1f49322e900874497174c547cb4b8387d63e5a5bdc09d0d511ce61348738962b026c354455f9f4a0d86145855e856b026c14482b506c2094c12a8f910666449a532c657044125169a48f8c9263002409d8f44921711f499a48f980463e32462c85511960f6244ed1750239226e42a88cb0d5516fe27890870b7e242446347c582763e2237bc48908fe3c6c7cc46ab89f20f62354c0091e8919fe1828f948b7309a4165455f8e2e0aea1fbc3e71f2d0f4604891db054e0a747c88f8f1f26073c77d809b0d564d52118c28503c702bc7c941cb835a31420d2c2a90e1505ae1898781071a032488884d082af0fe47d1414d860a3e22004c1a51f46055c7cc83f71f3e05347908f950f6e00242af8f8909ea0c1458a919d161100260d28fa307ee3e7c3db81571f321aa47ce83ff029a0c040b58f8d11f200247c49221063600443e28b7b02d227a45c186351f49002627a80091f260a6c92f416b8602055c7cc81a51f460fdc7cf86a91f3a0ffc7cb837d029a3c847ca803703ae48847508f890c1206b4783885310aa24bc465816b23ce18c44f48fa482af053405481570c823e4a0abc2af02ae05340d28fa307ee157c9108f9f063600441f987b70f8a3ab47ce87411f4a1c545c54157829a3c847ca81a51f463e240ab8fa107ee3e7c0e5830507a1072e0a680a901220aa47d286411f260fdc7cf8f211f2a2274446889b245206b4182813f191604747ce84ef1c7d055e7c485b9046218c40a68f211f2a06b41fb8f9f09e6055c48581ca82af2434408814d1c963e442dc8fa509163c847ca8297035a06947d180a903c619041118f9306021c5c1b386f5045a29940ab45b9829a078c75643d1827e0cc2118cfa5029a3c847ca8f89035a0fdc7cf84f3091605347908f95052e06947d180a90c823e4c38b86f7128a24240e5d24702ad05ae3db867e829b3e3c0d28fa3015205ac7d281cb1f26053421280591f1a00e447c91d50e2a4a240abc3f31f3905360d28fa30c6e0a540998157029a3e7c7c48307046208520e5c1a51f4618dc14a871707ee3e7c0e5814d1f121edc18389310429072e0e58f99034a3e8c38b8e1907da3e3447c91d482d73e3c0d28fa302d63e4c1fb8f9f03963e6477f8f9107a238641f683f31f1a23e413c8f9d04aa2314390862f0dba2b921e8c1cf050e06947d18133029a3e241838211046321cc44f8330839706947d183f71f3e0a1c354863b1f3a0ffc7cb81cb029a3e2427a83072561072e0d28fa307ee3e7c3548f9d07fe3e5c1be863b050e02a402c8e19003a3e3447c81cb1bf906961fc8f99034a3e94118830d1f2508c6118847b1c3d08c62028f9704623e3c2dc8e5f1c3a0f444648f892402157c0a683011c324f147c64f2786e23e4a790c0a923ed3c6e1f78f9c9e2314049314f0789ea04fc08e4eff81524fa277dc6371ddf3b9c7d24ee98c620a847c8829b1f260aa47d2828324ce3144486926f0dee1c5c7d1865707b23e6232cc29b1f260aa47d28283013e11fc38c865926c5001e0d6830b24e64a5c94f8007042d3b8e1538e151f1d3b7e141829b053a3e3c7ca81cf061602ee10b9217017529ee38c8a7a9dbb3e2418a8f94974f031c5d348419082172a76dc1291f113b56142825505693b4e1538e2f1c5600540658ed30f022e643d482269da70054153865b04413a9e46992291d4e0c0418a8f8902760472753d11b221a3e64752c63107b13a7e7cf86730f8a051c3db89a49d2b143c7d04e8988fe3e7273ac6b11cd7166c2e64e49868e44d26f9c6431f1d31d6358934698a30a3c939497b82660c040a68f4518ea25ec7cc848918a239247d2497b824a053463a8f45010a04cc180897b23f237dc7cd8f97090a4c540488fa5104a0aa415291791f1e38e47c8497b824a05341888f9d1e8a) (q (ReplayFast.packedGroup 6 0xfc47cb8f451f461c5c7428e4f10590aee58a81ab02ca0324063804d002e4b3490082bb1f2a1aa40d5804d002e0c647cc864504b50c6628783e50c621a7215dcb15011e0a8c3798f911f46073c70d934f1e8a0aec7cc41ab82ca023c0628f8b0192031c0268017010202240d581a91f423e547738009054e3e947a28f8f05764a647cc42bb9c5e38ac1e8850f1f4619541f24165818a3e2c06480c7002e38bc715831b1f1e024404981651f4a0aec7cd83191f3202c40b38f93068a06ac7d0850f07ca15cc32a8fa2868b024491681651f4a059c7c9871908fe024c2b18f9506363e3c1a283191f320aec7cd81651f4a0c6c7c780c5018e0134318863723f23e8c282918707d60fc41fc8f9f1f423e5c7ce864b1e890c660b28fa501220c6c7c7804d0126002494c8f44857705947d284850122024c2b18f95018a3e2c063804d016a0aec7cc8319024e461c1b78fa1066606ac90f931086330aec7cc81651f4a121420d80910126158c7ca831b1f1e03147c580c9009a02d400b83e50c621ccc7358fa0857705947d2831b1f1e191442141658122024c2b18f9506363e3c0628f8b0192031c02680171c5e38ac254869b0ada3e6c35682bb09621e043578c491f220c0409381cf1c7221bc94f927f119e49cc11a816508590aee356870b0e1e38ac71780c5018e03242b18f95095215b47cd809101263e2c02680b5063219941b7833323323e4c15d888b1e864c447d08511121d1ab67158e2f018a031c06485631f2a12a42b68f9b0c62197c4218f988adb1ab435886650f0112a604880930ac63e5418d8f8f0192031c062804d002e38bc7158be10e1218c432f870f1f32210c7cd8977088210ec9b8856d088612a475c8f9d060211ec24b8c730429210e048809306363e3c0268481001220647a247338356390c046830110b60dbc1999310885b1a6c2fe842d07ca0e0c7cc466586324e722cdc73300a5158e421885b0cca494c0628f8b03520d7c18d8f8f0192031c02680151c5e38ac44a86310cbe3e644868f911136166c34d86b11f423e6c2438563125524360d4804d016a005c0e7833b26763d440b7848110de156c7cd927f08821a6c11a459b91361abc35887810f52166c62d48958122210c42d866524a603147c581a906be0c6c7c780c9018e02d400b8015096222547cd890d113611047c8855b26cd225600b8665173221fc7cc9253018a3e2c02681a906363e3c06380c9012212c49b1843707061c347178e2b0d3610b42ad8c5b0f021abc44a4c5b8a2217325ccc66524a603147c5804d03520c6c7c78017018e032404884b126c610dc421885b06be02d400a8e2f1c563e845cc8f9b0ac64c4419d8f9111361abc34d8781085a0e0c7cc851307c92e667c5890d12ef110421d859f0af9243634d86b1112b22547c844b19c5e38ac2588fa1090e120c7cc8f9b120f0f944838dfe896338bc715887f1f3211ec7ce84b109023e6a258c70b095212c499387810a22172a43fc50f07c9210e3329253018a3e2c0d480c9018e01347178e2b011a02444218fa1041611ec23c8f991f36143c32f91f8908711f49164665a4a63e940628f8b03520c6c7c7804d0cca1be4966808d24e64804484926f10fe13bc4868f990c8a0f6c0058842921b13bc0628f8b0352143c2828fa11f3e1704923855b0ac63e747cd8e3d230521fe18d8f8f018a3e2c02681a90df249cc93792cd2402005c1f28f990c8a0c0c10bce0b042d1be606380c5091612242428fa11f323e6c8c391f88ccb3e94062863110fe1ea433286f9091611fc7d08f9d222e172a37cc69b0c623e947c581a9009a4b3448686f88ccb03147c5835f06363e3c063801511363e44181866490ff18c47d280c51f1606a41af831b1f1e0324063804d002a38bc71587810bfa226c7c881cf067621fc11a869f1f364cec00b847f087638f47ce487f809a02d443f927f10b6481c0b78489090a156c7cc91811f35226e1a582508ccb1d144bb8872863703147c580c9018e01347178e2b18b60c0418d83150f023e540d486651f3208c462885fd1f4a23a496e84891f22494c359d2cd10222762332cc5b018e03247178e2b06361e0409380170cba0f92149c65d0cca1e02026c283002a0a4c026821e8523484408f8fa109de0a3e27a80838b9617847cf404d81063e940268f990526022c05a8e2f1c560c04172828f0c62196c6288b990192133c7c485cd1f42226c908428f85260a0c118c0150441020e118829305060054375829705223e547c88083043e088474086db06d20922041c2930506005410f823105223e44359828b1f260a5c7ca86eb009a3e64149808b010e020c14180b5002a0c0418a83171f12088431886670d5204ec73f81171f2e45cc9d5882b263e3e32026c231052638bc715804d1f3623e47d28297051e3e5247cc017002a489c33186ad05ca23e2147c28b1e4d013611882930506005420d8cfd05ca0a3c7ca8315009a38fc7d282911f220e0436d8e81044138fe00b866307ca132c76980ce851f0b941188293002e38bc7158297051e3e947c886630d5e23e65cc83e4809b1aa4141804d041748b4048404d810e33f414983151f120c0405a813b022e45cc4158f3d083600540268ead1f490136118800f002a1bac1488ef31f220904026820b11f133f6149828318b7005410f42318526) (ReplayFast.packedGroup 6 0x69c05a8299053a3e447ca81cf1dbe0cec18580bb09de13d495182171f423e7c4378b7b1e863e749c1816e8523494c0ab8f89011a3e3c183821782323e6424481571f12069c026936311964b34900808d1f1e191410b408d802a02341488b151fa63e4a148c15b011a0a440ab8f8907b60a841538f911f2a0c1418d43db811a08c2148c1191f32055c00a8489090e3e947d082a9044e0b9406784cf09961732046c15b02323e640ab8015011a0a9c1488f93043e0c0417280cf099e132c1a8848712dd0d460ab8f89034e013493086a885230dc4046c15702b6343c00a808d162a0a42046c15702b6343c00a808d05233e4c96d82e5064102360ab8f891f2a02347d186531f4a053408c8f990912069c02692cd102202d494b84ef052213d47cf84f91f42005418d8f9106a20ccc124825302323e6424481571f12069c02692450e32172c2ef8f9c86a3055c7c481a7009a205218dc1571f12069c02686b285230a844ec8f90811b3e540ad81191f32055c339831b05520234105c47b041502360ab811902b619cc18d82a924a63e240d38f99009a02d40469173029a0a4218dcd0f140a199c3bd80ce8577032c06682928357055c1838f88823306ac0ab8f8902320aea12bc29d05463e4c7c88b152675046608c825703560c040ab8f89002a198c32b92db2462087c7d28fa31f263e441538717162a3e540d69267045f490492741198356055c7c4867f02323d14054809105563e941f98e888233055c7c4813b0232021402941198356055c7c481191f3a11e47cd822f0575046605a808902ae3e244129229023213bc0d583ef07e23e7c7d184f31f42096c7c9831b095a172a18dc82d248220948bc808504ae0c6c7c786630abd0c6e12b86310356055c7c4830b1ea23e548ed8f9084b7055c1a88f8884af055c7c480b5002e0f9427782571f3a0fbc1f98f45027a0c6c04480850232484c12d431b84ae3e740d581571f120c6c7c983519c4e02cc7ca864106163e3a18dc2571f3a0fcc7a283f11f46055c7c48b15063606b47ca922d1dce0f447d24257802e0f9426581ab0602055c7c4804d1c5e38ac2468b7b06a23e84280850d00123d1409e83db011206b40d38f951f163a3c0658f930f0239242f48f9104ae0fac7cb9315105e239c708849708864cbc224442d804a2dec4ba84971f36110c99742579e8a3e7c5bd848d1c5238b47d1841900a61c841ce882d105e490449788e7056e126c24b86d304ae09542e98869123e1edc30d868287b7005c1f283511f4214040ab80091e8a04f45bd84ef1f1202d408c91731056014a1a8cb7b02ae3e240d7847d0d520c6e00b83e509de055c7c4804d016a21ec0ab87c485770c1c7c741ab82ae0aec8b9882b00123d1418d8f8f03563e4c1a2813d07d23a147cb4345962a014a18cc3eb1f45096e1f783e7063108be0ab80151c5e38ac23f847d1f4a3e8491388f905ca22d497e80ce835700540d5829b045e096a18dc0091e8a0aec8b9882b10a64804026831106363e4c04281aa8637013431f4319827a2e2a188ce830006084215dc1571f12005c7178e2b06223e5418c8081011206bc0d38fa11f16002406580cd1e8a0aec7c7834507ca0c6c32f8f9d245a3e941f883d11f450d160ab8f89016a13bc280813d02350c6e0d58f93009a005c7178e2b07ca18c432f82151f4a21dc38c88e710810aee15382ba8633055c7c480b51262045a188c1571f12013405a81ad2652045c27780091e8a04f41f483ef1f2e3e74188802516f64cd20d5c1571f12013405a801702ce0a7c14d829d05323e947c78f951f2206b40d5927316f63e741f783f11f4618dc3a2920107e6214c7a2813d1cd90c2690b8744857702440ab8f89002a38bc71581af034e3e847c5857501960a4c110425b9f4a198c110414d82ae05320d5d251253e047c6f7874482cb21744088e5882af013405a80171c5e38ac06280c701923e2c0b281ab02ae3e9414f82ab054a3e4c7ca8f91162a0cec15d825b1f3221fc7d089071f364c44241921e84b705940ab8fa505523e3c1558f95054a3e4439d816502ae3e941548f8f018a3e2c1558f95054a3e4419d81cf053e3e4c58a81ab009a02d400b886f253e49fc7a19273046a05bc240869b04b50aee0b281571f4a0aa47c782a51f22073c14f8f93162a0aac7ca80c51f160324063804d1c5e38ac318865f1f322434395821282af05940ab8f93053a0a6414d8f951f223e3c15d886f061218c4181874486130aec437816502ae3e4c14d8f8f053a3e5414c8f9106123e6418192a2861305940ab8f9305363e3c0d580c51f16013415d86f9240e2dec7ce829d1f2a0a647c8833b018e0d441f88fa30c6e338215dc0c51f1605940ab8f93053a3e5414c8f9106760a6c7c781cf0356013405a801724fe3d0c11a816f0d361a7c12dc55b08823e6a0abc0c9018e005c00a8e2f1c56055c7c7825b1f320a4c1f281270445096e0628f8b02ca055c7c782a71f2a0a847c8833b03562c54026848926ad055e58a81ab02ca013415d8fa109160c247a283191f32096c31b815684b72c5499d8f910546096c7ca43199c2a1a047ce430983560134939926f259a480418c8f990c8a4d3c721800b00060c041ed830924450c660d5804d266a23540128b831f450aee15d847f0dee122437c8f9d1f3e3e6431883e707e6))) (q (ReplayFast.packedGroup 6 0x247a28b7b25310c26246844912ea0dfc72686ed104a22dc21442a38c823e3c0288fa306121cb47d286451f3237941b882a2861319047c780511f46369c71b82cb1f4a0a7414c86451f320a8e7c88f9500a23e8c0048f4507e23e7423f8e511cb9014614880510c6e37f2028c051052322bc7c740b3a3960882028d15f1f4a00247a282951bca02447c88051053a3d447ca887322f24c24484882501663e642448818816700247a28053009e04cc01280b31f2e0fa409e428f9d2a3e2212bc01b07120e4412b8f9684b7095415b42579ad23e6a11ac47b1b4108c60d781b11db9085e45782171c5e38ac7c9823107ca13bc28785071f1204f41a288252452088c1108301054e04740d68f9484632dec00c837b07120e447cb8f9b08f2392c4f48f911f4a1c64406421787d214047cb91f907ea00947cd8fa3115e3e4c390897481330264415889f011e051c1128301066102660498098834b023c4a98f8d04622094469808f12a63e34118882d2482024c11a820b042e3e547c982892672069211ac08f12a63e34118882f11ce209474d804d1f3a11ec81283d31f360dec0578f8d011e3e4c11a87071d1620a211acf931f1a024c3878497088610ec63a88288463008c049804e842f0aa40b3420b800e13bc27a8f89062a04c20ddc287162a001c94d929f00a60c44099813d060204a20d5ce07063105962468b15093901267cb8025091a14840248e1112ea3e6c20c8157905e239c2908287162a47e41f584ef1f2e16ec7d0850f1f1205347ca8e110eca02240d3842d1f1505367c481ad0c65047e2fb862c82333e4491f8f8a809b01347c98fa3080e3e7c92f8b1505560a941548f951f223e3c1818e3922f220942058f450133051c029408597ea3d12028cf45162a3e4c5bd8f9d010a001c14f829b05323e947c78f910c6e3d4443b88cb00a23e648f380991c3e0df427781331f2e04ac1fd813c80a33d1458a8f9305363e3c14f8fa50c6e0a647c88f5122f22094439890926120a747ca8b7b1f3a0464059813300a200941fb40b3800e04ac09484ef0a1e0c047d083670b8216f4199855b016504667c48b151f260a6c7c7829f1f4a18dc14c8f911ea245e4412887322e60a747ca813b1ce60004028408d8db60a02034c383090a234c1ea86451f1e18c481284ef116e3a6c00380691f22399c34f855b011a3e4c14d8221039208d4199833b016706047c5408d800e2c5448b81ad036206a47c48fa11f1604ac89081b70b8d01a61c1848511a6397c1ea404d8166457a003c01702323e640468f8b000e121c240847b1f423e6c7ce85770872127c9cc400780d2001c7d2925302ca06ac7c781191f32055c7c4804d00120c347a28f931c02047c46488cb240220bc188811300a5047e08c8f9903563e3c0038fa5029a3e841868f9300123d14850863b1f4618c40ab8f89009a059403492531c0206b47ca8df90e5202440468f8b002e40941e98f9b06fa15dc21c8f9708c206ea003c069023e3e4c0b281571f1206ac7c79253009a04647cc8645000e390208fc1191f3206ac7c780690012497c7a28cb71f3901a60b281ab1f1e04647cc81571f120134105811f00d23e9432280071f2a0a741518f931f223b8c7a88f9d10ee232c92c8e171f3644f47cb411f82ca06ac7c781191f32055c7c480b501022dec58a8f9d1f26096c14f8299023e3e947c888530c8a322a034c16503563e3c0ab8f89009a02d4034420b82ca06ac7c781571f12013405a820b042e3e94034c2ab1f2a06b40344217841602347c5814d1f4215dc7cd855b02ca06ac7c781191f32055c7c4804d0c8a001c9328f950d3e0a8c7c8420b82ca05347d081571f1202d40408b7b162a3e747c9825b053e0a6408f8fa51f2221344678216835706ac105814d1f420a847c882a91f4a013414d8f93162a055c7c482a71f2a06b49b18437042e15747744217811a3e2c08c8f990ab615dc7338f9a841706ac1508f91009a0a6c7c98b1502ae3e241538f95035a4d8c21b82a91f4a05347d0808d1f1604647cc820b09de13d47cf85e11dfa171c7cd855b1ccd082e0d5829b1f262c540ab8f89054e3e540d6804d016a005494b8301044506ae0b281191f32055c7c480b5002a00247a282310c620f644639173043e0c0409d811a82df04ec0294165829a3e8427781191f32055c1478f88829b00540b28f8f029a0a9c78081651f1e053415381571f1206bc08c82171f3105360b28f8f029a2c547c9829b24a505367ca81191f3202d40ab8f89029a06bc27c804d252d05960d581651f2604647cc816f1f4a191410581571f1206bc10bc4f9009a02d49299296841704647cc81571f1202d414c829d1f223e541858309242105be0b28f9302ae3e240d781191f3213e402680b5053e494c94b830b1c8105963548b1502ae3e2402681af0c8502360468164817711ec916408d81763e940468f8f02ae3e240d3804d053e494c19e86431e8905960ab8f89011a3e3c1838f9302ca04647cc820b06a23e4a041c0831f41059658a80bb1f4a02347c7815702b6343c7c481a702323e6405a82ab054a3e547c8830b0676059418d816f090e11ec2ad8fa11f3a17342e484cb255502ee0468f8f02ae3e240d381191f3201343228489052202ec7c98b15042e0c2c12b8f9481770a4408c8f99011a3e3c32281571f12) (q (ReplayFast.packedGroup 6 0x84418088da800b00247a280030126001c0028325025100160048f451f26012c7c7801d09de000c0498301000a3e84281859a800b0a1c0048f450006121c9168e4d06220014759887680973e4c00e84ef0006024c0048f45000e012c09487ad062a0c4c7ca828900a63e640288825124a10247d0848704623802028c0531f3200247a28f93000e012c09483151f2a0a24001809300d23e8c02880991f3e4c047d084870462245a028c007025200743d684ef00123d1431880511d3e4c047d04069800e04a4189801d0f5a13bc7178e2b00d218c432680510f0214247d040698ce622ac0038129062a3e5414483010006023c4a98f8d00d23e7c9808fa104620d92034c0091e8a008c00181a51f4a01a4916405380123d147c98007009604a418a8f95062600743d683010006024c0478e2f1c561414285850f1f3e0a4c7d0814704622494412809911563e8c15a894480970074001808f1c5e38ac092804b1f32142c289933e8097007409281330006024c04780091e8a012c412931f23c23e32025c8d3003a0494277804b1f42000c04780510c620892028c48711a60f62025c01d09de000c0478e2f1c56142428891cb245a089c23d8ea4809302bc001401d800e04ac0df8003835205347ce801d1f1e01440048f4500063e240d68f9523b63b9c7c88fa50e3201240898834809300747c781a900063e240d68f9523b63e44029882522f24222001c049029a3e7402580851f32014400e8f8f050e00247a28007026204ac180813300a620948bc8e39042208547c880030c6247e46fb80911f363e5c15283091f49014e0048f45068a0142024c0851f320f841178f95035205347ce804b010a3e640048f4500a200747c78b1504aa3e240d78fa10a023b9c7cf813d1f4a0f440298fa307d6012212ac4ef029a3e7402580851f3200747c78051162a00247a285050a1e3e7c7d081470ba21c540dd8f9b11c612540d5922e845f06a40428f99035a06c414741a98096014400e8f8f050e2c5493980091e8a014400e8f8f029a3e7494d81651f2e02147cc83e9037505960128e4c829b012c0428f9900a200747c7828700123d1458a814d24e64a6c148414d829a02147cc809105563e541528f91003a3e3c0d881a9045e3e847c58e3923da250a0a6cfa5010a3e64028801d1f1e00247a28b1507e20fbc0dd8fa3111a0d82025c0851f32014400e8f8f050e00247a28b1504aa05940a6813d1f2a476c7c882951f3a095c7d283e71f2e009402583f1104a3e8c8bc86371ea10a56028801d1f1e0a1c58a80091e8a09540b2814d1f2a11fc777425780a200747c78287162a00247a2825502ca053412b4165810a3e640b28fa108fa3c6a0b2c0851f32140478d80091e8a02240428f9900a200747c784791f3605948fc4255810a3e640048f4500a200747c7800704aa04a409583010a1e3e8423e848b1f3a3e9404882a51f2238e48bc882505233a141fb4255810a3e640048f4500a200747c78b15000e04cc4bd81310a1e3e842458fa50122014c77382a51ca1021600382550112021414884ef025625ec0984255803a3e3c12a8f9d009a014414380091e8a2c5440c41138602001c09981131db50136322863b009a3e92148c09104aa3e74028801d1f1e0a1c0048f45162a4a647d2804d054a18ec7c88f5110ee45e4465882507ae0014741408580a200747c7800901090956028801d1f1e00247a28cb71f4a09549f48f9084ab00747c780091e8a014465b8fa504aa095e7738f9484ab00747c781cf08f600247a28051050e2c540038255122e49cc7008825253e13bc029821102660c2c0958f8884ab11ec0048f4500a200747c78287162a001c0d68f89045e084443b9179104a3a0c0298005026604ac2778eb2845f00741818f8e80d3002414a8f44803b02441548fa500a201a47ce871908fe0a847c882a71f2a0a0c58a80091e8a001c12a8f8d03ae08bc7cc801d1f42085c31883e1043a04c47c481ad0cb100760048f45000e06c44858917003a237c12b422f80123d14117863105220a563d08e4c85234f440eb80091e8a001c00e802500363e5c1d98ea0845f388c1488fa280d3024402882a71f2a0aa47d28283162a00247a2822f0e2e3e8c1f883fd1f323e5c244837d004a013c99a8825036206a446980691f423e2c1e98f9b0bc613bc77e422f85060aa47d282a11f220a5458a822f0546222492742a3919a1bd2117c2a91f4a0a847c880091e8a2c542448f9907ce08ba14ac0091e8a2c5434d869f1f3611647cb8025009e209441688d32482493c38b86ef0dda3e8c1f88da11f310956011825513e108be7cb8e85045e20b2148c71905222c540048f451c9a007400280250046256c7cb8f8d1192188c0eb9241040e094c15b42918e3211ec58a8825105e234c473838684b70a1412d40519f260a440288f9d1f260a8c0048f45052a3e447a89179104a024414f829d1f4a3e5423f8e5c852b37947c940519f260a5402883f11f450a560288fa31f320a540268fa50c823e3c1fe8f9706fa12244bc8f39039e3e3439c8f90852b0a546f28f90852b3e641518f9d052a3e6c44788c9240219047a88f8e852b3e7418686411f1e3e6415182951f4a0c6c7e08f90863711ec0048f4516f60a3440c4319853216e2186c6411f1e3e747cc80511f461cb47d28295852a) (ReplayFast.packedGroup 6 0x10a61de83aa881310cc97c84cf020e010c01d8e9687fb34dc29989ee854b1aec35a82a50e1509762d484e4805700ac12e8fa887ef311c9e140b386420c8c15380b287e71a2c17c43ef85b2147a1f5c6d91751047e36b811e87b704948ee821313d6333a1ebccc91ca90f56294891887a3008c33443958a4601ea1c4c83d1c090e1e281920a87071df417282e325a64dba1bfcdf525d2049c91b436786ba0d5c5de43618f12447a003c485000d0d467be84471ef5097e7d7905a8057016c12e902104be40ca014c01f005200ac7b9434780220054083434581fa03ac115433d8f9e185a19cc693279d029611680a48667030c61b43318db63aea192c2d91986224a091c3dd0f5a12fc3c883c307da0fac4f58845024630048e5801a86371b849634317817e05ea189c0a300f300ec03c42b5856a0c4c2a6853b1b290c4e15a85a90626153469643138b46167418982b5062e10842a68dc30a9e05bc50843178a9a36b2189ca81056b0ad42ce85a3062636f46d4854f14160c6c48888fd062e0cb465889c302b6058ca228ce68637148488483178a76363a189c3170b520c6c271854f13b60cb4197831318fd0c6e2ce84210636153c4fb431b88421674271831a862f168c2ce85a9056a0c5c362878509c60c946ce853b0a9e35e44ff84bb065e314c19984bd02c60cc2199c5a306ae0cc679e8cd6864b1674192853b0a9e27dc6f589ee864b138c192832f0a76310c19691b319290c962ce8deb06370cbc625832d2366327218bcd0b1a2a14ec6f58cfe862746cc61742b5958e0c4c55e85ed0b46153456685a9151616745538421156616143f887f70a4214ec55184bb0b66369449d848d09221bac15a8acb15062b02189c5a30a9a2b342d48a8b0b3a2a9c2108ab30b0a1fdc29d8ec315462b0425d85b30bde0ad449d4311899e133489c430d90020a3a185c79313f230ac3c041618a8a058213fc6bb268a09fa184c6d926f10ade00c8249049e0a949cb42b58a521e6425d910b0b6623fc4b288f70f7218d427d42a38a5e119a029c60500a50a8600a800f040d0a5636d824104fd0a462488722851f1f448a3428b90061b84162874685131bf404842878c561df417e425b87464e2212bc77f067109562fa86890e9508d63f88476846347cc72a422f85b20be479181fb024e006a10bc7530e9e165c94242158bfe0f8c3334213808200dc0ac420b8036039c75041e385b230020ddc3e126c106ae3c982d91caa46cc1bc831f008213820d4d1972631069600b8013020905369c6814d0a6614d4697416f8b662ad20b2c7ef06f105369c6814d1aed055e24f9150829b4e342988d34828f051c7e881411ed1051e09b813b1eb904fe2d98d92827b363c6c48d931b96365209ac13513fa278c29189ec826b04d446889de826b14bc4ee41298ee21dfc1904119a0f63e1c09a900e82271e343d387ff26ca46f44c1832106f24e3c27f920a81770d743699428814f0d7436980610b3250e2052c6c10ad502661dd9292811b0f04274877b0755022e372862c8113200c77c40878ede1dc47704085a5a64afa041c52500f712dc1d1859509b101a61ff84250e8d014e2198e4680a307ec08182fc809b1da42cb85931a91012e053807680931b9c4d940238efa1dbc18f401d989a04fc0a38f528017029401e807b250216b476b82ca80130a6c96781d724fa0b2c8fa8685008a46cc101400786fe4862002c46f0dce46042cf847680071b6474040018002000c0578f9305123e541428f9105163e941438f8f0116021c0028f8900123d140038f990016209475384ef041613e4041400b800600247a280051f12024c0b7400780020a247ca82851f220a2c7d282871f1e022c04380051f12000c04980091e8a001c7178e2b0cc6446c1878317072a04ec27789251d4e2092000c0051f12000c04980091e8a0004044922d1be6002c7cc80091e8a11f423f8fa11f4a198c10b400b8176000a000c0051f1200247a2813b0002012c4169241104a234c74d80051f12069c7c5801d00a23e3c0248f93000648b4011830f062e01347cc800b1f1a014c7c881df068e476404692dc80a7000c04991e904b61a6c387871923e23e92005c003245a023c0038e2f1c56075c0058f97261e08d2026c003245a00147c481af1f42069c7c580091e8a38bc71582170aea0a4a011c003000200147c481a71f1600740288f8f00923e4c04980091e8a001c0118f911daa478c7c64023837248fa000c0511f1e00147c48003012600247a292230002008c9248f8d06020132028c0091e8a00147c4813b003a012c4129179245200147c48003000e06e484489d30231012e0018093001221f200ec00303c6000c04980091e8a00147c48f95035a49cc94f8917104a00747c7830b0621007600e80091e8a012c0118f8d009b075c001808f043d012e0028f891f2a06b40048f450006024c729401d9f2a00147c481ad00123d14180804924c23e4a005c1d71851001600180af003a00147cc850f1f4214147cf80091e8a3e4c0258f8f0006024c0dd88e300163e7423e85d1092a126c0d58e07245e1c647cb8fa31f363e940b2865102ad002e0588002800b3e4c0258f8f050e00742778005104a234c8bc8051009a084c00583d680a300742778005104a234c7c9804b1f1e0a1c0019179000e3e7423d83d30016)))) (q (q (ReplayFast.packedGroup 6 0xaa48f081d713d2196c00480ab07da02a40e580371af61acc9698285254e032402e8bc4850b4b4c1d989e90cb618c4154847b1cf641a48249039137a20a443b9269013e0a1480e926f24e6173483c43d9801202ac054897d08060ffc01b8d7b03ae1d041ec84e11c9608845f2808f258601647508a010c3e0f047df92d3137a048483a9069209241f481c869f0e3237746c585251abd0f66004897d03ae48c490693d107da281401b82fb0406082431283bd04fa06d473e41178e32235a055c97d006e0e2c05583d924624f4408b817f261610ec232846304f9045e1c5811687b30e2c4be81d7006e13847258ea1022f0ef408b40ab871600dc0eb8c4507fe35ec15491e1093227ac41283bd0cbd00264be81d7006e02ac967829b00123a8413983b3077a0f6443c887c87b300dc967897d03ae3a841d9927d09c2196c6bd8371244215840948bc4839700dc9109062827311fc38c849a815325f420183ed07fe075c08880a924624b3c10f920d23c64f4488982a90266118409c90e71ffe43c485c90a3219602dc23f809f035a0c1454d41398e8218c409c847b102a21cc27a83d924de21fc7f58ff303963fe243fcc3521b642c438c8b5890e7402c99b90d4902b11ec42a9251119621cc27a83d88273401487c90d321fe13d461a8489118902a64be840307da0ffc01b8d7b03ae0c04054900521f2439c794813909ea366c7508855076618941de88cb204a43cc62286b3102a209408bcfbf087502a6180897d08060fb40eb803701523f4c725822117ca27a4047805902663a841d983bd1f7e4b4c21d80b5022e43c485c90a3219611fc04f811b835a2a6a08bc87f0236045c27a81ad21a921fe23d885524a2232c43984f5204a429485e81cb219d21ce86090a921aa072e04f81ca815313844be803703ae02a4750862510e521f621c86b3105121de1d992d3019a2f12439c7ab02221acc437cee7064121768d992ee89c31eac4be840307da00dc9da84e10cce05fc3fb86e70ef617fc27383ce90b7052c424c0bd02551386270865f83ae00dc75044e1a76a17d41f68626810b4bbc32f81d709c205944be91b305f64f4416f808489c300dc270484386ae0d4c52a48418f9e33b241ac13b026e3d62417cfcd02823d92416c24113e520ae89391fb063d1bce3798a870b263442414c01b0442087c2678cf8904b27a49a084cf18a1206634493b4902b48c472587ab13d64d6496e843f11d21a8e0bb84cf019d117e22f86a08897112c22286a2901b1e4471947c58326190a01ac03525f51e8e2b48b00807300e41e74519898e14623d0cfe51fda1c647f3478986ba2ed2293c7890a4e272429289c08a4f149c2998c928f1326fc640852d19191e0e23f8a7a8ed32a4c00047659e4a2e822e9c3af0ba511a63c082fb018630a2012ce1d004a11a219bc3371bd24092389c6e50d261c4c67492d28ec316541d18ac304b51d2e3b9877d0cd11d1696c877b1d310cd617283348133153c04c473b8a9e456239cc6c91f6514c62988d2a8e6712e4410472d89221c9a395c6fb18351ca629781d28e2b0f8432a47138e2a189a06bc98912da2a7406b8c3a821b005c009810c8e231c4c7f787111fe91c8609380ce8df31eb437c47178e023a0238aced103fe18ba383cce912cd1be628d82a782520a9c2b946f793d61eb48ff8dfa8deb12fc8c540d98dea283406c80d718711bd64f1898701be26e2379c5910b322aba377ca9d0b26352a359c77d05ca259a356cb350d571b2459c46a99bbe1b0c6e84227a21a089c1548fbe8d3b294c1a9835b14ed1a2e1ad835718251a0e53786831495111e87a90f71f863e1422388e08d0f05e42c0468394de0d5c60a46818f363252074c0e901f2006a33fc0b11dcd0a5e0d882968ccb162457f42b58b560ad20b0c7a902c1198e24386aa8acf16242b34481885e1e0a19bc481066d140e2d185028a1f153c287431b90060c6a198c7d10661095e0818256842b1ea410a465f806e05fa32cc16d1091195e16291c48cab14fc96a44f189e2421a325c53b1e3d0d363d8834c8c7b1b8431e46438b3a3b2a189c19f062518fe36b8e3a8c671f443b687750e0619b43e9918125060172311c7890ec1186e1728bae8c2f1b5457d45eda6e223d22f1c5890f451786367890088a7164c22945df8b2e4a722e9c59f17a117063e98c5c8b7b0b8c6df45bb9006220a2dcc0a30709166e05193868aef01048dd4271820a04240218e6e801709c40054297852e0d922bac577088115ce3b893ca874b1694371849f07490fce3ff83f2844b0a9c112456d8b220e8c297901a81eb16ac07a856b8a9e3c622b1c59118490e562f583950cea217c12d455f8dc2396a2aec6e3078e34149b7877b0bf64ae466d8e928a97008c316451f844249f42fd86288a2b200c16486dd0d264daa289c78f256914467c081412005143e07c83c309d11436725834885231b2c148450b8bea4d8474386668a131a548ce41e9843607a2283c7892509140e2a584e68a030ec427244ff87c21ea425f851489f71b9c98b44bd8f1e4da2258c68f1a4912b63e984c1012e380a254c68726c9127606f8eec892f07bc8e444859b56058c56544839bb6378c3768de088f3167c371842f076e11d2230c7a90a3510de18a921a885b469c07b91b284cf0d7403085992246099a175c0c705d5) (q (ReplayFast.packedGroup 6 0x4f4072809f21fa43a486f81af09e245d4783409f823a431480790d921de027c05b81ad09ea11ec43d411d89e617445a840e582220a5c38c8e8d01ca047442a88cb057217441cf8d72857342cc84290b6852f0a5c86890e521ba400c99b83a91176213214bc1af09e6047442688531176204414b8ff7218e0ea4864413d85720cec38c90e321ee13e409e433ba16a42fc27c8b5c857343ec86190d7201a42ac881809f016e11f408d418f994e235c34e818f090631ac6b28ac901be40320c7c34d0f72258c43082b90fbe063c56542b99ace2b2c2ef8c6c854f1e6434042158a92168c27641cba22213aa0a6c5950746318209aca0f1a79045e0a6813481cb13d427990b68103075c01b80810d12082405480e505b24832072c03701021a24054877f03ae082479e817f0ca60fe4205800702220024258840d0d1a3a8491892cf043e478c14181612312059413e81c3036a172c6208e7d1d22110c5ae80c7818e13d446b84f3216e439438c90ee818f031c27c90f722061e0c85f40c7a1c643ac3c190b4810300240eb803703960bec16c821f05520392003c00903ae00dc70c80070102052c08b81cb05f6031c16c821f234e0aa410a8130822f052c0eb803727a204847508ed1022d02064be800701024f440eb8be5001204e20c2c6ed171104e66818117a36648ea040c0070012075c01b81cb010225f417d80e5940a02161ef89f88103075c004800703960aa48f082d912fa0bea003c0810ee6001c34980e4800f075c0c28221000e173c9e880810f5a172c3d3876f0ee61db43b88e4505060c044f48be51c963f4c70c840d07f2102c00480371af61a6431081391cde0f6408b81b1054e1a84042857d04fa166c22184f720e241ac830905d052e13c446588b282731a647df85cf0b9604e400b839b0692060421e8e9108864b641ec8117054e13dc4be833a827304e400d42a7a086174482241b781d213a209cc97d036a475c0be80ce8103391400381d7030a08849e8840d07f202042e786f90b9502060eb80371c3206149e88be51c8a06dc10486930102001c20683f9081600249eb8138836f0b64190413983ae27a45f285cf0442392c9e88fd3006e35ec0da91d70d420a9c190897d09ca1de462083d9022e0214748857d0676094c2e89077208a406438c84850805020634a832105b20822003c037244206140eb897d13d22f947e9840b000e414481e813920b1001e0eb818513d2392c9e8803712fa3a847df860904420a0c1808fd3081a0fe42058009000e410c82090451f9640cc81f904b217600bc1be84d7075a22fc45e881111c60a5c4ec90472026118c24a808106c9001e0c281d712fa27a41fc840b000e418409c9064800f0fe470c840d030a4f440eb82210df225f44f48e4b006e3a847df86090602102c00482b920e241ac82e90351fa20df426b802f075a22fc45c8811116e0a5c4ec906d202e118c00390671dfa15d40db801724d5118e221859b195a009a15cc97d081a06149e8803703ae3a844f48e4b0c120c04004847b013e04e47eb907720be40ec017837d09ae0eb445f88bd1022238c4ec8495203e110c226859b1f7104e604f81d704420a0c9e887190272239492082b904a621720c2c03703ae1a240c2846287ab1e641ea45b182d610b224dc3570a8d118e4be846289331f4c24c4463806e075c0048e190d1208242708e4508ca05fc329923126161934347868d081a0fe420584630b62075c10f828323c608249188eb5259e05fc12983790152469c3508805036a1dfc620839b07b215f4748843d08860cec23e849b2082411481f85d10b7d126e2d88e91093613de2e8878320ed0cee835901720ba40d47e884d70676331224dc5b11d22126c838906b20c2417424585be8937027c24d906520ee407c40d905e88c700dc0eb80091c321a2410484e11c8a11948f192311d6a4b3c329868f0d1a1034205837901521a8440281b50b961dfc620857d08c5138688891888937027c38c81392486239224cc7810577133c15d446582c2132492b44638b8e045e839906d208e045c83d4403813e1c648bb43d9a0a240f4829811720b10aee266801a84bf14bc5a441cb806e08242fa923a82d70e5c66140ab87be0aec00d40279f5e097c7d8844d20cd002670c840500120ffc01b81d71c8a02ac7e993d117ca27a43a08a01250e0ecc96989eb12fa009c19040ab880a02ac0e580571c8a1eac01b83ed02d60ecc4f5886e850b14942978b50839700dc05581d7030b25f4750416b8f56075c9da8667041217fc21640ab87da10140eb821f0552281405580e5806e25f405440ab87da075c202821f0552187c1de92d30cce391402b81d7006e009c07380e5040601e40554027880a009c68740a983ae38c2013ce1903ae00dc0138209077a189405483ed00ae166c055816b1fa6392c13e416ba6a64ed2055c1d7006e08243129231259e09f2013c0a907da075c01b81fd1d42009a054d2ef236600dc6bd91e325860212004c3ff006e02a4004922120dd009e17d821f27a20aa4502400992fa0f6415491e10cbe0f6415491e103ae27a432d86310cc2002405583ed12fa02a40e5847b006e35ec1d98625077a0a1497186b325a626f4414887702d63f548349049203a49a404f88c3251a009c7db826d0065009e013818509ed0a1631283b307b2) (ReplayFast.packedGroup 6 0x45ac548405b909621b402d88ac800b10a42fc876f0ce630b476083830dba001489c8105a36602f446f400582a210a43b787750ef619cc1de863f094230b476083830f1e02cc08283430832103c0a180051a010d0e1a18558820b1b7433981a70aba04121a1c4290bf21dbc3ba877b0f1e049c2828dd70685054621485f90ede1dd43bd8673077a1284616878f02a21064003885f1bad05462148673185a3b0436e88e70a8a10a42fd85f909423b041de812102a2006c1a1803d079b47e42374105817a041402083cc91f7508c13e48f99caa46cc0779138836f19cc68286270ef617ec0db48e78efa239a1e6c6730c5e18a41e68ed091eb03441b04271863e08844f482c104e123a636e811113d23b9410148e78ede237a472c1f90859238e33988e19dca0a2c33f89d091bf0c8c190811117c9236e5f289e924fa09c246ac5fb01d1033e90e80ce91a3181c0604033a59600cc20c48cb87460d82463c00708290f462a790af07a239ba286c2e10a1a3dfa462c0190026081a45fd20b063922f68cc83789173232480447c58b2a35020c9c19309c32df433b8b8484e3200c0b2873e83cf079c35c4193832609c4193c36d03510ab6463835906a62b4a138c873035746648bd41a9837e02420c9c8730ce609c415684ab23ae51141b482e10faa200c3d5828b117606ac8cb83272416064c2e181a8870f19cc45c4271917e21cc33982ad04e20e1c27088d11196017a270c673267a3b921c3c803051622ec02f88d084e319cc43988bf055a22f43ea880309c2511405f91d706d20b843d5828b1176234c462919704e21f141c3832691a70b6472a91f5063d234608483471caa08c410348cf8982167443ec687017e1602156c87310fa12bc15686e1119921f64398673051630fc3d586731caa08c415091f5040e08ac5d6887c919b200c339919926660242465c8030ce61b5437d8a4c917b475c1b482e10f5612bc817831e855b19cc3d582ad18f61bec62c8ee5224d0ab645b87ab0ce622748cc933d043a0ab43348601049d06a60de81a8832706f40c98e69117923264d4832f013d231e5758355159d2316170836900be06a2461cc7d15cd22fe8d98c3e917b0b841b481a891771b5437d873c917307141b88ee70e8106a6a2291d7224206a245bc36d113922d63c887810fd6139a459c7910fa613043c048af90e21962455c79122222f1244fc00708252276257809089a30f7c2688292850b0a1459e85291681226e90a8d151b7a352c2f08db2899f1334267843b02f215fa44ac0131bcd224e20b92e500b121860818860911f16a41e484e709ca0ed407443c98b52130c88880e9079213b2446c599132516ae13d85ab04f9179e2f38c6891171fb42258a8e894b200433986df094a2d8a444c7f70fe21cfa3acc57709d50ff61fe852d8a4a14b44f245358eb235e429a89ee8eb314a43ac487f93d60c7a04bc4c1012d21f600a82e3181121ee1f0812502c2304426385c890ef0b841b491a5288921ce5be867b171903b6076857683830704773486f8da6099a430c0ef00350f461d880e8853b1eac14e829f07a1217e1728d16812f1e443e980971bd916462c8858f19e521763d587090cd1215630d8c0890a71d8c2cb8aa8909b0b648d9882992e20be2412c3331511206e3fb84e4902f13241594815817e041a408d1110ba11bd68f281c68a7314e437a47dd86ba2eaa235c6c308d51efe2d284fa8f071c0404845ab807a08222afc787251513862af87910b5613823a8c60f12bd1116919827886a312fc1594027804e04ec1a88817088a11347a745d98b66176234fc0451cc5188e1a382fc8c1f05ec18b82a11e81182e0e2809089f71b9c77c43eb896e14944f0418989f60fac0c440f18bd61e7407843f987f2182c30786228d031b9c75d44038b2a0e8c20187510ea62adc9c446678b5a45920c3c5b30fba061c93889488cc723bc490937e8cc31e6c151465f81a23cf232dc2bb2286006a30fc83d0f0118562cf8c708c1b096c42f807a8bbf1b6c3fc45d1876a09722e6c0fd140d07ce40081f283cb086c0f245c7974e04aa1a8c3511e9916fe08382fa8b371d3c3ab88208aeb07f43728b948adb1b8c27a44f78db213d62d28f0289e712349cf446388c60bf2278c1011d8a1dfc95c44e1851e017a26bc6df011111ee23d82fc898b179474e44b18aa646f224ac1eb259111ee3bf93b888c71dfc275444b8f9a35c2205c7cb12c1100e367856c87f3183456243d98202303495c43ad9e12413a1d4c6c10dda1c8a1bec58d06790d962f586750c290cee3c391408573130488a429786aa0d5c51f419b8efa1dcc3bc877f0cda066c50241afa31e06b63bf81ad035d08b65d1835d14b106be28791a7076213820d6c2dd231d069e37183c70b523d820c7c695078215343df87ef0fe245c209ec6ed08961c8a09cc76f0ee21534770411d8a9e0232088c5fb03ae18a2072c8fb17ba14945e940c79b6208b466840b796d22bd204fc4c518a502061298e6080b706bc27c889d0cc5001e4be800680131eb428d937b0eee1dfc09a400783ae02044f48e4b27a200dc110808f00b23a847df813305060c045f28fd3000e044400491b3036a475c1018129027227440b286a1081a070c274867308160fe434a827d0df2016c73e85cb088611b420d809f031e069c0638d92813f))) (q (ReplayFast.packedGroup 6 0x19cc08881e505560c8c31988c30b8d070606680210aaa064c95f83b3008a27ac2fa87ab0f1e19cc0e087070f6e0d0a0e0d2bf076601144f585f50f5619cc101811103ca070418f40cd8a3e064c3398169073a4df437187f70fd21afc2fa92df279e1eac01080050f1e09541d98bc513d612d4155849925a604d48ae861b019a08744938ca50e26148488b8f172766142a389c2ad1076355453f8ac48e032cb42cc8a1c8c5f165450d451f83860082155c7ab0436079442e82ab063d052e0a5857289a318ac317877b1035097e12f8b6e899f38d418e42878ce618ac14385f90bf62182216c6e50e0d0fb61458afc834f1fcc0d383cd8ede1df43ba877b0f1e21240594383933e19e44d1430f9c7a0f34209402180420a4e002828d971a0a2e33c8b8484ef1f2c5c4427184420a6c13d42118f2e2e120d9d10f15c901a66ea86c717f5016e04784b2804300140c986730f5617d41088021078218fc315805b006e064c00282110042016c76187e90ce617d41e0862b0c7e01a43d5878f08260f7c0d9866901561dfc17282768367064c33985f500420f04315821108260f7c76187e9043622ac1008005187e016e1e0867304e2153c20c40218f5600140c9867303660f1402d802100b20fb42ae808f276a4f3c38440218f62064c002821100d2016c2ac828503660f141d989eb0bea1eac3c7888500422152055c7ab2506171c98c40218f56064c2fa878f03660f141d9821b000a084403487b100b615641428885003603048d98193000a084403487b100b6156433984170f5617d43c781b3078a0ecc4f5821b09320a144428bc50036032406080ab0602008202dc00503260844034828503660f141d989eb073a3b042fa87ab0f1e19cc02d83ed0aba4d8431493cf25be395410d86bf0fd2006c24c8bc5019a230441d84b5051505465e48ae680b7064c2fa86730f56016c33481510e0206a20a8c193000a06cc1e283b313d6016c33987ab0bea19a4941883880b7064c0d983c5076617d43d5878f0436006c090815103261eac2fa878f03660f141d989eb04361264002821100d2171400d8121026618c418083e900b60a3437287ab032617d43c781b3078a0ecc00d8bc51d8227ac24c8121025221ac0da85ae851b064c0d983c50766086c14688e504050a360c981b3078a0ecc00d878f0bea0c04002821100d21eac4f584990b8a04cc318812100b62f1406684b50ce63b04460839d0c524f3c72a86bf10760a2e652890e8367064c002821100d217d43d587b10ce618fc31581b30ab2106401bc03700b2001c8f88668836700140c981b304e319cc2fa862b0c7e1eac02a800726c219a41ef928310fd06ce0c986730bea189c31f80050f5606cc334885d25060a7c0b241b3842219cc20981930bea189c372862b07be086c2168c470fd21e3c002806904e21344149863f232e087420c87f71d8206cc93191d7099d09c60c986730bea189c372821d000a0c3c13840698bea1eac33983e126c2086c14592d300d2142a145c89f0c5500862e2801d117226a484090731f0a43dc010809d12fd09de3c786730c4e1fa43fb875884e305940df82ca8423064c0028ec103e702c425940058422064c36e8673000a07cc66f88010956220c28a8231236639540fc80ed017a240428f8ee70639099e59d8ae704ce28b2108c0050357070c61f41a3920a14ec2ce853c80d31e3c3e885f71379001633981930dba01a468288f9000905c672589e90d6d04161258299281903b6339817080d31ec40c98907000a1b743398515046246cc72a81f911b601a40768559020a05c69698ed10c4d04163398017017a084445b831c81db395411886dd0ce6239448683b326dd01a672a81f90462145433983830dba1eb41eb810504e2016489c92d3116e0f74209400583261b743c786731232068c00283c11dea34143bd87750ede03b495c40058356241c3d88193000a19cc1c186dd00d2230c2ac86730c7e0ecc2fb88030a2a30f444e821080d324640c98069288a017c0b8871280d3200c0d181930dba1e3c33980691dca0a2c162871319d207fc94a88b7002e09f4615827680d31ec40d588e70ab2203c0d18c4718aa48ac034421187ca224a034c1a3188e24640c98515100606ac48387b1000a1b74180867312120f14034927b25a623a444281c90a2616842e288c91172429c84d8fc31f0a0a34108801f02823832473c193120e1eb436e86731006208c33981930706241c45b86dd11fe09c2461c7ad0f1e19cc3e885f7137a1c1c3c092d71405068e48c89070f62064c33986dd0c5e0f0447382850ce61b7431793cf078218a43ba83c50f1e24342ac88030ce6208c8cc873f03464adc31e88c291cf19cc36e89250c52049c473493b824e02ca498c0df131924ae11089e91a25249636e86730c5e33949694919832614540d581c6901f4654297880e836f0f042a781b6922f08844f492f2835719cc0c9890712120f1436e890d0a2a200c0d58911987a02420d5c1930dba241c3398803104622dc0d5490f855a2b145a6490d8ce6239c485c1211da1242628a867307061b74313876f0bf6489413849078326240636e8515119923fe088831e91bf32ec2948cbc90e31f9c438913e90971eac37f821d0cd115761f6800726c1033e0678bc486870484191800702a3221406081588287) (q (ReplayFast.packedGroup 6 0x329c3d2878512e623c423980051072216c20f8b0d07ee1782041c0050e3d01de4fc85cd05f500d62348c850b262972016c02d006a19cc1a881af00ee020c196888d13010d4601a8455037507863c9867303360be417d82a1008205fc115866c806b240401a418d85f20bec1508e08806b28b40168005006a06341ae835715a60b6c3ea867300ee200c2528f3d054246644af810306f2183c103835106d6006444e843b070e172c321418da33219cc016803500ee1e940d78803000a0de40f0818d09560e1a0c6c277000a1e140e38973011e21941b782db1e7a257c068818c894b1e4c33982f905fe0b740cd83df10c100d6016803506ba0d5c5699199100622c479e8379054201041b581a9020d00d6262803484cf0b7431140358ce600d425591990e821bfc305403588aa0e8401a867304ce1d0437f81a908e70cb44d342678ce600b413b8267000a200c1bc91e303d61e14246933d0cd60f84142889a84cf001433981e190060de417c88b10ee61df40f08d5106dd00d622a8277005a1e14157803503d6099a01ac2c10f2600143d8867305f20bfc3bf87790ee61df416e819b267e0f841ef874b13f200d4398804301ee156420c44558ce6200c25086df1106325c64c40e3800a2c0a03bc8030dbe128464c880d0b520eec07182c910f211dc0098076883f001458243f7800a07ac17f8b05161a2c2c06888a28743001458b431586ba0d5c5c8429391121a8433f87468067153c737402d8c6200b47758ec10d0a33c41ce83c525960fdc10181c900660014149831507420cac52343a18b320cac61143158b2e16541958a4485270a4c63c859914b90a4e2cb859514b506ee38085970c5d00ce00288990c121c3c01940bb8f5206ea019c0050cfa24b40198785065631a450a8aed27822bbc03080bb0002107c06980dd101500ce50b8ae9160e147c582402d806600b20adc76310a63502019c08302b600cc1958a150b322bb20adc32b142a165c2c98aef0a922bd2019c673094a00cc0a6c4730ddd020e0028673142e165c2c9859910b62c2c5828549006500b601685e701060cac01c40838d8e0cac41c402d805a00e41958ace80730014568403389420eec0719159062900b63db87070eb221fc383885d005a153c339803310fe08143c28293065631a450a8aed0f9601843f289731f7a219c46e861108aa106c2108af3098216740ad90ae805b001433983a113961e143e58869065623b457b8a1515da0e8c2f1808300c2053426f8af315e2123401687d30f520f842a28c0f1b9a066c1c680388e0f217441c80050f6e1c1c3e5878510fe21a4476891f040a0014339888710b6153c0198a1715d22c3458281ef00c23ef2019d3c70065221e0028887272a298c9c88a5a910f00145748b0d160a0e8c24e487f86b20d7450a485d90061b7c3398c990592233242dc005160d20e60028b1090371e643cd8c90815723ec13d4037806e02aa2c0c0a304f906460fc911082b71604068815b03211fce46790ae890b121467543518f220d423f6c7070eb30cac4e3471390c20bea383d43315d119a637191328c6728a41ae8ae48c3705a41ce88b105fe23d43e787cb19c5147e03080df0001142e1958b00898b2f3457344738b2e163c55944698b2e221a1f1c35706aa284a1a1c2f905fe03dc155c7930ce6066c1f189f885270cac57b428d876e1fca138ce4b04e106ce0608106819b01bc239406980d219e40d94069819a01a2043c0870cf242345c342578efa02ca043c0871baa1b14690419386b61fb2066c6c10d9a2fe2055cb9b06aa0d7460c805f149d021e36086cb1a3d00de1ac835306b62edc02f8a3880431f2c6ef4005832619cc0108037051a001455083c10a923c3426880870efe130c983800710b60c8a002c03703260aac0c98005004200dc14682930bea19cc1a187e901560b6467c84c304ae033445540ab8326001401b8021051a0a4c1a186e50fd219cc55083c11e1a05a43bf92f101550d0e761819285270a4c155c6d71d850a4e2fa85a30ce615ac1e08f0d01f21dfc1559110851b168c5588192806f0a4c01b82d9000a064c33987ab068611a43f486d719f20a34055821b098a0c4428583df17d9142e10e8709276913162fa878f0ce605a412a82fd071a12648ae4469832600dc339937d0bea189c1d987ab0aba3b0416c92e1098a19cc9be81f90f1e17d431387d108d113163d581f90f1e0b642fa820109322e74965843f098a22bc02e44c583f217d43d582d90f1e11a21c9d38509b21654683434383261eac01b82d9000a19cc72a81f904020d0c3f486d719f2469c1c981c0868700dc0c986730bea395410081f90f560084313855501da15740738ca0862b4604207428d8f5619cc1f081c1a76a3a1c9b040cf968a19e45a44037800a00dc14640cd843602ae2fa87ab0f1e02ac3344037819a064c067851f0ce600143d586d70bea00dc31287e900421e3c18a8419082a0f843d585c70382445a18ac193019e1b940668c47004215040e280630122070610e811186da0c72067c7b70f5603340c992bf008a1e3c1d989eb0bea00140e0811109324b4c339855d1d8200841a187770fa2221421f83e900ba06f49b083150212033a1a1c193257e0ecc2fa87ab00421e3c5e280c10192131400e89a682234afc1d9804513d63b042fa87ab0f1e) (ReplayFast.packedGroup 6 0x1a5409c428d8bf20a321d0c1550342138c08443838f963b3a105c20b04110d0e2c9911c842f1d2410b42a38b1e0a8a192c79306490d0616c8e0e85ab1b0484e42cd8f2212b2158c6db05610aae43c85ec85531b4c229428b973a0daa0a1c1430a5e14a45464287850e0d5c3c4428794da0d5451a412da36e35b4096424384860d741aa8a7484bf0d5c518424397720d5c51d41e19cd24e4c0f041cb871a010e02183ce82ef00b478640d38fa6131c15940839b7a163c6b1406992a2350202bc4670ea61e6c17c82fb03d603448cf8507190d00b61e183b110c2444493a400d800a00b4069800d00ae15d42c883ec80af034c006867325c2020a01ccafd06a62ca2006c083001a00b4002803915ce0d7438081b5010e00b401c800d15ce0d7438081b5000a19e4587832d070500e600280d303360374760800d005a19cc01c81c3036a0be412a82fb03f2039c07692d300361fbc1ef81f3236a015c209403980d206f4006806900be00e2067cb0306aa2b42034c00501a6066c06e800d04aa072c0678069194a090c0bb85be8487003412a800501a6066c06e81cb019e01a4652831705f5072e0068255000a034c0cd80dd005a19cc3d881cb00d206642ac8ca5048605dc969801b07be105420780ad00b1090e00284c5065a090a12ac3e307ee2862121c3fd0fc6265c4ca89991302061c4cd41cb83363b0433983c11d860a1c3fb81f9039621841ef81f31c32104a069c0d30cd500860108a7706aa28f2010c35706ba2eea006c3a1004200b43d88255001a06bc239406d85aa01b2006c25f048611cc0da800c84cf17fc1ef83af099a4ab212fc0210cd619ec19681c31339090e010802d16e900860418021048619cc1e08169033607e4888918908e5008613b802080d307e413340218042090c76089c50a160014121819b01ba19ac33c80690042097c8d0800c833302ec6ba819884bf1e144b988f110d217d43c7832d132a266c17d82f901a20fac0fc8729132e26643e9882484870a2c33540698d822dfc76086848043020c0348021019f0f045508f0d050e03bc2619138804300840da8472804319ac33c80cf00422e12067c0cf0f96090a067c02d04be06ec76087010b2e033a12fc78510d200141968383132a066c06e83eb05f20bec4cb81f9020e0ccc2a083e1017a118212ac32b2345064608084f1257208040c841e18b860d02043cb13065a268a034c02d0ce60784043806903fa30b20f0cec125c226120adc53b09fd00860e1800d81060014339800d03360374010819903c202ea010c005010600340cd80dd00423b04016867325c226142fa815b0f0a0bec17c80d101ce07e489c92d307be444c1cd841b04ee21a44b988ed11ba087c5cf8b4c843f287c5978b5108a62b6206ec7930ce60372010c00d010619cc0cd80050042066405d82ab03c30aa410f81f905f1066e1008254804300b46998083001a3b0433992e1130a056c3c2802110d22d645a48ec1005a19cc97089850f26001430d83eb04020372006c00d01a719ec5be400d82b6020c016819b0f96097c0698a29001a0f8433980050bc61ea43c288690f262d240f0834305f627840fd81f501ce12e4115849916c900360168d3303361f2c33f879b0c622d240068b58833700b45c340d3805a034c5bc40dd810a066a069c02d0d862e1a006c78510d223b425b83eb173e0b3406980dd22560fe42f985f10cfa24bc0064701945219e45134315862a28bc1aa8a428dff167c373847700e601bc76c871c8ddf43b450f45798b1a33ba0adc02d284a1bbc2bc8ec10cf6056a377c5790cf21b1e363858f0b2e2aaa363cd430b262a522cac6c7152e165454246c78b2e166467a46a381be2e7a0c5c51f03151a163608b368cff001458945919b7219e42c8466b805a2e322bcc5791532164c6a345798b1e165c55743938af20e4a321cd53012118be1e08bd68c470f0c02084ec8a03153c273854f0a0203a2308c1d3173e35ba122ceb5048a0242307c52f0a5234c22bac6730ae9179e16d88291e7900b6471802c8bc71dac0cd41638cee0ad2030c06102c63eea2c8c59106562be22c8c005161d162e5208cf30b1634ea15ac99f065a2c3a101c797103500b6101802d0dba19cc04181b70c7228dc0fc80ed002e2e720dbc77d05ba0b7c087d2d3075502362c887c51a1900b6339802d011a200425582030dba208a046c10f04063bd43ba86dd011a0ad40448203021e1b740db8c3e840700b4270408d8ce61b7477a8d05078202342fd8bd70082218410145e18bc228e41ab8bb68bc30d741aa8a728bbb2db42978b46821f11a4087451f86b60d64509410f805a147c270810f0105147e40186730dbe128441142e985d21a8a262ca1706ba2b420c5c18b1429129645882db0ea111a65b9852f16990fde1ae8bbe821f145436e878f0ce62e5410081f901da005c16f91a705f6016405f80c3021e02242d7843b0bba160a087c7750fa622141d5843f07f621c2071c10f05f500b601680e307ee115608083d905f6107e1e183b113f10fde0168005036a1fb21c3c6dd114d038e01681bd01c50d06263881d0681038e22a89c5005a06f4071436f8efe0b7c3e3436b85f20bfc07e89f886a3173417e40e3805a06e407186dd1199038e016805f06a206d401cc47300720d540714351805a1154041805f036a))))) (q (q (q (ReplayFast.packedGroup 6 0x11441168163087d08b6028822d06ae097a21fc6610b7d0b3665382cd1935018617c82df05ba1df43bf808525a606dc08f862d0fee13ac2c882ff002600ec732881b087e0182275c77d05be0b74969862d0fee18ac08f877f09d618e43f2886107ea0e6c2e58e651ed610f230fc7d10c3d05ae07582d90f2607d42e68c2902d6251a13fc23f04fd0ee632383b8864b0aec19247639c7a11da3adc69317ad181616c92550c0a218220bce3d082d1d2625084108d5b14fc78e46618a6a26945ad852b16e1177607380f7003512e656c8b9f15ad102e5948b1b16462c843b18b188407080c00681170f7225a440f89c50ab6003408b85bf019e0d5456e879b065a26541ec898a85ab3334460870f130a0b54006840b16d62b845a28b0f06aa1982205c5dd15a22b7456b8adb15c60b4c25c852f081517763cb800d0f0a0d544ab8467127202942ee42d5801a2c9c5928b1916422c7c2f782d4883f06d404342fd883e1ab45bc40438086273c17e4421944a288c50e83eb14350b56376842109220b5212fc32d130108b6116835504bd1cce59f82a316bd1ab636586ac8bc71e14434846711da1d4c3cc879b09b632022f0c68925c1066e73783b1215d02160cd8689010a178a2c6c6cd0d922b7a2adcb2916422c9c59283ed1631088e11193d125e90146581832d132100b62a4802d0fca006416e805088df38f4237405180a20be40fa8614883f1b3c35642cd85ba1dcc166859d0e92107a121c521260d008617f80d10486156c0104523a2963512121c203001a0afc41a882917c61ccc7ec413d9b1a36ec2918d60804320d4a128203130a00343c287b912c625a44b288eb126a24a440f87fd0b1a0a1c2df802110422e7c2f082430eb604f23fec00d0ff920a60068255194e119a3fec7cf0f96166c660410f83f2043a24fc82915ca1b4c59c4061930a080c0068ccd04aa127c03087fc8a5b161c51040618a5a2d3c50f8b57165e018458e4839965a2d2436587578f72119c4b187cf0eae23ac26c8b1a906b0a145b88b5b0a462d2a087ced1021d103e2cf84d6815b103c0568414905f19cc31f800c90531b343658ad4904b18c44d54823857610bc2e58902903710ec43e476b8ed6006a2cacd871ab6148c6da449f8f0a119c3dc859514fe258c4b2849e8ed31da47ee481182062044430481781f646ca406c7b912c623ac48e84dd2392360c68f807b1aad0d2e45f834a8d6f0a2435b476b85761daa405cbcf10150ade41e82b700351d263a4886084b71f3c3ab8cb904b63312070c3a901c2372a025c04b08d9100e201846c8a4b237c292852f198d202e68e86d317ed1fd636f84a10776453a231c4330549096e1d188a904b5107e20f846287630ec443047e582061d423e3c835105d1f1682c813b1ef10e7e5288dc081071e242c7839f010512ce3be82fa815b02b4259436192ae0d84562892125fd0ade15b867e8f53023c38546b1802600645ea84990fa210f2127c6b1049d1e266b38d4f1ac519d633a8db68ef3352c69b8c9f1a7d1dae21a839a87230e441524197832e09ea3b1c67b07d51d862c2874b28491d662cd82168ea344440bb474b8fa231c2015c7f5027600aa35ac7871ded185e36a86170d691a1e00b859d086a1a1a3a4c435119d1c4e1f284108903120400d47079a2214bc67b4701a5ce367a379c2490be51b167da904504b240da34fc483220519fe2188e46836744440d9467d8dda371a336c5cb0af90e361ef838d118e19b233cc6790d9a1b2c3648bc68cf319e45f986d31a3119e636786d1179519d66d185b31b1119ae6e18dad0b663652298c36b03ea07ec03b4367969a2cac5b989a716ce14c4516429390060a4a14bc29706ce29e227bc2d90f2606cc27f84f680431bcc0108466841b460410687c68cbb1f442fe8c89102e006a32cd341054911262248df11ff5191e36186c116f118e627287f70c590f362fa83cc8c630cb4582424b8496093c04791b48c5f477c93e83788c5317d467c87e90c4d186e888825c8c2b27e438945ff8b5211d22f9c70b0d6d17c638585ed907a1ada2f2d15b2589170e2e183070606414a2e1d02d211d16fe10184668b2f005c00981068b23389417f458d92c623ac4b284df050f0a1c4344579811e071a2bacbb3178628cc5e08d2b1355155632c8378827f04fc6e0450b8bca3c0a09fc13f1b5513fe17c82fb0082454a27bc65d064513c62cb87cf06ae141a14ec6750bd61d8209ecdcb027a1bb414e44bd8fa6168425e449f8fc6127c2bc8a7c89c7288c2c68b5e842f085c23344c78f3214a423344ad8a5e3192071ce7101c506663448198893f1b14445447b8b3a2ac2239c6e305f21df416f82dd0c5a0edc1e5801a80d301a44a885891b2d118637185551d820ef41d2849f02ae47e493c841088a707f489782f907660f144fc418383060f2496c4403a3f2104210ac317069d00b610a802d03ea11ea1fcc6931859017621e805c87732ddc3648b8682030ee408043f78836372a1ecc35505450ee61ec83b9051501269bb8c450091040675781010d3e0f621f6c6ed05210dbe3b9836f07ba27e219bc6e50c521df431c8a36853b0cdc32341938f16064a14dc29b05390fae2978402831316b40c443e38fa618520c8c9d503210f3e349862e81771a2405d43c38fa213da0f2c60103c90d9636483648273) (q (ReplayFast.packedGroup 6 0xe4c1014405872632bc202440f80421c7a202c3cf08ce05a60b483d4873f0e7c01087ec87db1f3425f850f00fe0fb45f48e6f024625021f6c1ef17e10ae615c850082d31e443e687cf2782312c61086d502d10fa636786c90e0d0f566298c3b07d630ba1e3c1c3078d0f3e2b49190878f0e141cfce55187d0e4e36886cf17250e160e1817686fb476c222425b8eaa096a010c7b1116200821b7c4c10d0d0d461e3861a867b1f642cd41e98c0207a219cc7d3081d0cde0fe83368657180c33f418f8986174209cc139031d069e1e381a6834712fc0d1412382461952078c78701e10c5636183d485bb10142ae40a185c61aca005c0a100150b565ac8f1d16910b1e6de83eb1ac50a6e5a683eb16e50a3e36786aa8147274405191da84ff19cc270800d10e61bec772426395660cf466b425f8c7a0c4c17f42579b522b1c1be8ce68433129c375846a80f301e46b540b38f2212fc3d681250caa143c05981b787ba27aa0b1c5a30f22058a0d5c5fd100622ec61e889c83272d345b983eb1675064656f867715c1058e3d2867901bb200c14740a583be086203cc03b00f1022e3b7878f121600ca011c163036a008a028c0a5171100e6242839e8047058c0db8327004500ce3bd877504ad008e0d581b7004600cc29080390aca008c1e080330a42064201cc3c109a203740c880390fee15ac2728149025100e6131862c8067018461f8023078203741e781ab007206dc03080510a9e00cc2688191055e00fc04584510325022e372826301150646350816517be1392011c1b70046299c34485f525be33c416a81648047058c0d581b70046064414289af239e3f4a0c8c1b70356008c0b281910509008e0308c3f036e00e412f802319e203743448a6707d2059440c829b0e11097e0db81ab284a00e40308051004617d406e868914ce1eac96f839d1e621afc6e7821104bd008e0d581b7058e509401c806100a21e1401182af05ba329c0c986e503220d343dc896312d2207c848893f114a1a0c34e872d129a1c920c9cca70f0a2614108819308ce253c13f42dd8f86475a011c1ab036e0b1ca12803900c201443c28165037e008c6538191069a1ee44b18193050202ac1c292dd0a95064e4c28211127d064609291cf1e0a340c17292d30c59008e0db816503560b1ca12803900c2014417091d7288a3c14725834d00460c743dc862d2242258c4b483c50766064440f871d04ee064c848851f08cd0b1e36e8803058d0b56057829b05950b36316827100450b1e34982c719ca1df43b7892b063d0ac632a824727261fca14ac79916b909fe3cb8c271b6e1cb46ec4263a38e008a12fc78512e6119c478875309b22d320f4c2e303d1091e25f853f0f5a049429e422d86d24972108c51f062901ee96e925d063d01ae22485748073047c1e080390672047c36b8a670bee1b5c32c403fa3ae51147259121063900e60db81ab0072047c2fb878f078a0ecc6378284807301ec10886d7023e17dc9e7869314ce00fc11687d1078a06dc1d989eb0f1e09fc09a806b03560e740308051007108b61bb84bc80f7084401f806b023e0f140db83b313d64f3c36b8a670d2606ac1ce85f70fa20184028878f04f608fc9698135045a00e61a689c50f72258c01c807b11d60e4c41c422d8b420aec0b9866c807f084408f83c5036e0ecc4f593cf0dae299c34981ab073a17dc3e8806100a21e3c01f8197047e04d41a687b912c623aca128039045a20e424e86ee842306dc08f825f048e1b5c53393cf0d2606ac08f839d00c201441088262848f0da48eb824701ed098e4e2849f055a1d5a12fc11f279e1b5c53386930bee19640db811f078a0ecc12f878f0bee31bc9e786d714ce1a4c0d59425023e0e74028834d093e09543ab425f86d2475c1238536843308642f941ab80c206aa101caf515de0ab415140f7878a0ecc66c4039845a00e41a9820280f7258c47580f700f62d049c28b5e845b2bf4576807b15e9080e590807b163107866d593851acd01ee4b4881f12c6236403d41b7962e0cac0308b00835b1a2c524419395da2bf463483ed15f1064657a8a231666064c5b641698b3a19ba0b1c061187d04c63e78b2a807f0ac401f829482072cec2258b6681ef2cb49c28b3081e704c40ac407b92960a4420d807a819f1664131407b8dd63bca03cc19700f2023c128406188a6018407988b1019e01ec06ec68902d1033e03d875b1caa01840c887b101ba1f0406782f90a420dac0de801306de045a06ec77d0bf217ec1a840cf80f6047c030819100a20be43b98985194e269c06e80f703c22714618832d019d03de3d88985194e06f410140dd837a0b5420f407b80c20ecc14540619caa22c43d884730041014633993cf00190086010817705f20bfc2a2877f0ee60b742ee83dd107e146a010cb8f05f20144010806105fe034407b808504aa01ec59587cf1016070c14285e2810b070ca12407b81ba1382030c051035a0be2010c05105f20b7c16e81af010a4b4c0db811f03860082028c061020616d4028822d05fe1f3c068816303761e1443488ed04be0cb43188b070a4e01ec584425f932a2e7c4cb4177934e0cb458b41638d9e1b44412410380c20a9c3c282f905ba1dfc0bb82cd02c616d4228822d05fe2f3c49f810312c6037433087b882c70be403082cd0efe0b740bb85b5179e) (ReplayFast.packedGroup 6 0xcfe10c86990f56153c04c91cd01d21dfc0ec821b23de489418f4209836a0822043c0872321082630482fd0c121ec434c81eb04120f1c0fd81f50f261eac16c91b301ce08ac24c83a302f60cfca128005014f029c8c84087876a021a19fc7930f560b648d980e704561264a1280050f0e0fa4292814306ae151c4ae86b5061222843ae87d10db6187c2d883ed1d0208a4329833f06be26b21e3d42503d6001430482fd050a46441ea835b084108260da8609035e1ec434c821f07460bf410c93d30a9e07ac002845102f608243fb86db07d613b41ce916d078e0f8a0bdc17b2889087e3e9821e841306bc22886090f621a6417e81eb000a082418a8405835e086421c81bf0f063a02104c6090f621a640d78451043207ac00283eb0412194c21c8e81078d0826104850f064e26b2104c6090f621a640d7845104324f4c2a781eb0f56001410489eb0456076445a83ed078f2e242a383c70d050fb660b86ba87d706bc07c80e913d6086c8bf86a687c722941dac4dd0f32332a18ad1910d06229418a868b15450bd62d4832b076a10c4136847485df23ac36487df0fae1f841f185eb05de184c17a84de85df23ac448891d0f0e18646c882ef09aa25621f1cd85157e1a8c6ac43d1800a1ee44b1891d2392371426e8a4f06ae31a455d8c18878f14a466543a7a22214021d1c83b1576326a038c5ad00e2334a1c8c3a7160d003600681b502ed0e164a384310a610d862e286990cea4402184c60f0a450b569df880c858f168440e865a80a32e140288b2a856b128c55242b190d2395c35a42a98db2118a151c3df07210a26200840726ed09963b68ec88433006455c421792d624542b1421597b212445e04087858e34a201ac2a91a45003601a867b171a00d400680870c12200c39584e080af297c98940358e3e05dc0e181af08d21c7c0bb81af010e070c10b88b11e7a07ac06880350f362d34516814d067a1ee426e896317121f741328ae6806b1c7c10b8f3d01a222c40f582db02ee06bc04381c30c1200d46518c8f067a086465986c900ae13142f383af04fe327410a87290cc632c210cc71f02ee06bc64780870386328c79e80d10c120ce464e82150e521294658821911dd085e38f8177035e070c10b879b169a2cac5168b73029a1f3c1ab84670f721afc36186c90da225ac5c48b8d15ce245414442178e3e05dc0d78087038629ac63b8035191e0d5c3e782a3056232cc364919f092a085a158c4a1056a2744253839317c10a8e38f8177035e323c0e18ca317620ac436882a2856b12843e884d7058a0b5422f84a685130b140df828909e6319214dd37f239232aa066c8030535000e36c859f08661c5c00187831c7a0332158c79b162d086637382c50942086214dc6e70b3e10cc1f1876706121bf4144938b019909fe373827f05b6128c76c864284ff174c37f426585b606ae1208eb723de3b620c8c4e30b2614b2043c6091676099413f871f04ca0a6c33b867b001a19cc0c884d3035e021c0d582b4853700343e784e110e62cac0a28c7a832309943db871f070a114433b867b0d9e00840f5878503222d241d1863306c1064601082a1001a19cc3c981eb0f0a1b5406e85af05260ac4157923d18f606444378a2684cb1c7c132829a85ef0e4c17b42d593a20b1416a429b870a0a6a17bc579113a1c3425342d58dea15e4919882c85630b6c79e814500820e242b8834e855336dc1f58d5c84ef1f345b34265835e05da10acf3d028a0b6c10a425f894e27440e28ee68247048c29c421f8f2213042de83d084071f443028f0e814717f45e240218042008c5be40218042028c75f82b082d34ff457a40a788420d5c20540a39676028c1e3825f004239542288169040630fc13b8005098e001414d871516b9028e05183c700423954228816916e6029c5768ad516720cbc0f78993080a467a053c023078e05a40108e5508a2097c0518b73187e001458080a7079e14a42908a2d05360fb45ae40a7800a0fac26383cf0a42029c56c871515ad029e3c2897311ba24fc4a78869123e466c26383eb03de204c9b986b5073a17a43ae82f701a20b5414886eb014e1ab4276821f16ae1fdc98140a78f0a10845a382a92642029a051c0a3004205a412f83c71caa11440028b7304ca2bb419783cf132610162978529165a1c545974265878e05a40108e55000a11445b9825f15ce2c0414d8813079e2e2429485fd18f61bec5ae8897224e099212fc02305fa028c405402180461c7c010825f10e60f1c38f8177167606bc14d4087810e06bc5a443938d1a23820b4c3c7004605a41c98e5501460e7e17e845116e630fc1cf82778f9e09dc55d8b2a873f00142638b3b16ba068c14d40a38cae028c31e439382d2008c3d8871f1162080c12f928705fa04c460582a302ee06bc5a64203878e2dca0b4c3c700461ec43c2839f02d24a1c34c8679081e114415883cf16e614bc29482031242255c2b48ea88407080c0d184048563395458041a3824a1eb409181a282d30e7c1e380230f0a103c72a800508a205a440583cf0a422dcc2978529056224844ab87c9169a02cc5ae42b1840610143d6839314e20ac2202cad9092e2d52101cb45092e2b5a0b4c451000a10143da8c530a522bc40b483690a1905a60028169080a14a400284050a42080c57882b185620e4e3e880b28407))) (q (ReplayFast.packedGroup 6 0x187c44a836f05461e5405685210f72258c4b58915123a1e1c228828f04c646448e48ccb2212368a043c7d1014500e60fa82f50c2900d60018e5503d646cc01380fb11c200e401a86e70db609bc8eb8086807321ec66440358006009c47091b301ce03ec8e08e5503ea07ac020800501a600d415e826923ae029c04384810071021e8e080050c1202149df8143010d029e3e8883d0be216c435d4035800a009c00191b31caa07d4069884d11c2039c07d91c103d6010401a83af00ca00e413f848080731824184803880cb0ebc195843104da08ec2374035800a009c00191b31caa07d406988e101ce03ec8e081eb0082182401a93bf007203a41a68285101900e60028317288a095a01ac003238246cc07d8085000a009c72a81f501a6213447080e703d6010416c87930c121f4455d883d02d21fc403280350f560e34290828f014d00d655d91b301f6470472a81eb000a0a141a687b912c623f401a8057007105a6193837881d31f4c19240d381ce010416c87931992078c19982b30153001c42240658b96196a001c003187d015626587208007070c0da805510f6015401388e100ca02a400180208153019402a802711c202a41e3406580aa009c470854f00ca008404c818f01d207940f48237047e1c22032c055004e18240698daf00c9034e2a785a9111e05ac0ec91ee80cb06fc10f93d302f6153c0b594230fee342435081d9080a497202ac60900ca151406981b5004206fc373805506da0dc41be4065836a07840b48285004e2384002814d00420d343dc896311d6068c15781ad000a0d3414287b912d2207c4b1891d004e2384364816d00ca1c9c24681fb06ca1bb41ce8b891576464c0c341fb869a0a143dc896311d605340fd41a3800a07841a68169050a1ee44b188eb004e23840a681a3035b359c5148afd0d462d620d1c14d050a0084373828104f601bc0b694110d9206b40d141fb944e2d5457c86a3168907860da8005069a05a414287b912c6247401388e103d605b45c091c9069a359c1778c6c82db001402b816c835b0bc458041a3800a04c414a4169800a068c0138169035a099c161854f0f221b9c04c85a9239a0eec0c78777260e0dcc2118128835b153c0da80210dce16a41dd888f031e09ec98381df029505a601388e10c1207ac10c834d03c20bf40b4826923ae06d4228839f0d0647441e88529035905a601386090432078447081b5073e05a434e836923ae511435081d9057105a601386090432078447081b5073e114417e834d03d600140b48057220e0f420f0c54f0b520eec447930703ae052a0b4c609004e23841cf81690a522d720b6c6c7233e441c631416b8f560864311820b13d6079410d8ee7063d052e12e814b09d9015678289af05c609c2018c7d10bbd009e02a8e55004e00c40fa81fb0f6218240b581bd0ea21eac8d982d90f2613fc1a086a70642194c32692a1018105ae34c84ab04bd056e0488daf22a9015661f80318386009e01886e102b61e4c16c91b305f207d402a8027058a27443468089019a06840cf816d10d503363d682d905f207d48d9859709fe08bc8ef8322811314ec0cd84bf05b20be40208238804f01540ad91b30f6200c43708005004e045c2ac89d106d225f4442808903420bdc0c980cd06cd009e0ad805505b20be40fa91b300621b8416289d106d20db44be831b1c6a48cc44e83b10fea09f4253874d1676009c4d3415b80aa30fa069c1250432084c6fd89eb23be300202ac031064e2742018c6090f621a6402a803103c246cc72a81fb03ea056c16c8793066605ac104828901d6034c11cc5c906fd08263738e5503ea07ec8d9833305b21e4c32e83e10f56165c27f822f254a1a9c9418401080e193433888790fd611b20b5ce5503ea056c11c405d801210dc02e415b8a76056c0cd85c8806300c472a81e08063015430487b10d321eac0f082d9236600c408b8559041203ac6048007110a05ac11cc0050325082616c87930f5613fc1a086a70186193400388850f0100c60f091b303ea0b643d8879300aa182434c87ab230a03bc604821d0ca6299432680071166171410486e70b520eec4308811112a101c01888ad10ea11dc09f87192502215a104c1fb03ea46cc3d582d90f2621841d891110d620e6a0f0cc3f00ab18243d8869903c20f842a2812525a21be426584c90ae6086c104826708ca38f402a83bf08210826109801a83c3082472a86090f62082419f826b0d3206d4001c6e70f56000c17091d7288a0da411c823d064238f409091210ba6006c1df86fe8007053414280050c120c540c380030772329c14a82f11839061e0c382850d92184c3d987b912c623ac0f04187993605341428187052b0a54233426b8dce1a642a785a9077647341e481e9046e09ac3b1433f8412099e0da8020841318243d8869904120cfc8d980e7035e47040f580050c1225c41d7826702f60e8c12b83098d921aa212bc2bf028646443c38ccb0f3213743dc825712c5050e292814309360c221d1c43106564e5c136826908be39da19fc2090c121ec434c833f036a02a630493d30dce07ac3d5800527860c548eb82e1226e08e40bd826d015238f42cf8cd2862b0534142860907460ee418a43a3850a000c1d186c90f661ee44b188fd00710e8e15f82852322061e3418ccb23a230ec52b81871895) (q (ReplayFast.packedGroup 6 0x31b461084b7072a1b246178289131213c452b407d8ffe4aec0358dc90f4e193c5a68b8516ba2cac5c6879d096e1f3c1a982d10e7101ae3ea80e880cf30248ef812b0641018e16c8e55236603f4075817f1811015e1a3802980522f9465f8c08805321241904001a37a155c3ff87a70c12000416c8e55054247d495d8c08800346f42a180010372489401440018aca0002023c54d237900060008a610af209348de9365081a182410287ff0f4e1e3434792bb0a9a48cc2aa8101008e00ae0158ae6808f04244ca808912622602000d3650d2e1f4407482ad000100a63ff83790c820332000c0010ffe4aec014804706e20332023c1b90c8100a63ff8001037248941bc40019b9246f430493650a9a0424200840d0ffe4aec10280010022003c02387a702ae30243be80570db201f2000c565237a153406b87ff0c124d9495d8029107a015c0b281c70126172c8de80630db201fc3c6854d0ec21fdc35f8109081a101c3e880e90d36081429086730f4e096c000806703920b8c30f8c09096a077c044814700d63f747ef8259101101ae3048205016e0e3c283821480cf01fc084869b0c1208141c0865b0112051c0338f5502763f1a033c25b0212182410280b7071e0854465857480af1e9c02b82e3014a302202bc7d101d2055c0a186f280534d948de83f508021034203854d0ffe4aec3e880e90a4219cc3d3878d002a005c1728157134221544eb805706da0e042f48e79012248cc04980d70e160424304820500523d547f08fdb172e3f8a014c609040a042400080290b961c2c3b0869b016e4e541c78ad300d61fdc033859f0cf22b943e787870f4205842af8343110220dc73040678e161a6c069844300ce20c474d81611fd21e8409f4161839a422c119406b8e9619b421c806a8113182410289b501121da20abc5790441050e1b680cc82470b946a641138cd64022081d2a9247104062e38607025503a6170836902265112072c27d0502076411640d38e16079c21c80190c061bca066c9a10ba902a6381869e814f1b6415184310735028e15491c302e620f202bc7a70f1a1dec3bf885480a7210c60f835b14f1012e2d4804b0bfd00e60be83348007000c304803900ae014c35f86d10eca0b648d981bd031a47ac0b183bb02ad014e02b8039000600143c3860900a61e4c16c91b31caa08c470c81eb05424ea410391f523ae07740518521037a06348f580a9014e30243b8918b239a0e7430e891f04aa040a053ce550462081c0ee88c505b21eb4101925511a6110445740a38006182402982d900ae00e40538609000600e402b80531caa08c410381dd23ea38648d982d90a92221492a80a2815b3954118820703ba47d48d982d90f2602a62e080a2814f06f40c640a39c6a0c741b6860a811307bc4c6407b8f0e46a202bc0030146014c72a8609000608c410381dd2752475c46281eb0072015c16c8793000a203c29a81011c4231bc92a825508a2326c3f58a9f22d9015e0298e550c12000c11893a923ae07ac001800500ae46145b98b4d16562b9c1aa858f2321015e12a8b73145a164c8c84053987e00e60e180030c1200e472a91f503c608c49d488c5041607748d980d1035e014c02b86c30da22f3c07289f517d2300c5ed85670836391a029c0390006182472a8231275223141058057179e0ce4029870480af00e48e080030c1239548fa82312752475c0f181eb035e00141428255029a464201cc1c30006028c01c8469036a00e40a6807a8073000c0518609000600e40da8205004202b4290888f002a02a40c880a7000a062c04c80d102f6015c64d81ef011102b60da80a9032201ee0018005031601ea054c609000606d4102873b0041029e27e8bee81471b445734097824a0584232821b0ae502263c382b0810f1f8c39985870b122d0203dc3cf160101d66418b7280af314c6218c210f9e131a024c6a7017a302201cce2122d2205c3d680050246008404b8246806b1b6421982a50ef6172c778402789461c4a001c035000639540138005009200e437384f51c32211201cc049007200d40018e5523660b643c98027000a182470c884500ae1eb40e581bd05ae033202bc0051caa386442291b300820b643c9860900ae1eac0e581bd09fe13dc3538413043a445a02bc8e107fa001472a8e19108a07ac304834d05aa395470c91b30f261b6c40383410b2e107428593068093070c01a4039806a000c72a81f5236601043a84035800600d472a81f52366010416c8793004e00143d880890072015c03d80eb00ee16b40248075075e128c73b8059073210bc8c08845082a283c2ac407b804e000c01a80890072015c72a81f52366010416c8815288a021c3d6807b23de071a043c0350072000c16c84ff004e022402b8e5503d646cc02087b1000a045c2ac8f33014e1eac35384f7043a001c20b405791c239540fa91b300822aec02b8077075e0e1202bc7b11caa07ac8d980410f26001430483410b2e10240618087019a045c2ac85c506c2440402b813e807302243738003004e00d472a81f503d646cc02082d90f2600148c2861501de00e471080a9014d022600281930006009c47080351caa07d40f591b300820b643c98005230a1854077911101120ec405480a70db6028a054c7ab112a02a460440a7869a14d426e8b88814700143e88abb107a) (ReplayFast.packedGroup 6 0xec1298001063a26b4350814f22ae00e4381817904a2329c336805b0b8a027c21e8447050a120c01190e121fa11347e2403984760242017cdaf00a90096221800b019a1b9400883b30bf218b431380170032004c076803b021a0dec02580e9026600040328039004a08b4134826d063a1a8423c814f22ae11dc2e28023091a0d3414280b4804b033400586e50076012c09980e90022006400b801306f60ecc08685f90c4e18b40328039037e0094912831c804b00ec000800b00960334074801106f60ecc08684430dca17e431680650266006400b80130c4e00e48eb848102f200bc142834d0b8a03b40a7915701f20092017c5c50e06120c33590e1201e420c856909f005e02e40e781d48073110c076814d0002392c5f28007238e475c35084810b96008c1a68285004a101c01c80a919b900e638180b316dd0096201848d0169008e38184830cd643148708f8701364db2008c00b019a00ec025814d004a00441938038802303a460386e5002207dc67480e50046065c339803f047a08fc2dc80530906349c140893f055e253c3928de280731b9401a831d0242006c96981ff023900d67258221011e0af405540258076012c06680e900161b941de80e5004a0db41b48be500e6006c09089d70c4e18b401a808b06ea00e2054c123027d00e6339885f04ca04842b9836900721e5406883a1106a17140a680a90f72258c47586111699022e2f9826d01f21d8a01ac36d006a08b48f78090804b002c06683bd01ca00ec02580e9029a301c372811d03fe27ac00d808b0242189c190831d0ce61e5410789170c5e392c4a9927d13d2001c3f891d705060f942e5802502b2104495e848d016a0a1446b813d0b2a120c02986c1020102d60a680a90f72258c4b4896b11d6207c48a85db16d6059463483a916dd02a633580a8804b048418e8e4b0ce602d41de80e902660c04290840702aa2e340a680e1004a1e2424187b912d6245425680b38d0602cc0a14025a1fa437c8388f8321d213e4243802481c3038434180b302c6370a070c493091e046c08f8b89024e03845c241278906365482c84f92199048e5c78b8501c22e2208fccdd0906436208dc11b03624c3208dccdd090641ec08d90ac823b039437282cc81b318bc13840b38d821c445568c6901be3512039c6e5002207fc1e580730239011e08b85590b8a30fc06c403b801603340238f5f097e1e3c29d847b0c960f048e9802901ca00ec05981a5021500ee07286e503fe00ec08ec11f1ad5042e3d689eb1276006a03cc127006e1bdc1104047819a011c763807881a70dd41bb831d1c96015203cc00b019a3d7c0058029008e033406983c101ca01e204fc1910cd6027c09f91d10d0a052c5b940e58dca17ec0fb862c80f3042c1e081830dca047428084e90fe20c4c03c862f099e0dc4072411d8ef610ac888410b878217dc08f842b03ee0e9c07cc7f101eb06fc0ad40d38a9e011e0238099987e2e3a02ac581015500de3d6812280431f342ec400b8042070c0054021987e0082019c77710d604a2013c2e500a900865c784b10017002c06980cd187e151401983db0045002e069804b004e008403a8b7301a6012c0138021050a001400080991e2a258c49a8b7d001605b41a6811d02d24f0449e8c690dd6119c01b85ef0d4a08a48eb82ac8133034c0258027004200040b880f516fa002c0a84021900606d42a780f9040a008436f84a1077602643fa85a924f236643a48419080619443a1402796e6009c2c380cd009601d40698ec70255009e0698027050a033402580050216127c760834d0f72258c4758ae70d9a06d40d6410b81a6009c025810b036a062a0b8c35915cd042e58080f5850a00145ae8b4d0f32131c0b1833d04ee037c0858a2c804f034c066804b000a3b1c01380f50052326c24f82110297131c5ae404b987e034a019c3bd1d821b8c3c787ad024a151401983db0c59009e2a780f507821b8c3a280990b523b040c78c470c464bc4025802702963ac4201416d8a2a1a4c2fa884b012105ae014816082d31b7434988031499047628a8693100617dc488400b8dba1a4c3c7880309423b041de83f9085232642dd877b0eea1dbc0058d01061d03e636e86931dea047468288d4804f153c04c85a909ca223c07c814b135a07642f680271dcd034e0698b8e81c31ee44b4881f01c105866f08ba502c2376a0b2cb4116a21a8c51141638262119a0b0c5ef0705044e01e8c5e81b30364084811282af44a4357824f0b6d051e2e48c66812710bc04941439b6e335c3cb92f6825729a40c88af310c60cbc4cc4101a51e1c8c3aa874f0c9103a634a8a0081af075c0b840a5814a359a069d3650d2a03360008b7c816f35fc33e8d7c80a32b9c0288b8c814b1e2467d82911a95025e3c982d90f0208c40d991b2812713342cf85cb0af501263d580488113200c8fa83930c5d01fe118809707ad018e8d983450f5603ac8c28e5505b21e4c2ac81171812018c0038531110a0e3203ec6db086a0a92035cced06ae2b3201fc84115760742014c369007e1eac43b40038aca0de2000c00100062e3a000c7a702ea00a40008585008e109c3e98681138900a6766800100d646cc72a81f505b21e9c3ff936525761a3c014406b808e000403e8c530f4e193c03e91bd0a421ffc95d806b1b924d9461d8c631886)))) (q (q (ReplayFast.packedGroup 6 0x64008800b0011008e3808d808033002c10287930b4e0c3438d8c5480171e3c36e8693003220044db800a80331a4c0ec80110c7e0064257802323b603da011c6931006002a00cc693002218fc0ec801901ee48f40ab874080331a4c36e81d907023c4c3f88e8f0e8d004602f8c5480170764124923d18aa1bf436a873e80130514102400788b61172002c00900031e4c16c8001000a001c17d8e55008201fc06681f90fa61fa43e88ec107c202ec95f805d25a615040a34007800a000400480cd0bea0fbc72a40058012000406680051caa07e416c87ad00621f543e8882b0eea1f9c8d984ef060218bc4be8011006e0c7c4278851075644e40ae837b07ba21b424483d324da4a8a002c009019a000472a823103f200bc1f74001800a002411891b30002039c11580070d1a212c0d44007801200148d9800101ce39543d580cd03f21a2496991390c7e0f7c0e04001801246cc72a800505b2012410e8001011214540484001800a002416c91b30092086c10e800b01d617341ef80010d124b4c40c863f0e11000600287ab00120b648d9804904361e4c118800b068a12646e49185004a395400380d1000206f42ac806300d222143398781096a374c5a184db11e225ac07f80228017001400482d92366012410d8e55000e08c43d58793019a17841e686891d82126404b8d1b0eee1f443f386290aaa27ec2b040058052002400591c11caa0b648d980eb00ce006400287a70f2a1dbc3b6877101a201048c28025004e0a2c01881f9008e00cc01a81bd138a261465387b912d2207c4b188eb08ce156c1aa84b8806b1b5c01f403381d64b4c3dc896311d603442d6828d0dc615b405382b5104615646538059080612341f8839b08361de40e98be3010e1842013c0190012002c8e08e5505b246cc07580670f2a00148c287a7004a1ee44b188eb0ede03440008b430d32009c29881bd0ab200cc03e8703220a020c5cf80b6806701a430840278002002400c800b238246145a18e5505b246cc07580670f4e0094002879501a2009c019858b015a0232013c009001639548d980412752475c068801923820b6407580670f2a00148c287a7004a1ee44b188eb00022d0c0e986990ee2009c019858f037a15645f580c7215100ce3dc896311d62e7c5a9402781462d82012c1bd022d0066004800b238246cc72a82d901d6019c3d38b8e801700940048033019a080416c800b0dba200c349810f0c5e03bc07384cf00ae09941b8829280170024013804b069a001401c8025006603340fc80d10062013400587ef0dae1884312824b0376475c00c81c300a50066653834d0b2e25f4121803480170134004802700960d340028039004a00cc06681f901a200c401d80e7010a4b4c00c81c30016014e41a805280170b640054053930a09543dc8969103e119c19e80a480770d3400281f900620b6427f83cd008e00ec65381bb07fa00d2026c04b000a00e401280090066033410081f9006203ec3a883c1008e013436b8018809b0d34653853508a200d2005c3690016052418e401983f200c42fb8019008e00fa014c0250066033440186930c5e133c1b6889d06e2279a00cc20101ce3b4431381f9006200643b580291c6a00ea025c027171d011e16c836900160d2a01fc849007500e601280090066033410081f901a2009c0188039007e011c07384610bba043c002809300520adc1428c9b057e0d343c287b912c6259447586111fb20a1a023c6e3040207e401882d900ae13fc1e688150eda10a41a6800509ea511408b803b194e053401a403f807203340128009006608040fc8027006200fc07384610bba043c02680930b8a19ac01482b7052e1c0c60284831e7e05aa01fc20105b2015c27f83cd102a1db421486e303f200c427a94450ab2045c026806b00761c0c60284831e6a058201dc6f301ae044201cc0cd077a1b8c0128009006608040fc803101f60d440d385a9080e044c23b40358f7225943c282550f7a21a2019ce55001100c60fe8e54804f033400480250f4e04e416c80e900ad00968d98008804701b43dc40098012070c02540198d121a4c15183e480230f141d9807925a5002600481b50095002e7258be50691002600580cd00121a4c470400980160334372800900460024008887b019a00242fa80110076002c372878f0212299c95f81ff0766009a004c0090022002c06686e50032049406980f480330044066850901310026008803b019a1e3c0058ec1077a03940128019024a15145f381b7001100661de8ec101ca0094017878f0212009c264875f085e00a401882390dca0ef476080e5004a00bc3138407046a0062018c06f038d009e4f5801b026a4874013402f8f1e1dec3ba85f9021500960ff807306d2047200cc0730dca036401b801b1da20edc00c8cd50a0a0c740ad82a5045a47ba00cc43102b63a8c8f740118016033437280110032008e0fb8a668033006401d80cd002212a42fa87ab00161b943c7868914ce4afc050842d05ba07fc24c80290b8a16bc023817d0046030442288ad000a19aa011c12100660cd200cc0cd1d82004600580cd0dca004400c80250bf20ecc009801700761e3c017802306ea08b401882a30ed616ba011c00b002203341d986e50032009401a804b037e17e401794110c5a09a4a118017002603b41bd80e90266) (q (ReplayFast.packedGroup 6 0x94002913b100a150400c81c30b4a0f0c1d286690dc609941064019804a00640de806103f2080400987510f621e140dd849f006e09540988869038623b40718057134e315c01a8533005d00de01280190026127c00281bd00c207e4100875103761ec479e80d10386015c4d38037006a0cb42998673098a1d62009c025002600b202cc5ad00b1016e7ab8f5a805300a4468405980521d2a02ac0290aed01460149316808b00a43fc40318b3e2d9a017c66516cd00a6014878d171d00a63c98024803b00a4017400d801a1fec34880190089003634891b900aa0b243fd86910dba04e4018801b0bca193c100804b003a1dc43b9876f002e0bec313828b102a01640288583089e3b9c006401b8036269a02cc3fb2299015634887fb229a1a4436e87fb0e8e0fec1304029805218dc31a909280a3006409c80310b5d010e2438042809b17940108e18802b1a4c36e800f00962e52007c00f0029010e021848b08fa43a2021d0e508fe43ba016c00b16f9008e13793a88043155c00340118aa6001e3ff914d0d2e019401087ff235a1db48a69119171a00441f9869503d6001c01181bd03861efc0168b7d037648e449188f116ba269c9488b4c804700441f9800703ea07ac3ff914d0d2a2e340328021223246f45be8b1716ba2dcc91c891b124623cc4788043035e066c4d3885916cd001e8de8b17009a00443ff91ad0ee60bec1f98041229a1a549d481eb171a01940109119000e38d48f58023035e2df491c892311e2010e5ae8b731d562d32011c9a715ce2d745b981150a561b12003c04d00221ffc8d6877305f60fcc020914d0d2a4ea446281eb17fa2e34032876f22321e3428e83e500aa0164003818d16fa48e448d8933004607cc4e78410804748240c48050800f46f43ff801107e646b43b982fb00b2013402a807517fa44648a68695118a0f9428e85cb1c2601049d481eb04462e34339876f0eda1dc43c691a106e20d244e687db01c6001c208839d0086482465389770b0645bc0114007a4b6001c90485830046151c69c405982a6109202ac011009a06bc22a8564809b00443ff91ad0ee60bec1f98041229a1a549d481eb171a01943b7876d0ee206f40e1818d239a168c8c58f03073a1ba40e28b7d2472248c46e805506f238dc0264055971a019400883f303d62ff43ff914d0d2a070c5be9239124623748d68771037a1dcc0c691cd0eda168c78186e923160e7417d804127521dbc6fc804d8d7a106c5168ae700aa2cea01fc3af014d0046580801128062e32008c03f073a1c3c176806500421ffc8a68673235a1dbc3b9877117fa446434a8b5d16fa1b241b289231242247446e88f1129e01640e18b731d562d341dd855108a22cec51693e3092201341488b2b15ce0044024405980b246f458b403fa37a2c5c19489a7036a1ffc8a6869516fa1ffc8a68695235a1dc403585cf00ce0b3c3c582ed00ca008433987950ede1dcc5fe91191d7e2d74081803f03e2016c5c4801102621ce425b84bb169a39bc5b3406b8652269c034c1c316e5019e2c284e500e9004619880111d7a37e475b406597fa2e12010c7ff004244645ae402180ca2d343ff91ad0ee6034417d87710a06139c39b90af0b0a2dcc5808b3b16ce1e2c1799403171a1244365802080cb019406d80df134e06d451640658ffe46b43b980d105f62c02031c22527aa0de202ec0bf1cca0654013405b8dda1f2c36484710676282494784b709764d3202cc329134d01362cc804c80af00141c840558da6033a029c7f7052501363698456809708040874049830a2e3201ed1b90079011e10b87b880331a4c36e84ab1002006439e40459066172a01fc7a316f900f601b8b728077001458b4037807200dc4aa8a10807300140bb4037800a05dc4aa8037000a32d201bc955065a2e3a01ac035065a28aa01ac005142d00ce2bd818080631a44962876f085100be84b90ff0c8a439a014d0990c7643a200ac017002a469a013c109020e01044584025800a1c7a00ec7ff04ca4b1200dc00516020ca458b4019900246640e289ba802707f403040118daa09041628657105a16ac9e98219007a0b9c8c6838903564d72006c00d2332279a006c4ab000a1b74008863f07f60f9c9a0800d0032313c36e80110bee4f3c31f93410716011400c801d00260fec1ff87d10f1e006c05e85770ade0e1a00dc63f279e01142fb87d100350076188830a80370074796801a803b1e3c3c080c901e607b200dc1db05d5004e36e80110c7e0fec00c89b1279e00349a084af004a17dc77a83ff008a0e2c3e8878f0036007489882bb09320ba418580130afa1fc40138fbf0e6209f406a40279e1648f439f401d8c7e4f3c00d851903ae056408b85c3003a263a00dc045071617dc3e886dd0f1e0304013801a804b011493d942303ee0b1a00cc4af0dba00442fb863f279e003400c8025004f076435b402587ce4e043b884af07f64d0489880250afa1fc44884025818a227428b8c3d0ff61eba00cc1d7044e40bc63d40138f02459c0659130802310ec22c8936801b18fc61987d1001a0044397851280231b74401873e801b1f443c7873480170014006400983b2002436f84a100e24ea421486930bee0412004c00b040a1e4c00c80110012168406e40098032004400582052752010400981d9001210e425986168013) (ReplayFast.packedGroup 5 0x84006869711c206342f2800905f63724007876f0ee21ffc03191b10022172c1f282ab1c0a2f8400982c100a601740128037003342545c2401380161a5c470864f0ee6001c2a68021001a1bc40c640038016001c206804c8003002c0098011236200642e58003083600040038557134e2c2c0b78b088027002c00891b10ffe0d7c2e58003000e155c000812f1b92018c01f400380160d8c3ff80070aae0d7c1bc80af0a9a000c01780150d7e0124009877f0ee60094962805d0ce61a5417f81eb04e638dc01980390cce01140218b7c808b002c6e48b848087002c003854d0a4246c400891c9124624545c685eb1676158c6a5860d1af1004e005800300920d8c3ff802f0d7e00540098dc90032000400385570022153403a835f06f202bc29082f905f601140f58425063203440ca80fd0596009414f84b50ee20e5c962913900ee19cc20381c90086016401c8c8f09b623bc490829b000232a201cc00b1b9246c43ff80070aae0004097806306060c1401c90308087002c3ff835f06f202bc165829f2362001c2ab8001025e372400c91f900c61ba434d8033139a0c0c18280431ec640448159027013a057a024c00b0ffe0d7c45e403380022c5a001c00b000e155c00887ff06be000a00cc00b0ffe0d7c1bc80070aae00442b2800b0ffe46c40038557000204bc1af83791b92004402482c105320a7c2e580190fee068400a86b905fe10944d380370072046200cc00b0ffe0d7c1bc80af002209148d885cb000e15342ab801900ba0bec3bf82df0065006600587ff06be00448d885cb000e155c000812f1b92018c00c404980161ffc1af816706f1006600c8047807e00ea022c00b0ffe0d7c1bc82f905f609cc0d08eba806b002c9698695006900fe01b89cc807301245c240118022002a01bcb5d0b662dca01ac63f066e017a017c015008900b604786f1000500962be8b66803315fc5b340178b062d9a00ac5a116cd002e0058b8e802720745b3400f802e012c462400b807201a400c85930b9e00bc012802d00c207e4002800b054e004c573803916ba0d740d7800f002a2d349698b8d096e20bc5ff88210cbe04c200cc025005a01840fc8201000a002c15380130f62006400b83b3105e012c5c68ae7007228b436681af033a2d3409883d9165500be00580250a6a06bc142401980ee469c01a89a68017002c5be8019004a0014030820103f206640178b89170a00e40d7800f002a469c5a692d31da22e341ee8cd50a5e0fda017c02f026600e2017c5f70dae0014012806103f20664605913b040200644d381af001e00548d380ed171a00fc59d8b4d0a5e011a00cc02d16e6))) (q (q (ReplayFast.packedGroup 4 0x37243ff8063004200342e592c50ee21dcc17d8e65004a005437a400f801646c400887ff1b92018c0108009001a172c003854d00ea269c290800f00764b1401e87710ee60bec37a805d0342175c012891316ba23dc42c400f801600246e487ff00c646c4010812d001a37e400885cb23ca2e344d38007081a101c1b886f523b600640cf800f04f200aa007c00b002646c4010812d134e00245c680110ffe3724031800d0b9637e4003840d080e0dc400c80d1115a1a5437a81a1170a231427d800e8027002c00887ff1b92018c8d88021025a002400689a70b96001c20686f5171a37e42038371003203ac45687bb06d6004c02a40198a22046438c9047026e3fc2009c00b00122e3434a80110ffe37240318021001a1bd4298858d06d607ac5c28673026212d4019879f16fa2cac169807a801f002c003854d0a422df459d829d169900360058b8d000e15340108dc9236200443ea88b11e7a0b6c020800d004e165c40a80c3069e071c2e580b10f520f9400780130d2a1eec98280288027002c6e48018801f002c6e491b107ca0b6c1a78011006e009400b80310876051434a803d008a00742488b3a801b002c0108f3d000e153402e8f3d01d60b6c4588011069e463401a800b11623cf402087ff0046068402840098016193c3b980070a9a) (ReplayFast.packedGroup 3 0x2540279057104e10042038e37251a41340409050802b0c1c58b4013a05204ec7ba400f8016001c2a680210002269c00187c700ba37248d8801123f23c441fa8047258a1dc400b400d801600048d88021025a269c00487ff00061f146e48b8500c62c5c5ae83ad022a191481440098016001c01089a7236204b43ff8dc900c600246fc8013081a0fd40068b85001e04dc0a08f671eda19147b1400f80b604ec7e48fd70c8a3f3a006c00b00261a548d88011001e00dc3ff8dc900c60084004800d0262172c5c68e650dea2e1400a8025006612d43bf82f903d62cac5ae8b7d05a603c2009c00b2362004400780370012)) (q (ReplayFast.packedGroup 1 0x8400d4001800a002c00080110ffe001c8d88dc900c6008409689a7001200b41bc8003170a211c3e38275001e00340098015209e3d947d6863b003e) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41477 : (runProg 6 (evenMask 217) (s41477,get4 s41477 0) p41477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h79 h80 h84 h94 h96 h100 h103 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have good : Claims4 f s41477 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3304 126),Z7158,(R u1 Z5 1)⟩,⟨Z910,Z4892,Z910,Z910⟩,⟨(R u100 Z1858 100),Z5308,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2548 121),Z5968,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3524,Z7392,(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),Z5005,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z5464,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6244,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z485,Z3738,Z7849,Z485⟩,⟨Z1341,(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),Z1341,Z1341⟩,⟨Z2220,Z5725,Z2220,Z2220⟩,⟨Z2864,Z6608,Z2864,Z2864⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4733 u20 20) u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1668 1),(R (R Z5184 u20 20) u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2346,(R (R Z5806 u63 63) u127 127),Z2346,Z2346⟩,⟨(R u121 Z2964 121),Z6875,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,Z7203,(R u1 Z37 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4913 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1879,(R (R Z5339 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2599,Z6020,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z361 71),Z3589,Z7639,(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5027,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2068 100),Z5491,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2738,Z6376,Z2738,Z2738⟩⟩,⟨⟨Z522,Z3780,Z522,Z522⟩,⟨(R Z1390 u92 92),(R (R Z5108 u20 20) u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,Z5744,Z2242,Z2242⟩,⟨Z2897,Z6674,Z2897,Z2897⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4764 u20 20) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1720,(R (R Z5207 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u126 Z2384 126),Z5828,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,Z7241,(R u65 Z69 65)⟩,⟨Z1058,(R (R Z4936 u63 63) u127 127),Z1058,Z1058⟩,⟨(R (R Z1923 u69 69) u103 103),Z5388,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2630,Z6070,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z421 65),Z3642,Z7728,(R u65 Z421 65)⟩,⟨(R u96 Z1217 96),(R (R Z5050 u63 63) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2115 121),Z5547,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2774 62),Z6452,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u28 Z560 28),Z3820,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1471,(R (R Z5150 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u100 Z2273 100),Z5768,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2927,Z6708,Z2927,Z2927⟩⟩,⟨⟨(R u80 Z802 80),Z4804,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u100 Z1752 100),Z5258,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2427 u63 63),(R (R Z5851 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R Z3119 u92 92),Z6988,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨Z267,Z3452,Z7273,Z267⟩,⟨Z1093,Z4959,Z1093,Z1093⟩,⟨Z1955,Z5410,Z1955,Z1955⟩,⟨Z2657,Z6160,Z2657,Z2657⟩⟩,⟨⟨Z461,Z3690,Z7816,Z461⟩,⟨(R u121 Z1274 121),(R (R Z5068 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2167,(R (R Z5580 u63 63) u127 127),Z2167,Z2167⟩,⟨(R u126 Z2813 126),Z6520,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z606,Z3858,Z606,Z606⟩,⟨(R Z1574 u32 32),(R (R Z5166 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2308,Z5784,Z2308,Z2308⟩,⟨(R u57 Z2948 57),Z6747,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4864,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1799 100),(R (R Z5284 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u80 Z2487 80),(R (R Z5871 u63 63) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨(R u62 Z3192 62),Z7088,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3318,Z7167,(R u1 Z16 1)⟩,⟨(R Z914 u84 84),Z4899,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1862 100),(R (R Z5312 u63 63) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2560,Z5986,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z315 7),Z3545,Z7518,(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5010,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5469,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u100 Z2695 100),Z6262,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z489,Z3754,Z489,Z489⟩,⟨Z1352,(R (R Z5093 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2228,Z5730,Z2228,Z2228⟩,⟨(R (R Z2875 u103 103) u127 127),Z6628,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨Z660,(R (R Z4750 u63 63) u127 127),Z660,Z660⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2354 62),(R (R Z5810 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6884,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z7218,(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4918 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1894 u5 5),Z5367,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2608,Z6029,Z2608,Z2608⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3596,Z7683,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1174 71),Z5036,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R (R Z5498 u63 63) u127 127),Z2072,Z2072⟩,⟨Z2744,Z6395,Z2744,Z2744⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z3789,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u28 Z1397 28),(R (R Z5112 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2248,(R (R Z5749 u63 63) u127 127),Z2248,Z2248⟩,⟨Z2905,Z6684,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z719 7),Z4769,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u36 36),Z5215,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2391 126),(R (R Z5834 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u121 Z3058 121),Z6905,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨Z141,Z3417,Z7246,Z141⟩,⟨(R Z1070 u69 69),Z4943,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1931,Z5395,Z1931,Z1931⟩,⟨Z2635,Z6086,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z428 65),Z3649,Z7777,(R u65 Z428 65)⟩,⟨(R u96 Z1228 96),Z5054,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),Z5557,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2783 62),Z6472,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u80 Z573 80),Z3824,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1495 u94 94),(R (R Z5154 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2279 100),Z5772,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u57 Z2933 57),Z6719,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z811,Z4811,Z811,Z811⟩,⟨Z1756,Z5264,Z1756,Z1756⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5857,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3124,Z7040,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3481,Z7281,(R Z271 u5 5)⟩,⟨Z1103,Z4964,Z1103,Z1103⟩,⟨Z1963,(R (R Z5414 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2661,Z6184,Z2661,Z2661⟩⟩,⟨⟨Z470,Z3707,Z7826,Z470⟩,⟨(R u121 Z1280 121),(R (R Z5073 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z5584,Z2186,Z2186⟩,⟨Z2821,Z6530,Z2821,Z2821⟩⟩,⟨⟨(R Z620 u5 5),Z3862,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u96 Z1580 96),(R (R Z5172 u20 20) u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2318,(R (R Z5788 u63 63) u127 127),Z2318,Z2318⟩,⟨(R u121 Z2952 121),Z6759,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z859,Z4870,Z859,Z859⟩,⟨(R u100 Z1846 100),(R (R Z5291 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2507,Z5906,Z2507,Z2507⟩,⟨(R u126 Z3197 126),Z7115,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,Z7175,(R u65 Z22 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z4903 u63 63) u127 127),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u100 Z1866 100),Z5330,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2576,Z6002,Z2576,Z2576⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z3564,Z7602,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u7 Z1145 7),Z5014,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z5476,Z2044,Z2044⟩,⟨Z2703,Z6276,Z2703,Z2703⟩⟩,⟨⟨Z493,Z3759,Z493,Z493⟩,⟨Z1379,(R (R Z5098 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2234,Z5735,Z2234,Z2234⟩,⟨Z2881,Z6646,Z2881,Z2881⟩⟩,⟨⟨Z677,(R (R Z4754 u20 20) u84 84),Z677,Z677⟩,⟨(R u65 Z1698 65),Z5194,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2362 62),Z5814,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6889,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,Z7226,(R u1 Z45 1)⟩,⟨(R Z1044 u5 5),Z4922,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1903,Z5374,Z1903,Z1903⟩,⟨Z2613,Z6036,Z2613,Z2613⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3611,Z7703,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1186,Z5040,Z1186,Z1186⟩,⟨Z2076,(R (R Z5505 u63 63) u127 127),Z2076,Z2076⟩,⟨Z2761,Z6416,Z2761,Z2761⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z3800,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5140 u20 20) u84 84),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2255,Z5757,Z2255,Z2255⟩,⟨Z2914,Z6695,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z725 7),Z4781,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1740 100),(R (R Z5221 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2401,Z5839,Z2401,Z2401⟩,⟨Z3071,Z6911,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3427,Z7260,(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R Z1075 u69 69),Z4948,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1945,Z5401,Z1945,Z1945⟩,⟨Z2645,Z6104,Z2645,Z2645⟩⟩,⟨⟨Z440,Z3665,Z7788,Z440⟩,⟨(R u57 Z1242 57),(R (R Z5058 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z5566,Z2131,Z2131⟩,⟨(R u62 Z2790 62),Z6492,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z581,Z3828,Z581,Z581⟩,⟨Z1499,(R (R Z5158 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2284,Z5776,Z2284,Z2284⟩,⟨(R u57 Z2939 57),Z6726,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4819,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5268,Z1765,Z1765⟩,⟨Z2459,(R (R Z5861 u63 63) u127 127),Z2459,Z2459⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7048,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨Z291,Z3501,Z7286,Z291⟩,⟨Z1114,Z4973,Z1114,Z1114⟩,⟨Z1973,Z5423,Z1973,Z1973⟩,⟨Z2665,Z6208,Z2665,Z2665⟩⟩,⟨⟨Z477,Z3713,Z7832,Z477⟩,⟨(R u28 Z1299 28),(R (R Z5079 u20 20) u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2194,Z5710,Z2194,Z2194⟩,⟨Z2837,Z6584,Z2837,Z2837⟩⟩,⟨⟨Z631,Z3873,Z631,Z631⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5176 u20 20) u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2330,Z5796,Z2330,Z2330⟩,⟨(R u121 Z2956 121),Z6795,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z884,Z4879,Z884,Z884⟩,⟨(R u100 Z1850 100),Z5299,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2524 57),Z5935,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R u126 Z3202 126),Z7125,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3326,Z7184,(R u65 Z33 65)⟩,⟨Z954,(R (R Z4907 u20 20) u84 84),Z954,Z954⟩,⟨(R u100 Z1870 100),Z5335,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2584,Z6012,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z338 7),Z3570,Z7626,(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5018,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,Z5484,Z2054,Z2054⟩,⟨(R Z2714 u84 84),Z6292,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z515 u3 3),Z3764,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1386,(R (R Z5104 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2238,Z5740,Z2238,Z2238⟩,⟨Z2888,Z6664,Z2888,Z2888⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4760 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1704 65),Z5202,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2368 62),Z5819,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z7236,(R u65 Z65 65)⟩,⟨Z1051,Z4932,Z1051,Z1051⟩,⟨(R (R Z1919 u69 69) u103 103),Z5380,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2622,Z6052,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z392 1),Z3632,Z7716,(R u1 Z392 1)⟩,⟨(R Z1206 u32 32),Z5044,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),(R (R Z5541 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2769,Z6432,Z2769,Z2769⟩⟩,⟨⟨Z550,Z3806,Z550,Z550⟩,⟨Z1459,(R (R Z5145 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2269,Z5761,Z2269,Z2269⟩,⟨Z2923,Z6700,Z2923,Z2923⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4797,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1746,Z5231,Z1746,Z1746⟩,⟨Z2408,Z5847,Z2408,Z2408⟩,⟨(R Z3092 u64 64),Z6916,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3445,Z7264,(R (R Z188 u67 67) u84 84)⟩,⟨Z1079,Z4952,Z1079,Z1079⟩,⟨Z1951,Z5405,Z1951,Z1951⟩,⟨Z2651,Z6128,Z2651,Z2651⟩⟩,⟨⟨Z453,Z3672,Z7795,Z453⟩,⟨(R u121 Z1265 121),(R (R Z5064 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2157,Z5574,Z2157,Z2157⟩,⟨(R u126 Z2806 126),Z6512,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z596 u92 92),Z3835,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1518 62),(R (R Z5162 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2291,Z5780,Z2291,Z2291⟩,⟨(R u57 Z2944 57),Z6739,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4856,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5274,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5867 u63 63) u127 127),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨(R u62 Z3182 62),Z7065,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3517,Z7290,(R Z295 u69 69)⟩,⟨(R Z1123 u94 94),Z4977,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z5454,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2671,Z6224,Z2671,Z2671⟩⟩,⟨⟨Z481,Z3729,Z7844,Z481⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5083 u20 20) u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2207,Z5715,Z2207,Z2207⟩,⟨(R Z2851 u63 63),Z6600,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z3877,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5180 u20 20) u84 84),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2339,(R (R Z5801 u63 63) u127 127),Z2339,Z2339⟩,⟨(R u121 Z2960 121),Z6855,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z899,Z4883,Z899,Z899⟩,⟨(R u100 Z1854 100),Z5303,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2541 121),Z5960,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7143,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 (R u96 Z3305 96) 126),Z7164,(R u1 Z6 1)⟩,⟨(R Z911 u84 84),(R (R Z4893 u63 63) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1859 100),(R (R Z5309 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2550 121),Z5976,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3527,Z7396,(R u7 Z305 7)⟩,⟨Z1129,Z5006,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5465,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6248,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z486,Z3739,Z7850,Z486⟩,⟨(R u28 Z1346 28),(R (R Z5088 u20 20) u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2222,Z5726,Z2222,Z2222⟩,⟨(R (R Z2872 u103 103) u127 127),Z6612,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z652,Z4744,Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5185 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2347,Z5807,Z2347,Z2347⟩,⟨Z2965,Z6877,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,Z7204,(R u1 Z38 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4914 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1885,Z5363,Z1885,Z1885⟩,⟨Z2602,Z6022,Z2602,Z2602⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3591,Z7671,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1169 71),(R (R Z5028 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2069 100),(R (R Z5493 u63 63) u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2740,Z6380,Z2740,Z2740⟩⟩,⟨⟨Z523,Z3782,Z523,Z523⟩,⟨(R Z1391 u92 92),(R (R Z5109 u20 20) u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2243,(R (R Z5746 u63 63) u127 127),Z2243,Z2243⟩,⟨(R Z2899 u64 64),Z6676,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4765 u20 20) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1729,Z5208,Z1729,Z1729⟩,⟨(R u126 Z2386 126),(R (R Z5831 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u121 Z3046 121),Z6899,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,Z7243,(R u65 Z70 65)⟩,⟨Z1060,Z4938,Z1060,Z1060⟩,⟨Z1924,(R (R Z5389 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2631,Z6076,Z2631,Z2631⟩⟩,⟨⟨(R u65 Z422 65),Z3644,Z7729,(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),Z5051,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2117 121),Z5549,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2777 62),Z6460,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z561,Z3821,Z561,Z561⟩,⟨Z1472,(R (R Z5151 u20 20) u84 84),Z1472,Z1472⟩,⟨(R u100 Z2276 100),Z5769,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z2928,Z6712,Z2928,Z2928⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4805,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u100 Z1753 100),Z5260,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2428,(R (R Z5852 u63 63) u127 127),Z2428,Z2428⟩,⟨(R Z3120 u92 92),Z7031,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3454,Z7276,(R Z268 u5 5)⟩,⟨Z1098,Z4960,Z1098,Z1098⟩,⟨Z1956,(R (R Z5411 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2658,Z6168,Z2658,Z2658⟩⟩,⟨⟨Z462,Z3691,Z7823,Z462⟩,⟨(R u121 Z1276 121),(R (R Z5069 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,Z5581,Z2175,Z2175⟩,⟨(R u126 Z2815 126),Z6524,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z609,Z3859,Z609,Z609⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5168 u20 20) u84 84),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2310,(R (R Z5785 u63 63) u127 127),Z2310,Z2310⟩,⟨(R u121 Z2949 121),Z6751,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z853 65),Z4866,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z5288,Z1805,Z1805⟩,⟨(R u80 Z2489 80),(R (R Z5872 u63 63) u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨(R u62 Z3193 62),Z7094,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,Z7168,(R u1 Z17 1)⟩,⟨Z915,(R (R Z4900 u63 63) u127 127),Z915,Z915⟩,⟨(R u100 Z1863 100),Z5323,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2561,Z5988,Z2561,Z2561⟩⟩,⟨⟨(R u7 Z316 7),Z3546,Z7587,(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z5011 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5470,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2697,Z6264,Z2697,Z2697⟩⟩,⟨⟨Z490,Z3755,Z490,Z490⟩,⟨Z1358,(R (R Z5095 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2230,(R (R Z5731 u63 63) u127 127),Z2230,Z2230⟩,⟨(R (R Z2876 u103 103) u127 127),Z6632,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z669,(R (R Z4751 u20 20) u84 84),Z669,Z669⟩,⟨(R u65 Z1692 65),(R (R Z5190 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2356 62),Z5811,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6885,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,Z7222,(R u1 Z42 1)⟩,⟨Z1030,(R (R Z4919 u20 20) u84 84),Z1030,Z1030⟩,⟨(R Z1895 u5 5),Z5369,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2610,Z6030,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z366 71),Z3606,Z7684,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5037,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2073 100),Z5499,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2748,Z6400,Z2748,Z2748⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3793,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u28 Z1398 28),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2249,Z5750,Z2249,Z2249⟩,⟨Z2910,Z6686,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z720 7),Z4773,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u36 36),Z5216,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2393 126),(R (R Z5836 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u121 Z3059 121),Z6906,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3422,Z7247,(R (R Z162 u3 3) u20 20)⟩,⟨(R Z1072 u69 69),Z4945,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1936,(R (R Z5396 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2642,Z6092,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z430 65),Z3651,Z7780,(R u65 Z430 65)⟩,⟨(R Z1231 u84 84),(R (R Z5055 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z5558 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2786 62),Z6476,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z574,Z3825,Z574,Z574⟩,⟨(R Z1496 u94 94),(R (R Z5155 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2280,(R (R Z5773 u63 63) u127 127),Z2280,Z2280⟩,⟨(R u57 Z2935 57),Z6720,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4812 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5265,Z1757,Z1757⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5858,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7042,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨Z287,Z3491,Z7283,Z287⟩,⟨Z1105,(R (R Z4965 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1965,Z5415,Z1965,Z1965⟩,⟨Z2662,Z6188,Z2662,Z2662⟩⟩,⟨⟨Z472,Z3708,Z7829,Z472⟩,⟨Z1282,(R (R Z5074 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2187,(R (R Z5585 u63 63) u127 127),Z2187,Z2187⟩,⟨Z2825,Z6532,Z2825,Z2825⟩⟩,⟨⟨(R Z621 u5 5),Z3863,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u96 Z1581 96),(R (R Z5173 u20 20) u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2320,Z5793,Z2320,Z2320⟩,⟨(R u121 Z2953 121),Z6760,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z864,Z4872,Z864,Z864⟩,⟨(R u100 Z1847 100),Z5292,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2509 57),Z5918,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R u126 Z3198 126),Z7116,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,Z7177,(R u65 Z23 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z4904 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u100 Z1867 100),Z5331,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2579,Z6004,Z2579,Z2579⟩⟩,⟨⟨Z334,Z3566,Z7613,Z334⟩,⟨(R u7 Z1146 7),Z5015,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,Z5479,Z2050,Z2050⟩,⟨(R u100 Z2704 100),Z6280,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z499,Z3760,Z499,Z499⟩,⟨Z1381,(R (R Z5099 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2235,Z5736,Z2235,Z2235⟩,⟨Z2882,Z6652,Z2882,Z2882⟩⟩,⟨⟨(R Z678 u16 16),(R (R Z4757 u20 20) u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u65 Z1700 65),Z5197,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2364 62),(R (R Z5815 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6890,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,Z7227,(R u65 Z62 65)⟩,⟨(R Z1046 u5 5),Z4926,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1905,Z5376,Z1905,Z1905⟩,⟨Z2617,Z6040,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z370 71),Z3612,Z7709,(R u71 Z370 71)⟩,⟨Z1198,(R (R Z5041 u63 63) u127 127),Z1198,Z1198⟩,⟨(R Z2080 u103 103),(R (R Z5507 u63 63) u127 127),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2764,Z6420,Z2764,Z2764⟩⟩,⟨⟨Z546,Z3801,Z546,Z546⟩,⟨Z1447,(R (R Z5141 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2258,Z5758,Z2258,Z2258⟩,⟨Z2916,Z6696,Z2916,Z2916⟩⟩,⟨⟨(R u80 Z795 80),Z4782,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u100 Z1741 100),Z5224,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2402,(R (R Z5842 u63 63) u127 127),Z2402,Z2402⟩,⟨(R u28 Z3080 28),Z6912,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z3428,Z7261,(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨Z1076,Z4949,Z1076,Z1076⟩,⟨Z1948,(R (R Z5402 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2646,Z6116,Z2646,Z2646⟩⟩,⟨⟨Z447,Z3666,Z7789,Z447⟩,⟨(R u57 Z1248 57),(R (R Z5059 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5568,Z2136,Z2136⟩,⟨(R u62 Z2792 62),Z6500,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u80 Z583 80),Z3829,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u62 Z1507 62),(R (R Z5159 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2285 100),Z5777,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u57 Z2940 57),Z6731,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z827 1),Z4822,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5270,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2465,(R (R Z5862 u63 63) u127 127),Z2465,Z2465⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7049,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨Z292,Z3503,Z7287,Z292⟩,⟨Z1115,Z4974,Z1115,Z1115⟩,⟨Z1974,Z5426,Z1974,Z1974⟩,⟨Z2666,Z6212,Z2666,Z2666⟩⟩,⟨⟨Z478,Z3716,Z7835,Z478⟩,⟨(R u28 Z1300 28),(R (R Z5080 u20 20) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2196,Z5711,Z2196,Z2196⟩,⟨Z2848,Z6588,Z2848,Z2848⟩⟩,⟨⟨Z632,Z3874,Z632,Z632⟩,⟨(R u96 Z1641 96),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2332,Z5798,Z2332,Z2332⟩,⟨(R u121 Z2957 121),Z6798,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z885 u20 20),Z4880,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1851 100),Z5300,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2525 57),Z5942,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R u126 Z3204 126),Z7126,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3328,Z7185,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z958,(R (R Z4910 u20 20) u84 84),Z958,Z958⟩,⟨Z1871,Z5336,Z1871,Z1871⟩,⟨Z2585,Z6014,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z340 7),Z3581,Z7627,(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5019,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u36 36),Z5486,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2719,Z6356,Z2719,Z2719⟩⟩,⟨⟨(R Z517 u3 3),Z3775,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1387,(R (R Z5105 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2239,Z5741,Z2239,Z2239⟩,⟨Z2890,Z6666,Z2890,Z2890⟩⟩,⟨⟨Z683,(R (R Z4761 u20 20) u84 84),Z683,Z683⟩,⟨Z1706,Z5203,Z1706,Z1706⟩,⟨(R u126 Z2377 126),Z5821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,Z7237,(R u65 Z66 65)⟩,⟨Z1053,Z4933,Z1053,Z1053⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5381 u63 63) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2623,Z6056,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3633,Z7717,(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5045,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u57 Z2095 57),Z5542,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2770,Z6436,Z2770,Z2770⟩⟩,⟨⟨(R u28 Z554 28),Z3808,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1461,(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),Z1461,Z1461⟩,⟨(R u100 Z2270 100),Z5762,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z2924,Z6702,Z2924,Z2924⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4798 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1749 100),Z5232,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2423,Z5848,Z2423,Z2423⟩,⟨Z3105,Z6926,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z247,Z3446,Z7266,Z247⟩,⟨Z1080,Z4955,Z1080,Z1080⟩,⟨Z1952,Z5406,Z1952,Z1952⟩,⟨Z2652,Z6136,Z2652,Z2652⟩⟩,⟨⟨Z456,Z3675,Z7796,Z456⟩,⟨(R u121 Z1268 121),(R (R Z5065 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,Z5575,Z2159,Z2159⟩,⟨(R u126 Z2807 126),Z6514,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,⟨(R u62 Z1519 62),(R (R Z5163 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2295,Z5781,Z2295,Z2295⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4858 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u3 3),(R (R Z5276 u63 63) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5868 u63 63) u127 127),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨(R u62 Z3183 62),Z7082,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3519,Z7291,(R Z296 u69 69)⟩,⟨(R Z1124 u94 94),(R (R Z4978 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z5458,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2677,Z6228,Z2677,Z2677⟩⟩,⟨⟨Z482,Z3733,Z7845,Z482⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5084 u20 20) u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2210,(R (R Z5716 u63 63) u127 127),Z2210,Z2210⟩,⟨Z2852,Z6602,Z2852,Z2852⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z3878,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1659,(R (R Z5181 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2342,Z5802,Z2342,Z2342⟩,⟨(R u121 Z2961 121),Z6857,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z907,Z4885,Z907,Z907⟩,⟨(R u100 Z1855 100),Z5304,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2542 121),Z5962,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R u126 Z3301 126),Z7146,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 (R u96 Z3306 96) 126),Z7165,(R u1 Z7 1)⟩,⟨(R Z912 u84 84),Z4896,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1860 100),Z5310,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2551 121),Z5980,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3531,Z7498,(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5008,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5466,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2693,Z6252,Z2693,Z2693⟩⟩,⟨⟨Z487,Z3741,Z7851,Z487⟩,⟨(R u28 Z1347 28),(R (R Z5091 u20 20) u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2224,Z5728,Z2224,Z2224⟩,⟨(R Z2873 u127 127),Z6620,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z657,Z4747,Z657,Z657⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2348,Z5808,Z2348,Z2348⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6878,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z7212,(R u1 Z39 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4915 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1888,Z5365,Z1888,Z1888⟩,⟨Z2605,Z6024,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z363 71),Z3593,Z7676,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5029,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z5495,Z2070,Z2070⟩,⟨Z2741,Z6386,Z2741,Z2741⟩⟩,⟨⟨Z529,Z3783,Z529,Z529⟩,⟨(R Z1392 u92 92),(R (R Z5110 u20 20) u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2245,Z5747,Z2245,Z2245⟩,⟨(R Z2900 u64 64),Z6680,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4766 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1730,Z5211,Z1730,Z1730⟩,⟨(R u126 Z2388 126),Z5832,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u121 Z3047 121),Z6900,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,Z7244,(R u65 Z71 65)⟩,⟨Z1064,Z4941,Z1064,Z1064⟩,⟨Z1925,Z5391,Z1925,Z1925⟩,⟨Z2632,Z6080,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),Z3645,Z7731,(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),Z5052,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2119 121),(R (R Z5550 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2780 62),Z6464,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u28 Z562 28),Z3822,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1484,(R (R Z5152 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u100 Z2277 100),Z5770,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z2929,Z6713,Z2929,Z2929⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4806,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u100 Z1754 100),Z5261,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2448 u103 103) u127 127),Z5855,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨(R Z3121 u92 92),Z7035,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3456,Z7277,(R Z269 u5 5)⟩,⟨Z1101,Z4962,Z1101,Z1101⟩,⟨Z1957,Z5412,Z1957,Z1957⟩,⟨Z2659,Z6172,Z2659,Z2659⟩⟩,⟨⟨Z467,Z3694,Z7824,Z467⟩,⟨(R u121 Z1277 121),(R (R Z5070 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z5582,Z2183,Z2183⟩,⟨(R u126 Z2816 126),Z6526,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z615,Z3860,Z615,Z615⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5169 u20 20) u84 84),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2313,Z5786,Z2313,Z2313⟩,⟨(R u121 Z2950 121),Z6755,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4867 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5289,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u80 Z2493 80),Z5878,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7107,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3320,Z7169,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z916 u84 84),Z4901,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1864 100),Z5325,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2563,Z5996,Z2563,Z2563⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3547,Z7598,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1141 7),Z5012,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5471,Z2030,Z2030⟩,⟨(R u100 Z2698 100),Z6268,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z491,Z3756,Z491,Z491⟩,⟨Z1359,(R (R Z5096 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2232,Z5732,Z2232,Z2232⟩,⟨(R (R Z2877 u103 103) u127 127),Z6636,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4752 u20 20) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2358 62),Z5812,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6887,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,Z7223,(R u1 Z43 1)⟩,⟨Z1032,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨(R Z1897 u5 5),Z5371,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2611,Z6031,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z367 71),Z3609,Z7686,(R u71 Z367 71)⟩,⟨Z1177,Z5038,Z1177,Z1177⟩,⟨(R u100 Z2074 100),(R (R Z5502 u63 63) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2757,Z6404,Z2757,Z2757⟩⟩,⟨⟨(R Z543 u67 67),Z3794,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1404 28),(R (R Z5138 u20 20) u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2252,(R (R Z5752 u63 63) u127 127),Z2252,Z2252⟩,⟨Z2911,Z6688,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z722 7),Z4774,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1736 u36 36),Z5218,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2394 126),(R (R Z5837 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u121 Z3060 121),Z6908,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3424,Z7257,(R (R Z163 u3 3) u36 36)⟩,⟨(R Z1073 u69 69),Z4946,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1937,Z5397,Z1937,Z1937⟩,⟨Z2643,Z6094,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z431 65),Z3661,Z7781,(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5056 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5562,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z2787 62),Z6480,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u80 Z577 80),Z3826,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1497 u94 94),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2282 100),Z5774,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u57 Z2936 57),Z6723,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4816,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5266,Z1758,Z1758⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z5859 u63 63) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7044,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨Z288,Z3498,Z7284,Z288⟩,⟨Z1108,Z4969,Z1108,Z1108⟩,⟨Z1971,(R (R Z5416 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2663,Z6192,Z2663,Z2663⟩⟩,⟨⟨Z473,Z3710,Z7830,Z473⟩,⟨Z1288,(R (R Z5077 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2188,(R (R Z5586 u63 63) u127 127),Z2188,Z2188⟩,⟨Z2826,Z6576,Z2826,Z2826⟩⟩,⟨⟨(R Z624 u5 5),Z3866,(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u96 Z1584 96),(R (R Z5174 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2323,Z5794,Z2323,Z2323⟩,⟨(R u121 Z2954 121),Z6763,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z869,Z4874,Z869,Z869⟩,⟨(R u100 Z1848 100),Z5294,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2512 57),Z5926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R u126 Z3200 126),Z7117,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3324,Z7179,(R u65 Z31 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R Z4905 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u100 Z1868 100),Z5333,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2581,Z6008,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z335 7),Z3568,Z7615,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5016,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u36 36),(R (R Z5480 u63 63) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u100 Z2706 100),Z6284,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z503,Z3762,Z503,Z503⟩,⟨Z1384,(R (R Z5100 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2236,(R (R Z5737 u63 63) u127 127),Z2236,Z2236⟩,⟨Z2884,Z6656,Z2884,Z2884⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4758 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1701 65),Z5198,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2365 62),(R (R Z5816 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7233,(R u65 Z63 65)⟩,⟨(R Z1049 u5 5),Z4927,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1914,Z5378,Z1914,Z1914⟩,⟨Z2619,Z6047,Z2619,Z2619⟩⟩,⟨⟨Z387,Z3613,Z7714,Z387⟩,⟨(R (R Z1203 u20 20) u32 32),Z5042,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2083,(R (R Z5508 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2766,Z6424,Z2766,Z2766⟩⟩,⟨⟨Z548,Z3803,Z548,Z548⟩,⟨Z1450,(R (R Z5142 u20 20) u84 84),Z1450,Z1450⟩,⟨Z2261,Z5759,Z2261,Z2261⟩,⟨Z2920,Z6697,Z2920,Z2920⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R (R Z4783 u63 63) u127 127),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1743,Z5225,Z1743,Z1743⟩,⟨Z2403,Z5845,Z2403,Z2403⟩,⟨(R u28 Z3081 28),Z6913,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3430,Z7262,(R u100 Z182 100)⟩,⟨Z1077,Z4950,Z1077,Z1077⟩,⟨Z1949,Z5403,Z1949,Z1949⟩,⟨Z2647,Z6120,Z2647,Z2647⟩⟩,⟨⟨Z450,Z3670,Z7792,Z450⟩,⟨(R u57 Z1250 57),(R (R Z5062 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2145,Z5570,Z2145,Z2145⟩,⟨(R u126 Z2800 126),Z6506,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u80 Z585 80),Z3830,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u62 Z1509 62),(R (R Z5160 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2286 100),(R (R Z5778 u63 63) u127 127),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u57 Z2942 57),Z6734,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z833,Z4824,Z833,Z833⟩,⟨(R (R Z1788 u3 3) u36 36),Z5271,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R Z2475 u64 64),Z5863,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7051,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨Z293,Z3505,Z7288,Z293⟩,⟨Z1118,Z4975,Z1118,Z1118⟩,⟨Z1975,Z5427,Z1975,Z1975⟩,⟨Z2667,Z6216,Z2667,Z2667⟩⟩,⟨⟨Z479,Z3718,Z7837,Z479⟩,⟨(R u28 Z1302 28),(R (R Z5081 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2198,Z5713,Z2198,Z2198⟩,⟨(R Z2849 u63 63),Z6592,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z635,Z3875,Z635,Z635⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5178 u20 20) u84 84),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2334,Z5799,Z2334,Z2334⟩,⟨(R u121 Z2958 121),Z6809,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z895,Z4881,Z895,Z895⟩,⟨(R u100 Z1852 100),Z5301,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2535 121),Z5947,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R u126 Z3205 126),Z7127,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3333,Z7186,Z35⟩,⟨Z961,(R (R Z4911 u20 20) u84 84),Z961,Z961⟩,⟨Z1876,Z5337,Z1876,Z1876⟩,⟨Z2586,Z6016,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z341 7),Z3583,Z7630,(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R Z5020 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u36 36),(R (R Z5487 u63 63) u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2723,Z6360,Z2723,Z2723⟩⟩,⟨⟨(R Z518 u3 3),Z3776,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1388 u92 92),(R (R Z5106 u20 20) u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2240,(R (R Z5742 u63 63) u127 127),Z2240,Z2240⟩,⟨Z2891,Z6668,Z2891,Z2891⟩⟩,⟨⟨Z685,(R (R Z4762 u20 20) u84 84),Z685,Z685⟩,⟨Z1712,Z5204,Z1712,Z1712⟩,⟨(R u126 Z2380 126),(R (R Z5822 u63 63) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u57 Z3032 57),Z6896,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z7239,(R u65 Z67 65)⟩,⟨Z1054,Z4934,Z1054,Z1054⟩,⟨(R (R Z1921 u69 69) u103 103),Z5383,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2625,Z6060,Z2625,Z2625⟩⟩,⟨⟨(R u65 Z415 65),Z3635,Z7721,(R u65 Z415 65)⟩,⟨(R u96 Z1210 96),(R (R Z5046 u63 63) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2102 57),Z5544,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2771,Z6440,Z2771,Z2771⟩⟩,⟨⟨Z555,Z3809,Z555,Z555⟩,⟨Z1464,(R (R Z5148 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2271,Z5764,Z2271,Z2271⟩,⟨Z2925,Z6704,Z2925,Z2925⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4802,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u100 Z1750 100),Z5233,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2425 u63 63),(R (R Z5849 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3114,Z6955,Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z259,Z3447,Z7267,Z259⟩,⟨Z1082,Z4956,Z1082,Z1082⟩,⟨Z1953,(R (R Z5407 u63 63) u127 127),Z1953,Z1953⟩,⟨Z2655,Z6144,Z2655,Z2655⟩⟩,⟨⟨Z458,Z3677,Z7809,Z458⟩,⟨(R u121 Z1270 121),(R (R Z5066 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2161,(R (R Z5576 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u126 Z2809 126),Z6516,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z602,Z3840,Z602,Z602⟩,⟨(R u62 Z1520 62),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2299,(R (R Z5782 u63 63) u127 127),Z2299,Z2299⟩,⟨(R u57 Z2946 57),Z6743,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z847 65),Z4859,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),Z5278,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u80 Z2484 80),Z5869,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨(R u62 Z3190 62),Z7083,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3521,Z7292,(R Z297 u69 69)⟩,⟨(R Z1126 u94 94),Z5002,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z5460,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6232,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z483,Z3735,Z7847,Z483⟩,⟨(R Z1339 u94 94),(R (R Z5085 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2212,Z5721,Z2212,Z2212⟩,⟨Z2855,Z6604,Z2855,Z2855⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z3879,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2344,Z5803,Z2344,Z2344⟩,⟨(R u121 Z2962 121),Z6858,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z908,Z4887,Z908,Z908⟩,⟨(R u100 Z1856 100),(R (R Z5306 u63 63) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2544 121),Z5964,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R u126 Z3302 126),Z7147,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3317,Z7166,(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z4898,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1861 100),(R (R Z5311 u63 63) u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2556,Z5984,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z314 7),Z3534,Z7508,(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5009,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5467,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2694,Z6260,Z2694,Z2694⟩⟩,⟨⟨Z488,Z3750,Z7852,Z488⟩,⟨(R u28 Z1349 28),(R (R Z5092 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,Z5729,Z2226,Z2226⟩,⟨(R Z2874 u103 103),Z6622,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z658,Z4749,Z658,Z658⟩,⟨(R u1 Z1675 1),(R (R Z5187 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2351 62),Z5809,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6882,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7215,(R u1 Z40 1)⟩,⟨(R Z969 u67 67),(R (R Z4916 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1893 u5 5),Z5366,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2607,Z6028,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z364 71),Z3595,Z7682,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R Z5035 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z5496,Z2071,Z2071⟩,⟨Z2743,Z6394,Z2743,Z2743⟩⟩,⟨⟨Z535,Z3784,Z535,Z535⟩,⟨Z1393,(R (R Z5111 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2246,Z5748,Z2246,Z2246⟩,⟨(R Z2904 u64 64),Z6682,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z5212,Z1732,Z1732⟩,⟨(R u126 Z2390 126),Z5833,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u121 Z3048 121),Z6903,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨Z87,Z3413,Z7245,Z87⟩,⟨Z1067,Z4942,Z1067,Z1067⟩,⟨Z1928,Z5393,Z1928,Z1928⟩,⟨Z2634,Z6084,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z427 65),Z3647,Z7771,(R u65 Z427 65)⟩,⟨Z1224,(R (R Z5053 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z5552,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z2781 62),Z6468,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u28 Z566 28),Z3823,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1487,(R (R Z5153 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2278,Z5771,Z2278,Z2278⟩,⟨Z2930,Z6717,Z2930,Z2930⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4809,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1755,Z5262,Z1755,Z1755⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z5856 u63 63) u127 127),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3123 u92 92),Z7039,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3458,Z7278,(R Z270 u5 5)⟩,⟨Z1102,Z4963,Z1102,Z1102⟩,⟨Z1959,Z5413,Z1959,Z1959⟩,⟨Z2660,Z6180,Z2660,Z2660⟩⟩,⟨⟨Z469,Z3696,Z7825,Z469⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,(R (R Z5583 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u126 Z2818 126),Z6528,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨(R Z1579 u63 63),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2316,(R (R Z5787 u63 63) u127 127),Z2316,Z2316⟩,⟨(R u121 Z2951 121),Z6757,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z856 65),Z4869,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1845 100),Z5290,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2501,Z5883,Z2501,Z2501⟩,⟨(R u126 Z3195 126),Z7113,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z7171,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4902 u63 63) u127 127),Z917,Z917⟩,⟨(R u100 Z1865 100),(R (R Z5326 u63 63) u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2572,Z5998,Z2572,Z2572⟩⟩,⟨⟨(R u71 Z321 71),Z3550,Z7601,(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5013,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R (R Z5472 u63 63) u127 127),Z2038,Z2038⟩,⟨(R u100 Z2700 100),Z6272,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z492,Z3757,Z492,Z492⟩,⟨Z1378,(R (R Z5097 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2233,Z5734,Z2233,Z2233⟩,⟨Z2878,Z6644,Z2878,Z2878⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4753 u20 20) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2360 62),(R (R Z5813 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6888,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,Z7224,(R u1 Z44 1)⟩,⟨Z1034,Z4921,Z1034,Z1034⟩,⟨Z1902,(R (R Z5372 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2612,Z6032,Z2612,Z2612⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3610,Z7702,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1182,Z5039,Z1182,Z1182⟩,⟨(R u100 Z2075 100),Z5503,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2758,Z6408,Z2758,Z2758⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z3799,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u28 Z1410 28),(R (R Z5139 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2254,Z5754,Z2254,Z2254⟩,⟨Z2912,Z6694,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z723 7),Z4775,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1739 100),Z5220,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2396,Z5838,Z2396,Z2396⟩,⟨(R Z3069 u127 127),Z6909,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3425,Z7258,(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R Z1074 u69 69),Z4947,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1942,Z5399,Z1942,Z1942⟩,⟨Z2644,Z6100,Z2644,Z2644⟩⟩,⟨⟨Z436,Z3663,Z7785,Z436⟩,⟨(R u57 Z1239 57),(R (R Z5057 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R (R Z5565 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z2789 62),Z6484,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u80 Z579 80),Z3827,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1498 u94 94),(R (R Z5157 u20 20) u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u100 Z2283 100),Z5775,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u57 Z2938 57),Z6725,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4818,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R (R Z5267 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2454,Z5860,Z2454,Z2454⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7046,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨Z289,Z3500,Z7285,Z289⟩,⟨Z1109,Z4972,Z1109,Z1109⟩,⟨Z1972,(R (R Z5417 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2664,Z6200,Z2664,Z2664⟩⟩,⟨⟨Z476,Z3712,Z7831,Z476⟩,⟨(R u28 Z1291 28),(R (R Z5078 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z5709,Z2189,Z2189⟩,⟨Z2828,Z6580,Z2828,Z2828⟩⟩,⟨⟨(R Z625 u5 5),Z3868,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5175 u20 20) u84 84),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2326,(R (R Z5795 u63 63) u127 127),Z2326,Z2326⟩,⟨(R u121 Z2955 121),Z6794,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z882,(R (R Z4875 u63 63) u127 127),Z882,Z882⟩,⟨(R u100 Z1849 100),(R (R Z5297 u63 63) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2518 57),Z5930,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R u126 Z3201 126),Z7123,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3325,Z7183,(R u65 Z32 65)⟩,⟨(R Z943 u3 3),(R (R Z4906 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u100 Z1869 100),Z5334,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2582,Z6010,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z337 7),Z3569,Z7625,(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5017,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u36 36),Z5481,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u100 Z2709 100),Z6288,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z514 u3 3),Z3763,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1385,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),Z1385,Z1385⟩,⟨Z2237,Z5739,Z2237,Z2237⟩,⟨Z2885,Z6660,Z2885,Z2885⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4759 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1703 65),Z5201,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2367 62),Z5817,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z7234,(R u65 Z64 65)⟩,⟨Z1050,Z4931,Z1050,Z1050⟩,⟨(R Z1918 u103 103),Z5379,(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨Z2620,Z6048,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z389 1),Z3620,Z7715,(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z5043,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),Z5539,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2767,Z6428,Z2767,Z2767⟩⟩,⟨⟨(R u28 Z549 28),Z3805,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1455,(R (R Z5144 u20 20) u84 84),Z1455,Z1455⟩,⟨(R Z2264 u36 36),(R (R Z5760 u63 63) u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z2921,Z6698,Z2921,Z2921⟩⟩,⟨⟨(R u80 Z797 80),Z4795,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1744,Z5230,Z1744,Z1744⟩,⟨Z2405,(R (R Z5846 u63 63) u127 127),Z2405,Z2405⟩,⟨(R u28 Z3091 28),Z6915,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3443,Z7263,(R u100 Z185 100)⟩,⟨Z1078,(R (R Z4951 u63 63) u127 127),Z1078,Z1078⟩,⟨Z1950,Z5404,Z1950,Z1950⟩,⟨Z2649,Z6124,Z2649,Z2649⟩⟩,⟨⟨Z452,Z3671,Z7793,Z452⟩,⟨(R u57 Z1251 57),(R (R Z5063 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,(R (R Z5571 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u126 Z2803 126),Z6508,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u80 Z590 80),Z3833,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u62 Z1510 62),(R (R Z5161 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2288 100),Z5779,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u57 Z2943 57),Z6735,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4855,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1789 u3 3) u36 36),Z5273,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5865 u63 63) u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨(R u62 Z3181 62),Z7052,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3506,Z7289,(R Z294 u69 69)⟩,⟨Z1121,Z4976,Z1121,Z1121⟩,⟨Z1976,(R (R Z5430 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2668,Z6220,Z2668,Z2668⟩⟩,⟨⟨Z480,Z3719,Z7843,Z480⟩,⟨Z1313,(R (R Z5082 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2206,Z5714,Z2206,Z2206⟩,⟨(R Z2850 u63 63),Z6596,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z644,Z3876,Z644,Z644⟩,⟨(R u96 (R u80 Z1652 80) 96),(R (R Z5179 u20 20) u84 84),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2336,Z5800,Z2336,Z2336⟩,⟨(R u121 Z2959 121),Z6818,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z897,(R (R Z4882 u63 63) u127 127),Z897,Z897⟩,⟨(R u100 Z1853 100),(R (R Z5302 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2538 121),Z5956,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R u126 Z3207 126),Z7140,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3335,Z7187,(R u1 Z36 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4912 u20 20) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1877,Z5338,Z1877,Z1877⟩,⟨Z2596,Z6018,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z344 7),Z3585,Z7631,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5022,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2067 100),Z5490,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2735,Z6370,Z2735,Z2735⟩⟩,⟨⟨(R Z519 u3 3),Z3778,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1389 u92 92),(R (R Z5107 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2241,Z5743,Z2241,Z2241⟩,⟨Z2894,Z6672,Z2894,Z2894⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4763 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1717,Z5206,Z1717,Z1717⟩,⟨(R u126 Z2382 126),(R (R Z5827 u63 63) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u57 Z3033 57),Z6897,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,Z7240,(R u65 Z68 65)⟩,⟨Z1056,Z4935,Z1056,Z1056⟩,⟨(R Z1922 u69 69),Z5386,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2626,Z6068,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z418 65),Z3639,Z7727,(R u65 Z418 65)⟩,⟨Z1212,Z5048,Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z5545,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2772,Z6448,Z2772,Z2772⟩⟩,⟨⟨(R u28 Z556 28),Z3818,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1469,(R (R Z5149 u20 20) u84 84),Z1469,Z1469⟩,⟨Z2272,(R (R Z5767 u63 63) u127 127),Z2272,Z2272⟩,⟨Z2926,Z6705,Z2926,Z2926⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z4803,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R u100 Z1751 100),(R (R Z5234 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2426 u63 63),Z5850,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3118,Z6978,Z3118,Z3118⟩⟩⟩,⟨⟨⟨Z265,Z3451,Z7271,Z265⟩,⟨Z1088,Z4957,Z1088,Z1088⟩,⟨Z1954,Z5408,Z1954,Z1954⟩,⟨Z2656,Z6148,Z2656,Z2656⟩⟩,⟨⟨Z459,Z3689,Z7811,Z459⟩,⟨(R u121 Z1271 121),(R (R Z5067 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2162,Z5577,Z2162,Z2162⟩,⟨(R u126 Z2812 126),Z6518,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z603,Z3854,Z603,Z603⟩,⟨Z1553,(R (R Z5165 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2304,Z5783,Z2304,Z2304⟩,⟨(R u57 Z2947 57),Z6744,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4861,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),Z5283,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2485,(R (R Z5870 u63 63) u127 127),Z2485,Z2485⟩,⟨(R u62 Z3191 62),Z7084,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3522,Z7367,(R Z298 u69 69)⟩,⟨(R Z1127 u94 94),Z5004,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6240,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z484,Z3737,Z7848,Z484⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5086 u20 20) u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2219,(R (R Z5724 u63 63) u127 127),Z2219,Z2219⟩,⟨Z2858,Z6606,Z2858,Z2858⟩⟩,⟨⟨(R Z650 u69 69),Z3881,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),(R (R Z5183 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2345,Z5804,Z2345,Z2345⟩,⟨(R u121 Z2963 121),Z6869,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z909,(R (R Z4888 u63 63) u127 127),Z909,Z909⟩,⟨(R u100 Z1857 100),Z5307,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2547 121),Z5966,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7156,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41477 ok41477)
