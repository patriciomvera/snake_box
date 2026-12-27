import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31877 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 918828889500385324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021381) (lf 1044919782925336602) (lf 55531042021381) (lf 55531042021381)) (lf 57731273482311)) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944579064422562) (lf 1008906379606097974) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129207314784459) (lf 15906676941)) (node (node (lf 12013756563) (lf 1053965465221333003) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 963886876006727764) (lf 12550840499) (lf 12550840499)) (lf 5839167571) (lf 16577650871)) (node (node (lf 120409073901723) (lf 116558434009172) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 6493920523659648335884) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832853205) (lf 3375389))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 9150404814656219037748) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 1044928579018358826) (lf 125908377247941) (lf 125908377247941)) (lf 127008828350631)) (node (node (lf 918828892453707908) (lf 136349643374599) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577741) (lf 1008908578629353530) (lf 130304007577741) (lf 130304007577741)) (lf 1495239061920104460) (lf 7584211049)) (node (node (lf 117110136316053) (lf 1117021358502264843) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 8412724221582542372950) (lf 99517816152213) (lf 99517816152213)) (lf 48933972369477) (lf 1941693)) (node (node (lf 86322065875085) (lf 1117019161626607718) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 7231817308207136849932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1843297) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 963869283820683316) (lf 15637733541) (lf 15637733541)) (lf 14430101703) (lf 1621357445551800420)) (node (node (lf 1433759) (lf 100064618741814) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 9150548936441364922432) (lf 4228243495) (lf 4228243495)) (lf 8707854109071898083468) (lf 1666396739890462770)) (node (node (lf 84023517546408279781031942) (lf 918833290231250996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 9150612004428334268512) (lf 100617327796375) (lf 100617327796375)) (lf 48934106488855) (lf 3187075)) (node (node (lf 6375596055) (lf 837755300114546716) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 909804095509299212) (lf 12819325087) (lf 12819325087)) (lf 7181475939) (lf 3326257))) (node (node (node (lf 1188959098322862084) (lf 3441003) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 9150422830154240180278) (lf 58827831877675) (lf 58827831877675)) (lf 114362498449544) (lf 1630361895557480490)) (node (node (lf 14026940557) (lf 112157702848523) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 1116998268758130752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16040714443) (lf 2023543)) (node (node (lf 10268885140) (lf 1026922979823222842) (lf 10268885140) (lf 10268885140)) (node (lf 1531963) (lf 16442130464) (lf 1531963) (lf 1531963)) (lf 66526963769431) (lf 3260687)) (node (node (lf 11208532131) (lf 8486529180390187106332) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 8560054943508725055508) (lf 5033730115) (lf 5033730115)) (lf 1603338648727339044) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 9150548925446248644652) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 765702102915039268) (lf 13758931139) (lf 13758931139)) (lf 56631493189671)) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 9150620988537844842550) (lf 24741897609229) (lf 24741897609229)) (lf 129207314768067) (lf 1957999)) (node (node (lf 46732801187861) (lf 1117015860944044039) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 8412724220483030745172) (lf 12282388643) (lf 12282388643)) (lf 6107586579) (lf 8121032793)) (node (node (lf 981886983952629915) (lf 1053959970750283862) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107357) (lf 7305577262904345001996) (lf 12685107357) (lf 12685107357)) (lf 15101305037) (lf 3522845))) (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846928735012479320070) (lf 8265006135112823734324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 114355115524152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805189808295)) (node (node (lf 647185) (lf 85769423388683) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 1116994970223247418) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 121510062301387) (lf 7584210993)) (node (node (lf 117110136283269) (lf 864776900563173404) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 1053959968065929302) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1531272257522401300) (lf 2015470)) (node (node (lf 990895282651873420) (lf 774704905331245084) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11732412989545260630046) (lf 76969572302860) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 53332689952801) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 1008905280094470196) (lf 11879620745) (lf 11879620745)) (lf 127008023109831) (lf 15638257893)) (node (node (lf 1187857) (lf 1035930175722176523) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 9150566950839874437184) (lf 11879702695) (lf 11879702695)) (lf 6376005711) (lf 2007219)) (node (node (lf 118208171548823) (lf 1035926880543096884) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 9150639026026098540640) (lf 135801968320663) (lf 135801968320663)) (lf 103367511432038939215151174) (lf 3178761)) (node (node (lf 12819095703) (lf 864776897878818844) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 7674755338759085572108) (lf 1581121) (lf 1581121)) (lf 15369789635) (lf 3473717))) (node (node (node (lf 10268778629) (lf 3162479) (lf 10268778629) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 8486367065097252634678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 127557309071496) (lf 131407411962059)) (node (node (lf 936845489248239752) (lf 116555749425163) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879702701) (lf 9150566957436944203852) (lf 11879702701) (lf 11879702701)) (lf 12396644407632502292496) (lf 7986798679)) (node (node (lf 1269787) (lf 954868684320047168) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 5460866824533992112136) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 52232909840411) (lf 3162391)) (node (node (lf 11476983971) (lf 1053928082228723740) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 1044916484390191124) (lf 14161584323) (lf 14161584323)) (lf 130307497681061) (lf 3277119)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 9150620983040286703660) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311491) (lf 1044926379995103270) (lf 125907840311491) (lf 125907840311491)) (lf 128108608643271)) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 864793390553235514) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1053962173263995074) (lf 13503521126143398363182)) (node (node (lf 99516339626131) (lf 1053967664244621323) (lf 99516339626131) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 9150611997831264501844) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14295916691) (lf 13872496543862660726840)) (node (node (lf 18143888236565) (lf 1035951069798908000) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 666609716973174796) (lf 12685058221) (lf 12685058221)) (lf 14832738461) (lf 3293473))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 9150449850652492824628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664488512300269574) (lf 936859779073704010) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076843046387410583718)) (node (node (lf 647199) (lf 1035922479140667403) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8043735284817523802176) (lf 1433647) (lf 1433647)) (lf 114912724033677) (lf 62129454063665)) (node (node (lf 7822230218758660702340) (lf 954857689203769388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930775) (lf 1008926170815397978) (lf 34638441930775) (lf 34638441930775)) (lf 1098999269653364932) (lf 16510730430)) (node (node (lf 2214846491) (lf 9150395794262824747036) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 7453232280287582666764) (lf 12953575611) (lf 12953575611)) (lf 6510223393) (lf 3457325))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 9150611980239078457396) (lf 96768164659336) (lf 96768164659336)) (lf 13356277897) (lf 16712016101)) (node (node (lf 2214731785) (lf 1035933474257109003) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 9150593972437638709312) (lf 12819226795) (lf 12819226795)) (lf 7449731147) (lf 1859795)) (node (node (lf 6715326495144419672198) (lf 1008906382290452534) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986125593821334) (lf 9150639029324633423974) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 135254360342726) (lf 3293449)) (node (node (lf 10625756950164884652048) (lf 954848890426392604) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592289) (lf 8781559983183671934988) (lf 4362592289) (lf 4362592289)) (lf 15504007331) (lf 3408183))) (node (node (node (lf 10268844169) (lf 3342703) (lf 10268844169) (lf 10268844169)) (node (lf 129204227498147) (lf 9150503894947532996662) (lf 129204227498147) (lf 129204227498147)) (lf 58829979623499) (lf 1071986469458690250)) (node (node (lf 82814444134824463330082835) (lf 117655261069323) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751766673) (lf 1026932872743518284) (lf 106114751766673) (lf 106114751766673)) (lf 123709085573325) (lf 16712130791)) (node (node (lf 50029725442067) (lf 105563317731392) (lf 50029725442067) (lf 50029725442067)) (node (lf 105016045559979) (lf 8560199052099731406856) (lf 105016045559979) (lf 105016045559979)) (lf 1558295504352788506) (lf 3293463)) (node (node (lf 15235113123) (lf 819749697698054188) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 82469278122006) (lf 15235342531) (lf 15235342531)) (lf 128108474179749) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 8264961099116549947444) (lf 15369281669) (lf 15369281669)) (node (lf 13758931077) (lf 909820589123387434) (lf 13758931077) (lf 13758931077)) (lf 135805324288167)) (node (node (lf 774704907479523460) (lf 105563317338123) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915460059301) (lf 963872582355566650) (lf 103915460059301) (lf 103915460059301)) (lf 44535388921869) (lf 16040943791)) (node (node (lf 99516339658901) (lf 126451354222603) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387139475112869924) (lf 9150639019429028773972) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14698569923) (lf 2007277)) (node (node (lf 1279039888305635348) (lf 1035953268822163556) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 7453160222693544607756) (lf 1564735) (lf 1564735)) (lf 105784551419033653416149022) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3162463) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 8265096207105371308084) (lf 15503646887) (lf 15503646887)) (lf 98531217821735768159698950) (lf 62129454243941)) (node (node (lf 1302673) (lf 1035926877187244043) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 9150539929242110165056) (lf 7449485359) (lf 7449485359)) (lf 8117504253868195217548) (lf 974899)) (node (node (lf 10256632915856606773254) (lf 1116987275789402156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730989123407855638) (lf 9150621008329054142554) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1098999269653250196) (lf 925793)) (node (node (lf 2080595991) (lf 7896026204447548293148) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 765688908372852748) (lf 12953575599) (lf 12953575599)) (lf 1843408) (lf 3211569))) (node (node (node (lf 1368199) (lf 3260777) (lf 1368199) (lf 1368199)) (node (lf 127555161342088) (lf 9150639001836842729524) (lf 127555161342088) (lf 127555161342088)) (lf 15638077637) (lf 58830516477995)) (node (node (lf 5436088337) (lf 1116998268757737479) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 1035933474928508992) (lf 16040583343) (lf 16040583343)) (lf 14027448523) (lf 2040053)) (node (node (lf 7896026205551422750854) (lf 864793393237590074) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023607) (lf 1103463281961631756) (lf 66524816023607) (lf 66524816023607)) (lf 135254360244374) (lf 3244301)) (node (node (lf 1335331) (lf 981870488190664732) (lf 1335331) (lf 1335331)) (node (lf 106115624304816) (lf 693635710233821204) (lf 106115624304816) (lf 106115624304816)) (lf 1876069) (lf 3391803))) (node (node (node (lf 221195) (lf 3424627) (lf 221195) (lf 221195)) (node (lf 837765199746654370) (lf 963870383332311094) (lf 837765199746654370) (lf 837765199746654370)) (lf 113813212455107) (lf 1071985919098699946)) (node (node (lf 14161191059) (lf 119854284357643) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1053954470507790412) (lf 3691421747) (lf 3691421747)) (lf 123709085556881) (lf 2023639)) (node (node (lf 120407194837147) (lf 963886878691082324) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221098) (lf 666609712812425228) (lf 855787295844221098) (lf 855787295844221098)) (lf 120960977551514) (lf 3244315)) (node (node (lf 29140078338053) (lf 837764096207568940) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 738675005042491418) (lf 1613893) (lf 1613893)) (lf 9003056068993060733092) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 9150503889449974857772) (lf 11611185315) (lf 11611185315)) (node (lf 11953868503918561476612) (lf 93462246801440) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 61029942616135)) (node (node (lf 42333143932933) (lf 3375481) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 9150593966940080570422) (lf 1417261) (lf 1417261)) (lf 120410416439491) (lf 15906676909)) (node (node (lf 14161240211) (lf 123152819290119) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 9150548947436481200212) (lf 12148170915) (lf 12148170915)) (lf 6107603027) (lf 2039929)) (node (node (lf 120409073868947) (lf 1117009266021957716) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559227) (lf 666609714423037964) (lf 12953559227) (lf 12953559227)) (lf 14832853197) (lf 3440925))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 837768494254080052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 8560226095687728234544) (lf 117111747289221) (lf 117111747289221)) (lf 135805726941383)) (node (node (lf 139275) (lf 136349643497592) (lf 139275) (lf 139275)) (node (lf 130303739076749) (lf 9150593969139103825978) (lf 130303739076749) (lf 130303739076749)) (lf 1495237412451287052) (lf 62129856913489)) (node (node (lf 99516339626117) (lf 136348502524016) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319574692) (lf 1008923971792142422) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1531272257522516036) (lf 1810621)) (node (node (lf 846763051944411276) (lf 128653061914730) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732417495893935570990) (lf 7305604284502109274124) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 53332690018385) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 9150548929844295155764) (lf 11879637129) (lf 11879637129)) (lf 15503843527) (lf 1621361843598311524)) (node (node (lf 1695903) (lf 100063074762763) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 8412697187890150195264) (lf 7449468967) (lf 7449468967)) (lf 1695823) (lf 2023669)) (node (node (lf 100615582834835) (lf 963869286505037876) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 1035951067114553440) (lf 105015642742935) (lf 105015642742935)) (lf 52232641470535) (lf 3195139)) (node (node (lf 6375858207) (lf 7896071240443822080028) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 76971719983116) (lf 12819292335) (lf 12819292335)) (lf 7181492323) (lf 3375413))) (node (node (node (lf 1188959098322862084) (lf 3457387) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831894059) (lf 7896071254737473241142) (lf 58827831894059) (lf 58827831894059)) (lf 1044949476048404616) (lf 131407546245323)) (node (node (lf 11879456905) (lf 1117004865827602443) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 954875278705459276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16040714439) (lf 8121147495)) (node (node (lf 84122707067016) (lf 102264782848058) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638576115755) (lf 134701180715044) (lf 34638576115755) (lf 34638576115755)) (lf 66526963769429) (lf 3293455)) (node (node (lf 11476967587) (lf 1026906484464451612) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 7453277320681902964756) (lf 5033746499) (lf 5033746499)) (lf 1603336999258325028) (lf 3162431)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 9150566939844758159404) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295802051) (lf 90165859516452) (lf 14295802051) (lf 14295802051)) (lf 61029808136231)) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351106279510458404) (lf 1053942375879884854) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 981897982156300482) (lf 62129856929895)) (node (node (lf 86321931657363) (lf 1117015861950873696) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 1008922872280514644) (lf 12282388627) (lf 12282388627)) (lf 14430150867) (lf 8121032761)) (node (node (lf 981886983818403986) (lf 117657945636950) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953559221) (lf 7453151215494289850380) (lf 12953559221) (lf 12953559221)) (lf 15101304989) (lf 3178785))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 8412580087702768582708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 127550328864824) (lf 1630279) (lf 1630279)) (lf 9076870068535266394310)) (node (node (lf 385035) (lf 1116978477548142603) (lf 385035) (lf 385035)) (node (lf 8707709976289488486540) (lf 918839884616663104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 121509793849541) (lf 62129856716849)) (node (node (lf 6641530511650192507012) (lf 1008892088639291420) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319459988) (lf 9150639020528540401750) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 121510330785941) (lf 16510730430)) (node (node (lf 8117414155484147122316) (lf 9150359765465805717532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405495) (lf 7453223273088327909388) (lf 106115691405495) (lf 106115691405495)) (lf 6510338081) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3506533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637815461) (lf 9150593965840568942644) (lf 15637815461) (lf 15637815461)) (lf 8486466157489704943750) (lf 16712016103)) (node (node (lf 1140957193) (lf 102262098051083) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 8412724209487914467392) (lf 12819243183) (lf 12819243183)) (lf 7449747535) (lf 2023651)) (node (node (lf 118209782161559) (lf 98966247964724) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 1117015860944175200) (lf 855784546461073558) (lf 855784546461073558)) (lf 103367511432038939215151126) (lf 3211529)) (node (node (lf 104464276209814) (lf 9150449837458353291292) (lf 104464276209814) (lf 104464276209814)) (node (lf 35738356228145) (lf 909804096448970764) (lf 35738356228145) (lf 35738356228145)) (lf 15369789603) (lf 3506485))) (node (node (node (lf 10268778629) (lf 3244399) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267569981440010) (lf 864791191529979958) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1663051) (lf 131407411962027)) (node (node (lf 1204243) (lf 1117009263874179083) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 1008918474234003532) (lf 12953460911) (lf 12953460911)) (lf 12396716465226540220432) (lf 7986798647)) (node (node (lf 32437673631771) (lf 963875883574804544) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629402) (lf 693629115311538184) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1558297154224275530) (lf 3211543)) (node (node (lf 12013854883) (lf 1116978477548830748) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 7674755343157132083220) (lf 15235326147) (lf 15235326147)) (lf 125909316706469) (lf 3309887)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 9150638997438796218412) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 1044926379995152422) (lf 125908377182403) (lf 125908377182403)) (lf 128108608643239)) (node (node (lf 95118293049477) (lf 126452897726475) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 9150449853951027707962) (lf 97318390292645) (lf 97318390292645)) (lf 1053962173398212802) (lf 13503516619794991923246)) (node (node (lf 117108525670547) (lf 125351842578443) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 1035944470044786772) (lf 1482805) (lf 1482805)) (lf 14698602707) (lf 16712122612)) (node (node (lf 18143888236557) (lf 1053965468308422752) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 8559955859918876213260) (lf 12685058205) (lf 12685058205)) (lf 8265136760400524181660) (lf 3326241))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 918833287546896436) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106338197510) (lf 1044946171204403274) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870068535266164902)) (node (node (lf 647215) (lf 94565516541963) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8412670166292385923136) (lf 3288719403) (lf 3288719403)) (lf 130306155323533) (lf 7583965233)) (node (node (lf 7822230220957683957892) (lf 963864888458526764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 9150593986731289870426) (lf 31339772698647) (lf 31339772698647)) (lf 1098999269653364884) (lf 991345)) (node (node (lf 2214846487) (lf 6863008536317934354460) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 765688906225369100) (lf 106115691372719) (lf 106115691372719)) (lf 15101296848) (lf 3506477))) (node (node (node (lf 581639) (lf 3178857) (lf 581639) (lf 581639)) (node (lf 127555161342116) (lf 1035926877858742324) (lf 127555161342116) (lf 127555161342116)) (lf 15638077639) (lf 1908965)) (node (node (lf 3288473609) (lf 105560632983559) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 8486529200181396406336) (lf 16040452267) (lf 16040452267)) (lf 6375989319) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 1026920780799967286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974220062870) (lf 1117019159479058534) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 118211594469526) (lf 3326217)) (node (node (lf 10625756967207516225564) (lf 963856089681149980) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35737953509409) (lf 936825694615896076) (lf 35737953509409) (lf 35737953509409)) (lf 15772442819) (lf 3277113))) (node (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 954863184077553718) (lf 129205167038635) (lf 129205167038635)) (lf 99739700883462732043010058) (lf 1071986469458690218)) (node (node (lf 10134659219) (lf 1117010363385823243) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 9150611993433217990732) (lf 12953460881) (lf 12953460881)) (lf 15101206735) (lf 16712130775)) (node (node (lf 50031738724379) (lf 1116998270905679936) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 1044909887320686600) (lf 105015911276715) (lf 105015911276715)) (lf 121510733373595) (lf 3326231)) (node (node (lf 8338730055520019054755) (lf 9150404810258172526636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 909809594007109654) (lf 14161633475) (lf 14161633475)) (lf 130307497435301) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 8412535051706494795828) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 909820589526040618) (lf 15369674949) (lf 15369674949)) (lf 128108608413863)) (node (node (lf 918820095555379332) (lf 123155503644679) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130303739125901) (lf 981886980865081402) (lf 130303739125901) (lf 130303739125901)) (lf 42336231399437) (lf 16040911055)) (node (node (lf 117108525703317) (lf 1117019160485757030) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387139475112869908) (lf 1117009263874408532) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 14698569875) (lf 2007261)) (node (node (lf 1279039888305635340) (lf 125354527031396) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 6125012663782550487052) (lf 35738356244535) (lf 35738356244535)) (lf 12913153249393756454942) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 954862084565925940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893165251) (lf 66527500755045)) (node (node (lf 1433745) (lf 98963563118603) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8043744292016778559552) (lf 3154468903) (lf 3154468903)) (lf 8707800064226900869260) (lf 811091)) (node (node (lf 10256777031044682629126) (lf 819754098428919860) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104703966975552176150) (lf 9150639022727563657306) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1761367) (lf 925761)) (node (node (lf 4228112411) (lf 8264961085922410414108) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 765688908775505932) (lf 12953575583) (lf 12953575583)) (lf 15101296848) (lf 3244337))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 127555161325704) (lf 1116991671688364084) (lf 127555161325704) (lf 127555161325704)) (lf 14027366537) (lf 1630363545429098570)) (node (node (lf 5436219409) (lf 1116998268757737483) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 9150620994035402981440) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 2007269)) (node (node (lf 84122774184073) (lf 954865385785163834) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023605) (lf 1103475376589717516) (lf 66524816023605) (lf 66524816023605)) (lf 1108003719927611542) (lf 3162383)) (node (node (lf 2617548835) (lf 9150566931048665137180) (lf 2617548835) (lf 2617548835)) (node (lf 12953567408) (lf 81367618813972) (lf 12953567408) (lf 12953567408)) (lf 57731139264581) (lf 3440955))) (node (node (node (lf 352267) (lf 3473779) (lf 352267) (lf 352267)) (node (lf 1053937981860438178) (lf 9150548930943806783542) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410416455883) (lf 15906726117)) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 9150639015030982262860) (lf 3959857203) (lf 3959857203)) (lf 15101206673) (lf 2023607)) (node (node (lf 102814874558611) (lf 1008922874964869204) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 6051198665889813790732) (lf 855787295844221082) (lf 855787295844221082)) (lf 990912328639266970) (lf 3277083)) (node (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 765696604954247194) (lf 55530505150531) (lf 55530505150531)) (lf 9003074083391570215076) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 954857686519414828) (lf 12148056227) (lf 12148056227)) (node (lf 11953940561512599404548) (lf 5906038816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 61029942616103)) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1026920778115612726) (lf 26941055131685) (lf 26941055131685)) (lf 129206509461699) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 123154362925152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 981901274516242516) (lf 12148170899) (lf 12148170899)) (lf 6107619411) (lf 8121147497)) (node (node (lf 837756402579759250) (lf 1008923974476496982) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107381) (lf 7010429357724455305228) (lf 12685107381) (lf 12685107381)) (lf 14832853149) (lf 3473693))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 9150422829054728552500) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 107758045659192) (lf 125907840311429) (lf 125907840311429)) (lf 135805726941351)) (node (node (lf 253969) (lf 136349643374603) (lf 253969) (lf 253969)) (node (lf 6936768500368374268044) (lf 9150620990736868098106) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1495239061920055308) (lf 62129856913457)) (node (node (lf 117108525670533) (lf 136347495825419) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098981675319574676) (lf 9150593984532266614870) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1531272257522515988) (lf 134156258083004)) (node (node (lf 990878240020267148) (lf 1117021360649863274) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893935570974) (lf 7453178237092054122508) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 53332690018337) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (node (lf 15637815463) (lf 981883682330198068) (lf 15637815463) (lf 15637815463)) (lf 15503909063) (lf 1621361844068098150)) (node (node (lf 1695919) (lf 1116992771199516683) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8634058116775067467840) (lf 7449600047) (lf 7449600047)) (lf 5436465227) (lf 2007267)) (node (node (lf 118207768879251) (lf 1008905282778824756) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322663) (lf 9150621011627589025888) (lf 135802505322663) (lf 135802505322663)) (lf 65427317907527) (lf 3252619)) (node (node (lf 10671579287) (lf 8412580074508629049372) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 1044912086343680012) (lf 12819292319) (lf 12819292319)) (lf 15504023779) (lf 3391797))) (node (node (node (lf 145136138895364) (lf 3506539) (lf 145136138895364) (lf 145136138895364)) (node (lf 58827831861283) (lf 8265006136212335362102) (lf 58827831861283) (lf 58827831861283)) (lf 127556637982856) (lf 131407546245291)) (node (node (lf 14026940553) (lf 1008922871206674443) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 963882477960216652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1712209) (lf 8121147479)) (node (node (lf 10268885128) (lf 1116994972370796602) (lf 10268885128) (lf 10268885128)) (node (lf 34638576050203) (lf 16442441784) (lf 34638576050203) (lf 34638576050203)) (lf 1549304248956297302) (lf 3326223)) (node (node (lf 12013838499) (lf 1035913683719208988) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 8560081965106489327636) (lf 13356277955) (lf 13356277955)) (lf 1603338648727093284) (lf 3211583)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 1008900882047959084) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 909817290991157284) (lf 15369543875) (lf 15369543875)) (lf 65427854647335)) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 9150639002936354357302) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1053955576194228418) (lf 62129856929871)) (node (node (lf 99516071190675) (lf 1117015860944044043) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 9150593983432754987092) (lf 12550824099) (lf 12550824099)) (lf 14698586323) (lf 8120901689)) (node (node (lf 981886983952621714) (lf 1117010365533585494) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953559213) (lf 7674512144379207122956) (lf 12953559213) (lf 12953559213)) (lf 14832804045) (lf 3244321))) (node (node (node (lf 872488965) (lf 3342681) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 8486367063997741006900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687883331) (lf 1044939574134636606) (lf 56630687883331) (lf 56630687883331)) (lf 9076870068535266394278)) (node (node (lf 647179) (lf 1008900880973791243) (lf 647179) (lf 647179)) (node (lf 8707709974640019669132) (lf 9150503900445091135552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 112713566560397) (lf 7584161873)) (node (node (lf 7822122132367603810436) (lf 85772108431388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 1117010363386036310) (lf 1499191) (lf 1499191)) (lf 117112149942421) (lf 2015422)) (node (node (lf 990895282651824268) (lf 6715425576528734748700) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115691405487) (lf 8560027917512914272268) (lf 106115691405487) (lf 106115691405487)) (lf 53332287299617) (lf 3375405))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 8486529193584326639668) (lf 15637717129) (lf 15637717129)) (lf 14027382981) (lf 1908967)) (node (node (lf 3288473613) (lf 1116994970222805003) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 8634085138372831739968) (lf 16040468655) (lf 16040468655)) (lf 5302214727) (lf 2023635)) (node (node (lf 118209782145171) (lf 1116991673835913268) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 9150639028225121796196) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 118211661586583) (lf 3227913)) (node (node (lf 53328528777233) (lf 918820093407363100) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356228129) (lf 909804096851623948) (lf 35738356228129) (lf 35738356228129)) (lf 15772475619) (lf 3522869))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 9150449851752004452406) (lf 102816082665643) (lf 102816082665643)) (lf 58829174317131) (lf 131407411765419)) (node (node (lf 1543675923) (lf 1035945568885194763) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 9150593979034708475980) (lf 12953460909) (lf 12953460909)) (lf 12396716473473078771728) (lf 7986667575)) (node (node (lf 50029859676187) (lf 1026926278358106176) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814563866) (lf 765686707202113544) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1558297154224275482) (lf 3227927)) (node (node (lf 15235080355) (lf 810742498443296812) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 936830092259754004) (lf 13624729795) (lf 13624729795)) (lf 130307766132933) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1116987273641852972) (lf 12148056197) (lf 12148056197)) (node (lf 14295867589) (lf 7453277332776530870314) (lf 14295867589) (lf 14295867589)) (lf 131407277777095)) (node (node (lf 112710479093893) (lf 100065759780918) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511147) (lf 9150503897146556252218) (lf 103915728511147) (lf 103915728511147)) (lf 1679437) (lf 16040943847)) (node (node (lf 117110136283283) (lf 1117018059967332363) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 9150621005030519259220) (lf 31339638579237) (lf 31339638579237)) (lf 14430134467) (lf 136905708437736)) (node (node (lf 15944730714125) (lf 123155503775840) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 8781316788803793485836) (lf 12684992669) (lf 12684992669)) (lf 53332690034775) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 9150503893848021368884) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504384708614) (lf 1044949469739286608) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9076870067985174806694)) (node (node (lf 81605370723245044590002182) (lf 1116987273641295879) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8634031095177303195712) (lf 3288719399) (lf 3288719399)) (lf 130305886822541) (lf 974947)) (node (node (lf 7822230220957885309060) (lf 1008900884732313644) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638307581975) (lf 1026940569324912730) (lf 34638307581975) (lf 34638307581975)) (lf 1098995421161226388) (lf 991329)) (node (node (lf 4228128799) (lf 7084369465202851627036) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 7010528436916257636364) (lf 106115691372703) (lf 106115691372703)) (lf 1843420) (lf 3522861))) (node (node (node (lf 1122439) (lf 3211625) (lf 1122439) (lf 1122439)) (node (lf 1044931881714614408) (lf 9150620987438333214772) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14027382921) (lf 1925227)) (node (node (lf 5435957257) (lf 105562176880704) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 1026926275673751616) (lf 12819226791) (lf 12819226791)) (lf 7449731143) (lf 1728691)) (node (node (lf 7896026202252887867526) (lf 100065759592502) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 1117021358502314090) (lf 35737953558581) (lf 35737953558581)) (lf 135254360342678) (lf 3178765)) (node (node (lf 10625756967207516225552) (lf 9150548916650155622428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115624304816) (lf 8560226075896518934540) (lf 106115624304816) (lf 106115624304816)) (lf 15772442787) (lf 3309881))) (node (node (node (lf 1253513) (lf 3359091) (lf 1253513) (lf 1253513)) (node (lf 102816082649251) (lf 9150539923744552026166) (lf 102816082649251) (lf 102816082649251)) (lf 99740291179273090748661770) (lf 1071986469458493610)) (node (node (lf 10403094675) (lf 1008926169741606923) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1035940071998275660) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101206733) (lf 16712130743)) (node (node (lf 85232590957989897410068490) (lf 112160387498060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 5534689831825006821388) (lf 105015911276699) (lf 105015911276699)) (lf 120960977617098) (lf 3162395)) (node (node (lf 1351717) (lf 8486340038001930223660) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1044917583902081046) (lf 15235375299) (lf 15235375299)) (lf 9003074085041039229124) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 8486322028001467220020) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 8560199070791429079082) (lf 14295801989) (lf 14295801989)) (lf 131407143526599)) (node (node (lf 918828891648401540) (lf 123155503644683) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 9150566947541339553850) (lf 97318390243469) (lf 97318390243469)) (lf 44535388872717) (lf 16040911023)) (node (node (lf 99516071190661) (lf 1117019159478976523) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387137825643986964) (lf 981902374027870294) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8043744303020015894674) (lf 2007229)) (node (node (lf 1279038238836817932) (lf 1117018062114979940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 6272586616372495335436) (lf 35738356244511) (lf 35738356244511)) (lf 12913153249393488019486) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 9150539922645040398388) (lf 11879637157) (lf 11879637157)) (lf 14430036163) (lf 66528037642343)) (node (node (lf 1695889) (lf 1116991671687872523) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 8412679173491640680512) (lf 4228243499) (lf 4228243499)) (lf 8707854109071898132620) (lf 811059)) (node (node (lf 10256777044238822162438) (lf 837768496938434612) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841255) (lf 1117012562409291866) (lf 105015642841255) (lf 105015642841255)) (lf 52232775721031) (lf 794689)) (node (node (lf 6375596059) (lf 819740901605031964) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 7453277316283856453644) (lf 12819325111) (lf 12819325111)) (lf 1859683) (lf 3260721))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8264979114614571089974) (lf 1400875) (lf 1400875)) (lf 15638077577) (lf 1630363545429098538)) (node (node (lf 9731940489) (lf 1026932871938015243) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 1053947873438023744) (lf 62126769446957) (lf 62126769446957)) (lf 16040730831) (lf 2007253)) (node (node (lf 84122707067016) (lf 963872585039921210) (lf 84122707067016) (lf 84122707067016)) (node (lf 1405158271937331252) (lf 1103475377126588436) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 53332287348821) (lf 3211535)) (node (node (lf 2885984291) (lf 1008892085954936860) (lf 2885984291) (lf 2885984291)) (node (lf 12953551024) (lf 7453223277486374420500) (lf 12953551024) (lf 12953551024)) (lf 57731139018789) (lf 3473723))) (node (node (node (lf 614411) (lf 3506547) (lf 614411) (lf 614411)) (node (lf 1053944579064430763) (lf 981884781841825846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 129206509478091) (lf 15906726093)) (node (node (lf 12013723795) (lf 1026943867054456843) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1117004865827897420) (lf 3959873587) (lf 3959873587)) (lf 1008921229322190992) (lf 16577781975)) (node (node (lf 120407060603027) (lf 1026937273474383956) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 6124985642184786214924) (lf 855787295844155546) (lf 855787295844155546)) (lf 120410617757850) (lf 3293467)) (node (node (lf 55528894275589) (lf 864785693971841068) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 84668301377562) (lf 55531042086981) (lf 55531042086981)) (lf 9003074085041038983332) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 9150539918246993887276) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565911115702276) (lf 127550328864800) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 57731273252903)) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1035927977370370102) (lf 26941055131661) (lf 26941055131661)) (lf 129207314800843) (lf 1067481769849749676)) (node (node (lf 1220629) (lf 123152819290123) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 9150566961834990714964) (lf 12550856883) (lf 12550856883)) (lf 6107586627) (lf 8121147449)) (node (node (lf 981871590655615122) (lf 1026938372986011734) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107373) (lf 7231790286609372577804) (lf 12685107373) (lf 12685107373)) (lf 15101305045) (lf 3490077))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 7896071253637961613364) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182341) (lf 111056580591672) (lf 125908377182341) (lf 125908377182341)) (lf 131407143297191)) (node (node (lf 385041) (lf 1035913683047514123) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 9150639005135377612858) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912724082885) (lf 7584211025)) (node (node (lf 117110136348821) (lf 810733705034629148) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 9150611998930776129622) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1531270608053633044) (lf 16577847487)) (node (node (lf 990895282651873428) (lf 136349643374704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11732417495893667069982) (lf 8781343810401557757964) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 6510338129) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 9150566944242804670516) (lf 15637733513) (lf 15637733513)) (lf 127008023044291) (lf 15638257893)) (node (node (lf 927837191354318982) (lf 1026922976333217803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 981890279399964736) (lf 11879702699) (lf 11879702699)) (lf 5436465223) (lf 2007251)) (node (node (lf 100615985504407) (lf 1026919681288339508) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322647) (lf 1053965465624068192) (lf 135802505322647) (lf 135802505322647)) (lf 52232641372183) (lf 3318163)) (node (node (lf 12819095707) (lf 8633941003393546321948) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 7453340366678639755276) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15772459235) (lf 3424565))) (node (node (node (lf 145136608681990) (lf 3539307) (lf 145136608681990) (lf 145136608681990)) (node (lf 90067113590792198824411146) (lf 8412580088802280210486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 127557309087880) (lf 130307900137643)) (node (node (lf 14027202705) (lf 1035944469373550603) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333661712) (lf 9150548943038434689100) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 62128917192781) (lf 8121147447)) (node (node (lf 10268868744) (lf 918839887301017664) (lf 10268868744) (lf 10268868744)) (node (lf 32439015923739) (lf 134705744511032) (lf 32439015923739) (lf 32439015923739)) (lf 1794139) (lf 3522835)) (node (node (lf 15235063971) (lf 9150620974244193681436) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 81369766494228) (lf 13624713411) (lf 13624713411)) (lf 128108474425509) (lf 3244351)))) (node (node (node (node (lf 286739) (lf 3539277) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 9150593961442522431532) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 909818390100131878) (lf 117111747289283) (lf 117111747289283)) (lf 108203214782563847118798886)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 1116992771199991862) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1053962173398221003) (lf 13503521126143666798638)) (node (node (lf 117108257235091) (lf 1035953265466703883) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 1026937270790029396) (lf 12550824083) (lf 12550824083)) (lf 14295916739) (lf 66527500640313)) (node (node (lf 1286173) (lf 1117012564556841050) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 666609716570521612) (lf 12953559197) (lf 12953559197)) (lf 14832803997) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 864790092018352180) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687948871) (lf 909835982286176326) (lf 56630687948871) (lf 56630687948871)) (lf 8781695141208057757862)) (node (node (lf 385055) (lf 1026915279751708683) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 7896161332227578953792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130305886871693) (lf 7584161841)) (node (node (lf 7822230220957885309074) (lf 1116978479696379932) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638441930791) (lf 8486511200076538052698) (lf 34638441930791) (lf 34638441930791)) (lf 121510330671253) (lf 1949886)) (node (node (lf 1302559) (lf 810733702350274588) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 6272640659568023879692) (lf 106115691405471) (lf 106115691405471)) (lf 6510288929) (lf 3440941))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 1026919678603984948) (lf 15637815433) (lf 15637815433)) (lf 15637995717) (lf 16712016101)) (node (node (lf 5435957261) (lf 1026926274868150283) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 1008911877164236864) (lf 11745452199) (lf 11745452199)) (lf 6375989323) (lf 2023603)) (node (node (lf 118209782210711) (lf 864791194214334518) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220161174) (lf 1117018059967430756) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 135804116066455) (lf 3260681)) (node (node (lf 10625612834976808796176) (lf 9150503880653881835548) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356162593) (lf 8560199054298754662412) (lf 35738356162593) (lf 35738356162593)) (lf 15504007363) (lf 3359031))) (node (node (node (lf 10268844169) (lf 3309935) (lf 10268844169) (lf 10268844169)) (node (lf 102815948431523) (lf 918834387058524214) (lf 102815948431523) (lf 102815948431523)) (lf 58829040083011) (lf 129207851638955)) (node (node (lf 1812127763) (lf 117655261069319) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8486529206778466173004) (lf 11879686289) (lf 11879686289)) (lf 14027448525) (lf 2040055)) (node (node (lf 32437539397651) (lf 1035933477612863552) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414162721943142426) (lf 74772696727560) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1558297154224209946) (lf 3277079)) (node (node (lf 12013887651) (lf 9150395803058917769260) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8560226080294565445652) (lf 14161600707) (lf 14161600707)) (lf 130307766132901) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 7896026217641687826484) (lf 15369412773) (lf 15369412773)) (node (lf 15369609413) (lf 93464394399786) (lf 15369609413) (lf 15369609413)) (lf 131407277777063)) (node (node (lf 112711552966797) (lf 105563317338119) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 954865383100809274) (lf 130304007577771) (lf 130304007577771)) (lf 44535388921925) (lf 16040943823)) (node (node (lf 86321931657349) (lf 1053968763756265483) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 1053958868554301524) (lf 31339638464533) (lf 31339638464533)) (lf 14430134419) (lf 16712106216)) (node (node (lf 18143888187405) (lf 1117015863091724384) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084401006900703232156) (lf 6272568601973985820684) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12913153249393756520526) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 7896161325630509187124) (lf 12282355879) (lf 12282355879)) (lf 12027736550504854511622) (lf 1908841)) (node (node (lf 1187975) (lf 1116987273641295883) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 954868681635692608) (lf 4228259887) (lf 4228259887)) (lf 8707854109071898132676) (lf 974931)) (node (node (lf 1237015) (lf 94568201453612) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9150612001129799385178) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9003002017000365523092) (lf 991297)) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 7453250294686092181516) (lf 12953575607) (lf 12953575607)) (lf 15101296848) (lf 3178801))) (node (node (node (lf 1237127) (lf 3228009) (lf 1237127) (lf 1237127)) (node (lf 127554490237064) (lf 1053941276368257076) (lf 127554490237064) (lf 127554490237064)) (lf 15637995657) (lf 61030076604459)) (node (node (lf 3288604689) (lf 105560632983563) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 9150611986836148224064) (lf 16040452263) (lf 16040452263)) (lf 7449862223) (lf 1108019663920054450)) (node (node (lf 7896026205551489900678) (lf 1116992773347541046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 66524279136309) (lf 134699301666824) (lf 66524279136309) (lf 66524279136309)) (lf 1108003719927611542) (lf 3195149)) (node (node (lf 10625756967207516209168) (lf 8486484144393913319452) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953567420) (lf 1044912086343942156) (lf 12953567420) (lf 12953567420)) (lf 8634112179769926238370) (lf 3359035))) (node (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 8486466144289054965814) (lf 129205167022243) (lf 129205167022243)) (lf 99740291233317385788735498) (lf 1062978719843958954)) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9150621000632472748108) (lf 1466419) (lf 1466419)) (lf 14027432081) (lf 2023655)) (node (node (lf 102815008792731) (lf 1117004867975446604) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 5682263784414951669772) (lf 105015911211163) (lf 105015911211163)) (lf 120960977617050) (lf 3195163)) (node (node (lf 29140078338083) (lf 8633913990591875072044) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 84666153697306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9003074085041039229092) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 819754095744565300) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 8560226092389193351210) (lf 15369543813) (lf 15369543813)) (lf 131407143526567)) (node (node (lf 918828892453732493) (lf 10201653360) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577765) (lf 8486511182484352008250) (lf 130304007577765) (lf 130304007577765)) (lf 1495239061920104516) (lf 1076488969238724782)) (node (node (lf 117108257235077) (lf 128650377510923) (lf 117108257235077) (lf 117108257235077)) (node (lf 1387139475112755220) (lf 9150566962934502342742) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1744981) (lf 1941725)) (node (node (lf 1279039888305586188) (lf 126454038659174) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576148527) (lf 693631312187310092) (lf 34638576148527) (lf 34638576148527)) (lf 12913148743045081579550) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 8265105214304626065460) (lf 11208532105) (lf 11208532105)) (lf 15503777987) (lf 66528037642341)) (node (node (lf 1695879) (lf 1035927978913873974) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 963875880890449984) (lf 7449468971) (lf 7449468971)) (lf 8707854107422429315212) (lf 679987)) (node (node (lf 10256777044239291965446) (lf 864790094702706740) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841239) (lf 1026943867859796064) (lf 105015642841239) (lf 105015642841239)) (lf 52232775720983) (lf 3162371)) (node (node (lf 4228112407) (lf 9150404801462079504412) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 7674638245168773726220) (lf 12819325103) (lf 12819325103)) (lf 6913040483) (lf 3309873))) (node (node (node (lf 1188959098322862084) (lf 3391851) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827026571307) (lf 837769593765707830) (lf 58827026571307) (lf 58827026571307)) (lf 127557309087940) (lf 1630363545428901930)) (node (node (lf 11879456909) (lf 1035940071326973963) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 9150639008433912496192) (lf 62125695672337) (lf 62125695672337)) (lf 13893198023) (lf 2007221)) (node (node (lf 84122707067016) (lf 1008908581313708090) (lf 84122707067016) (lf 84122707067016)) (node (lf 1405189058732695606) (lf 1103496267847827476) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 66526426882133) (lf 3244303)) (node (node (lf 2886000675) (lf 9150593952646429409308) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 7453250299084138692628) (lf 4765294659) (lf 4765294659)) (lf 1603338648727339076) (lf 3506491))) (node (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 1053944578930204834) (lf 9150566945342316298294) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129206375243971) (lf 15906726061)) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 8412679184486756958292) (lf 12282405043) (lf 12282405043)) (lf 1728595) (lf 16577781943)) (node (node (lf 120409073885339) (lf 1053958871238656084) (lf 120409073885339) (lf 120409073885339)) (node (lf 846779546229620890) (lf 6272559594774731063308) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101305051) (lf 3326235)) (node (node (lf 10773132750418740527108) (lf 9150449846254446313516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505150469) (lf 909811793030365210) (lf 55530505150469) (lf 55530505150469)) (lf 1892455) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p31877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc636c86f08bef1b6c2fb43278dbe0c9a194c6df0651311602c8c448477016411d45338dba14ca0a8c05702a1055e02b815682b3015c0ac415580ae05520a9c05702a517d636d85f48bfb1b6c2fe45f98db617e22fdc6db0bf514e636e85388a6b1b7429a45318dba14c229bc6dd0a6d0c9636f832486571b7c19543238dbe0c8a38ac6d90e2931c636f8c709877016461d47a585b234820e7c7a504d1017e0e7805e80cf16b40334d678ba600a23f1c88b0fc60e9a6b2c67d0e491fae3e487b190e61ec23f2c5c70ced069634087248347069439181a28f730adc06b83cf05c11e9e3dc87a6875301e40dd83650582077c19a826b0f4e22343f283a88897016c22547e79a061f9a3d0c83d0fd51df63be87a099cf0ccc67348078fda201a3bac88b0ee9358e01284289ac31cec0ea4d1f804e10a2668cd1f04d502d605a86ab19a108ae028822a8ec31d8405a4d5f81ce357626d80c69ab70bac0634d598fee1d226abc7770ff1355639c82e4909f21dc4274d538b4e13b23fdc7fb0169336615d8cd89aa3039c6a64d4f8ff2201644688049a9b0b1c063475b809a018e05a875b11161d240318005111d352e2d3859a99ff02d467f813a9a93016416480c680cf019c68d81d49a8f013400380629a8b0cd467340218042124a6a1c0d3099a1d126a0c4c5009a0f8c2194d3f809a10ca69ec81109d5008601080c68ecb1d9405a4d3b809a04ea3a2c04d0e8934e614282e099bb1d6c05a4cd199a20b92447ccdd045521de44788770d8134ce0268d329a6f1d343dd4ccf999e019a69ac04d00cd34ce017805e9a63034415a8ce69a5f013401880609a5b0f3c1724d2b8b5213b2673c04d1a1220f43d08229001e00146734d09809a1d443b88d088ff71fec11747e990da1fa2674c0b519d20752675c015016a33ac3a147ab907a1eaa3fac8810fe920063f688008efb20f43be475d996e348a3acc75d0169073e68d81ce810f0134065808700c21d343ac4d298a0a16542b6426780f6099a3ecc88f0fb133f606f829d19f9349e222855a8ec71d8c05a481b911e206a692c2fb063531f617d836a8f4b1e9463e82e09a470bec18c4d2189ba031a3a3c0dd0e8d345e0b982fb1a2d347e05a8ceb0f4d347644587a48f3b22043ce4d1b8f1a1d36440874c9a33013c05a8cff0281345e18c8cad06d51f5e44887d69a2b1e9c3dc82e28eaf22343ab4cd399a60b8a689c5e119c31b0467088429a1b038467ec041013133e644687a68ff733f43ce479980a234323aac0b501121d6c44587548e8f00e404c47418f321e843a087470e921ffc67c475f8ebe02d23a2c0b50eb61d7c3a087450e921fec67cccf900c5344644087fa9a1f1e8441e87fe9a1b077c1154d0b87c6151c21c476d809e034c05a875b0ebe1d043a287490eda342602f800302711ee644687b89a0f13640634d0599fe02d267dccfb0169340e440876c9a03035c1e98cd499ff1db467ec8810ebd33ee3b08c7302711efe3a387be99f3001c219476991161da267bc04f005e034467ac05f199f02d466787488ef721b43bd4ce399c61e62679c1b9027133c61e982e099df222c3cc4777911a1dda3fbc88b0fed33b605a877719d722343ae4ce9999e1e2a3b7c76f10da1e7a673c13900be33963b48ce391161d22670c89110e9337e3a387a090bf223c42f4cdd8f4202d43a3876299b70b4413e4cd983be08a266bc0fb031933561708cd3816a33463db8ccf91161d6a666c24b07b9332e01f80989993085c5794cc78dba10542c68530995b32b43eb47138dba1c4a662c1eb03da1b5a661c38f192133060398462997f01bc0b24cbd82960d4265dc08f098132e60b98198996f22143e2c88f0f8932d636f82ff064932ce37a8ca89963079c01447cf91221f3a657c6dd0a16163c08d8532995b22443e14cab8a061492654c6d90e2521e643c86c0994f1e0c40ec887103920be41788910f0132962b6836b194720d442087de9943206464fc891105d32760b9836e9937162c0d448258a922064448882499331e0c3e3c8870f8d325e282856c992b008c01285d6992316446484c9383e20b4c13d4c91811e06a262bc6c518ad323e1c78724991b0b4413c4c8b859e09ea3f8c58d0d02108425b4403880600543f8888b0e7d322636d85f50e3e14c2643c5010a4532161bd837f03c6320e168827a8533078c14c827899030ec41bd455987da156263fc4df07da124a579c6df07160c8a577caef15e32bc431c863f15ed2bc657e863b15e92bbe5798af10c7a2bba63ec88b0f6d31ee1c3837e98f3222c3f14c77871a1c9263ac7fd18e721b43b74c71870a0c0419140bf817e00a20f3c1e503ce1b5a637c0f90a3931b636586d10aa91bc6378871498d71be45924839911620e2634c5890981319e4ff838715251c5e36c871698cb2d04631c6d90dde1c4a2acc4df0915154e2ac86cd0aa531861f384a718bf1364245420d8a2a145c36a86c706460884106802898bb1a143638c5b8b220e543924c598d8e315e1c78c558b221c92629c66518a30b4c13e4c4f83d209e2626c4710cbd21164478844989716243924c498daa1b3411c8350988f11c42b84c458c4e30ea621c4f309f6031a620c103030d30fe61f8b0b0abe2c8a61fc5610ac62c0261ec50f0a2200a261dc1e9059e08ea61cc5950a0a15aa61bc2dd0515) (ReplayFast.packedGroup 6 0x143429b4e0f8e02156a706c701069d381e20d8e058a1614d2701c41b0a7138061c58217065537fe43186609bef142c2994df587161c926f8c2ff064d37ae1c583249bd310842fd4de7995a349248cc27318f5245e40e87da921f171c33848ff8b0612042ba48e78b0a234246fc07508d123460bf85769193106c64448b18b9600a21a9c5cb06a5198e28685748c9f193c6f589188c9f2464331883310c6202c6f888ff00fa01dc344891d122e37a446f84a307f222c438f858711ce0ff448785c70bea193c6f348b18cc620cc4318689123a245c3318833123220dc3f087b111a2232433f88b09bd3246433188370fc220cc3d88df111fe162433e88d180f201dc03d8de90e4a37d4458828d05ba37dc4684df580f201ec1c383911be937a636c8de69193198c41b87e110661ec403b807b051a0b6c16e88d111920f6a48ec07d00f6197a47bc3870e4923b60938328914f046c299489385b21a7a331c9191be223fc6ff88ed11ee198c2bc85750d8e1b34368872d0e520b6470281c705b237c447f889300fa01dc03d8697018e229c3328bb7117303842db48a7838e19dc39283711c0236c2331c9191c06239c03c80771c0e37a439687290cc61ccc48e86d90e4a1cec46888c907160e3c3ef88b9114e1e1c705c109033938263da828e9c0f24646f584e10d3e0b646f4872c9c0b1a7c26e85b29c0724646f4850d0aee15d436e89190e5a1ca40e382d909c21a7c33486630dae1c941ba8101030a38061c7873b11a123b66f888ff1bfe01e403e8de10ae2239c27f850511da1be42a885b3089a14c26ffc07900fa15fc2c388f71bc2239a6fec2730ce537ee2e385f6919301e403d839906da0ec44644df984e60de26fbc383071637d646488b91be70bec1b74df18e722462273c07d00ee139a6f7c07d00f637926f6c2ed07a9139e27384a09bd71ca46f4c6ef1bcf1ccc48e4de58b8219826f1c4e10d3d378628185709bbf01443ff8d1119be1d7c005822a9bbb01f426888409bb7330c063484f909e183a5dfc0430135032e06a80cb01a62efa6ecc3e31b8d375e027854710f231d40a04dd5856e0f3c1d04dd38062374606980609b9f17343384dcd856e0f3c3b187a10741372e2c581ac9b9300c46e3c4331b8b35640304dc38072026a6e0c2cd09ba1a7a6dfc5130ae936f60e280fb030936ee34284be9b731be43954db7866204e26dac1bf066a04e26d9c5130afe15d23f2c67b0fc936c60c28189020615d268ac28503ba34526b3c74900c1188e2ea8d668c3b187431186d687e3163c39243ef87e20fbc36b4daf87260c8a668c07b057a0d946684ce399c608aa6d6c50b0a6112ce15084b29b5721a4418856a9b53140c2b54da780b6031a6d2c3cd00bd368e0ed8d3319c608a26d0c2ff0645367e02b81c9018d367637c872c9b371d4c40b84ec9b3319f433b4d978d2e1ca26cac5c70be9364e1978cd89b2316fc2f14d8f8ace05d26c6c0df053a0bd21d7c3af018d362e096813501ee0c8a6c4c50b198d361e1ef84309b0b03cc0ac47a58392015c3d24d55805a064c02f4347866633ca19fc347067e1b5a68dc74f0ea21e3c3df8d5503a9074668d81d09abf357c66c4d8385f60da2044c49d011136062a381409a7b210469e4d7f8fc21b026b8cd71078d35f61f2844a9af7077c6778d1d045209ac1968361078d35e629d85ff089535de2c687249aeb079c1114d738e861f0a6b8c2d90e5135be1ef84329adb136c22544b3896602726b5c1c901e605426afc79f0fa60d726a1c35b129534fe16c82a989c6031a152c2a90e420a9268ac2b31a2a09a269dc4170d02315c2fa4d3186c20f241e34d2d8e9a34d2695c74d00c1343e07084b10139342e33f82aa839f01ec14281dd039d33de672806087d30fac1f486d699bb01846728cf291230f1c16c888f8df21ca21a9c5c900510d2e1a586cf06a5223668784328fc71f8c3db435f8e1e0d7a033c04d00cd073e15981ce9117014444747fb80a21fea443c07d1a851d060298740910306cc67b487f899234aa43ec2b71a5921ee26b859e90f3133c685408780ee021a439c05b1abd21c60d98d3a90df06cc698486d898e34fa032c04d00c90186026806084530144114426980f609a20bac07902e910d602984348867014c219447580fa11d2218c053086110e60298438886f014c21b422d80a208b2118c051046108be028822e8283013c0a0413b809e04ea09ec04f027904fe027813e8273013c09c447380fa11ca044c077011109ae03d826a88ef01f423b4869910e21e2428c88710a120a64438828908f221c42348579102215a420c88b19b91cfe445873e9007222c43447ef9116200a078c7ef01e11f863f787e08f9b1fbc3e647b58fde1ed23c4c7ef0f1120d6420883490572104415482190822082406c84110191e1e420878690c721cc431480b90e6202a424c87310911d0e448874290bb224442e47ed8fda21c241fc7ed107d20b63f6882c902f1fb440b483d907a21ba42dc83d10b51f5641e87d48f2f20f43cb483b90da20ea3e9c86d0fa51e3e436878e802b223400a47f3911a1fca3cac88d0f291b0643f86c090eb21f4360476790f61b023a1c8750d8103c63b380f0802b1d0c00a473f8e7e005202fc0d1009a017a6b4c36503760af41d04cd980a23362679c0ef009e33ca389c6f30e25)) (q (ReplayFast.packedGroup 6 0x3da61fe8e609ecf161c2994975933625d41fe8980810f0dfc1498c84805b00b40434f658b5a13b27b1c0b3016208a43b7813e9ec3076c16082289b8703746e14f5f807603cc0ad812c9ebb14342bb4f5b8ba200a2239c3e1092e11ca7acc66d1ce1322e0f48c8a9eaf0b0419787fa880b00dc2ee84049c2f0e4470b4f558cfa174c23f86709b4b06d46d24f538c5e18ac1a486fd02b13d460f0823a9e9f09cc1534efb8c163bea7a6c59103593d2e2c685369e93140c2914f478f3608aa14cc371053139e613387ab1cf12ec603b807d17613d1628e86d69e8707047a0c54702753cfe0688060802b01ec0ef80149e7b17d479dc6d10a6d3ce619a886e9e6f076c1144f3583be222a799ceab0bc91e6615d87989e631a546e7490b8d2a1caa0e8c1d11a652416631890b0e662412797c5c50bed3cb61608d448c671f1418f462f8c661b2c3174f2b8d0a31da794c00d08713c9e3b481389e4b12043384f0783b63c1a739c1b91ce53c8e0fd85e49b8f004c0028dc69e2f0e2478b4f218b7e177a78fc68318ed3c7634187249b930f7c6e44f1b9ae60c6270cce191c653c6602d80570a16155a38ac2310ede050237ac6f50e2938de1ca8e369e2f16140bf81a69e2b0ec41c183d89e2716143924f119d22349270bc683043a385c1914f0f80b60164786c5c50c613c2e3a787fd1a8e10c2784c66d0cde18aa6eac1b51ba93c1e15a888a8e831d041154f05820203dc0d34f03850209ec1838f01870e0dea77fc58503593bf60ed8efb858608aa77cc58f0a613bde2748d2b9a562052493c92f12520d6c49344ad895a3bd61f3848a9de71bec3954ef187960b9262ac38918a93bbe2b481749ddb06e407781409dd7013c0e087629dd30fd436b4ee7857608c26dfc58308f636fa64dc427008a17ea5ecc4f90b6d29e607a818c91ab2b6434a8adc9183138433483f509191ade4318832897b21743e140918dc61b9437386b90d6e1ad439a87330e6e024443387e114f212f46ce83991182235476883b114fa297c2bf8e2902d20daa46acd9d07322b1c535857f1c520ef40b4836b152123066ce888f05b20e6446088d515b229ac34d8695078a0ef40638add15220da41b5826102d205cc4fe8bd9139123066ce888f05b20e6476883bb07622a1c4608a5f0d361a541b4836b018e2a2c130816902e627c44de8bd9872a023464d4091812229e65408ed1159d024604884bd94f23b4455f40919b3a223c34482d91dd2024476883bb150e230434d8695018e2a2c25e865b08e226f453784f91da512f676883b114be0e647738bd9106d02467748d9d111e0b6434488d515b229ac34d8695078a0ef40638add1522196c32e847108d6098455589fd0b1213e4048868509793ba644786891b3a3bac1db8ad9158e1a546d98ee915b93bae4478689150e29f434a8db315163ba6235865a9dcf0b643448ed107760ec454388c114be1a6c34a80c702e62a2c746865d188e27c412e8e4714dd3b963e187cd0e8622242ed87109dc715b4770c82f03353b7e1c187249dbb1bdc3944edb8a163b6638086d69adb11946b684689daf17042ef4ed58d6e1ae474a4ed38b1616da768c6fb1d9f0edc3964ecd8e420f62765c7210e3e06a40d3803f013938862e387e51c4219c2764c481097d3aee2e28eba9d8f20344254ec58e02154270ec5c11c3a196a761c68b0b86196a760c40d083e00a26b1c0171ac53afe02180a09d7b17042f08e199c322132671cce300c13aee32385f49d730e643954d558362355275bc6cd19513ad627a85ba9d6721d4758c8210a453abe1308c1697b7208443a4bd98fc205cc1b5419397b62f640c98b829d5b1784755c8490f913aa617c831a9d4f1bf46934ea58b0e37da751c4d10d2220f43b14ea18f8a348a74fc5c10bc13a76238865a9d371704130865c9d3311c42b54e9788e2198274ac5251d270c6c748c7cd10453a3e2828c469d1b09841b7865d1d17218c3ee4e899092177a6ecc4cd1bb13a1e39183d69d0b09241ee4df58dbe37d2741cd2b0f193a061c783d69cff1c8c1ee46f38de632a273ec043013907be0f781f10dad39ee36b81f106fd39e603d82b30ec5353e26683e30872353c23b4e7781ce13f239fc05103b61cfa73ac4d107c6182c21c4e7381de33fa738c48d092639be2c18e289cdb0b040e1875e83ff076c0ff4e6b823a0caa734c5a30b39399e0e383770309399616382931cc7078c13c4e618b82178a72fc499092e2e1a72ec7370e762d5272dc73b167937166e284309cb3138c3944e57898e371421b4d158cae345272ac0450261394e313823a9ca30b440634e4f8cfa19ca076c0ed01de2dda726c101031933fe0278cfe9c9701240144e498b9e1bfc36b4e4785e20e34342809105551e9e15982e10f4e099a134c2b303ba0a141344e4589aa180c2194e438d560b92720c1c501f60562682c1b31a0a04fa71fc2ff07260c9271ec377191938ee1508e3981be027271bc591012e06b271ac5870b6938ce2df85e09c6314042ae85249a2716fc6894e2f82320c92716c5870e4938ae2c385309c53144c2bb413581ea0612097c135002e04ba713c6d10be938962868cc69c4714342984e2185a60a6270fc6510e2938762ef884710c1386e070809c9c331f3418c4e178da617ea70ac5810a1a14ca709c81b108a177c35d85229c23) (ReplayFast.packedGroup 6 0x3e966568d829f47149c7d0c82110953e7e0b98bfc9f3b1bec1a64f9b8dee18d27ccc1f103c617da7cbc51700513e5636886cb0aa13e4e20b8eba9f231714324862a9f1f0d3c7c6c1c501f6061a7c5c1f50bf53e2644287c510360c6c35f85249baf0ec46eb4f85842617f27c0c2ed04260aba729c6eb1ca53dde63786d69eb300a41878f4f8a2e1b5a650c5031bc232842914e0f8a2e05347074d3d81b634f2417c82f1c153c2e36187249b0b36140b24ef79be632b46914ef190d221843304eef8e761cf45244edb94521ce45174ec9882e17ea736c3551d5139a63e68ea8843f087c2fd4e5793d6042458d4e5390d22182721c737159934160278d04925704244954e2f8fc20dba710c1e9059e0a026ebc72f0e5a1bdc6e34db7904238c24bcc56112f133c62b1855d1485334631c8e189927035477b4c8183763342033c0d500cd313e06a8f64983713847ac4c1581aa3c2a606c2b71de1302606d8e4297a701447364bcd899239a25e3c0d51cad2eee06b8cf0976307046eb4ba78cfe3d3a00ac05100292e963908e20974706f47774b998b063b2248fc6dd1db507fe01781fe8113033c044490f837e36da43fc0d910fd21f606b887c90f7070c43d487980a621e2150c585054111ce262847291eb0e4c71748d18c7238ca457c2d71ca512ce07084b2915b0e0c640466786023dda332c67b121d0a66168829885bb046471f429b8cd6324a056c2cf189d028e7c0871f00f201f403b807b05ba22bc051867f0cf622cc48981fb051e1eb43d987d7101a244425188cb07f20ff4474829b015a2edc5d28bab0cca09dc1bb8223008a14dc366872a815b028c457867b12263e0433f88b303f61954056829b014622bc33d89131f020b7403b807d00f619fc45981fb051e1ecc40687ad0fae244446584a10caa09dc14b84e500fa238445685a718190a6e05188af0cf6244c7c082dd00ee01f403d867f116607ec14787b3101a128432a86670536139403b807b11c22eec2d388ac8537028c33388af0cf6244c7c0867f116607ec32a80ac852f010411140ad80fa01dc16e807b11660a3c3d9880d094213943d687d71222232c3c38c9f092a01e447088ad015a3e2447c85a70add02b603c807700f622a4050819b008216a460440a3915e3e0416e849500f201f403b807b123e0a6c4688bcd176e2e940518c8b11661a1c5d888f50fba24444658377178e1cb437d86f91186390419a8b98814701dc03d807d176e0b7405180ad01560a0c341829712262ef46f782e310ca1f044068817094213b42d18bca97371b3439648d185363e04457891f05ba125438f807900fa3e14459868711ea1e143ee88331222232c5cd88a911a23e2447c84911bc20f9c1f9853111d12e6e03c807703360674084810711d22e6c26c85b7120e16ac2d88bd29737123c246850d11fb0f9c29b48d180f201dc64588d1018a138426f827b04fa009c0f8849102fe15dc5cd8ba717461b3447e48d1891e123401383f311a209fa480c2d30e5d2396305874085373e04457891f05ba1254390871f11ca0a6c48080e101be16dc4598687120e23d43ee89110e7a232c46b83b107b1240648f829b05ba125438f807900fa39f404f809d007e22cc34388f50fba20cc48888cb054223e42b88de109fe14dc47442a182fe15e214dc2dd014602b4055807d00ee01ec141868305420a6c4898c1b182a37bc43282e3101a1f04250881709da168c60c48e59f0222bc48f82dd092a1c7c03c807b1f1a02f4070848f091a16dc00d88e512023e2c05048e591ca0b727c6c91f05ba125403c807b1f0a027c04e80190036124424680c504f63e2e7c488b30d0e232c47a82fb0fba0dba7c4c7210e3e05fc7c3c5770daa0dfa7c2c91f05ba01f403b8683122637bc432880d0942139447088e5920e01f403b8683122637bc432880d0942169c472491180f201ec6f94901817602f413d8027091923f630586350c9d23d603e807700f61ec44058863051e128c33081f507f216f42e185f90c92193a472c71f00f201f403b8683122637bc432880d106a128c2b783f907fa23e471188e891c31c7c2dd48af9f0222bc4678739115923763678378919f1c7c2da48c783f60a3a456c2dd0e3e01f403b807b120219fc33d88ad11fa07ec14787ad0f66327c40684a307f20ff4472853100f201f427f850d0ae223d2457c07d00f63e1416e807d00ee219440684a109ca1ccc273871f18c616ec48642dd85ba1a04470873311c61bc6328871685bb1bc4390807900ee01ec46e86850cfa22bc48989111f0e0a3416d82dd119e3df443387e107aa0e641d8836d118d3e1e03e807b0f5a21747c2c65f1d861a2476e864e8de301dc03d86f11f0a238433e891f116638266f781fb1c12219a7c2c68511c11bc63788f850d0a318c39988e28de301dc03d81fb051e1eb442e8def0de216fc32787330c963e1a378c07b00ee07ec14787ad10ba37bc3d788470bc218dc31c863f0c9e1bc47c3c9210cfa238a7c2cc630e6622da7c1c30706993e0645d873318c622f27bfc3f91c553df603e807b0d52197a325c64b0de13dee1d8872a9ef30edc7794f77870a0de27bac6d30c613dce2e3867b0bed3dc61ef84349b0b055c6c281669edf038404f4dc789c20b4c336869e8e83371c3a04ee783be3b9a7b6c6f90a2615427b5c0450265))) (q (q (ReplayFast.packedGroup 6 0x25a64b48972a2271c0428b830b0dad44462c78c3d0052044c299510f82320caa886c3110dad442e2b48d4e81ef03dc07c86d6a21319fc39251078b2236ea812c5850ae9297617d82f914b932060ef8c809f0f0e54139902502fe16147c35025a04a171c33f82730ce619dc270848b07ce084c2fd51058cfe440e1ca91018b161c9287fc5050ae10ebe3818ace875b0eb41d750fd8e6630fa4b4c9690abe25aa87dc519091925fe4bf855f131124c6498855f126543e64b990f78e76269a799cf33063143d672081a694a718ec31f8a529f631ccc7d84a578e66295a879c5c10cb500862708020a1e311c4573504b8712412a877c8850e2143b62818501163943ae2e08ee4a1d30be484550e780ea059a872d0bf064527f639b873313f92aee28185011575438e39990e18e6e2ada86fc58b0b69437639d8adea1b72ab439d8afca1b328540fd8a5aa13f13d446f4c918b8207ec17c909e85430e240bf8c831922007c063847b0541435e67088d0a13b0e241e0817706f53fb6376909d1fd9435685590d389ea3b4a868ca31219f1cec52d50cd95721cec58d4e5b9cb62b22865c5030a0a2c0a817c3bf205e0de227cc4f909e2031a864c58f0a651ade35b8c4692a7254c4a34aff8ac22bfa850d0a10631431e0fd8fd91cc1431637e86d71eb7173c7ad4ee58dce3b92861c5d1046a18c2860c40f0a6d1e4e40b8792a12b0ef484a50bf840a085401450bd8dfe08e42e7843f0c6142ee222845e997b1c0465e50b98a2a173c80650b787fa175c7b450b58a2a3922859c739169d423e31f908f186d42c61d88acea15f01d42324e79856639e2856cc6316153b9617c83570e863acc7728883063217743884f1b85f20d5c78d50ab901242a284ac6fb1fe526162af89849037211440d8e9f212a1492854cc63159d429e7488526a14b1bb417c8874a1473e847b450a19d5639827f9c3071fe5427e3a188431d3d427617c8d72812b02547a6509b8a0a426617c86ed10d1425e0b481a6a12b041c0fa8328a127163c6d650918b821972847d08d1d3d39ee73d8c82a11b1ed4426508b83f63af2844c47b0af1421e2708ee909253ebe2778faea10b1adc32d42a980b60aa2841c0270a394206220869ea0ff149c7d08ed6a0fb11c424f507b83f63fda83cc3ef089541de1fe8f4920eb3e842f2507387fa3ac274ac2f90a063a52838c1a7035200fc098506f8dd241b62808eb2a0d71bb42a550698dee1caa833c5151f7d419610b85f8a0c7145436b506189b2123a82fcec10be9417620f85f8a0b30fe482c5049a092292a823c735208d416e2228466a0b307d42fc50578b8a17e282ac6f92059414e7e6857090130ec474042898e8621a43e1880910c20c6425182890cc1414638f81a68adb140c2b6504f8a06311a826c2190bf928a637386e314d128665148359143140ee20b90378ca617d219bc2f90dce0cda81acb330a062c3249dd037127624fc1ac894c94cb299481a5037a06e40ec4b9504b8602049c19250498e72296a823c73314913f360b48fcca08b170c345865c928725142b08942a08740fc1bd50418a163efa81fc30d061e00a27e6cfcd205940ee1ad903aa07b0ec41eb503b86aa255a81cc3990e5940de1ab835b129d3eee7dd84bea06b2a0c1aa8ad0a0670b1c13d5031843217e2817c2d30e5540b61d8872ca0570f9c246502986ae254280ec58f2039409e08d81ac9f671bfc11c85c50c9218b235fc4ff0d7e3ecc29b4a6586ae0d6c5324f938d023e4a812c6db0d023152811c1690ae13fce7f98378a0430c1c1de837aa03f1d1c2314ffd87ce12426ebc3831bae3ff280ec11b0a71406e7558e329c4716047115019884214c280bc5d10dad40560d0853699070dfc641837a92a70d5c4a950138e7a277a808c5cb040e17da807c35513e5403637e86d6a017160436e88f690a3041c70a460f865e2184428860e87030c1c1c04eb19dae3ac442550098a022c7a65dc5911975401e39a8737159540161fe8ca0a00708ec1284e1387fa384a7edc2391fb5400603a84669fff151c5c84ffd87622372749ce930a51175e2eb884a9ff70be46b98e6c9ff30be43758742916317f42fb842511613fde17c83189feb1bfc1a84ec58a263b127f9cc8b1f053fc637e84450aa13fbe17c835506313fb617c835503f60c627f5c4a31d8e178a7f4c04101413f9e17c835706313ba61f98ee89643157c2b18b209fcb02142514fe383f602141474fe18f9a0c727efc2f906393f761c1830707560dea7edc6ff1f053f66755831c9faf212c42687cd10423ee418e4fd589b216da7e9c213054d3ee635f85268baf208429443f587ea175a721cfb90e6a390a7e8c3990f9e0cda7e7c51b030615da7e6c6cf11593f2e26c848c9cd304247344fc9877a3f1e37d872c9f8b2d042ae8b269f870ff46434fc187da137c24648dd91ba1cb2417c82f1bc1329e6538e309f7f1be436b4fbd817a124a7d6c38d1f593eee24984d9098123f6014812b11f9328e651836e96172c2c39c873316192c2e585873516352b3e567873b0e6e1cf45a54acf9f761cd43998ace9f772b8439c8ad09f732b7c39e8b489f6f3edc39a873714513ede525873d146137964318de49f6b0d6c1ab8a669f67041c18d4fb18e6e2b727d7c4f7018d3eb617682ae9f5714540144fa98296154a7d3c3f50925) (ReplayFast.packedGroup 6 0x49be39a8733150149b611f815ca4d716a40db81d4a11b0a4484685e2a4d31ce44cb52678e7628c292fd25f147925b63998a2e928f25b41ad8946a4cb11f433852639b7a1552526ca53149a18f452752618e662afa92fc3fd1469155e2208556a4bb076c116525b8e6e2af292cc4a51d8e179292bc6bd063126469098990a4ab1ce44d352538b7e338667085dea4a31ccc4a54bbf9ab2019206ec46508ce0374258c4b1177d493e36c8acea49b0354697524b846e0d32924c10913a9491e4ef81091619491608489dea4871c6c2da52418c7a266a91fc94d03f6267291ec63f0c76267a91dc563132948e658d8639162948de56d873b16a548d639e8a6ca4671cec56b5231961e18ec589522f820e059a916c71b0e3a031c06f81ac81bb038406e8466a4571c6c27d85ba9387289c08489c2816b036c05a522985f6489e130836ea44b173434a867287e31b741ca83f0a44703dc0145221871a0edc6f64fdb877a3f6a90fc39906d13ae63448eb8a43b1a54315521b8c9a095a90cc03f0141484e4ca87332425485e34a8f78a42b1a0c10e8f2ea427192c4cb52118e662652907c2130d0617da80cc58d2031457e8af8028a41b1bdc34a862ca417144c1f952098e3e1c840d44d379a6e34ca4f0c63f13c1481e28592058e02052c2ab51b58dba160439251598afe162c0c342ab8e3e1c8c1554e998b1e46d201cc03922b12fde0208e1a904b321c2808824832f141474c4191832e06440ca8bf6a4071cf427652018d0217f28ffc0f501f215da8fec58f0a6d47e619791f8832f065c0c851fb8cf640da8fcc2c1045d47de30391da91cb135447251f585a60a028f9c23904a547c68b3872c9753163429c4b9f8486478a1d9c3b3206106465d48191173d26a64d58733135147be1c781a89d073a0c0eb51ed8366017a8f5c1ef191934de69b82e0a057136481551e9810a24e28f3c2fd06d547961ab894a93f327b469289f8a3c70d0c1ed40b5857202d23d3c1dd050a1e9a00ac2bb0029073e5c08b7b039e2dfa8f0c027004a0c441f451df85660b92044c0fb0111477626f83ed0895476e6ef843323b30034445c0131115465633d9194a36317148d84f4789ae1a4a00ac0151e8d475e1c68deca3ab15fc2bb51d381e605527eacfd50ae9199e1c183ad0cce35341ea51d182123aa28b9d1730b71473e0a58164a397472c50151cd869a0d4412c83b305e6367a68fc0491a3e088a8e5c733140113ae26284eaa393012411151c7a23a00a40868324a38b0e1419451c388a209528e0c07520b546fe10b85c506461c842fb46318b9e111c31851bd871646ee1db83d6a37344cc2ad51b78daa1b3c2aa4931926224e28dacc3d0a6146ce1c58da0a36319242fb51af891215d28d6c5170aad46ae61d8252a35307e469151a78e4616da8d2c04922612a265448adb06aa29528d1c04d19e9101624b8404a3430ccc66c519f859e031a8cec4cd07c610c28cdc27d04f207c43385199837204ea6c0c1c11b0137ee33d86531bf5465e33f86530b8e084c2fb51958b8e19ca7aec5811eb9464e6928e911c6146463a78060a31f1934317518d8d9a239a491c17f07120dea446c4d503b62232482c9050e6a248a8c5c1fb11a146260b98d2882bf38c4083815ea30f163c64749238dde241439c89229acf0bec3a1473f805e1cfc6b3518585ee1d0a8c1c547182937e61c38df89bfb19fc6fe51818836388a8bfc41b1d7545f616981ef1e053e061c68f8098130ae46045107812e441a887c393221d451e2c48eb4a113160c84448a78b1e229a85ec64d217937a63408de8974f0e1c5d34b998cfa2e6289ac683228d3d861c291349d4701f47514cfb809e33ea6e6c1b51b9935ee16682f489770aec6bd41d181a2074225cc4bb0e3e12e26e2c32f1ec1303615b87630f7e3032446c60b111a3bea60acc1518e621c400880031b8939ce03c8e72a2f7161c2dd51798afe16da545cc63151545de1c8820f064545d637b869d0e5545ce6ce888f0b6a0eec1dc84dd0e46031c07383dca2e33704397516f8bea4044760516d8212349264cc3910e492a3665c8c991a492a2e5458a8ca2d711ec2ba4a8b8e662a2a8b4c3d722cf0eec1dc80c6a2cb13743945163870640f2818c2eb07b53c3e18583090dfe3c3c2e290bd1d8240c488b46358ce602b431a51618dfe08e40a68350a2bf445c890515d82860d428adc6cd0d9e04128acc0dd0139104e2e484130be928665328a18a2af08cc0f951558eee1d2a8a9c6250dad45461c78dcaa29f140c293514d85761d028a5c14902c9452628685110319451e2e5820b0bed3e667cc82809cab06b40d480f51ca945160238130a08700a40bd9042a0c71c04831428b84c20a2a8a1c4bd0cb945061c49100a27f1f344448710a27b104c28785369e9f1bf47a7513b858e09f276cc5131db144e61308368811307140a940338066022289bc1e304fd44d61808324a267071407d8150a1e3071c0c64b2b963e43c4595513187ce00a2897c13b001221021f9c3f3091544b61a8834d0392054a895c5471ce505f628d8585204a15dc246817d017d40268659009160d44a60bc8576a24f1bfc88b86d6a24b0d44891c0ff0dad44863808f4ea23f0444014511d86060c1401451178612445a687c0431a1d446e0a1815ea233144c8125117861600a288ac1270655)) (q (ReplayFast.packedGroup 6 0xb841b0828301594cbe5c085418a822e3a994c02f0c2e13942279329170e195496f87491a3a1fbc1348b7f1b8e2e2c24b84c507c211d2996c6a30d562e4c995c24517014ca616b84e30d3d4c9e22b8b929a0b090c1238b8110ae2e4a1d2c19d0f021f5c6f983a48a831504682532386622e0a69fc70f0c851c563038605171234fc5ca4231837e013c19a87150ebe34643ce800f04611c56004800b0e293bb615882c905962df45c281df066a08c43b78eec9a7b1aac69e52f1836606d4627cb75094f0d0c5c242e38c4e2e2430b8b93019202f405c80bb094e2da4072930d171a2de45c086b105660a1417187c1102e4bc2253c1dd03ea189c5c48617172617fc06480bd005e01846ec87490e961d445c58d1d189e1e543df8b8105660a14134820105c619546ab86b107ce2e34253848c989f039c5c68c4f098e132c5c486271729313e5bc80e7171a032405c802f0bfe01ec5ac8c4f17122f1c29d9323057a0afc5c28b950c3e189489193259ffe2dd2891c34302b203f48915323809a22044208b75036206d45bb8b8506863902627cb7901ce2e3401792df0bfe1d243a98cef102e4c8c5be86270c362e545c986a3189e2e3a991c1dd057608aa990c0e725f22e3260ac0e7171a4be406480e316d2039c5c68b7926422df40d9802f00f602f405d8b59182a2e24991823b065a01844408749057a1da45c2813f067a0d1429d9078982b2de40718b6901ce2e340648fff18294c8e06480e316d2039c5c68b79004e06cc05e844b0a762e3c6998b910b5a1d2441c859ca64301ec15d92f9110134c615982851a6e34c4133531f9a8e2da27b1c53b0a8e3d8a09ec2d516b2008c080813d0dae448437e823a827b03ac011853b05aa016430f823b065a04f4639874f1c1e071c27180c700e6032495e531d8fee1da498d832d068604fc5ba531b988a30ec5c485ff086d4c6606993178e9234d298ac0c926272e3407292bc99cf339c5c153118caa0a02987c333170544be40a88111a0644ba986c05501c6031a985c32d068633cc5ba5309865a0d841de8b85079a0e92983c18f03094c160da82b710814c0e02e8166a60310cc6accd591a694bfe03d82bd0ebd4bf634f82410caa073a6a8c2b505762e046a88b7ea5f74b9c5c452f989922e42725c3e91c954bde02c8b591a6601845bd802b03c200c401483e9170d4b8606c8053098a01f41278b8125c64b8497ac75f25e706dc5c852f19eca2e3a976c34316f94b8668892e123394b8e15a92e281b70ad4263805301b613845c88b8b00fa2de40db875f1a224bb2977cb8101b600bc03087490fee351c5ca84e117222e2c976d2d723394bae01792dea5d300bc6ec4f6382b22dd279bc4cb1729341679b8b7d1ec6341415880b305660adc15c8b7f170a2e540f4919d086e2e2c2ff866d04760ef47104f638ffa31cc9528b789a0b34145b480d31a661d243b4813d027e004405884309a0b3d8c26380db086200346828b789ec72e347b192e789a62e4294dc3cb074d3d8e6c3845b170d3cde15a833303b63cdc7b1879f0f4631cc400929b02794b961278b80a5c7091c5be52e1a5ae2e4296fc0d500c14b7606d86b109d94b6e14282e2a5b30f2c8ef4d4f8c06195c6a792d78a7a2e3a96ac24916f54b4e127862e9e6b01ec79a52cf80f601f45bf8b8b09b23942322c24d17261a9430584d5171e2e0c387864510a61fdc67792cea5a3182c26a8d110f3a4b3e21992cd80263bea965c85717264b1c964c24d16d14b1e06d82c311c94b165c3902b894e40aa94fc60519c64a7a961cb77258306c45bc52bf836e2de2671c0010016338a3adc07d098a1d6a95ecd3516d135166a28b74a57713b495cc5a3171d215e95c8c090d560ae430184c710ae21ac34848578d56180c42b87370c894ae630182b90d56131c95bc7b72407200c3484d4797020ae435584c701b6480c5c992b70ffe1d446a38e44a56f180c41e8690a4070ae406d88e516fa1aac263824116f600bc03087510ea61efc40b920305c94ad61e98b78a5673bec5c452b18d461a945c68b81059621ca6f3cde718f94abe1b8839519194ab626580d50d56366c69a52ab872a02340d64193864632d4022812c832306440c952a99ea2096a63dc38718f544a655c89cb021228c285bc54f0dad38361cb872497d7445c70649678b0a44a24a0c1fb216d12764bb894106b6259a24bc49717d6126c5c64497893a125c5c552a786ca09aa695c0d51a5613aa952c1b30a8204fa7b2c4c71ec94a8e01f8132a543011c09944eb892e13aa94fc2c30eb54a7669584eca53700442184c7b98f6071c1bc529982020612652c17319494a5e85f83269d3b170c74e529584760952949c1731d193c6e3738f1aa52308e412c419f810a04240cf528f8a02157c2924df58b0e37d2946c41b1b594a2e2c38e029f031a0c7c052898d3e1ca2842c471210a15aa62dc68518b54a1e36786d30c554a1604284a4a507170c0b7c5051ff105ae0b5816f19d54a0636985f89eeb1b3c7ba4d5796f617745c3487990f2355c5d1521d8dee173490e527f8a2615f2458c681116149f60138025062149ee34085f4a4f3083c88752778a0a11c484c88610cb53cee2c684211e7637a280bc6f7202d087e3418427043d2e9e1398387174e49d615680df013549ce2e5820b1bd149c61c8820f054d) (q (ReplayFast.packedGroup 6 0x355c69c8b810fc62e4c09f8b7d066609245bd81db19ca08b26c7c3cd074d355e3d188010fc62e4c0078b69027e2df422a845b171e2e245c386071ee2351629e8b909a731f8c5c9800f16d22de409f8b7d035e0ad406b84551712181c97391da9a6f0f4c5c14ce58c0e216e22a8b888fc7003c22e8b68801f003c5c987e3170a2e440e48b75038e03b45bc80d108b2114c5c38b89006233dc7a147e3801e2e4c09f8b7d035e0b0442d8b75038a2ddc5c88b7900f2034499f8ce50f161f8a672c13f16fa01440d7884109a6225e2298b8890b704fc5be83350582003c5c98b7901a23ce46d1885a90e3092c5bd485b96f6092c5c0400f801e06060688b78801f003c09f8b7d035e06045c4860723b60b045c28d3f0fe7339469a418183022e2c03e800f171e190e09f8b7d172234d43a4874d0ed22f4c5c281c9038e2dd45bb853f01da46620c0c13f16fa003c0d7844d170e34d401887490e961d443ba87f310b6101c5ca84a905760ad45bf8b810cda06046e044a9827e2df402881af19ea01e45bb81c5038e21c2203c2c3253d060622285ff089a2e1c5c78fc118fe125427a84a91f2606040f18d570c862c8420341818ace06bc060828104f60d840c08b770aee05d436a80ef1e0207245ba41ef83de0a02007cdcd172a02a45c884d31712003c98b48719a8a2e123dcc3351709003e67787750ed202cc09f8b7d0f7217fc3cc822b16fe0764007887116ea2de499b8b9090e306bc06180c1038a2ddc5c884cf17160fb433688538502124c1b08d8e8f731da468e8853170a1ee45c848538392071c5bc8b7501da2e4443884cf0a7647745c547b9815202cc09f8b7d035e030c2678b8b07da47746a281c516ee39c460d865516fe077c953413f835e1ee45c0824316d204fc5c18897170a2e443a7878f16f203441e687e39a6e07523dcc7b90f7b035c5bc47b98f722e0a09fc8530ed204fc0d781c9038e34fc5ba80ed17121f8c09d8b95266222ba3dcd2b5035e1ee43de878f16f234e40ea4dcd89ae2e4269ccb9116f234de2d28b8e8f730b6c09f87b91a6e2e246e68b7b04b6186c61d8b7f056634e26e6c1e1048222bc5c9893f172934de3dc8b69112e1d3402688530ed204fc0d780c11a7e2e1415b82e11a6e3d442ff8b9109a61d7c00693009a6f0a0c15b82db10a6200c09f80c116f6096c1428b7f03d230ec13d85ff0c2e19545c88f4717291ee64298769027e0304123823f16f22e4c5bd893f172a34dc5bf81e9188a2e240298d3f170a1ee4141827b0cda2e2c03e84cd260934fe0d781c9038e2dd40768d019e822e42429c13f0e921edc429889716d2090c11f8b7917062e045bd8d0118762dfc69bc2b3050a2eea680c2471726090c5c08b8316f20f4c06b893f172a08fc06085ff046a189c3128b891a0221f417391df170a0a0c5bf81c9038e09ec7848b7516ee2e4432a8b8b0a8e442a680c6b1171a116c5c78d571a7d24fe15c933c912f225c5c0823d16f600bc494cf3f16f1225e0698d34827f04fc5b48897047a2e040699317112e08f45c08b83065a06bc63c87690faa2e1415b929a912f04fc5b4832d16f600bc03287490ed21f545c2813f16f624a45c0824517262e0c5b4802f065a2de41e68f3f0e9e1f4c44b4929827e2da4017832d035e034c030874918f21da43ea8b85029e2e0a3eac1c9038e4d0c5ba414f81a60f2c15b8d3707420a0c14287d4827f0cb41238243029e2dd40b0813e8fab2dfc1b080ac827f2e0c5bc8b8107a62e4c0d789290a761f5409f492997062de45c083d311322ddc0e383db17224cd44b5489996f20f4c67987d58ee21f5444bc35f171d053e11f8df104720cb45c18b7904862e041e980d716f606bc0618b59039207148f183410692053c0a38b8516ee068c44b893f12d624a483c889912de0adc5c4842f085a34046e681f703f205aa9a5c24116f54d2626491a2a68f00bc5bd533990761ff2739c547086d1f8e3f18e7316f11f8e0d78b85058a4ce4123824316f22e4c5c08b83079e1a9406b83310fc60b929a0c7490ed2243c5c15339a6822de2739c1c716ee2e4403c8e731dd7135c123824317262e045c182b90d4a035c1e98eeb0f7e0b92739cb9109ae071c5bb8b6901a24ce473953458ed24d0e6798b76a6772da45c283cf056e034499d8b7b005e34dc141828516fe07a46228c3b04f62e242ff866d1bb22e2a9a0cb6926722e149918b8501a206bc68487a1074e4cfe1e68b82a67b1a94172533b826e2e1411e8b8107b62e0c0ae83cf0662253a99ccb69014e0b1415c8b85170207240e38b7916ea03b45c8823d16f600bc03087490ed24cde99a88709ce739cc99ac53f171d4cce16184c30d212efe3018bbf086d4cc6999862726614cce29d8027265e4cc67ff8b88a65f138c2255325857e2e541598b8105c63052977c0b3014e0ac41f192ef0bfe08ec7a8802316f600bc03087490fee10c429d9325265307240ac52ef87c602cc21988010ea6029c69a52e9814e0ac40738d4910e6137426c8b89172a2e2c301824316d208f49748b7aa4d708f45bd4d53898e00bc96f8753102e03545c886ad1aa50e8e06a926a8197139412382450482185c5b48b8317022dec017932917124b7c3a487511a3a31e43df92ef16d2032c5c082d70d3e19541348b7f18760cb49978b7506862e141e582b70746) (ReplayFast.packedGroup 6 0xcb41858775170a0d0c30f8b75027a2e5415f82b916fe2e047328b7b04862da4017877f99ee04e209ecb75004a189c9978517027a04123bac30b05c6001c0128b59058a0af45ca8b7f0c4e19ac3b5d121265d187e1b083c7065a001c05780eb06862dd430f8b6902721dac3bb877509c62e545c882bf17462dfc3bcc37716ed1dd6158801d001e1f8a30fc3c7000e0d0c5ba832d015e0ac4075801d001e04e4639874f0c3e2e3426d9315018d187e05783c7000e0d0c5ba832d01d604e4639874f1ec20d1423580250c3e2e54313932f0a2e155230fc2e3002e008c34482bf0cca2dfc1398d4504464d1a1e3c46b05c6001c1588025002e0074011800f16b208ec45785cd1b9e186c3148b950cca19e433e867f17260b1415c8279170a2e0481f92b110e608f412186d7171a2dec5b48c3d005e34ac2148b8685c7001c15880eb003a003c1718b95058a0afc15c8b8516fe2e047108c8b06ee0d841498b7716f6091417782431726031c5b492e9005e2e346a992df17121d2426f877517222e8c5c543718c3e0502171c007056203ac01182e309c613845c48b9117160dc411d832d078e2dd42a38d810c3f31d48ce43c78046001c158837104762d6407d80ff06920d0c5c2917d1b0d0dc634d82e3800e0ac400e8023001e031c1b8828116fe0acc5c0869f05c649aa1b8c2b1003a001c012801716b240fc1b8869f0703187c8a94371804a0d8400382b101d6008c07f851b02062dd42498b7717160dc42ff8627171221e45c8437184760ef47818380800f029c15880eb004a005c00e800f16fa0b0c16082b505762e545c28b8116fe35445c68f65261a2de45b483c706c240fc1bb837116ee001c0438b7b0d3e00bc5c887270b521de428d8493171634cc8aa8ba28ef317fc05980a716b21b5c30e8b891bb2324c5c584951181001e5c88b7d05762dfc1618b950cda2e2c32a82c1170a0f1c1bb8b7706c20ad45c0800f05623d949868b6916f202cc075856917461de43bf874d100e11dc0038f3e878f2df415a8b81001e0ac47b2930d16d20b045c2801d16f2031c6a88b8d05762dfc1618b950166029c012802316b20a04646866b05e20f1c18591211e821a545c880ff265e2dd48c18b889ecb2df41618b9509c22e2c5c8801d1aa22e3415d8b7f05822e1405980af056203ac011869705020d841bb8b770ad22e8c3bf883f2572166a6a8c2c3172a003c26e8d509e831c9c33586d69ce313843348e708b33168c2648405102e20fc27484950ab2159c95f85988b2f2da42d184051a6a132420287490ea620e440b859709d13ce66e38b7e8b2f12542ac85670b2d34be02684c9080a1d7c3a68d2e8fdb1814161822b0f461fb49994da599de364e3a48d329ac306cc5bc4d57809e01449768b749a13132c26a8b8d182b21cc5c4406796f203245c08b8303660cb400783d31a121e84984806710db1fcc09c4067836603ac00180ed260e017a008c2d7005e2e0c202805d001e09145c98d5700c235243a482ef05e631e43fb876910722de40338b750366243c008886d182a2dfc05693091875019e5c18b791ac22e140da83cd00ce2e3a6c3c2bd16fd358616b800f16b20d0c5c88727099206dc2d4859d0a76448c0f6861f0475243e5bc8b83001e04dc0d9890f027205745c2832d078e3d8438b893a874b06fc3a6804f080a4bfc5bf87490fee0024008800301de210416082b716fa2e041218b6910da30ec5c1832d074a2de26abc4e31aa62e221d2c74f0fa61d2463c81bf079a36941d2835c90db17fc313886d1711351620280609a7f09145c94d39805e49aa672cb7f170a1d246778cd39b262e0a416c83f10022e1c4098b89098e35146c348138b5a10145c884c9036e21fc96e84e90d562e4c24a8b950ab218542b391dd0a7616623fac40509ca2e2c24b84c509d11f8e03980c68fab138c00787b9859a4c32321c2cd1a4115963d18cef10021d24219800700c914f612782430c5d12a61228b7c84630b0402b822796ea06fc67341af80f60a14669413f899604fa055c00f05620ae4055413f8366013c20285ad0d4644bc27640aba61a2e02007c00f171a4be40078b8d035e2de40558b850392071c5ba80ed172216a45c7853f02761dcc40b882d10fe1ccc2b240ab801e2e34202822701562de409f8b7d00a206bc16087610f1e2e442d4933f03a902ae0078b8d080a04fc5be807901562ddc0e281c716ea2e145c893350461101606c8b78844f17fc29e8b89001e2e3409f8b7d044e2da45bc845708a22e4c5c38b8f0c0a16b45ca87b90a7a2e240078b8d027e2df402881af080a477429d84a90ec2210441d881109d212542ac85670b322e42254c53d17120fb409f8b7d05820aec5c28b7f038e306a202c00f171a04fc5be8051035e03045c5849707c213a440a881310221fd44028841080a11d415d82b516f619545bf8b8103c60a4c13d4227895204fc5be82c1044e2e143f987d489532e3c321800109511ee603e807917162ddc8ee81c71b3914f60078b8d098e1ee45ba81c516ee01e40d7813f16fa01445bc80d903922e14160876110762e445c7853d17991ee65c78b79001e2e340d780d90b5a1ee43b98d03102e1e346b08f648f7304fc5be92a51a7e1ee2007cd571a722e040078b69027e2df45c187e316ea07245c28dc525a91f8e0078b691706))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc03c800703022e2426f84e317222e2c5ca81bd0ad2377432b87650e92201c1e64181839a2e340558b7d01ae0d245bf84c300a203ec5bb8079000e06045ca84e117222e2c0de85690ec220ec6a54181898603ec5bb80070301073606b834916fe130c05e82e3170a02ac5be80fb16ee001c26d87a517122e540c0cb910c1606f479a40d7815603ec07f840507422e3426c857d01ae06045b440d796ee10145c684d917162e442b484db172a2de40d180d717024b4c5bc8b7d080a2e3426d8b890c16275c0e684f3165d0d2607d8b772582130c0558b7d00a203ec5bb8079000e1d843b1875f0eca1dec66f8d11100e0d245ca853d09be2e2430592cd0b3512ae25587248b37130c219453d81f62ddc03c8007098602ac5be80510ec21dec0758023171614f4140836117462e4229ecb8b098601e400380510eca201c3af874d0caa0f342b48b90885f0f8c21943cd898611dc1f183e117122e1c22892bc8693130c075802309c613845c48b91171615a45d183e30a790b8e0558b7d00a203ec5bb807901fa001c0758023073206ec1a483a1085e1dec17184c309c613843b28b8917222e2c403856917460f8c1b283cd08ed0b8e217877b06920e8407d8b77073202ac5be80ff01fa008c5ac859b0bfe18745c4861f05c62dfa30fc1bb000e03ac01281df06ca3cd43cc8175099a1e6c2b38b8b19f2124c32a826a85c71a54171459b86920e8407d8b7700f2001c0dd80ab16fa014401280fd01fe166c3b28807085e1dec1cc80eb00462d645c8861f171615a45d1836516fe0b8c33586550dae11dc1f18b890a9e4cba30fcb770c3e1886249848d0b0615da30fc0510caa19b46408b7e8b372d645c884d3099e2e245c58473a65e39c485b442f86920e8407d8b77037602ac5be805100f2001c00e800f0e9e1d8426180c71722132498a43a1803a003c0648405018e13745c6434981f62ddc0558b7d003a003c5ca8349019210140638b8d09b613645c48b91171615a496b83a0879b19541718b7e874339d499c887a86932e5407d8b77037602ac5be805100f2001c1d08dcd0ec21d7c41d8d11069214ec1e68b890c16222c21c43cd8a7603ec5bb81bb003a003c5c88b8f10f62f342b38569171a2e2c7d78558869303ec5bb8079000e06ec0558b7d00a237343b288070ec620f45c883490c1618145c48b9323ba114c5c5844f171a15a42398b868693001c7a3865506910e9e7ab8b8287431bdc1d0434981f62ddc0dd839901562df402880fd000e008c1a443a18bfe2e5407d8b7703760e640558b7d00a203fc07e800700462d6436b85cd06930b8c5bf81df06ca0d24135865717163cd4012801d001e130c265848d1f5e2e321a4c079000e03ac3d48cf90ef61d640ba84d509a2159c5c48c7f17150b8e1408f0104f502ae055823901560d0c1a4801d001e0b8c0648405018e2e3426e873085c70b8c5c4805301f62ddc0558343170a06ec5c180fd01fe2d641a486d7065a01e400383a7172a0f345c684c70ec61e841d083cb170208f41218b7b16d200bc8d143a18376001c0118d6907422dfc1b0866b23e90f3607d8b7701560cb41a18b8517060b8c5c483a7172a014c0dd8143029a01e4003801d001e13745bc80c7079a039c07291e316d225bc4b5842f199d0e9e02981bb00f2001c00e8023001e13543b187610f421efc41d861f171a0e9c06380e716f22e045dd83cd1baa0a0c6b4836104f22dfa1d3cb8d09aa06ec00384d917162e442b483a70e7a166a30fc4d51a0a2da46a382450e8a180c5c942e381560d0c07e80ff16b20d2436b814d004a18849978730815703fc07e802316b208ec0558b8901a7188431486d681572d6407f80fd004608ec1c08b950bfe03ec5bb8007015604f45b480d325820b8a069c4d501d6008c20280d3171a2e0426c824517162e445c983e30ad210cc6a787f916fe1ddc4028ba30a7b11dc1b0931085c72d641c0813d16d22e5426a85ff00f21d1209ecb9509aa014c21580790a7a091c5bc8b8117062e4c0d883d301ae1d8c3df893e81572d6407f80fd004608ec1c08b95003a003c06380ab16d234140728b8c8157007400780c701922d6407f80fd004608ec1c08b9509aa17fc07d8b7700f2001c9608744800f008c5ac82b1000e04f45ca82e3047602ac5ba80fd01fe0e02055c0ab171202bc075861f1a011dae7ff81408c3f0ac4011800705c608ec2ff80ab171202cc3b9843790023ffc21b42e386160cb409e8b9505c6001c05780a701d62d6430f8b8105660adc5bf8b850cd60d0c1a286d716ea2e0c0818b7710da2da412388991725187e007823d048609145bd8b69172600449748b8c827b02ac5c480070166029c15c8b81027a2e2c1f18243048a2da45c98603260104f615c8b8101560b8c00382b1004604f411d8245243904f617182bf16fe19bc15c8b81058a2e1400380a716b20cb41858343068a1b5c5ba810316ee08f41218b7b16d200bc66e40ab85c6001c5ac813d17160f1c5ca82c501562e121e3c025004622bc313866906161daa055c2b1003a003c09e8b8b09be031c1718007004a005c0118b59057e0ae40558b7f170219bc1e3823b0c3618a417782f3170609e47ac8f610e2e448c0ae893a878f04f45c584df05c60afc5bf866f000e2d641858345224208e483c413d800e02bc05380eb078e) (ReplayFast.packedGroup 6 0x101a0c0c13b16fa02ac5ba81b901ae2e24003860b09aa0f1c21b8b810f7a0e9c19a8181170910de1e380d7171204ec5be860b01562dd41638b7f1ffe3bb21e3c0d7171204ec5be860b01562dd41e383cda61e04f21e3c0ab16ea04ec5be930f074f035c5c484d501562dd40dc800700f204ec5be860b0ff504f606b8b8901562dd4075801d001e032420280c7171a13645c88bb1171504ee06b8b8901562dd4075801d0046003c09d813d019210143de8b8d17020b246a48643047613645ca8b91065a09145c58b930c062ec209ec13d01562dd41d382d5170a4c8c20343a780f202ac5ba81b9000e04ec09e80d7171203ac011823b065a0f1a09ec0d725f504ee0b483a705aa0f340558b75037201e406b8b89009e001c21b8b95027604f426a824116d221046c98b7a886f10dc5c68169074e0b541e680ab16ea06e406b8b8901d6007400784dd018e4c4c3a487691a0110de0b483a705aa0f342ff80ab16ea06e403c80d71712013c00384c7086e1d921e6c0d701561ef41d08b81048a04ea1d3c3a717260f343de932a879b02ac5ba8b85074e2e4c30b8b950282035c5c484d50799101e06b8b8901562dd41e6c079037203ac00383c79ffe34621d3cb8502d2035c5c480ab16ea0074007863702760b5c1d083a70986131c0638b8d2626039c0728b790e922e043b48cf3065a4cea1d3c0ab01ae05a431b813b05ae0e845ba81b900f22e24027800701d61d8463981410ed504ee8ad92870c561b4408240d78276035c5be86270c521ca21b2c4db1719060616582d117022dfc3de8f3481af02ac5ba930f01ad04fe9918b84827700940c0813f171a11545b4844d170e00c4055844b0a762dd40758b91038204ec639874f00c904fe0558b751ac200940c0844b015604fc5b484050a762dd407587f3027504fe012818108962e3c29d80ab16ea001c075845708a22de45c98b87036616b409f813b172a1dcc3ea8817107e2e0440987f4830302ac5ba800701d6130c26f84db17222e2c5c681c100fa101467f80ab16ea4cd45c840d781562dd400380eb01ae130c26f84db17222e2c5c681c100fa101499a8d1881af0604639874f074e2da41b28b7d01ae2e040bac7bd1a69035e0078b5901ae0b244398d0902ea2e321b2c3a716d20604639874f0ee2337c003834906ca2e0405480d6874f06043b9881708aa11445bc8b8d170e2e3c2d687f5105a2e0406b87d51e6d0d9600382e385c601821a4cdd105c70014114418181562dd46b080ab16ea03ac09c40d781562dd4027800701d600940c082cd05920b2c1638b9516fa2e145bf81bf00f6035c3af8405171a114c5c986051dce337c3b88db484d71dbc773418181562dd400380eb003a003c063930d01922da45bc81b3027233ec6398001232105d62628b951716189c1e3869e828302ac9918b7481af340c3ce81411af23b9a055c00701d600945ac80fb01fa03fc5bb80790156035c0c08b95059a0b6416982d717022e145bf8b7d0f7a0d9402882e302ea2e245c8847317162e8c2678cec82eb02ac0c08b9505ae2df416c8b8505a62dfc0ba8cd2839b0cbc5c14175815606045ca82d716fa014407d8b7705b22e141698b7f06ca077c1668b810f7a035c0628079000e03ac012879b0f3a33e43bb875f04d605d4266865503990b8e0558181172a0b5c5be82d316fe077c1668b810f7a0b645c280c501f62ddc07f80fd000e2d642ff861d1712187c3be822a830302ac0c08b81058e0b245bf8b7d05c61e6c1a485ff0f310d26171879b015606045c082c916fa0b1c5bf81df256602ac0c08b8105961a2406280251b72112a171c0fb16ee02ac0c08b8105962e141638b7f06ca0b245be81df01ae031400380eb004a33e43bb826b02ea195432b81cd8ace124c5c5418183022da402680fb16ee1ef406b8079000e3734667418181f62ddc055818116fa0b545c282cf16fe0d945c28b79079e1ef43d3823f16f506063de80d7015603ec5bb8079000e2e4426b818116d207345c482e30c0a4c9a171c7bd1e6a2dfc16883a7170907363de860b1e0e19145bd418181ae014407d8b7700f2001c3b18cdf03022e2477d800519e9060606b80fb16ee01e400391a3080e00c45c9844f170d035e07d92c281572de40c08b951b9a03ec5bb81b105c607345c58181172a007400780d7018e03240558b7d00a201e400380eb004a008c3b087630ef620f479a869316fe195442942e385c62e240c08b9501562df407d8b7700f2001c3028b93089e114c22b8b91170e2e346978b6885c706045ca801d001e035c06380c901562df407d8b77000e182c26a82e2839b06045ca801d001e035c06380c901562df407d8b77000e13440e68b890c160b8e5bc81b123b507360c08b95003a003c06b80c701920b8c5c280ab16fa014407d8b7701fe03f4003802516b2073422585ff0dee1b5c3088b9325624b0475141cd83022e54268801d001e035c06380c901562df402880fb16ee01e4003853b172206f42b487611076167a0c0c01d001e035c06380c905c62e140558b7d00a203ec5bb807901fe03f400380eb004a008c5ac87270dae2e440de81811716133c2b487610eca1dec41d88071746167c1b0853b039a0a045bf8f350bfe1a7a0e6c6550b9a11dc99783e317110606334862081af02ac5be80d706922dfc261805101f6)) (q (ReplayFast.packedGroup 6 0x2de49708b8b098e014c9718405171e16b45c183d3048e07545be878d0f164b4442091db172a01ec2ff8f3881b72e245be81d916f6076c06d8b951df61e743dd8b791a6e30220ecc2b500a610142618007001e4b2c5ca84e117162e4403e83e3257e476c3b188410ebe181c66f87491a222e4c2188f63065a0b8c96441af972a13845c58b9107c601f40ec8053080a130c003800f044a07840f48b7b16fe0acc14292bf035e1d8c3af8e790d621eac6888269086210cc32c8f630a8a150c2a3884f16ea0d8c25340b597021ac43de84e309be2e545c580b503c207a45bd8d1516fd02d626f8b8b00fa2e442718b950d62130c3de80070476101c05f8b6916f22e0c77583d316ea02d45cf88d2880f07040e18c4e817f013403e82b9098634f48d18e5f00560f9405f43cd97221324202823d16f600bc1e384e3172a09145c986a3079701843a9881725750f1e0078d49002308f45bd802f16f2039c5c680c9002201845ca8753265a0e9e40b887f1721017602e8b8281af07646988b7e80bb2e041d0874f0fa618dc02e80bb01ae4aa21d0c0c91a690e063de8d2c86bf4b742278b92857b1d4c8ee853b0b322e420f1c5c70bf5073e6e38b8a80cf2e4c22e8b6917060af45c084dd16f20f4c0e78b7d00ce0d7a0e7cb9308ba059c5bc8b83057a2e045b487bd1a6a1d2467787f7070211645c3845317120f7c003800f039e2dd402b815102a60cb429d8cd908622dfc05882b507a61ef40f18b870062346c79f41e3856a1ef41968da316f6078c02683d3000e0124898802917160f9403e8b89099a33543b182830f424c2413c41cf866621ba033cb8116f20f4c05d87bd0c2e090434f8b7b0caa34cc0e78749187631e419692f100ce053c62743818f7a0ac416c82d305ae2e145bf8b7d065e0f2c66c879d19de1eec3a482e1050a2dec12692bc86bf2e043de800f00b20b5c30b919f25f90af65c18b8f18c60af402a805702c61c3445142bd801e013a0c0c05700ba1ef45c08405171a02a405380c9001e04e4321887303022e545c48b910ffe180c66f92d7177e0014017822b16f608f45be414197222dd43de8b81080a2e34007805d027221cc5c480a90282060473980590c0e2df20a0c7fd100231cc3a982bd1e8504e65b487bd17020b2c5c2813902822e0a09ccb750f7a2e041648b7d05962e1419a82cd172a18141638b7f0f3233bc3a4879f18e6029409c82bd800601920a0cb6902822df43de8b81080a2e3405480c9001e015c3218b950c0a47e4677874900ca15940188b8903d711345c34181801e03242028b8d0f7a2e043218b9510e6031c5c484d91c8a0f8c5c541418f7a2e042028b8d0192003c02c82c9047a090c6a4864310e62dec5b484d9172a2e240178b8b07c639144008753125104f60268c3b1ea22dfc5bd807b057a00bc67a413b9a3a04f409d8b7e827b134499581e905aa01f400382db0f7a04f41208c3b0686355c5ba884103722ddc73383771c7a4abc140867f055d04f63fb807d001e2d642ff861b0c2618645c4805307c610e4420853b224635845ba413b8cae4cac134934a8207114c02d800f02062e540278258820711345c38453001e040c439825882072e4c5be860516d200c40818b7f058e0962081c79919de1d2403240eb8e9224a2055cb69015211345c3803100c21d3c3e9845300b6001c0078b5909ae133c5ca8b8b009e02ac07582588203003c02d84d7172a013c5c084cf171602a42268b87006201843a7878f0e9202c45c78faf16f23f042d286550cda07545bf83c9079e12ec5c240eb801e114c5c9805b009e2e045c782d70c4e3d445c180d7865a2de41e9835e81570fb402d804f089a114c26d825500960b5c31380291f5e4cbc0f681eb24163efa027c0e70c8500767968b7c800f035c5c492e7172204ec5bb801d000e0cb4011818116fa0b5411d8b59020604041c08edc800f06045be801d05aa02ac5ba81c101ae2e242a3813b16ee040c080800701d6008c5ac8d810ee620040278d1900f601f40068b7f171610e41bb85ff1c4208ec33783450dad013e06b8b890f7a0e8409e8b81074e2e5200ec18116fa035c5c4801d001e2e140a0804f019210143de8b8d1702190c1648b95027a0e9e3018d3e809f2e1406b8b8901d602ac5ba81411b021dcc4008d0303022df40e0854702762ddc080804f000e008c68c92ff001a2dfc21c82cf0bfe08ec37d834e84d717fc7944181878e2e0406b8b89074e2e54305818101ae2e240558b7501d60b1c1658b7f170a0cd41358d80830302ac5ba83cd01ae2e241d38b950c1602ac5ba81c10a8e001c0c043a7878e2e04166840702762ddc012802300f601f45bf83a71715101e1e38b81059a0e840558b750382035c5c48547000e03ac67f43c781562dd40e080d71712151c00380eb0f7a2de42038b9519fe008c03d807d16fe2e2c1e3866d23e9101e3de80ab16ea070406b8b890a8e001c3058180878f04ec5bb80d7171202ac5ba80eb06c20ddc5c283351b021f9c6ea43a789c219b41408183092506066ef91d9087104ee09d8181172a02ac5ba807901ae2e24003801d001e0b341d083a7018e039c5c684c722562e421d3c181172a02ac5ba81b900f2035c5c4804f000e130c270876517162e4440083e30a8e10c209dc0ab16ea04ec5be930f01ae2e249738b810f7a) (ReplayFast.packedGroup 6 0x2da40b18b95059a031c00f81bd16fe19b414083b104622e120dec4c700a22da4202914c82c70b0c0b14103971203c4043810282c701445b4840511c904e611e82ac82072e4c0288b69049609145bd8b7d005e040c5ca8efd0f4633bc400874925be2e3426c8b9117164b5c73a410380a22da40178007001e019c5c68b91080a2f1c7b1832d030103c60438b9300a22da4003800f02722df41258b8316f600bc0ec81031712182c306860902c62e540338d7b171a0a0c20284c7037a4b7c5c887490e961fdc67787ef0f2a37140ff8b85062a076c2708b8b00fa0f8c8ce873f0a86151c7b187670d820cb443180f119b208020edc60b172a0b342ff800f16b21a7c32a867f09761c9414a8b7e820704e402881d502062e320eac087172604e45be81db09c62e5416181d4845b139424b8d2b07c24b7c34587490fde11d20edc05116d2021c5c9824b16f600bc09c8b7d1706003c96f874919de37145c282cb1b4d07660ec8163810e04e45be82eb02c62e341e4805116d22e4c1258b7b005e4b7c5c8874f0f1e0e8c5bc41d98e461c7c0288b69010e2e4c1258b7b005e2e0c09c8b7d03b603142618163171a101417a8283055a09740ec8b890c1618343048b9525be06f45c884e10e921d2c5c587f70fde1e5403e83e3233a07fc39f85430a8e0c543b386c110c603c4100d0910ad211da0eccb8d080a130c0288b6909c62e445ca8b8f005e1a9c0ec41db83b62e34391871f00a22da40438b9304962dec017813916fa003c1008b8900b6353415682f525be0b2c672420183b62e34391871f00a22da40438b9304962dec017813916fa17fc007860b172a4b7c5c88d7b0e920ab43fb8d4d1b8e015c5c58b750a8e46720edc13916fa021c5c98067172a182c44b41d98b464a720eac4df17222e2c03e844f170e01445b492bf1a5d06f60ed802f25be08043cb875082c7003c0338b950c16305209ccd3f010f01445b4800f010e058c5be8059078e08f45bd81bd1712180c5ca804f027106f60288b69079a0d920b1c087001e18143038b9517120b341544087810e015c02c8b7516fa058c0de930f117d06f604381630c6e1bd448d8b830e1e2e3a0b1c08700b6016402b86371eea3fd40b141819b4a49720b1c08700b201445be805716ea2e0c1998163112905063cc80a999de4c5a043c05116d2003c0438b7d078e0b2411e8b7b015205045c48873079a2e320a0c05116d200bc6ec8b8b09b204e66a98b8c810f021c5ca8051001e05046a680c716fe04e43cc8cef0e92014495e4141858601445b4800f018a130c0548741171221cc26f8b8d17222e2c351875b0fda06f40e181df16ee2e145bf83771cca076c5bd40a980a22da40c08140810f01445b4800f009e0b345c680c7080a130c27184e117122e2c5c88d4100fa1ffc6888cdf1bb200bc5bd823d16fa2f4c3cc8b8516fe1a5c732829906ee0dcc04340a780520f941f68b8709d62e2a028c1d917262de402a800f03aa2e04124824316f62e0c5be8051014e02942028b8d009e2e543028efd0f3e1fa4054822d10e502a60ea8b8104922dec1218b7d001e07645c9805500a210145c6804f172a181477e879f0fd202940538b8316f202a4986822d85962e141978d8e81532e240ea8b8104922dec1218b7d001e07645c9805500a210145c6804f172a181477e87a3100202a426c842f171501460ea8b8104922dec1218b7d03b6038c0ec8b9316f20154003800f05c64c342618051015e354416182c1171a2e545c287d508621c545c48b8b17220f8c2d484330ffa1ffc41d8cdf045a0cb47b1859c80a307645c9800f03aa2e04171930d0986090c5be8b7900a22e543ea8b891722181c0db91da80a307645c9800f03aa2e04171930d0986090c5be805104922dec5bc86051dfa1e7497a8b9316fa1814344807d0c9e2e2c26f862e85c707545c0824316fa07645c98b7905620b3416582c7172a2e145bf8605036a3cd426584d510b62e320eac1d5171a11540ea8b8d17120b8c07281d91726015400786070c062df45ca82d71a410b8e5c482e316ea07545c680e503b2015400782e705ca01ec03e864f16fe2e2c26c80c7233e0b4c31742e781ca0154003800f098613540638b9505ae0b4c5be8b7f00ea116c3cc8153170e1e8c29d88011ee10b965bc82e5170a06d41e782b700a603943de81d91726015400793050f6e24fc5ca84dd018e0b5c8ed8b7c85cb03940ec8b930f4a2e5430186a50572135495b82e485c70b6c5bc8b8307a60b8c5c283db06620b9c11f854116f50b9e5c18b85066204dc1a58075129d0b8e5c18b79036607545c680e50f7a07645c98055001e4b3c1718b7d1aa2181c19992e70ff50b8e007805501ca4b3c5bc82d5018e2e4426e8eeb172907565bc83a716fa2e0c1e9836316ea06cc0ea8437171107560ec8b930d621ef45bc82e303aa1e343c88d030f7e477c43e82e7127e2dfc5c28283172a07a46228e3d26162dda21bcb7906c62dd40d98b8307a61ef40ec8b93048e131c0ea879325b90d8e5bc83a716fa2e0c1e98007001e0b8c03a815125e20d0c5c282b706c50e9e0ec8b930d622de415a82e5074e1f02172c7bd16f234dc172443189c21ee20ecc45d171a07649798b7883b34b940ec845717110d8e5bc840509ca2e442dc84c9113a226c67442e396f2091e2d68b8e83b3))) (q (q (ReplayFast.packedGroup 6 0xaf2006c839000a004c5c48b91171e00345be805116d214ec00180bb16f206dc2d281010b39004e5c0800d16fa0ad4002853b00b21d243fb8cef00b6029c11580130869016e02880e9000501660288b690742000a006c005000603240288b69000e003c00681510e020d0402c874925ed01660288b691702003400180591726016c02e8b8e80b7003c003823902a1016663c800f000e05445c18343170a09045bd805116d20cb40a792f116f100365c08005000602ec0288b6916b2052c0068b890a9a153c6628b91047622bc2ff861b172a2e4c26b82b926321a94901400d800603240288b69262e1fdc002814b170214ec5c884d3001a0ae41598b9526362dfa006c05116d22e0468e8003019202ec0078059170a00342ff92a9048230ec11d80d716f5003626987f7000603240288b69009a10e400692bf1081016626987f70006032405d805116d201340e1884104d604f200fc05102cd00160288b69000e003c9818152800701445b4801f00b22e240548b8d0006138c5c88b95171e168c956400380b22e240018b7d016200145ba81bf170a003c02d8e5116fe02fc3a48cef23422e0a002c0b501522e3403180591712016c00f800316fa0ad40288b69000e003c0ac832d017e1d246778cd9045208bc5bf80050bfe47746be80c717162e1c169822d172902fe0288b6902ea007a05ac53b01522e3403180591712007c3de805116d22e3c5c885a30b2e0e045c5881509d20d7c72f40b181522e3403180591712016c00f800316fa0ad40288b690f7a003c05a8b7f01622e1c018924d23461d2403e800b19de2e2c11484df1ca207345c240b1816a2dfc03180591712016c00f800316fa0ad40288b690f7a013400780b10ebe01f45c584df018e0b4c5ca80bf0bfe338a05fc0591712000c5be844f0c9e18145c940b580c6007c0018b7d056a01445b487bd009a01ec3af80b180a22da41c0801e8153018c02c8b8900b6007c0018b7d056a01445b487bd009a003c26d80b1018e0b4c5bf807b016a1d7c3a680a8816b02c402c8b8900b6136c00780c705b202fc5c240b1972a01645c48063003e000c5be82b500a22da42298381172621ac35286050d21018e5c8801f00062df415a87bd00a22da40318227170a01645c4805b001e132426b84cf171a2e545c582d91a0d02a66e981ea80c701645c4805b00a22da400f800316fa1ef40078b910992135c2678b8d172a2e2c6838d350f4a0b4c672405980b202c4031405980062df402c8b8d014e007c15a805116d21ef43a040a78c16181c0338b9480c7007c0018b7d056a01445b487bd00c617fc973874080c7007c0018b7d056a01445b487bd009a029c5ca860b09aa193c03140a780b22e3400f800316fa0ad40288b690f7a019c30388871716371c0a08b7e80b310ac00f800316fa0ad40288b690f7a003c96380db098e2e543a085ff00b22dfc16980c700ae2dd46b0808700fa073a02cc00316fa01445b4801f258e2e5421580db00b22e1416c80a71ac2367c5ba40a780062df403d84c700a22da400f82b50f7a021e0268cce80b3000c5be81df00a22da400f800316fa0ad43de8059015208a202cc003039a2df2001c00305ae2e5400f80b5171a1aac26582cf16fe01ec16a8b85056201643de805116d2021c5bd81e101962e245c8805116d2013400381c3269221040158811014d032e16d8051263d02d6001801f059e2dfc03d82d5170a0b5c5ca82b10f7a01445b480b50d4a2e4c229845917122e1c26a8031234602fe0da8b78816b0ac416b8b95059e2dfc16a8b85016a1ef406580eb0f6e02fa075c8030d1d032e16b8b95059e2dfc16a8b8500a22da43de84d5171211345c38dd30ea21efc05f40b580a22da43de86550cae2e2c8158b87006201843a487510fee1efc05a80bfa5b22e0a05ac6a50d1a1a2c5c984531ade2e22043c07b009a00bc14281dd00c21d243a88d1d0f7e09a413380f105c20e743468840800701640078003171a341c5c580b5010e2e2205ac003171a01640078d5c810f2e44266807d00062e3402c801f0f7a01445b480871726019c5ca82b9016a468c017934a816b01445b481c3170a04ec98b408787c6007c3de805116d2003c06384dd172a3564722400380b2007c3de82db00a22da4026800f01962e4c35880c70986021c05a8b8910ae2e540d784e104762e445c5832d080e01f40018b7506862e0c6068b848007151c1b8919d000620043a992de810f01445b48b93003e1ef4003800f01d62e2431384df08922e545c88b8b047208d40ac8087017d03ae2ff805116d2007c3588857172a13845c88b8b1a82344440a887f16f1032e0758b89003e0b6c0288b691a8e032c5ca40f185664b6a075c01f0f7a01445b4824116f62e4401784c901d62e5435583ca81d7003c154408783822dd200fc087171a2e040ea801e810f2e0400f805b01e2021c5c9805116d2003c03384db172a35345bf82bf048a2df40ef824b04562dec677802f01d5007e0438b9309522e240438b93003e11645c383df00ce2e544468870803f2e240788b8d003e2e2c0288b691a8220043a984051a69007e5c48b8d098e01445b48405020603c40078d4916fa007c0b1914d16fd058e078805116d2003c1638d4d05ea015c1498b7517062dec1998180803f040c0078d4916fa2e2420280f100a2) (ReplayFast.packedGroup 6 0x4832203c5c723f5101637e863087db16245ec43e38b02198a1f0c67b1b2907160e28cd687bf038425843d38b0e14e21e7c38920850f36185912482fb005c0be43cb8772240219bc357066d0f1e0228cb0874f04ac09780471c450e962c4868109ea105c25b43658b7e18ec2af8364874716047b68fc10cc508a62df82290c723e8406b43a18d0a31521cec6cd20590e0637c872d1fe215441dc908086e30e3c1134365858e321a1b1c4691afa119a1afc11f083a14d21a4c34914ae32a452c434994ae1bbc52c40eb8ca603aa1a3c40b0a610d1637d9021060e0ef47c74341820e425a19ec5c51bd10cd620b83158ca63e12173c65303d10b9622286fd0a161542171c68511ed0b862df83fd058e3f0a16ac20702050b3e36e8e2c858f3a2440f42c38d060e341768fd28583042429441998212066215fc2bf145e296c1ac8a1e857f0afc535835b151d0afe1aa835715c10af634a8dcf0cf219fc05642b98df644b215bc0fd06210ad62c6853085670bec18e42b18ca21bd2154d01b063d0a6612881df85aa08ea00ac1df00290a5623886b70cb509ae0b991e684d316fc06b4267807205720f1c67b03c5091e17e88768463144c47f422f9d6e229a116c1fb108a1f14115d2570bc1002e005862c845315747e1422785e60f72100c2fb1e6507fe37b81eb8d361ca20f4c4172401078631d8e1883b715d40c541d98032008c09641d5824604447ad41d18dee1cb20e7cd710e5907360d4803f034d070e130904483830ff483f41bf81f23eaa0dec587024214cc36a850f0a224a5a0d9c65d1d160da20d7c0f5030d060601f809a82c728640b141758cee0ab427084ac82c72994525414f80ea0506326825a827f19f4792413d8d863caa09dc02704f209fc1698f5482070d4c2fc41018cfe09cc1c382ac81f7456439240f181221c42076c3ab1fba03ec1a740eba2de40441a98ec1209903a666486532501036e2fc85fd0da61c8419440d787fa177a065c38b065503262e2864720b902fe17f811d064d02de1ca81a6816b08e48c740b38e4616d2058c5f70e423682057c4451e1902ae1c8820f1b4102a6012801b0255029e1c183d6810f021c4cb89830aba2632043c087130a25ea043c56312f1019e36d8f1c80c70bec0fd922904c2231c0ca831c80c30424788852880bb1fac18c405b8dbe326202cc4151751014636586cd119101361c988ec806319fc338402b8abe3f0a00fd0f502b9007633f82730ced004e2408d988023086c0948328801f00a461e840f23f90036070809880171b4c365834c800f1a0c10991b0800b0e3c1ec4003871632d2000c00516ea004c09f800d16fa00145ba805116d2000400180c90176001c007800b047a2dec017932500c22dfc3a481e90ed2004412282f301da243a005c013065a00345be805116d20004059800301922e0407482b90566002c5ca8b7f1712019c61d92ef0c6e17fc3128b8b1b923c249624013801a2df40028b7500a22da400080030192001c007801317020acc15b8b7f170a07a469a8011268a1d22009c00d16fa00040028b750006004c5bf932524d5004e0098b85001a2df40028b7500a22da400180c9000e003c0f4801116ee34e466e40138006039c5c6800d16fa00145ba805116d2000405980af01920b1469c8b9500c21d241d28f2680230ddc7338e3d031a1614955400d80a22da45bc8001015e000c05b8007056a354416082bb17022e345c28b7f001a2ddc1bb8e671cca063c5bd824703a100360028b751706000c0288b6901921fcc1a3400b80020adc5c282b316fe0ae45ca82b516fa02cc0578003019202f40288b69000e2d643138c45067a0d1483c853b25ee4c743a4400180024b9c5c4805125f22e340558b9080130c048e240018002002c5be80090006001c007807b00fa01e45bf8b8b16ee07a41bb8e671c7a06342b992aa801700145ba8003019201445b48b790366339a004c00516ea000c5bc81b3019201440438b68800300145ba8003019201445b48b85037e00740028b7500a22da4001800117022de45c280c9047a2dec017888100c200249a04001800603240288b69009a00145ba8b85037e00043af879d10821d240058b7d066a0d22005c00b000a2dd45c281bf00a22da40268003019200044208749001a2e1c008802b005e2dec0f08003017602dc0288b69000e08ec2ff802922620f945c58887171100460028b75170a06fc0288b69009a000c064800119e900360288b6900620032000cb85000a2dd400080092682003600180c900a201845b4400b970a002c5be800d00120004196800516ea06fc00180c900a21dfc5b4400d800a2dd40df805116d20cb4006876d170100360088002801700145ba8b85037e000c06480511e5a2da2002c01f00b22df402d800505820ef45c2400580b22df40098cef003e0cb466c8b7f0006016c0028701001a2de4064805116d20134114800b10823e0c0d88778801b000c990800c80b701645be801319de007c1968cd916fe20e4001800d16f2039c5c680050a7603240288b691cca2dec6d19321015e2e442d4859c80b3000c006801180a200445b4401f801e001c00f8150801b0034009c74900b100360098b8917222e3c0288b691702000c0648381102a00345c684c90b4613a4276835f25ba397c3558b8717262e2c5ca924d0c2a)) (q (ReplayFast.packedGroup 6 0x7242ad481784a64c3412b4753873a1d4a3fbc2f30fed20561d883831bd9204e06f809e8cdb421c25c405580aa19b2312c0550c49182e02a860a902301548b4451b80aa146a28cc0550a31132e02a84ca8c0f015430345d780aa175a271c05509c50f1e02a83c684070154101443980aa10e2258c055096106f602a81bc8207015408141bf80aa06fa403c0551eb5201602a90c483ab01540ea480380aa341a400c0551c951ffe02a91a4809f0154027400f80aa003a3fec05517d51fee02a912686a701541a947f980aa48b23fbc0551ab51fd602a91f08fe7015474c47ef80aa459a3f6c05522e5199e02a86668fd701548e340eb80aa03aa1e7c055079d0eb602a83ac8fd3015488847e780aa447227cc05509f11f8e02a91168fab01547d747c180aa42fa3dfc05511611ef602a88fc8f77015476047b980aa376a106c0550419031e02a80c68f6f0154621402980aa00a23d5c05518791ea61de8d9c8f4f174c833434f81120d3a3d1c30122ed016e342805a8f43188c6fe44e988d613a23cfd1d521f615e23cec5bf0dd2435a3cdc2fd0b8209840d947999b6215e23cbce1321dd1e5602a86f703fe47c23c9c57f0b691e461cc8c7c8f1b170c5ed41ab872a025c88381ab08d6408a31ac5cd0c691e2e3ed83688c43188474f477f85da0f723bec239085d1886310884c8c270bf4373886886cf1704238850307fa184c7e18eb3103e0d9c6f2477b88e238723bcc6891db91dde01190828eeb487421782bd8ab20af23b9c173010a06721f9c6cd1b2e0fca3b8c0550e42089c8b4476f8dee242a3b6c0a11d7e01040f1476b83f633423b4c0550a3246bc01447658afe1b4436585750cd21ca2311c0550c451d8e086876180aa43923afc055040a42fc2e9851a8ebb0efc3adc6990e551d662c1867d1dbd1d4e6eb85748ea30edc74042d580aa0b523a6c6951db91d2e20782b486ef0ddc0c4474980aa048c88f473f87160f5a35bc2fb03c1075e1c783dc83a71adc19440a583ae02940e94057810a0a4202acc630e7e1ccc44f805700aa05923a2c3010ae5164e2c987248e831b6c33d87248e7f015c02a816511451c562c08e108e1f07d46fd46f58ace122a35bc6d50a6d1ac67dc831a8d571a2c1a44693882e101a348c127072647f436a83248d1f0ff41b2468d8836101a337c5bf0c72177a336c6d50a3219ae13b837e80c7210c42687d70f6a1f3403146638a0a329232cc4e10e510b4609080cb07163a140b341ef85a207ba32bc39907ad194639c8aa884cf069c0d68e4104cd19163998aa08c871a04210858d1e7918c620b927a8c53163c29c46258dba03dc29683c68c431ed4145461f810a000230dc6811e5d186656b873b169d185e39a8b3e8c2711c480246118e66168a306c73315a9182e61e85368c0f418c8af46038a0a2ac228dc6d70a33146c28c45d79d4e14547cb45198a3200a21cdca8f15c20e6c55445ad8e6e1ccc55544cb8da2132a2d5cf6b254217ea2d4c01d09c237f22d1cc3f16962cb42ae8b1a8b3f251c4ce459d870e09cc685459b8abe26021bac1c706ea4a622ccc75d0e21165e36e8d768ae70ec41c183788adb015401d9222807b00f421445698d9a1b2c2bb871f0ce51536496810912950a1e60f8bd5050e308a0d1c54d034515960d181ad0b0a43c22a7c391041e0caa2a6ceff038915161d880048a830ff42eb80d68a5314140b9829489db138477a44d5872a0e344e5873b13d512ee1e19174895b40643688de883db0e5405984d50a8a1bcc80980b309aa0e5425686f30a8a15041c88387071a1c8c38e854d15462ccc0b984bb14ca265c38081ed161a40d408484ed0fb61f7c40e8787106a149c7058de107f2126c03f846b1b762bb2276c1730a5112ee39184bb0a9e041c276454f96660f460b98d250f861f2c3eb878718fa0f4465c44bb966605cc084916d09761f0c54187d70e0214a22a6c73d0a8b1354059838d0a8a1bcc5684545895a0e3426a85450de62b222a2c4d5071a151439c8ae08a8b1ce41c685450e262ada2a3c173197216ac2b645458de60e3426a828318ce15041ca89cb02e6147c1c89129033231f41cc8d9c8a873a44655454181660e441c68edb072202cc77741998fb61f7c40e8787106a32ac0cc85a50ad912ee7368cad097514f648b85268a5340e463e44ed9bee2c3223ad13f1a4907b623a81ec89d701d48e744d5871a0d7e05983ae83db142c6fb8dad06be102c26a8439222e07b465e44e980fe12fa271d1170052175448f44df804a006c0994105829a041226ad113123e04ac88b83e5240d134e4d6835b137d080e10182110051133e2858e2a899b260c4978109129912b61c383950959132e0828f5a898f2a8431e8a9e89770e6c8f344b18da60c2c82f44ad8e46129a254ca9713820424511444f8bf6113c2fb44a78a2638a437c9262892f071c0e7447784a230ec1524475920a3c6216bcc3b04760b5c8ca4473918215d222ece91063911662898e290df21cb47df81c72531115e56a8737169d07be36786c90daa07ba22ac7350e662c8a229c0fd265111360ed857a88931ce457e4439821e047c01442bd8b9a0af2076c30b01d903a610b80e8886f19248df44358afe3f520bec02302f90cd63428334886713ec2dc413d8b1204f2008c3910021039e0738d7a88631634860442f8b9a) (q (ReplayFast.packedGroup 6 0xa94604ce35075d0a9615284f5075d05162228637215e430c2048419005205142eb42a580de18dc6048007062a483c10983df0d960a946e0872891273674449888e98131ccc3d2445789f611146ce8457111d1e9638483b288af1e942a943b3876601bc38184570e6e2aac55b8a2f139229ac317c3fd05f22e4a155c91f0c76185a152d1ab054904e60b380f302c9037617c8a5e80d718dc06e862f00d608d471087ab04361c7c3918139055523f661f863f11f90ece0378703057e18fc1d94beb883a011429c43478f56086c09580290816182a10dc533068e10e2045c21b01160aba5eac46708d210fc2144bcd8df22f325e9d2a904b12f366cf855496430bf474648fd964223f2372c6e30dc929a62828f1a945b477480f4a1d943a0d5c1ac8a2c943b29a41ad8a1c978f0dd40e3813506491a4609383930d220c945dfc41d08161f9a5ddcba3042a08143a445158a2a15425d8c11921cd2e8e1c98daf0656048c3f3474987261d243f38324973f1aec2f149bb8e6a26ea5cac3f90e123a4a057c6fd015d275e7b789d694ef0ff4160488185fa2202372c6e50dce29da50fc681143d2e4e0848e929723327c82944738d9611ca5c7c57b1c29165e3428596971b11c45e54b7982362de43144b8b86ea1cb25c4c6f720592e1e2e28b6884cf163c1c78caf0236099a5bdc6db0d02312a30dc2170c352de639088e11a1e372a5bbc3f920ad225e8558a81141a2d1c5508ff704c21f243e187b10fae0a2c44b8d82943715344fdc12f000121ce6ce83ed0fdd205e4f889bd102e29ba41fced31a1e454240bc0850212000234ed1d7044e07ac3f74575871607ac43543b39f6a286c1ac8a2a80df0ecc0378b591235050e0a1926d11610d0e394857f0a32378c2ba406f868601bc768869c88e71b4423987288d3b1cdc5bd44b18e6e1cd44fd43438df60ecc36d863712360f141a1820700ea3f1c1e187b711be17ac3dd80f722350d0e31b807504ae3f1c1a1816488231cdc54843e5882249ea058c3430e5901be1d986370b8a01bc10b80b080df0ecc31b86fb047217145bc86db00de3c3c44f419180e611a2037c3b31f661a7434d84b1078a031c31b86fb04723c342e286db1fb601bc40b83cd25223b4444d8d8d10e60f948bc85f5107e48247b5870b03222406399890089630ecc7d9869b0c6e1bec11c8f0d0e062e1c1038b770be6114425891cd159d2dde38183b30b8a18dc5bb85f4970f0ecc31b870316ee3cba5c2d1950fca2e0e34b848a970303dc0964b7f8a9a43b42924b7d808201140d64a2384c2288a5bccb7912352dee4b7863d12e12de66ce83c5078623b25bbc72116eb46ec5674b69884249ea5acc41b0b0e2c8a06dc21701b52c8e31b85fd164614c2597ce2b0bfa2c8e287851111352c3620d80751ada17242878c88862b1a0c18a4b098b16323a57fc72101d52ac617681d6953f36cc7e08ec4952f48ec4c0489b8432081c01445fd8bf217f4368889a81b718dc2fc80db0b92172c2114a578176031427e44279cee0f721e3c017084e295c31b84130db617d436886cb078d29963a48e3e94b31b6c2e39112876b106c80e434b876a051c1a54a578c6e17f42fb842706a5287e2108e272031286664a80f6930f0d6c4a443c58df60f1439648c99192261a4ebcebf007211a245fce15117e388a4e0c40b0fd126b62bf8724930b005c04e497d871e409a0bcc38f0b0a05e44bdc1cd013a47ba33ad19b0ce915ee2868581089a03d42bd49798f561b5a4b5d1191b7a49fa01ec515007901ae035841d08c9253e1fc8c8691fb2bfc584415385fe054c0798324884704a447e440f8b1a108c2998531081e10e2211c58d0a1e1eac21c84230a7124fe04780c69253045c0ae43c7878e14da47bc4430c5d14be31f863b123d0ece47b891b0a5e24a41d9923c925323dc31d863f0a5e1cdc56c418b81ea062a297c93f11ee246c494863f0a5e251e39b89708a5f063c2974929925224fe472891a925323dc31f890121be246a297c4bb0a5d247e39a8b4292373b441d749178e6e28ba487c73513b9242e6a18970920b26542b0898a816b02d412b49018e6e272247ec115005123de76888ae876701d40b28147076623b63db85b891cb02cc8dd48d38f6e16ea297c6ff0c6e08e485e807511624a4412b820305ea1f0427d816711be16ec2978f6a814f0eac05348c98abe25f245fc40b0871002e37f82cb059a002a458c30b22b922be399873715a9082637d83bd04120d1205ac0b5217a08e437f806d00e61f8c1a683510786367a453c7330c2d02d6221869b0169228e1cc81b2913f0f34896445d8a02042422e8524817f085405f489d837e403244dc71f0a61201628a8804913303d4096489785b60e6400248958f9e0cda446c503214e3492445c3930389016e2c4805a835716440d541c58b16069c0e28160910f0bf443dc26110f522061308ef090ff0be40f0487d8dba461a43dc4710a0a05cc651857090f33b842b848719c5e1b02437c3b71ef2013c1ed486d9cb21542435c2271021216e33e8596874f47fc1d342098ebe3fca0e9c3910a6e074c288850f04360824014485785d20bbc063485385f6422a41dc83b0e59213e878818d0182030c420c69f0e5d20fe878872c83d71be40f5483da1e2367241dc3e321e120e60c691ee8e63314466d8730905b) (ReplayFast.packedGroup 6 0x34ec00b8219083e07342fc86cb08e61cb41d8884e80cf0e3c2c580670db61c9469d86e30c8204c401180f51d9602ec1798073252919062c5864122a11b8e1c7858b00ce34ec72a864191720272074c0db01d2251a2ebcc150b6511163698303060a1eec83240e99c023324074812308890a7614e8e3881b700cc2eb80db0bae1cdc019864112e1036e20d80da8c83380466480e903b20c143dd461795aa18ec56c44359c4638942868435171e102c24645d7928e00cc1c583a3933618ec4cf82f783fe21aa064c0330bae0324019806f00ea185c1d187050e661cdc385870915aa2afc56e8ab70dee14042e082f713fa18bc54882610e62305a317c0750dbe18dc1808f6118e2184c0868205100210fc23242f7841e45dc60582f70bba3aca30bc63708ae4702309c3850ec63d821d1c73f044336140e4816481931ccc1d18f93006618dc90a80c9014200cc38187350e162b3c2778b4715d628348b1838b010a2a841eb826119b62eca064c2210191175e2e286370b36419421b8445881a1f9a1d1c73301a9051631b91c1028a1bf422290c30716032c2eb88070292137c7a940d58e060e8c58580330c6e470403783af0716035439a845515022d1c59f8a0d22c60f5c28085c115420e6417e861304c21e2a26fc4dd084d0e8e01983af0716089c40884dd1db9032e10a811d01950356176820f029d01ae1c28a90806701ac3998033129501ae06a8033074629345ac863700d6237c20f83b380ea02921d1c7330066035439b8a2f08661e52137c3a30c7a2782019c03301aa01ac8bd406184de07ca019c73300660184496403380c22604030854d01aa00cc035863707660d5c17c87091d260fe426f845f0882224a26fc35723a21f2c410917916fd0ece030806f12a90186035863700ea237c1fc806106ae0be41d98709245e3a4a1d9c63700d6237c03a8033162618ec587841f0149018631b806b11be0fe40378a73137a1c2c03787370e1229ac030916314bd00ce3998032814b059c09c813280671c242ff83b30bb2190442c878f10aa1d5c7c9806f01aa001c2cd80a100d618dc39b870b014a04bc26f89d1137a153450d82f91d2600cc5f644df89be26022cdc2190191137e0978f93000e1cdc26f83f920ae42ec10c80a1187a205a052c5a111be275c1fc859b014a30122cdc4df15c6307c50244df9726018417c8a5f171229aa1d9c73300de01ac31b83b313a226f44f489e306ae0be42e084c713a6470485d854d1729131e2af85011dc90ece1d9914701a913062cd898a88b3140487589a287670ecc6b192a1098e439c384806f09821c2c22c44c787be1e921d9c06f00d618dc38587090766237c260845985f21162260ca85151629cc53789f1021225021d9c3df076511664c0897517250356399806b01aa1164263841b0c6e36242c68f930d021fc426091dd08c60cd43a344c781aa116420d86370e6a1c2c38484ef15d60c54506808513ae2f0a22cc69d0e121162262ca810ac629ca22cc0d500de1c0c22c891f0dc61cd43858acf161613bc5408b470212474417c85c30f921f0c749874310c60fe4280831508aa283444790550d12295a22cc0d50db601bc38185c50e6a1c2c5678b0b09de2a0408491d105f21f2c749882107f24a3c6558ebb08aa2cc438f875308b1035606a869c878f2cfc31d8b4281ab0f1c06a806f0c2e163436e87030e6a2b3c5408b471e56170450681fb1e3613fc66340d580d601bc39a870b0e122a045a38b3f05f2265431b900100ea237c7e083f918522dbc61390a101aa4bac2628d9a878f185c31d891f0d3a01bc30b806b0e0618dc31788fd0e6a2c2c5408b470dee43ac27f85030a022cc422a8583238211148dc8e2880d7137c71a806a8747279431d89e280d7411c3848733121e137c36e806b00de1c0c31b82ab08360e8c27b858d0d0207a493d83c703ea16f404c84bf08d61cd43858acf1dbe28345408b471fee131c3e482611bfd0e8e035890f09be3dbc155873509de2bac5068b47010a2ee41d19061171a2cc25dcc7350c6e2c344ca4a578cba0984263490f921e13dc611490f8e121ccc2778a5700d63dbc37b87030e6a2b3c5758a0d168e40b4042827d154209845dc44ef8e66243a26fc4df09ee13d427787030c6e310c3998acf0556105c93d86cb0fe9310e26f84f709ea308e27786f70fea0eba26fc73300d63dbc38587091846137c4f68a33183e26ba611c06b1ede2b8c5028c1f13a1137e26f84fb09e63054384870b0e6e308c61e89c90fde3a1c2da4c3da3a204243e58821251e32ac3c98b1c984701ac7b7806f13e226f45378c1f810a2f0a60ac4f308ae224a26fc06b1ede01bc38187350e161c245858a0d1502292457589dd010a474408487cb00021e1c41084df1c1632ac2928fcb02d22cc427f857c8c5f185c384862e981b04249474a3f8ac6157c51f42a5a2e20f62035c06b09e60a9427d8c0c8eff13ec3ca43df871a1dfa035c2a500d60c541ef8f8080d71ccc035469d8e6a2922035c69d0c2e18ec48f82a50e6a484c1c68075044e204481e84db09ba01aa47ec8fd0c2e2a5c31d891f028b1bf40a2469d8d3a13dc27782a5181b1fbc8eb469d8e66295c152838d00de18dc60688fd152e01d4176825b04b21a747a84c0d8c2e18be03787030e6a1c2c5858aeb13ba2a043178a48854b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca225dc3c5097613e48bc44c99c92201c3fd40b58472193405a44a78b7a3e2a035c06b12e1097e0fa828e843b2f6404c420d91be1184342864d23ba12da0e7cf3b1bd2043c08f835282e30d6c531416d8a261be42aa41498abe1e5a035c06b1f6105166558f49020e0512035c0d900d503a62c184a681b3451c1d7406b8e6e05b4320806b075e087406c90df0b6a1c8c074820d0df21b7c2aa81491f1a073c1808e7a81d30ebc035888f0d1205b432080d901d200cc3998ab715562b1c35c8ad482db1e4c1d740d98e6e08744f1806b075e302429d86e70e06223c6ce86890f260e6439989fd057e2adc55588d7145e2b1c4e482f90a0611c404291d10f921f0c3e5880b10c6327c3e7878709423134827856b0672067c264825f02da05c406c8cfe843b1cdc03583af006630243bd821d006601ac1d78c090ef61a0c36d873303da1c0c51782bf156e44043c989c923a21f0c003881a943b1b6c880477b8e662b5455b8aab111e0ff434487930ef62b1a4f2ce691099206e55b8a2f158e2b642e185031ff101ae39b806a83df1b3c8fa81ef0e55091e51f8a370ac228e2035c06b048e036c320421d843a0e4470b8323081a107c3f3424793c61b9c0198703048e1ccc15f8a2f156e27244f28cb723a1091e1d7864100d6161c20d8e030ca638ac08785fd0a1e226a035c60d00d628741d780330e1a1ccc55b8abf0a0241cc098d147155501ae3068a1d02621b9c01985c10e662adc55f89e50a02157c4428883048e01ac40d43a395760e8a50ec131075e131e0de864082631c0c4f48a1d13c6131c51589c51566295c08487cb104204c2263ca1d0e6628bc2e08ab7098e2afa52bca2b138a47445594a1d8e0627a41d787330b0e1b9c0198a1d1ece14e427f83f914ae2b5452fc5c119c1295e17c8a2e943b041c52b8ad50b823b5c1fc8a1c94af21343e68ea9145d287608385870a6213fc51782f91ae63aa250dc4210e29286638189e98e660afa4f2c7110abe49824f1d0df075d278672081609347161c75a46b987fa1dea290c5211dad187618c86b90e21156e30e855a932b2adc3cb8aaa92f3001c1098683054e30ec329825292e31cdc3998a6a92b732547df4947943204b22a6c54d1301250634091b0925b1c0c8808ace8f7f30ec12842c9859208ea06dc65301b5111632984448c270c04309408b8722022a005c2c900151e2e1b987be8b931b3c3c54377838e0dda1f2c6f91cb105f6012817c86e717241f241ef86e607ba218c50f086105ae03c816a82eb05d4339419385fe064a48bc67f174d243e50e8a8891fb193478748b98e6e1ccc56a822d13f922763998916912f164400f4155a3a605541828dea9117192482b481b8b82206a42cc7351599206e28091851035186e324861a90ab1a042fb484f92b6157c4ae48179b3a22440e491b68fd715ec24680c3026a3d723f4c70318962b3a3d2c2e904a51e3e39984c08f171b545c591d48ec70fa43abc047085118be37b862e8ea71a6c40846e38dc610de3248445086d1c1639987048e7f1b54288850f0f820c9a194c3291c551bf628090728dc71b8c37e873300661cfc1d781bd0e6e2b5456e8ab7157e157c2808eb120e60fe4555864d213d1cfe1d784570b7116de27c85b68e0b25541ac89708dfb1904371c38b05ed190639989468c5f201c4bc4603872644522ebce35159d11ce17f86ff04720d4436f814d216a1f0222ccc211856357c6084453878207421d1c603155d03563f380d486d30e2c36a85110a1e1d82194c41d0816108c3d58f668557418422f41798b16454407a91ee80c308d4030414587f206aa098cabd251e2aca019c7330065007e1c7801e81a302e40bc40af888a085c8d887210652166c2e286db015e08d444e40c985fa489a033c1ff0f3d00ce064806f0746034409880330192019c037870305562b3c887863711ea2eec21f8f75047a0c1408c8075028a0f6c229815c826304c4068c06700ea00cc0c780c90e061cd43858737159e2d1c524838f22c63a0417c83dd15420e64176913b141a09841b48b6d18061f6c0688e830f8e46a2019c459006503563f580230ec100ce01980c900ce1c0c39a8acf078e0b4406a44598c6e019c06d80328263019c31b80da81d3048475240db842e11141938323021a2bfa064c0c901b61cdc033863701d21fb430b8c15238103a63f680e88193032406dd0df0065032603381bd0e6e019c09880db0c2e032437b87930c5e046444540db80de036a098c06700de036c074c73715ba1c243858637042e111403a8c7122ee096c548913b1d5e27f206dc73f00ea0882033c06f02620e8c22c80e90262036c033858f0dba01bc38187350e162b3c59f8a4908e63cac50681fb112d11ce098873500ce036c07483c705ca115436e8703159e0e3c2c78725168e2cfc2e086f708b22924385863715d61a1c17684730bae388c59845d78ef249da239c2f9168e0fe420e840b214207d43f482352386430a22cc0db0d22019a1d1c735150104c603380e901b61cdc4b88ed309e613ec869887d0d0e0bb43f78ecc81d3036c033858f08362c8a033c0e91302036c2c585d700ce01bc260813112aa266c4c58459129504c606d839300ce1cdc1d1897080cf019c074c7351329019e07480db0e6e019c4b8877f1da5019e39b806f0c6e25c4033838f0b16) (ReplayFast.packedGroup 6 0xbcc11e8811066642240198adc84533a1437c80870451090e6b18d6d045318dc40141df8716034c37c86f70042090c1eb81df07720eec19541df98c6034c37c82430d22021c0aa838b0dee00841078031040a199c10b83c906260f5c0ef83dd04960ccc01982288487009406986f907161b3c19286f70042083c01882050cce1d1410a821718c604b42058e2303ea2dcc56e41b9818611e40dc40d3804200c41028215042e0e2c36f83d707720eec121802908461d243f38e85064a2e0407c8c950c9a0aec3ea84670886034c3f782f304b10aee6b18bd508ca136c213424387160f5c010820f0062081433387450dbe00941218227102210ec8b282bb0812200473e83210ac90da64c5899f13020d944cd424387160f5c1dd83b900423a1412184090faa333423442438716008410a802506d204b419286d30486318c742821707522dcc114c98d132e260c4ce89a112ee08a44d343a98c9a10fc5ea84df0c550da61c5802100623a141b4840b07520c9421887150da60f74179824b102210ec231906107ed0ea6205838b0dbe0c841f78ccd08c9090e0108031040a085410b86df048600a43f385171f7e15d464a4243887a1452018c38b0486032c11380d50ba6009c40883a90d2e1214018424387160084102820f04862eec11383a9a2c60f5c4088c8d1579090e1d486370042085410b82050dfa0e2c36f91630aae1b3c36586f7064a090c09680251d0a206c6b68e65085219f42558d9884870084107838b042a155c8b183a9040a1bf4211840b10b61bdc31b83d70e4e323412191dd090a1fbc2138cc08aaf458c1d486370042085410b820f040a1bf436f838b07ae3a1464685690af62e041928b6d0aae109c5ea83628af70f5c1dc85cd17a60bcc6cb88108ad3083c102838b07ae32341dc82150dbe108c1b4840b0ba60aac36b832116da1c543f7877505e62f4a1d4c021041e08141c5882d07522eec8b1822707ae1c9c6468aaf0fdd0ea61c5882d0d9e0c9437b86cb0042085410b820f040a1bf40aa865518c6458c2bd8087025a009407a83a90e4e323472786790ad2358c8ee8c5f057515ee5b980210716085441686cf064a458c37b8217040a07d437e8c63084615ec56ec9a70e722c945518a8316822ccc5a282fd127d0ea681883d504f23d4412583a88af712242bd482d8042083c102838b22c60f5c646882d1776089c4088abd8d2e2abe2428242905b0e2c1eb8021041e458c10a86fd18c62f1c7428aaf1059112e2258460955f00841c58205042a1b7c21183690816174c36b83210a6924fe282879c905b021c403880387920f741258adc8dfb0e2c2b1456d8df2365a2b1c6f91b2e21aa2abc6d305561f9a261d03319160962241caeb0ac62b8a0dcc409037111fe180837b1c82059222dc0c70f6e110c2334141871636840a08b0e888b1b3c36a882c865710243ea82bb23ba10ec49f84b88577117c1268460855711fc6cc42438ba619e20dcc7d5157a12e2067c3fd163500861c5802107b90126204847907ed008636f838b06562bcc36786d3060646cc024856d00e632a422283050daa041c63883c90626093c12182eb05da09e437e80210d220f5c4088d6b16da155c0438333019e120c81240cf806610ec26190f105560fdc204845b1cfa2bbc0678b2b057606e4238877b8e722cca15dcb1b151e2d3c5548b3d16a62d54375836683732c645a8877b1699033e6078c1917fe2f2c6178bf318620aec0dc80cf23ed0aae1f3847905550ea66088c2117ea30041d48c2c80432bcc18182eb0dbe0e2c19586cf0da601242b6806d00e61b546c58bbf07ae0eec408837508762db47ae83f700421ca2155d1dd05551bf621f8aae80932bcc8d983030716012412d864d053101261c582f300922e8c37e843b10211bf6024869115e61b3c6548b2f010e46cc175838b17462d64591863705e6111436986d507ae0eec4088b6d10060fdc2048b73134a26344ce89770dfa260a5b9c7352421200e1f3880308c12cbe8d9838b06562bcc17986cf0daa2cba5acc64d087e4a1c23284670812137473b46598d9e1b54693404985e60bac57991b30716012459188110ea6110c943404987162bcc17986cf0c9a2d6432c801b009220445b68729265e37042304b6d8d9e365a32cc2f315e61b4c36786d507160cac6c587e7177e204421d865907ed2d6657986cf0daa0e2c19591b3165f0f5c6b585578aae2042591caf304ae0c0c11d4b0f95e6094418181df07b52bfe44784dd112520167a7880500512b765b98c0717ae355460042a58fde0a92566ca830e722a3a333c27b04fe02ec06080c50ccd2af667e83dc88471f9c2114abb8b1a12fa559c58718ed2abe12782431ee92a261698278950b188c339457d890615f2531c7330e6a2d1a52bc025003604b251fcd8b06550cce1998c2a94731b7c180851a88b31ccc537433397ea30441998458946f08841eb4a2b942a1ce450749e3a4d2269a40dc25903be0f5214cc29907a9012602380490655201e11380988847108c192469f85162aa2166c2cd0d3d16ee3bf85ba8ff7093c11047f196aa1e5e39c8b488ef718e42df85408c17194c20d8b2e81c33cec210858d0d0244f47dd80410c1649cc04c80bd01c2124c3f8420d80ea13d41064185878a1bec2bf8fc90e521e64270848d0f3e00940c2456b8df6)) (q (ReplayFast.packedGroup 6 0x2aa211dcfe910261d1c04f80a104aa02ec00c823a8573224c6ce80c311210abe13c8c8d0eb50aae2c58ace84b706240e3872c830328540a1c73b13fd019639d8aac8077019401080ab00d61d3436f8065004202ac035867f07221fa403280ab004201ac33f839100761b7c496403b80420194055820f00d60aac17482ef00760e4419186d5047d00ee0108703159e01941558391041e0c8c18186cf015600ec39687fb00ea096a01dc6df00ca0084055806b0cfe0e44716820f064617242a782ab05de0604156825d060631c451f803b04b618dc242870502850aae0328021015601ac33f8391041e0abc164832a84a3245c01f8100847f36742b68bcc84131cdc233400d9f7600fc0068099096e02f47d3406580ca036c104414381e222143ec87330e6e25c42088ac713920bf464e413b87d23d12096c2171bf50196104812d00ca048465a872305550196096843b057204b403283852129019609682ff0042019400b801b06be1d82032c1430572019409682ff004208fc6d781f5027604b417f8daf040a1bec36f8bbb0c0e0fbc7ca423f828604b437d82b900421b7c4a3835f196904ee381884f12fe23244b48931027613020a1c12d05ba0bfc16386fb057200840a18205046637c412882f5017a4a220a1c12d0042019437d8143017e0bfc36f802907d20fbc196823f197a1212196c12d0df61b7c17f8065028602fc01483ef004237c424281bf2409050e17f810d02860c9a163c6fb0786492a15cc12d05fe1b7c16382b90f4e04b410282150df60bfc36f86070f821b440a68554858f04b4010835f1b410ae6010848500c908fe11f824108c9054e31181530dae009c637425186a23d7c12841538c4600a477486710cee1a6413c413b84c2423a032c06500423022032c12d05fe019416e83931b5e04ec37f82391fea0d340e4847302a504ee09682ff00ca36bc102839305ba1b7c09d8a650df6425481083bd0f4e0d3a09dc2b9025a0bfc0328daf03ea38fc083806f00420b1c09d87330e6e22bc7d890e1158e3a7c7d08caa858f1ccc39b88af21c22b1c83b8aaa857304b437d82ff00ca36bc1028e3f0246044416e80210dbe0b1c19682b9046e1c0c1a18ace865b3b641fa9118858f36bc36f875e8413008432040658042190409680bf00ca3d840868c71070a0bfc36f820880cb04b421d80648263003425b4065826204b41e28189084e01bc196802106261ccc39b88af08222b1c55b89c915b20d740b985bf0fa61d3c03282c71e910196200806500ea2daa213c12d084e10ee37184298c9a1df2213c12d004204c41e281890e661cdc2088ac71f3e27220e2c7330e6e02444ca88ae826304b4010870302622b3c7e383c50ad615fc1e18de30f3104c60968021017e1c0c56786fb05fe1b7c1e2856b0eca15fc3cc851b1b8e08148ab412d80421b7c0358131060204b48258bbb0f4e12140108131060204b447a8705088504b60988c71040a3d8421f81c5084e04c41c2830118e20814010806b087e085411e8f6106d21b7c2148899025a0dec07c8f41111e1212214c42702620c04010806b0dbe184c3d38484884f04c46388205087e3d840e2813118e20814010806b087e085411e8f61084e0c0436f847f14ae10ec382842888ff0084098842718e201ac18086df0c261e9c20487330e6e22bc55f8ab715b21a3c5554131804211fc21f8131037a1c12098c021115e008423f8705087e0084035874d0dbe04c440b85b50f4e1c8c15d80d482631ccc39b8ad9157e2adc1b283fd026111fe010843f098e10fc8a3847e890b1ccc39b8ab70abe2afa23fc021115e008421f806b0e9a110c3c9870908221cdc51487370e6625c45558ac7156e2b6417e850308f30ff492944118e661042221c021087e38d48a3806b088622ba233c6170c7e18f4569409d80860272213c02100d61c0c36f8385084e108a056c6f70d2a1934056446387f23d2a221c73301221cdc4ca874d0c2d10fe01083ae847b15fc11e876888531cdc214860c88771bdc34a85cd111e3dda214c7330122185c4ca44278cfa312a211c021159d10262e986f70d2a0fbc7cd82410c5501568c6817f00aa1b5a0f8c36903e206be64183f7035d0da61bf8369035d0fde060827b06d10ea61fe8fa301ad0e2e21e855280c3174403043798e662412056c5cd1c9e02b4316436986f2071c1bf4333a266069a195c67f24e10aae39f8532838b04a40ef409d813a06b208cc1190389027604e80b90319039607284fc82772eec2e9813b05550c96110847e864349d415342c99b861efa15dc2151cd5096e12d82c904ad090e33e8d99151219c211ec57f1f9d08a631c89a681a7030405c80d283bf1eac19441b9804a1604244844c82ab030405c82f4828344cc6b5837a81a70bd48014021a37a00841c58227102213cc2dc40cb8bca38cc1fe8af4809345942dc40318e6625d41b4402180422ec4010916301960e2c06a80db044e0b4403a80310092034c40880c50371034e03a82d122c60e2c11380db01960354024820f004e1b7c069851907160f5c4088bc70af901261c586df15e6050436a86d305da0f5c4088bc7087615f402480d38d0e164a010c03118c60e2c1e48313004207d4102820f042e0854333874501a61b3c37b86f9064a05540ef802908461d2407a80871d0a201c12182291036) (ReplayFast.packedGroup 6 0x9cc0ba4043922e010c080423f9bf601aa11ec6371ee600ca10ed1950cca09e40628ef4842f2bfc2dc4215952a11c454e41f383e61b5a107c2af04fd08163998ad883e707cc3d540af815e24e20f8c695232906064fe81808187030c24641ef931e11c44bb41df8e662baa004c2510011076634d88f683ab320c1fb8c40838f2ab456f84711591070634c8697018d06fe020829c837b1ccc54b41af8e6a28320c9c3b922e905560b9898e82830dbc6f0813b84ba11ac3f2412d8efe45e2070c0e112bd04a65038a090aba283a091cb450e722d4a08ec739168104660728a8e815b02b453a41159f8a2c42056c0ad14f5044639c8b2c81f7194455140e58e7629b2070c56112b9035629f833a8183286c07040b58b0e44f2057c9350ac224ca056c55d150502ae2408ba48117117c23284d901c9019e4f5873913bd01862248aec80b718dc1f0803280ab030406183bb108100ee1e58e62804302ac01d8fdb0156192c36f80ab00760c0402d8055217201845dd802080c31b7c055803b0602016c02a90b9070a01841bf927f1836223a030c05b00aa1b7c01d83010a263efc8998c6c804300ec180805b00aa0e14010840102822b3c05580ad0dbe00ec180820f00c20e141b4826d1b3a07fc03383c1018e215c0df88cf011502b601d8301070a1b7c05590b900b61bdc0f885cd01ee1d82033c6f70ab6223a02dc0ab0dee00ec18083850dbe1e8c30988f5057631c47b080270b9e102451c81ae80ab02ac37b803b06020e1436f840100b60754091909d015a248c0bf858500aa146c1df820500c242ac1508066815b1b7c01d80ab0dee0c04200805b03aa1b5c0888127027614748bb803b21561b7c01d830101561bdc7748027213a0e14880902f015e085c20480ac815f31c401d40ad99061a1c0d084f90971016e010843b00760c041c2840100b6076405586df0dee295c63786d70b9a45dc0d7405b8dbe02ac01d83850602100409481150c5e009c102806106d209dc13a90170a5a14ac445842303fe38b424984530d0e13e410e84b8807702ac325803b00b602ac23980b480770084567803b015a047402d80ab00421b7c40b90b90166035201dc0ad007645dc055805b1b3a35ac32c403b80b602ac01d8021111e36743a68689073202bc87b81ee815b153c02d80ab0042223c6ce8891039205540e380ad060a111422386150c4e1f0412940ad81561b7c1938205042a02b204ec1ad013a069a057c0ab0c9202ba056c4cb1009016e055864b00b50226352828a80b7008456780ab00b602b404482dd017f15ac25d86950309022605680ab00b61bfc17f82391fea1b7c44f80890da24752056c05b01561bfc17f86df047202b41a888b1017e132485e851c815b06f402d80ab0dfe0bfc11c86df113e44b42e8801703bd016e3c9805b072604641a8405b825a02ac02d803b0042186c0c98793015a043430c80fb0e7627fc4e58a6d15822b2456f83a304c205cc17e86ed0b8221c207dca8f165a2d5458d80fb05fa140437685c11afd064e0de8350825b0084055803b047e083c003874d025a064c93c8603047904b6055823f22ee00843a6854f020e001c01d85c904d61864086812d0e76272c5568ac915be0e8c55c81730b8207043508294825b2cb458d80cf0a0204b2135c329047f008405586df0e9a064c11f8393220210dc343419383fe1bdc0c9423f80760084055874d065508f630c90f714da2ab45608a9315922b7c4b48ab90dda0d9a0f7c9ff15ae29b4549879b15bd064e2bf879f092e0742055cc630155054e2898fbe825b2c6c29e80fa821b2a4c39d8aa8815700840558ace81f727ac554839b151e09ac59e40aba28e02aa06dc4250bf502ae631842321be318c06d80ab060245dc6388217040a0e1401086df021a32141fb81830d0e03ec567410d8156036c6388215040a08f421140db815631c41028f61042a036c0df830122ee0e141b486df1f7e0a6c44740db98c602ac1c2803b00420d1487c8075064902e620d86530bf902ae1a780ab004238d405c82b911262bfc1f28fa91c1e469c0c940b98156367444782d90ada02e41e280d38866031a05cc0ab1b3a223c16c8021112202e40e485b5071608fc39191b70a2e1d82055cc6301560d74200811d0042034c107839122ee0c0c56781ef119e0c82069c021159e10041ae8121023a1b7c06982ff0df60b1c1e280db00ea16d43db876308c21c8c1f780d481a702ac01d80210f260caa055c0d322ee0d7405586cf00ea088439640d398c610fc1ae840102420084086811d0dbe034c17f86fb02a61c7c2da8ace81a7108c1ae840102420434096803b03164864010861901a607d4102832307d6033c39d8aad07fa2ae2067c0cf15f90fae1f5873b14da2b6c5608a9307460bf43ce43eb967a27ac57e8a15155202140b98ba086471d5c3ff83eb0646233c33b43239cc6323434c872e81a701d401080b306460c0c0698d84884f109c39d873d167d10fe010843b8f262b3a213cacb0e722b52200d0e706b90cb633b86710d32398a194d1770daa0c0c194432b865a1cec19543f5970a0f9c3f243e98e7625ca1afcb830ced0d766318351804200ec87c434f98c6108a0f8c1f1208207640d743438a2e256a196c9ff139629b45568ac115262b244438ade86572d5457e8a8f165a28544f58b3d110e))) (q (q (ReplayFast.packedGroup 6 0x7d4015814f136900ae015814f9fee1ccc3e488490bca0ff44e8402b936e0ff410085e51366212c82a8821005626e206bc8210055026e39989ae806300c412b809b115d02fe0a58cbf0411026e01885ad01ae38d439b81c5029e026c018870d0e661c1c27582991fb602fc2088ac721c62afc1b384291f610a66010809b00de00c439990e315b20ff42df836513861502104c3c50df608160e08728838b053c0188021060505c61fe8526829f053c01885ac829f00840a78fc90135053e0e28171029e00c43818acf0062026c7d885c100de161c20882051dae210c42687cd1a4a041c0488d6709fe14ca102c3f907a638ac08384ff1a4a1f0c0488d66838b1cdc0b8814f013601bc01887030822071448082051dae21343e6916d21c508161fe90e2838b390c55a89c7030a0ff4084888d158905c639b803112d9053e0188c0904ae00c404d806f0e062b3c0e28485078a223c21981c081af00c41d7409b804200c438189e90135031e063835702e1031e5138359142d026e04d85ff006201ac32a87370e66235476e409b806216b40188257041200c404d87370409026e01080310b7e1cdc4b889010e6628bc04d8c0921c5026e8e88eab01ad00c612b8031114e3b441ef809b018e01d40a782990442074214cc07503d6452c3fb40c780620a6404d80c70c7e0e6c54b40c7813600c432689d7018e1cd439984ef15d60e4c506409b80620f2c910809b16e50f2e39a82990062031c8b183ca853b1c3414e43cb8e1a1ccc5068b43154207ec35b429d8e6649bc506833b16850a661ef829c81370bb41c680750532006404d429d804200c412b829d0e6a0f1e31f806f006618dc1e38a49141a2a0437b842f0d2a07ec373835705f23f9c112872b1fa21f0a14ec735004200c41e591631da20a741e7c733154202440ba8598853b07ec14e43cb804200c4823439b85ca241204dc2ed071a11dc113809a871708e41c5403191ca00c21c5c075243500c60108e350062095c1cd82eb071618fc4a9439b85d60e6a14dc07505350e6e12b839b057b1ccc4cd412d8ede4874217812d07620af21d5c695111d0e6e018863f025e15343848be6806300c41cd85870b750e9e326807508b50e8e5398a6f137a27c41fe810903f63f5c791439b85420e6a0a4c091147628cc0a487ed14810e6e01083910e66008409780310a9a19345f4439383f602145d640319c6a00c21c8c733071747944aa403184ae0bac2dc84f309f61fbc6ce803085d701d40b285b9086616d405984f31d0e0f741758d9e870b298c3f841b98a1a06e216ac01905a90e06287874a86d300846ba435d876e3e721a8c653161906660848198869f16041d38e14868b09cc46e433b83f621fa195c07f22a1007600e85a909150c9e36e83268653264c2b08988864f19fc55943259d563c8a191d27d1dd10b1e399854c84af02c4003806981620b1c071806883b31ccc39b90e3190e2afa071c64903b208e47d9825701c635ea16cc3950d062872058c2d921be02c2182c48707c50bfe4c3896e816302e405842178a02359a058c2c7004208f4058821705fe0c0e399890a85ff1e3c17f4217858e37ec3818217159d02c603486fb0ca601d412b80b102c90bfe39989010e6e2adc1358a2e85bb224c1f28fa885b30b1c1d742c982121ac2163c069076e3f1c03442bb971e385471183e70fd500e608d82b90072059a15cc58f12f905e64c2817884ab162c1c7897a847703dc2d541d98c9247ca0d7c3ab07a905e62c58179107105f639083dc82b30edc1ed4103871e3c4a068c41b03c501a60108069057205d2034c069057249ba064c41f081a0f3a034c0c91bf601ac034868305860f2c3298f98819308ec0348dfb00d60bb42a24069857208ec6fd806b00d203241c7858f21561b9c010823d0db6411c399873514c62bac5508b31141a11c4130872501a2040c4458b430b86220433084bd0d7d040e7fe85ed183903461e5827c819301a415c8dfb047642ac373823d0e061ccc39a8a63161606bc5758aa11662098423885030ca622042de85c30bee17e45a18ffd1dba314c60e40c78042411a034c23b00d237ec15c802121563d740b490470e661cd45318a0d154203243ed87c710a23aa2034c2b91bf608ec03580c701a205f432982bb020605645b980691251031e01086e7057237ec11d806b02fa1eec32983f901a21c0c15d80c70e661cd45318b0b08aa1a7461f8b43190e140417c878c818f064c37b823503b2430c063845105e6095215dc5130702223a15cd0df04750abe39981ae853b1ccc506426d8e6628ca135c1091daa3e2438840d58fa20352128c109214e474211fc3f904a108ee11f823b0d063eb4161800705da0b22129c6830db62aca11dc0b9004208f4329823b04a61ccc34e826d098a120c1ab8bc50e6a13bc0428a0c84a737ec05c823f004208f4399823b0ca60abc1508253053a1302129c25304d50a8603a87ed0535094e2a682a104a626f404289f084a70be41ab825306350abe4d789ed146602145e2870d17ad0a86097854d000108ee32980a10b3608ea14ec88f0b6a0e0438f851701d50a6e0598a3684eb1ccc34e826da4de0d5c078888509de1f141ab870323a22c2a135cae314de27341ab91d104a732dc078425189ca4a120bac7350e6649bc1ab8a4881fb03f47df4101870e) (ReplayFast.packedGroup 6 0x8e47fa409586121bec662835c80db3b44036403988fa19d2007c11b0072103c70a802302360e3c04a858f034e003c119834b21560632036c021060613ac06c806c836f02f427b844a80db0084604806d00de1c3487185ad07fa22744fe81d91f423c8a0d8c0750c9a237c94884fb00160bd2036c02100d9041628b810480db4884036830283431bfc11c88b1217a080c1c5406d80da0ebc03a8165028e23b411b82e904b1059e03a83631cb240020adc2370f49052e380814b18921552036c06d15620ebc86f806da4420364036412d877a3e0a036c12d00620904126922100420c0c01080310df622c47b581668097024c108806d083a0494025414993821fca096d22118110386111877706d102be1d7808f8042005202fc4f71975005601590df002a05240194037812e19f47d68591071e3952017c67d10fa00ba00ac02b21be0052017c67d0b220e3c8b18d6507ae0f7462b8c5905960eec047802f00be008c085824308fa1fe2017c67d18ae330c09687b8802b05d401580150b2200bc36e8f2b005e0054015838f10b6077c015838f07ae00bc00a8d8900560054017887d21aa0eec0ad838f10b602bc0d086f7005600dc0eb40af8e06038419480af10a6250a0d0c02f005600542c8838f01e22214422887d21aa0eec0ad839910b6068479081b1020e069c8a4846283631ccc44287c5053227e20d0c88512921f643e2822d038a27d201bc02b002a00bc43e90d50776056c1c782f706f200ac00a802f21aa0eec3fb81a10dca00da0d0c591071e3d348f781132292063423d9024806f43541c7885b077621f42c884b5006e452480a403781e2221442f87c5071e069c08380370e521a24399909113f208b4511415b8b220e3c08d82b9034e12d48a48f4a805f00ac558802e822f1644342838f1e1640b462e80971c6e47bc07a811700bf23fc8784037869208b423a89f6805f09bc1d883bb005600542c8838f0bb20a743fb802f0e3219f401b809500be12d425984af0342069c0ad8075146d056e1f2855302b611820d0c1a104aa278202fc3b1077616441c78f4d23de042c0c68dbf265201d40b24037805e19f438c83bb0fee0ec42c8838f0792063c15281b7096a12bc157907100463c1413682970f1e30ac6128bfd180a302c12781b1006e017c5b742af831e068412a878f17ce30ac6128c0517e200d412791ed16dd095688c81eb107a39341a141b787620eec2c8838f1e9a47bc07a914504aa0632017c591071e0f240c7872516ce2d84127824b16ae2d8c017805f036e2d92152cd6b06650a760eb802a8533217c1168349127a252c0e18948852f07ac1a1425588f612e481286cd22c9023e1d883bb04aa023c09687ee84ab16441c782551e9909be740802a822f3c2c3964095822e0252136c2971ca909568f780f5228a2e640c641df871e3b4c1f6879509e20a920c3c3ed09e21fd200ac02b15620954015818721be1ccc39a80910196077c9378a0d053a298c17c822d03f641ec2ff86f70d2a1f443e487c30e5621243eb83990762179419b833915420ffc1fd91e71b0603bc00a42558056437c823418781e222140c3822d0e6609541ef8a0084ab1ccc0788885045a00ac7098ab1005628141338936844b0fe41e941c59a4a0d0463e418781e2221439990471466384c71a8a3a82f309540bc818c81bb008444e402b804200ac06e8174825b19f40e09264805704b406c802a825b04b4019802b228e05263a6852e825b0084015812d0dba16347958187029207140efc7330e6a49bc8748a0c838b411c0c3c02b134604b60a4870301ba04b4585926f09de0be437385c123a209ac3e487c3109214843a1414987be052204dc6850b1231dc36486c50135053e2b688728293052406e812d14c600ac2c686dd0cfa3b7c15781fb0e6a0f3c3a6829c82930374096870314c61ccc39a84ef161609ac14e83ab187d04b682380dda28e00aa04dc2731bf216a472383ac80571764010802a803b0c041398919003a31ec01281868057026c01580cb8e6a077a04dc02b0b5a026c019863700561c0c0968af08137026c01580cb01ba00c40fa845905f21ccc75e8af881971d3404d802b019603761ab8458819700c40fa845905f207843998af480c7018c74f409b84da00ae39b809b0e16026c31f803103ea032c01580330c6e29ac2338ff7085e03743b7402b8196026c31d863f006618dc01881f500561cd49378b43078e3fdc21791d701bb1f0c1128399112900ae04d802b019618ec31f80330c6e00c40fa812d150e3fdc3e588210e1229dc71a92308197026c31f8a2f013618fc019863714a604b434e409b8136286404d80cb006207d4399806b12e20be40f0874d15b1032e4b6809b8056026c065817507be0d5c3998e350745032e0ba8e3500620f7c0fa870d0e6628ec4f683fd20ee021492c8a4509ca45e204dc02b0062026c06581f50e661cd493782f903c23af45a1874d14c5035e17d80dc819738d401881f50e66035c065814907be0e8a0a4c2f91fee3af43e488490bca0ff458b864d0259032e5898a8713ca032a06bc73303c238cc17c884b109a29cc41087cd07fa0b2204dd0470e6638d40a4402b805618fc4e484ef006618dc096826e8057026c0158e3509dd00ae01881f500560d5c4da89b713760ff43f685e51372035c425402b8062)) (q (ReplayFast.packedGroup 6 0x287c2568681008210842f3853919360b2219bd25118c62532199c41b0b0e4a2c02282c883df07bc4d24215842a2a9a194c97723d224ba09dc17302750c8638e86c906fd0c2e0438be68613008482441b384c20bf437585c30d16070c30781b28483002c120430784721c5c181c00b132e40a401089448603163c946429d80160a7400582390e6a254211cc00b05d608e414ec71712ad08e617590df04721c5c49742398e2e0bac11c914712ed08e600583010e2e09541c682390e2e0bac1808255134e0c0c1c690df0042475c1768227099a04bc3f782f709e60a741148be50d662fba181c255071a475c11385870dba31dc3f784f311c10c0617583010e2e24e2180c2eb0e2e269c86f8021010a0bac24a89d70e2e0bfc18081f5017201a2180c02105d6253417c90df010a0bfc180860b05ca26744c686ed060e0c0c18585e5109a1acc184430b8d5a0c0a184c7b500ad0c1e17f8587129a0fe41e98e2b0592041c27f8beb063a2eb43e685db0d810c0e04284a524b2203c3da86af00ad0c0686f8021010a0bac17f894d05f20a743758301020e0c743e4884911a2182c4ce430180420bfc3058f67133a08a427f8d1285ff13344fd42eb8042002c1c84255804209520f8c89d12960bac823414190621f6c0a041938d2a064c37b81f08087084c02142bf87f2016a00ac7030016005415f42f58836016a04ccfbb01323ef409842e980160afa0f8c5c50cf607c431a8e63089d05162818144848f482c12340e1949a03820b0d32902c10b7617d9292859b07043d0421d89da0872165c56718c1091e2ac8550828f091c0a34229845249044ce42298c7608a2164c12f025603e429842b985f607ec74f82610c42210c16d87d7243e0f5215bc00b18550abe39d8b2c854b395c52d413ba2da1f0c64f87d71bc204ec6f941d38a0604247fd41278b1e049c0e94123824648da14ec123001600844874299871a195a091c3df02450a5e36e8ab28247048c14c82970536268214cc7931672451c57b829d14220a644f38085004229540b985b50e46161c58a8e0b0f02327c827856316a10a7682a8aa48533437c09140d98db6036214bc8e502450a064df810914e9080e0848202818f002c0638a4314f60d5456040e181c22942076c50501d901061c7804082033e9469240438d06171c7c3827303c60404009804284df09848a18d2484db1714324885504ad07960f282b6813b163c70a90c90c52144404e4259811e01aa12ac00b1275093e1c383b1068909061c6823985da25e2117c5c1188e0a544188833108e202c2ef86a320f906963408ec882b707ec6c84105927209844b240ff8f5614d2058c2e70161038e79d80b0817f0b1c2664069a47e24e2005c0210015010636d81a4801701a486f80e30082002c00380bf02b6010400586830426038c03481ed01fe182c18a80eb153e04bc206841f029a04143fe83770641056e020800b01c601a40f68b7a81c7038c02080690016001c136400b8082002c65983df02b60616457923282b709045a740e3808201a4631824f0db6084c00386830c160cd418a91970ca6095c07583f9226a483c0ad85bd0d96038c1178239131a26944c1868b0a02440c4c189a504721334293881f10c60612127cc630082002c910859e830b196c39d8185038d08e648589a6845f0bfc4d0410f8d061b6c63b40ed8b2a4212071c2c301da0a02034c0e300d20ac456740e380d2002c2134069a442010603484eb008101a602081c501c608bc3298069021d08be76880e3001622ba020c0e31da20c0a00bc099002e01043c5410586160412071ced104aa08e41278649045e038a127c239038a09541588ed1078a38d46ce83c3017e096432990df049d09662c485b68473095476886db04b21bfc11c80e30b8a086410383cd217a00a212cc259038a0954136c653021d09667688255056243e2127c49d1272249c09784cd049d093632984f51da6093212ac00b1da232cc30c424d9f260932127c08513ae000204fc09f1271093627a83a50d02105c5168c6881b319ec584409f92ee04bc266809f0c3e24ba034c6db0dfe42f47c988fd0472171406c80688487318c3808ecf159d03fe2038dfb14b2103444d40d981b20d3444d80ff067d0906527835b15a908be10c822e846f160c240844c8447088c2e58b68845f08e420287e322c2226a111c3730872190a104c1cf04ad04fe2e3813e834b16440d242039fae17920ecc1690f2106c650381091355002e768800a834305cc523416782e631f20a5cfd911a101b6054843080cb049420e91fc801732cc0054063a14605c2005c06d0016269c03683e900170714472800a801f07ec031400b9f920714659800f004201b42ec800b0f2602fc804810f0c6e451c86890df219a48dc0a583fd00ca033a0a5c5bf1e420434421884b1ace208437492490a4d043e37d8075021e059c3db84f309f60f0c11b82091de60b3412c411b83f61e72070ca5b0c722952005c075021e008437f814b0342046c1c5864d0362002c68f8419074e12ec91580e0817f02fc16e41c59da207120a3ca4b19e228f2096c6fb0259043e0a38164801f38d4873810f023e42a4007802123761c8c1a3830904660d720e2ccb3159d063618383bd1bf104c62c681311575046e3269290801f003c558822f159d003e00790a881b3) (q (ReplayFast.packedGroup 6 0xc1688e3511d5000e49282a90012248403d87df10ca000c48e9045119a1a2432783b120d1007615480091242045c6f78865003a22dc1c682d1052e23aa00ec2b504590026116819b1156002445b807900ee01ec18980a3003a0e0c46689110fba1f7c3d8880b0f0e231c705891511d6080c12f81e2803b002445b801d033622ac08b807900fa01dc39289ad0b0e23ec41788ea803b01dc03d86df0e321b7438e86db117a23ac48a82d10f66231a004c19b1156045c03b807b071a0c9c33f88eb05a21f7c00188cd013609cc00489ad0dbe0c845ad88bd03064a8c0848b5c8013238c455807900fa01dc47d8de1106e1e2470588bd003a00242de85c703ea24541fe8fea80070e340cd811700f201dc03d836112220db41b788bd07320bf436f88c5135a3684001818b07aa33f41498b9c85a3066c455811700f201f403b8787106a382c6f088bd11f61b7c4d642b580ee01ec704419ba1be045e03c807d00ee045c63188fb033623ac6f088370f120ad44668021076222f47058e8111550ad603e8079022e318c47d819b11d6378441b87e1122208b601088bc8337045c63188a511f601e403e807705a222f4051887d115608b40cd88790f0214143eb88f312221be481688cc845b08b408b8c6311f6229416880a310fa1b7403c807d00f60ad42b88c390ade13fc47985a50df2054482a872d04b647ac5fd42b598c6229416888bd106e1f84488916311990aa601080a2822f01e403b8021045a318c45e82a9119a24443ee87df0f62202c3c381171156382c0ce80a311d6041c38a82030dba160463b88b684070fe403e807700f6231c48a8fe50842238a08bc021117a0aa446689110fba218c40587b100ee01ec1018915118e37bc45b8921022e238c273892484070e3c01086db04050aa60108383073a415447982a911ce22aa154c8bd00f201dc05191b511d604246538e0a845b318c486420381463c4a100c5110a1a143c0a6804b005104b609683af011e1d44277412d831e00ac39a8021019a07ec005806f0e661c0c0968201063e1f244248e9f1c660ebc7bc8b430d2a0e12100c18f00561cd401080cd0e06041c08490ad0a721c8c5ba412d84061cd401080cd03f6063c015806f00160a0c2ec83f923920804119812d0695080e0c7802b0e6a008406681fb001601bc1168885056a1ccc01882a907f2080c20a90ac856b01bc00587110c3a1ad475642a9831e00c401080cd005601bc00582b5215a0e2c08482a8871726441c58b42856b0084066806f00160ad45d4850b020e030418f87c9085221247198b4285db160c79541799d021e4c1dd817880db01b406641ed8bae0bb40f641a1834228920f6c1ed07b90eb66198bd7093230d21afc08f114d05461ef8150829b009c33f85d504e20d7a095c14d02550e9e910815086bf0d7c33943a38cfe0fc21cdc3190199054637985d6829b0534010812f1da232cc2eb414d829a1c048d68451027103f637c85131da205b44478f6d205a1cb489981c9087a11044b58e291cde054424686690e3603f21c9c3fd20ea05c21bbc0c100661c0c199c0f1110a1f1418f820b8e66098a060c0c11c6a0262060c0c101321c0c399870d090a451c01881f500421e4c131820b1602274c4778b2911e22b9458e90ed021211c418f80810f862e4454c420b8f26157c58285050b722c5c381802104c61dfc02a8b1310de170c78d8a728183437c04cd0fd123609644538333076a0ccc1058099072613ba04cc58d070203042108681023e388c04c420b8666246c22a856106ee0d740fa8021019a1ccc341820b168e45fc45f8b431662170c534439388aa15843998a0d004211542b080cd12360ddc1ae81f51fce1f0c64f873305f201ac381918100c22d1c598850510f611c4829834a86f32774598890301010cce1bc833307260af2199c78f00420d7486f833287270964768864080db34941a5400d80da0032114c229133e26641c8c63f02450b8631c82e086ff0ff4837437786ee1bbc1b9437799520dce9378a8286d30d240198e9e86cf3a7c01081fb066d0d961b2896118c6259439b89591da2023a1b2c3650de225921b2c73312c50d8e164853886bb12b412b42d585f21daa065c00b09a501860658060821b1044086426d80163ed2058c26d01610b162c1916a84cb008c16a426383e2296a0ddc10902e640e46f341b58a062f6c8a7419384260cd412b41638016058a066d04718c6292a041c6950dee3dec0c9408188e205cc5468de71a4a06d43e487c30f96218c64f87d70f0e311c2b78df3033a1aec283850904c6099404180810cb6135c675403583f6170417d82611a463bdc85087c90f8600d43d888630fae231c145865d0cc2360c066819509360b1426881bb0ea90d6e8b18ace86b33a6c75c9138869b1ccc0f841af85da0e340d74241848209521a5c64518c62a8a1a3c737219d0d0e01588ae86831aac52d433f9d362cea13fc38d2211087e18f831d00160be44ab41d59bd2095a01fd181007e0cfc36e8f1f10fa20240ea8125043e38ec0be421f8dba3c7c43e867b03aa0494089841b029214c401386cd092220ec8f741d5871e18a404e883f215500fe20d833f0a72388c29880a905921b4436a8019043e011401f8c9b04ae078c390849103aa09fc1a089a5065207bc0828bb6868314c43668e1e867f) (ReplayFast.packedGroup 6 0x28406f848f00322f8c5ee827b050a2f7a00dc58721ee25cc00d8021007d006e0108037228e437c3c985870036003c19481ef12ee00144d2899d00d217047f58bab24320892007c037228e1e4c4c7897721be24bc87b8973134a003c2c38253133a17044d38151131a14142dd81230d1614a414a8fcd06c9006e2488027004a006c28787bc801f000c3c9898f228e25dc86f892f006e269487b897300420cdc4508983099a003c4ce824101020d9405187c700ed003e3c9898f1306140c86f8021099a451c4bb892f0b4200dc4d290f712e60cdc2e083fd02e20ea400788230c6e0d943e6830700ef06bc8e88956801f140c83f807d1119001687b8973001e0014083807700f6025c8a8407b804243dc4b9800f071a01dc3428005059e133203bc005001e43dc4b9803700420cdc03d88430fae01dc1b291d715620e6449784cd18fa10d40aa4077800a43dc4b9800f004201dc2668297053e3c5203bc07b1086327c4bb8005020e003c87b8973006e26942c59151016e3c5c1518169131e0fc48278982800b07d40108337000a01ec42687cd043d001604e836521ee25cc007838d006e2694002899d03ea008419b85890b2e0b8c4d38077025e087c3e4884909ea3a7c3568b5e80ef16241c680771c6d0276010833703ea0acc3e48849228e01ee002899d006e26940fa8e6107f2003c87b8973004225dc7b489830b0e08940228ab10591003e4d38021066e24e40028037134a26742e081f50b42003c10f87c910921ec41b38637060e02241b290df00f50226044826e80f707d40108337001e087c3e391470139003e01080051272267487b89730b4200dc4d28337114201ec49784cd0dba003c1b280ab228e1a1a007c00301a2003a03dc003020e16841c7915100f60d9415c80d1806a01f631b830680f743545fb8ed2800b07d487b89730db6269c03e810701a21f243e187c70f62202c3eb800506ca0e0c05180ab16f624e42f98105065601ea082c9771272041c01b8021125e0ca426680570e2a1acc0f784a0800b1b6c87b8973004200141c68683059e4404266400580420cdc17d8361006e269487b897312720414145922922720a3c16d8399032a001449740d1806e26944d381f50b42008419b8213127203441b28d2300160c1c4ab86370c9206cc09140d180420cdc03e86db03ea168487b8973015617bc1838ff7014e255a055d0f712e6008476f8b090b0e133203ec1f500420cdc03e87c7043d01f6109807c814743dc4b9838d0db61a0c4d6898f106200dc5bd829703de260c281905280fb20c436d81f5006e269487b8973004224e403e836507062dec4bb809d1612162c2f9807b00fe482472a816902fe133c4c78e8f131901ee87b89730f5e01ec148409d92ee24e43d790f712e6026c497407d80420cdc49c88610fb61ebc01b89a5134e07d487b897306c20bec14581c32272098489b82db02460e6414780050c920ca45c3812f0d5e2f8201bc021066e00dc4ce809d06ca028c03e81f50282133415987c3193e49544cb81170306066c06880ab131d05064d387391c6a265a068c0a3125e02741b2817300fa00dc4ce867b0b8e269c87b89730e72265c196814f08d643fc4c6407d806e26740689255132e00dc4ce81e307f2028c4978021066e02741b282fb1306133403e8173229e20740a0419b814600dc4ce802106521db417f4183822e028c01b899d0cf61b6c0108b7b0e4a0ca43b6858705fd045e87b8973014624bc04e8365006e267433d86db00420cdc1c68241064e26b44c1813b131d028e01b899d134e43dc0518972813b00dc4ce89a721ee25cc04e80a381b249a204ed0f712e600dc4ce89a70042093c36d867b1dbe0274194876d05fe161c934409d934e43dc4b98383006e26745bd92688137015c03dc2db1e2900de3a6807b12ae048c37585d90452008419b82f9006e269c04d80690296344c08384cd09fe1ce47b38996813743dc1ef897280f7269c87b897300420cdc0059217014e048c1b282fb0ed6488449c4037a1ee25cc1c791bb00420cdc03d836505f643dc4b9838f0bb2269c4ab803700d200bc4bb874d024608a4375814b0136041c04e8982806f1d3487b89730cfe0fc44c1895700f60d942ec89a70042048c11486eb013600dc4bb409b8b7e008419b82fb07fa338439c8503132e01f63c9898e80f743dc404897280f328d44d8808513dd01de2cb812f012e395200ec1c10e4e072a001c0030e6e00740fa809a803b01f40018077003a244c04780211176002c03c807b1dee029c465409b80fa000c03b801d1226023c01088bb0df6002c08b807924421d448b188b304b607ec5fc401d8006026c010807d117601dc0c1811711f21b6c03c807b1dee232c1c188bb00061cd40518907059e4404474801d1151060e0018021001601f4381818306ae098a0c1c07d1185045e001879300fa1cd448340b18042098a04dc1f5016101f6399800280ef000c39988d6803b01e403e8077105d000e631800311b61cec4924009923209cc187837d07820b32001cc63033622ac0048921124a000c45b801d11d608b403c807700f6382c3c287b110c63df4146401d833622ac00188b70012248408b801d122a1b6c154807900fa01dc03d85871bea3b7c45e88cd24521f743d8880b10c6080c14784a70cc1000e1548117071a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c406b80d9004e025c1ab807d14e503660f880c100661c0c1998599095102d6047812f04ae006c37b8013071e03642c5880916fa015407e80a99c363b4a012c08f0036008409f8025015202d40a080ea827f023c097825703ea006c37d86f70df21b340098021027e161c8b18153170a01540ab85f10a6e041c175837682af06240ab80c10066095c0fa870304720ccc083915b1135054e047812f0076095a09fc08f025e095c00d86f90026054c11c9163027e027c89b4153811e04bc12b801b049639fc2da41418042023c097825703ea006c37c86e10cf617bc01980c104721c4444287c5066e0b1c18f413f84ae07d43818021170a00cc06082c7066504be8a3801a804f07c41ab89bc80371b2c047802722c604bc1dc8727232a398c00d412fa2c6009c365813f011e004c12b803b07ea04bc1ed413f811e009c099c67b0d9640ea097c67b07c2092c2fd40278df600840ba802100261be437b86fb018200cc370871111061c0c39a8733208e0e14937802708aa4a0c59841178d0e21f207ec1a914f206b2047c08f11ca488407e408f86be0a8404782bc81fb1cd439988a7025a2832068c2f10fe9028e3fb81d680273b4404780130f26229a009c6db0042004c7689055111e05b44b580a304ae23040f2815281470104051405b804203040a040138026016c31b81950db6040c08b879300423b44011c0c104e9004e36d8195020603f408b80210b8e04bc12b80d10b063cac009813f0eb23b441698a890306008c5cd813302c104be0ca805b0be2171c81b405b8f26045c3818611025e08f402d85eb0066065407e819322c60cb42448139913601d409c41958cf600cc060868104ae17bc097c2b70f2604bc61541559d02075c1248220825f00840ba40fd832a1b6c07e81030be617bc020867b0432081c28c8793204a022e7e0808a81fb03f408b819b004204bc3c9870302a9066e08b879300421cd4823892b2159065608b82570e060084020812f0f26028c0aa8021058d060e13c827d004608da0aac30b029f1cd4181411786ba045c0108e230be621f41a741178412053c08b85f11c45053e2c086db1dbe17cc71141178446082408b82bb0412045c0dc8209040e10e470a414182ea00b6010802d01e1045e28686db020617cc77c41058dd2085a07fc7c522d903a60848e9481bf438c6318ab881b7104c21c85cb0bea18942fb40d181b6095a05ec8b9113902ee6918410815700841a64099813202ec05587370e661c0c0058acf00421bec3c981f1158e175c86f90e30376240205bc703016e2b3a04cc7350e6601bc381800b11ca03c412185a3120a026490b9221141a04b41a888a68177458c037870300162b3c07887a9016f38d424240ab8e6e1ccc548873511ca0d2a053d0cd0fda2c2a051d05501d1028636d823a8007000c1bc4035800600d2040c00301010276001840280ff0d2c39a80fa80fb04242a1831c80ef00840668b25215a11744ef407180e201dc6318b3c805b1cd444287c5005901de03b8021148a025c03e83b1070602740478a7d166a028412b81f500fe367458e880913b23f9c3e587cd104222246068b0505ea0b3c078867b018102865bd807e813b029c03ec07f0042291404b914700f9025e005835714f901f603e807f8e6a2cc203ec8e5011e2cd412b807d0fda2c7203eca9b004229140fa8d230f9a22243e5882100fa03c417a805b129e2c1203ec53b0182157c3468b0480ef1cdc56340718e6601c41ef8c6300ed017602e8c3680e301c4631873300ef1cec564407180e2318c8b180770e661d4403e407b8542001203bc0770ca61ccc5058a9d13b601ec04e80970f921ec4431807f013f081c329867b0b8e101c1968631043901fe39c8b3303ea282c54e8b3b226e098414581c3051e0b6c35786b3024601fc3bf8286813b194c7b981e916762ba4130808501722c1c8b687c90f62202c431828d03861acc0918b77250901ee329800b00f600fa04bc1f5040e0864159810702122c1c20d80fe80ef01dc3998b3680ef01dc047807d800a01ee150877a80ef3de4344916300161ccc5058a9d03f60bec6918cd10f92048c4319217067d01c663180210e66291a034c3870689004600887aa807f0a74002835700420cda01bd277140500b60668a5d0735009e399891e8037069412b40198aba41b418482fb01f5003e010801b1e92206464f881f1016127c27284a30fae218c00c8027031e3b4c016800f019900b67a48819193e36a440f880b0b4e127a007c4950a062d245a58ec320a63b440078123069629742e08edd03a22d0434d83990fde0014323848f227201c4356802d16e1009e00d8f491032327c6d4881f1016127c2728ca10032169c2dc850313be05cc82980fa80372cf400d886316763b0c091880b093e1394251807f092a07fc24786a70d5a43cc59b86470759006e40f8f490042291c16089db21be1dea00cc0210a3e2b3c72d8f490a06207c41188211016218c3e6849f09ca00641318b5505d2006c32d8689111e1ca459686fb214a2a3a00dc02104c61af418d8ed30549006672d8f49103e202c24f84e5094601fc4318503092a1a9c356873b15be41cc74e8185024607fc323848f0759003e761865b0ef2048a002c9e3006e0084002914721be1e4c0f7800f12720ca400d84cd025e027c17f80bb017a) (ReplayFast.packedGroup 6 0x1bbc36580190046006c39c80251681006e0168023003a006c00c803b00921bbc3cb86ef0dee048c31c86f90dc21b0c39c8acf164a0bb42808c91141d008e3778b1b0036006402786ef00462d2a027c03b0dde1bdc09185c316a9008e00e80190036012437780210df2008c59682a50a0236dc85240238d9a0b144b386ef01462b3a00ec6ef0df62b3200cc6ef0df62b3437786f70246008c37c8019215a2c945768b4b003a0b845a0401d8d960074329920e803b1bbc00c8b4b0df22c94856850100920be400d86f70246008c3618a0f003a2d2433d8acf02061c3c03b401d8b86426456788610386458c1a54019803a01240118019005a1bbc17c86f70246018439c8b4f0b7e0dfa00fcb4f13d6436422e40198dde2c2c011801d003e321c4118789103e202c00d80490dde1b0c00c867b004e040c1ef80611456019c94285b1033d006600e801f0dde1bdc09186e106b6014c00c401f87f2007402484070a021bbc37b81230df61b2c36780050e722b3c1c285c30ca640dc18a8075213209942fc8721142a1ebc26181f5103615cc16d869e803b1be4377811080371bbc37c801b0dde1bec56680710dc21bbc01186f70246012437c9009003e00742df82f90b2a001443b88270a9604dc03a816f103205740838e311615007600f86ef003a1ce458d401d80e2007c37790b30dde012400f82f9003a1be4804804f0b2a1bbc37b81230dc20e142e18dab08e20182029c5c30709013e3778049003e165417c86f920121bdc09180230df61b8433d8653080e40441fc82d71d66209430486011825007e02482f9003a1bbc37c90090dee048c01186e1215a2ccc576801f0b7e170c5a08b490dde19ec01186f90ca6465c2038dfb202207d404f80772162032200fc2f91d660fe41fe8b41080e2d2c5a4868b24ed007637786f92012012437b81230046008437d86e1003a016c02f801f00a642b45418b411666013c02a82f91032283c29281fb1fda0014083807715a201d444b401fa0122c0c53d8b1f164e0be47fc88751d661f0c40c883507f214940028107021201d44ea8591003e06ac063907b1411014e37786f70246007402d805f00921bec367805314ea29fc03e82fb14c2021c7188819193e34a40b488ad2469021e17d8a6121560a0203ec6ef0dee048c00e805b00be014c37d8a750df2402402486e110ea20847188005020e0a0403a859100f9017e2df85c31699014e02486ef003a1be480490a51056208484c886110620be402d86f70246008c37080710b2a34a42a4854b000a03bc2158053085a04dc02f407d803e2b3a02fc075092a012437786f70246008c370805f0c6e057c58d8b11163241143ce8a5f03ba07f404e405f80ea11941fc85231615016e3658024809f2c945418b3325062d2200ec6cb0cfa40ec027867d0dde1be480480490dee048c01186fb0dc21b2c02d8b4b151e2cb45a78b3d05f216fc2ca9099214a3acc6d58831104220ac1fc846b1a5238c42a5867102d2395c09b805f0039016e02786ef1635013e3778b0b0dde013c39c8c6a809f1bbc37c900900921bdc09180230df6013c099811c809f16fc038804f0e7201565419099214a20c44108525028a4912027c7391506283c17c811a80931bbc184403b8d9a23fa016c6ef1615008e3778acf0dde1be4011802d07be04a2016c6f90dde021c03a85a3004600b408a8021028e1bec05682f90dee048c0fd922f029500b637786f9010e009c03a8653005a1bbc37c86fb0042009c043807502aa0864052402d8df61be436585f70e4228da013c6ef159d008e37c90fc80370444635401794f62cb450482d5164d004e1318aa91a2e27aa001c08f0326000a006c7350735000e04780030046003420b865303210036011808f00060034009803b0082006c44786810db6105c81d86530da6005c3364023801a008c44784dd0fde3672011c4f7000500368b1803b011e000c02080131da2009c019800d03ea016a006c021001a008a013c08f004e171401d80030b12015401683b90b6d009e013808e804700cc0108022801b1a0419e81d5039e16340718421001900ee04785c7004f000c012c6812075000e00d808f0db6004c010825722c60094001867b0b8e0cb41f9832303ce083c5c24003800638d4001801b009200ec01385b9000500ee0598002804f009c447802d0776013c1ee4027811e458c012802d0fde095c0fa801306e200840488026805b006c396402591ca000e768808f007601f412b8219040e00948b1801b0db6004c01087ab00061b5c04b831108361c7c07b8536800700840ba82570bd600cc01081f50e0600b482380c11c0a1cd4399838500c2041c0018644812f00ec03e808f083640da01dc013011e095c8b1803b00361b6c010867b0b8e0cb45c28ed1064501f6047865304ae0864012916303ea00841d98703012d0096009808f04ae458c01d801b0db6008474083bb076e01f4012867b0b8e0cb41918b8480fb023c12b8219071e458c00d801303ae06fc12480fd0e3e01f41a9810b0346057203ec1d704961b6c01085f523c204e2012c01b22c6023c12b820704323a041db807d03ea1c0c0a78024812f00fc012407d8db6008443e858f0f5617cc2f4853701ee4432012c033004206f40788735110a03347508644803702d4012801b0df60a82013c0c10e66)) (q (ReplayFast.packedGroup 6 0x22600280739346008c0448e2500e210542c680590a62041c0c586cd00e61a04342867d005a28ac03380fb06120e14398817304c248a45fd87db0fbe1f1c3c382b3197207ec2d78c6480e73894011841500b2047c04881310b1a14c43668381012601cc6658fbb08fa1fd2049c0370122163402c8121004602247064091806e16344d18c77159d023e01b827e8047451c0114077800602bc8034023804619f403b402380f6105480e8022811b00dc3924089934610542c685310d9a40b456740878f0606740b980fa80fb170469287c90f620bec0fd8089211501ee8a381c480e710546c4807309ee06dc326846880ef21f4567406b8b0601c202fc03718b501761fe8b9f02e1016e763928480ab0284000405380322c6a027c639072100de029804f006e1c7402a8a3700a61c748dd405580ea013a029d243249d013e36c86dd00320012024c53f067100ee198906a8073403c4ff40378db21c6c2da8acf0d861c74363886d10d500b600183ae804f0c34335400984e60e2433f8027055a167417782110011009e1c4808d01260026004817b02ee0b32012c0cd1b060d2a00cc0030e060064567401d8cfa1a5c01c401b896204b48034019a1be0094037801d0006008400c890121c6227405b826a8033009404c888500de007400d8021000600643d4839716f602f2012c025005600da012c0250d26006a00ec0030e060084013401b8042000c3818027015600c40fa80030036026444287c5063e007408490e2803b000c480401b803a006c01080030f261c0c01d401d804a0074007875d1b3a15b41e080d2803b007400c802d0ada367401881f500061e4c00780bb0f9a222404c8891039216d41238c6d0e3e0cb2016c003004a026444290e3120203fc208401d8f260084001801d00de1c0c01d90e2803b000c00e8885090a03c200ec03103ea1f1405d4019a28e000c0108019003a063404c88850f8a002c01881f50176227200ec019013222143e2806f0016000c381802121c62274480826b22da03043d4810c803300ac0c98036801f007400c86fb0df21bbc016800f00421bbc868401d80421bbc105800f801e016c00e40278e660ba200ec6c30032003c0138003003a1e4c37d86f90092316c015826d009e157c39b8ac314ce03a44e2404f8056496a01bc73700061832007c037004e000c00780190df61b0c02791050685013e01b8049804e000c01086fb0dee22bc399873713fa25c400a833b15b100de0138003001e007400c879300421bbc37d86f90dc21b0c33d825703ea01248a0804f0e66104401b90ed05d2148c15f8598809f009c00186f9090901260138019000600743c980210dde1bec37c803b92021ccc39b848512e204241748e95158d00de41187cd1fce25c2013c00f004e37ec37780190f2600dc00780270cf61be4804801d00421bec36181f50426101c04f83f907ea45048b1825d00760a9414081b122520be41aa805c8077149c41187cd063e0c7417482f901c900de02d80278dde1bec01b8119006e007400c879300e21bbc37c90090dee048c00786fb0dc21b0c010914705f2436c30c85bf08f20ff431c81b5004e4414152403780321bbc37c86fb0059003e00c86ef0df6009400786f9005b0a6c0024023804a0012007c6fb004a008c00c87930dde1be480486f7003a0084370800f24ce0614012812300be1e4c31c803705f2338468983f907fa07ec0a1803b005a2bea01dc589004a08340024037804a0392007c6ef0df6009437b81230046017c00c87930df2402400e86e10d86003c05880370d0a312c26a8109151e3fec57040378dde1be437b86fb00321e4c0129009004602c4091805f004d003e377802104c6006437d80250dde1e4c37b81230046017c37c9009003a00843708b55169e2a3c5968b3d05d22bf406782f908e249dc0078a5f10ee36ac30280d4804f2d3c5478b2d15c23fb450a4025800601aa011c0190f26008437786fb0dee1be437086cb024640240118b5504c62a3c59e85c305f23fe43e18005004a2bf423886530536483c57082e9142a3fbc82c8288804b006437c83350499008e00c86ef0042008c0128027006e27bc09e9266806f006437786f90f26402437b81230df600dc19a89f2806f170c37082f90ece218c761846b0749009e377833514250096377802521ba1bbc012802307be284a012c6ef00321e4c01186f920121bdc09180210df61b84013802507be27ba012c0270d16170c3c9802505f21d9c43190451d86097459582c3006e01c2012c7930049009e3c98027005a009653f802514e100b62e182f90ece218c761873b038d009e0109266804700643c986ef0df2402437b812300421bec37086cf0046288452383410692170c0138a3508e20a544408169144a22b493340278b861e4c0108b7b0e7628c40208383136206845908a24804700643c986ef0df2402437b81230df61b840118a8b14fe1a2c0128a7116f6039437786f70246170c37d8041070626fc16e8a60804b1a2c2e18e9d08e221844328869106a1cec17d8a6d20a62982011c0190f261bbc37c90090dee048c37d86e10d9e0be40118025000a0a6c86e40258b861d9c39d8863208a3b0c0e1825d038e15cc10a402380321be4141824c803b006c37786fb00322c6c39d807b01bd006e00190e28033006400180268033) (ReplayFast.packedGroup 6 0x3c2c481870b650346631800480b7016c0ad40b5820e02ae00680ed0a6502663968e35001d023e035814d029d0166131814900b2028c098405980b2038c05680b5003605cc098808f0e3e161c04c800f0a0603c41a48ed1006e048c6cb8ed101561bac05680b505fa003c1c680d107b20e648f387db10d216fc8cb80b0806f07fc79880370de903c61c68263015a02d4238904f106620dc43187e11d86048c0ff80d107b20e641db91e70155023e05680b502e6038c131808f021e0d2405885c10236054407885290d1616ec091411b81c6026408d8503045d016602c813082ab0314038405984c601640a441538ace123a038c57700e1053e2bc8070829b1204038414b82fe01c2095c58500e103b62c0807081c315fc03840c58a2601c2023c04702550076062801c805f008401740ad870e02b40448130815b04c405680b101c6052c00c82630f2601c4076812301c21a2c35c8e35013102b6056812301db098c5c48148815b038c056800f04c640b40a440ad84c6052c00c868b0b861a0c1c381ed059e03c406680ed015a01c20a5c263049e052639d80bc828f07d44a08122807300e40154145a376018a0a1c6eb03a505060fd8d230f921f0c43187d7027f0bec1ac403385f60be4019413d8e521cb434488a282533f5c8a785e310461af47f040898d0a0222031c129159e175c010879321be36742da813900e21624281810507fa046439d811100c60e4c00c83ab009d04a6094884b10422b3c2eb80210f26437c6ce85b5027201c42c48503020a0ff40b881190e760442094cacf0bae1e4c44785b500e21a242c48105025204e435c826900320eac091413981be1cec0294129959e367486f85d70bb218dc2ee803d009e0464094403d8b6a162422b90bb1fe200f482d4119959e1e4c03885030042098c174812d01822234128810d077a00c2082c0d70e76036200fc1fb003e16fc08c88d100a616fc17d8313020a1f0c18e90df02590466374853b05f6210c3a187930231007e09e86e90a7607ec2ec828305f60c4c58585010f3a168c09c801e827b16fc0308b0b07fa0414421815a82732b3c2df82fb01760064585800f0a021d9c43488630fb60d6209bc471016d000e00192468073000c01c40b1800602c2043c003010d004e0018012802f000c00b40a78006029a00fc003003d019e001806680f3000c03c413380060aba098c003061104be0018280825b000c15241238006048a094c0032471049e0018a2a8243000c86c411d8006395a08dc00324bd033e00180ce8233000c80441158006269a088c0032251042e00190ca8207000c45a40ff8006242207ec00311b103ee0018b2c81ef000c59240f18006290a077c003152503ae0018ad081d3000c57040e5800629c2071c003146903760018ae681b3000c55640d780062bf206ac00315d9034e00189ce8193000c4ef40c1800627aa05ec003146102d60018a248157000c5104099800628f204bc00314d901be0018a1480cb000c507404d800627fa025c003169501160018aa88067000c530403180062a3a016c003139500ae00189ee8037000c4d840198006397456f838511ca0a84002c003000900561b88178801b143403840038006003445780190c1600b2008c23100e1003600a801b0e0602ac00c800d0daa00ac0378099110a21143e2804b006207d42f285e107f21af4032804d006600443d5804506320f4c7db404d805601bc04c8885108a02ac025803103ea178435e87c500420c641b4404b80560264442884500de006400680ab00360e542c78201016a012c2f283f9024e0da43198107009a0a8c0d6404b83ea0304064802b0132221442f8019001a143403886d50da21b3405e801b0b823a5c12e804b0f5608cc04b40c9801a006400d80ab04023ec2060cab1003502d600d83f10031013600686d50032013400d80ab040200ac04c8885108a01bc74f85e506d20fe43198737020e0f4c42c80659da200ae00c800d0156006c12c8201005500ce711814c801b02ac00d800d00620194558803280cb006c055800d00620e5400c825900ca19fc0a4814d04e20c144b38857054d00ce00c80ab001a00c42c7801b072a01bc04c8885108a027c00c8fb1005a3dfc76b400d83ea00cc00d8019074607d400c802b00de026444288450bca0fe4715802b00de026444288450bc21af43e28021001900ce010803304b2026444288450f8a02d205ec7330e6e02ac0018aaa81770e3c2c88092813b0274038401b8006005439b801a816f3d74038401580421ccc00a401b81ba27f400d81fb0e662a4417d8d2303c21f3456c888901321d3412c401b8c82008400d802b01322214037800b0bb202f205ac22b06d1006e05a85d90712006c39b858b01be2de404640b58a3e006201cc00b007102c630c8b4f0e7202d40028b410fda02c205acb4f0e7223945a040b1a1660a6c5a040af871e099c7408227001e0eec10240ad8d06402a02cc6850b120162052cc63014902ae0118018814b2afc3998ac081471e4c0384037806e0c8a04ac0370129027e01b9108813b00dc0814097806e07ca049c0371ac9024601b9100811300dc625407b806e3caa03bc037074101ce01b8fbe80b300dc63b402380463adc66340238042008c03d89a300ee0222011c68100e6008c20a858d0a6201641b186d11935))) (q (q (ReplayFast.packedGroup 6 0x1a34026c06501aa032404280030051012601b803d01a2002402481290191012609d868d215900f601080d1019900de0108149159e00dc0048361007a012433d85c701463dcc1f0832d05963b4a024c653007b002417d803c806f002417d836100420e5c5678037007b02c43a681230ed6029a01bc0430e81002601b800901460d6a004c0370012012406090df0079012601b8009007a458c39d90df005900f68558066801300dc7e48008804f1684567400980fe00840b0807f012e01fc5678e35004e0d5403f802105d204140048037010e02640c080850216141417c818f009a02c4014801908e2046409181ff0c92054c4eb8bcf0d421abc3568bd1177a039c5e44029801e00842e3867b0eda0152013c07f020a002401b8087000a02640c0810b0dda141417c80491d521f243e187cb1016327c3a18821032e325c2de801902d2009c09c914f02e200f2013d17b047e0f4c71580f9023e143c3d580290e42009a024c0490133042471a813880930be475487c30f961f3c41086ed1c6a026409c8399009232aa03fd163006f01fc068810c8013030c06d88150bae03745678009003200dc34180b1020a11c42e0802101c21a2432d813910c2219428183fd0d722074406907d02e21ab409640379f920e1c00c808d01be00dc43280ad0d120382056c47121e63a740588007800e048a01bc021015a00247e48387011a00dc06f81390a0620848a783f9062a033a01bc021025a00dc09740df81ae00dc07240c38506008433f80db015a0e1c12780df01861684034808c81bf19fc1278387059e2b3a06dc3df0219033e0b880b08187093c56740b980d601ea04bc0310e76025a026c313009a044406f809b83f601761fe831d1fae1f2c410805c810f021c8b18acf01d2005c0598063016216d45bd80ce811701ac0a684b6810f1ea48b18051802e1cec56780970b6a00de2c48036808f050400c403f816202840988325024d007e07a81db018604d200bc713002e03442eb40178a163fc400f815100461c4c010801708360c04946865301721a3490c871f01da014413281f50032022c209804701c601e406d8471007e2f02023c713003e041c023831f087200fa023c01f020e1c4c0a880230f8e2b3c093806100ce41540428086802f008400f81070e26054401180170a1602c402385311df203b403181270262018403381fb010a02843e487c70f62026c04340a18162049c09881fb00b60c7439c82f906e5016e058812104c63f7c0184047803e0fe438981230162041c0a8804680af048c05885bf0bc621343e6831d22c600ca023c063024e04c40ad81fb109a1f348b182b300fd007e38981510046142c7528e071c0a432405883f905ca048c2df812700ce04c4030808503f6016c84686b321ce045200bc01705623b442eb401780421bcc00b80b10e46051200bc6f30162018c00b8df7024a044c1d380232126102c2718116802f37dc6d684eb008d004e56783130252004c2e3867b0eda1a340b7800f0141004e00991630089004e03780b103f604a406080d71a461f243d8805705b60564060806f016207ec69187c90f62015c16d8fe304ba1f0c3eb82fb06c20c4c73f83db02fa0e64912836b0026048c0b48155002e02dc00f4129871e46ec094402f8042002c174802f025302bc002411b8b86048a077c68b023503ae344860b01c3003c39440d98dee048a05ec131068e034405e403d81620fe42034037804205840708021001e0be401b80b101de03ac00c80d901be11c42818119007a048a08cc5c31ca63b0a01ec2ab02220364016871f236217140038fe9014205da01bc10501c204e428185d900420aac1fe873b006e044400c914f20fe17044108637009e429401e80a481d71cec067c0210556035c060805305d2098c0968acf01c20f44281810d1f9200c412883f9019e0ff405840cf8e3e03bc00c8ebb0246170c0a14069801e00dc01080ef01620aac39d80c100a6012c174806f019e03840dd810d023201a201bc02101de02c4155871f01b203a40a580eb0b0e0384007811101be140c1fe8171103e21243378129024607ec9128429009a09cc01b414b8e7203a2077cacf0087161c0a581750e3e00842e382ab001e0284016811101b203bc021876d02ef187c0264175829605d4021810c82eb05b438f80210b8e0aac2c3800f01421db439d816f81ae030408e861f00dd05b60108160829700840a58161868e02f20a5c71f0042171c1558587001e02840a590e704a9032e01683550195052e07085870556052c0b0873b005905860708587027604e20a5c0c10276014a054c1cd015104ce3a68122805300a413b8a850cee138437a40a98b1602a48f7410b82660292053c73b009902461c4809080ef140c053810a80133f2400483b1159e00241e083bf0b16234a004c81500ee002439740dd81462b3a004c17504ba058405880090b82008405686890cba2184432883502de05a40a5816d00c6037414a873b0a0a03ea06ec0e5213603720b6c09701b249dc0b6416f871205bc1bd416da09e05b20bac38911b905be367872c8013002400c416d81be0544052416187121a0c048c0912155057e280852682bb053479841578e7203ea068c8e501a1053e00580d18542034208dcedd0245043e0e18018817f008486f8e35020e318c87380be81e3) (ReplayFast.packedGroup 6 0x402980150042098c008838d017205cc0cc865718f90046022802104c60bec00f812d001e030400b804b0002014c03780110032098400d8e3101f600940b98199245100960358155018a04f439683750b7a01ca00dc01100320114010800f00de098c17d801b103100460008053002e012c022801f01820084007812d00221a4c058401180de098c09082b30f921f0c3e58863193e1f5c3c38821027e38c42a38019002203ea00fc045000200542c8801f01620084007807b04c601bc05d82fb0032170401c401f8002010400a4017a28e000200ac001228e2b3a009c169011e0062006c10902bd00260a686650b8e19dc169806b0bf6022c25f8e6301223432003c0470161001600381548003000439c8004800f07643964005800a004c00c80090042098c17d800715620054037400580260064006800500a61404004802104c60bec00085a10a76168c00380c1023a1174718919303ea2064410800b0fae00c485285c10b8602c409183df236201bc39086572271004e006800500a600042d0802104c6001c0048013023a38c48c9882300161f341ef80a1004a00a2009c021000e098c1ef8012801b001c1ef80010b42003409880010e72005c0c7800905f6001406b811d00de014c042801f003200a404d80b0803f005c0378005031e047400482fb0042003c0038261003e3494159800b03ea00ac02d8027024500ae2e1813c804f07ac3b891b0803f001400780090f86006e3eb90392271005e00085a10e72019c00980170031004e00085a1005e004a00bc0010b42019c093800905f600561308007071e0024002800f05ee046c09e400d82ae0002002c001002e055c0068005000e1d445588266801b00042d08009002a0bec00685950a0a006c030873900ce049c012918902e6198c43d8ee3106200642d788290026002c01d80308037005400680070002165400482fb0b42019c14c8662801b0024003836101da006c1c6809f001a03b405585310816007c038402580c2019c0428126803700340768009002a0bec0028007000216840108127016a086c298809507f2106c058803f03f6431c31b8057003208d42174015800216840984007804e0006000804b002a034400340158002437c02540078002008417480e90096028c004826301820f4471a812c800300041ef8001006e2b3c00380b10e76005403180a4802b002400c80070162041439d80a30b82005486f85290059005600c868901dd001e08282d90032001c00480a308e23b0c43387e10b861a2c010873b00b200b40b38529073236740854001806e000456780a7002a006400480a3020a006c86f800b05f60084065805110f6042a00dc0090042028c39d80fd020a0bec00d802d10f6020408580170221006e15585b4802b00840a44001802a053c010801500120d840058035006e006406680d500ca29741b98261003600ac74080c9010a000414787af0f5a1f1c3eb885d056637cc32f800302d204da000c085003209841b081f5062e0f6c16d913b10260a345da80010f5a0cbc198885d175e2e5c32f865d048a36f407985bd0bf204dc950401b81aa00dc00c8009073244e43ee87b110c6070c09186f7003607d48d88721044e1d4c3f78e591f21006e130828f0516021416d81d7019100560128123002a0e3c17b4015806e00d400a80190012019401080cd1da20dcc00d826101fe03541b080c9010a010c03681010f921f0c1cc839f0f62218c3eb802b051e0a346f9865f03f207dc16f846f08da05aa021c021019a041c00180ed1c05009600d8037006a005400c800900ca008406682fb0d16170c1378e8d020e05a401280b7000500961c7812b034d006e01b8035002a006400480650042033413082fb01aa0d84238801b10c2219c3e387e11a4a348c6f98025020e07d40b48173073203241c7875106e600ac02181230b86046493b8077002e03da021d051236100ae344868b01b21caa00dc01908e2002413083610386313409186890dee3e4432487311f821a8460e40158012008400c80a3017e00ac130804301c6005400d80790ee61e143d88863051a1aa4626401580120d8400a40438012098405f80a306c20bec69281010f921f0c1cc88630fae070c1b7812302e641a43448c4d002a034a015c0bf01460024010802b2396040c0758d2508e21f243e1808110c6327c4d4865b071e162c35d857102d202a201ac009004200dc00c80b10086034406680ff00ca00d403e4043816200dc00c80090016010c09180d1009e0dcc0d98064808700840058037003202c42e0800906c21bdc0a780cd14ba00f6032803984c204f201bc037007a010c024800901a202c4051800b004200e43a6812302da0bec02881fb127e031a024c021007a437c02c83df0091010e01e804d008616d2026c037029e00f601b800b0042058c01e800500120d841ef80af00ca033452e80d5009a0154058404d804203340fd805d002e03dc282874d0f3a048a01ec00500120d841ef80af00ca00840668a5d01aa00f405881fb009a0176856800300b9013603a801702ca390405b403d80420334041804d002e0d4201bc037007a2b3a01bc03721be008402c8037007a0126059867f0506027c1678068807b0f7c01bc009006e00f417d80d100ca0124058876b0265012601b803d01a219ec024809d00ab)) (q (ReplayFast.packedGroup 3 0x59c3ed87df103a1e1c41a8527033a37841fc84e8800f00040788014800b00a4013801b06c2007c18980110002003c00b8067000601b403281bb0f921f0c3e5806b1092218c3eb8821000a03dc00683f9000e1c8401580b11f26002408781228057000417d918b06b2048c0ae8018800f000404680930d02001a014c015161603c40004027802a0e340138b0b01120002013c015071a007c000800f017202240dd8066803f004400a800121aa1d4401980270e720054000801f008202c405d80190b82017c007803c804f005400090d5003e009600d834a803f02ec0ef401b8e72004600a9163003e030402280170096) (q (ReplayFast.packedGroup 2 0xd84008801507be0194004801d0e5a00641cc91390fb61f743e3886301420c740e181468013006c0038005002a0f7c032801f0006003c000800b05f61cb43fa839905e639fc0be8009002600343ed401385f631f489c8012801b0c4c3e380a1063a07d417340098036007c0038003215a019c000807702e6) (ReplayFast.packedGroup 1 0x631800300460002001c003004202f2001c00322c60052001c003000e0092001c01b000a0c4c003801f0006003c000800b05f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31877 : (runProg 6 (evenMask 217) (s31877,get4 s31877 0) p31877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h80 h84 h92 h100 h108 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s31877 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z5265 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1732,(R Z7393 u108 108),Z1732,Z1732⟩,Z2616⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨(R Z1075 u69 69),(R Z5491 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1905,(R u126 Z2815 126)⟩,⟨⟨(R u65 Z430 65),Z4659,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5758 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2086 57),(R u121 Z3060 121)⟩,⟨⟨Z641,(R (R Z4865 u12 12) u120 120),Z641,Z641⟩,⟨(R Z1499 u125 125),Z6890,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2380 126),Z3451⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,Z5325,Z910,Z910⟩,⟨Z1755,(R Z7683 u108 108),Z1755,Z1755⟩,Z2655⟩,⟨⟨(R Z298 u69 69),(R Z4041 u12 12),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1118,(R Z5569 u120 120),Z1118,Z1118⟩,(R (R Z1948 u46 46) u54 54),(R u64 Z2883 64)⟩,⟨⟨Z482,Z4715,Z482,Z482⟩,⟨Z1322,Z5796,Z1322,Z1322⟩,Z2138,(R u126 Z3208 126)⟩,⟨⟨Z683,(R Z4896 u12 12),Z683,Z683⟩,⟨Z1574,Z6924,Z1574,Z1574⟩,Z2454,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1000 84),(R Z5387 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u100 Z1796 100),(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u71 Z330 71),(R Z4358 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5623,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1976,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z519,(R Z4788 u12 12),Z519,Z519⟩,⟨Z1381,Z5841,Z1381,Z1381⟩,Z2198,Z3318⟩,⟨⟨(R u7 Z723 7),(R Z4976 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1595 127),(R Z6995 u92 92),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u57 Z2512 57),Z3551⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3805,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1032,Z5429,Z1032,Z1032⟩,(R (R u100 Z1866 100) u108 108),(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z364 71),(R Z4543 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R Z5650 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u71 Z2019 71),Z3018⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),(R Z4820 u12 12),(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨Z1447,(R (R Z6310 u80 80) u92 92),Z1447,Z1447⟩,Z2248,Z3386⟩,⟨⟨(R u65 Z840 65),Z5042,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z7116,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2582 u54 54) u58 58),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,Z5283,Z895,Z895⟩,⟨(R u100 Z1739 100),(R Z7509 u111 111),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2629⟩,⟨⟨Z269,Z3864,Z269,Z269⟩,⟨Z1082,Z5501,Z1082,Z1082⟩,Z1914,Z2825⟩,⟨⟨Z459,Z4665,Z459,Z459⟩,⟨(R u121 Z1276 121),Z5768,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2102 57),(R u64 Z3088 64)⟩,⟨⟨(R Z649 u69 69),(R Z4872 u12 12),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 Z1536 126),Z6894,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2388 126),Z3458⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z938 u20 20),Z5345,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1763,(R (R Z7759 u92 92) u108 108),Z1763,Z1763⟩,Z2659⟩,⟨⟨(R u7 Z306 7),(R Z4111 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,(R Z5584 u120 120),Z1125,Z1125⟩,Z1952,(R u64 Z2887 64)⟩,⟨⟨Z486,(R Z4738 u12 12),Z486,Z486⟩,⟨Z1339,(R Z5811 u120 120),Z1339,Z1339⟩,(R (R Z2162 u46 46) u58 58),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z702 u80 80),(R Z4934 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1579 u63 63),(R (R Z6936 u80 80) u92 92),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2463,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z5400 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1808,(R u84 Z2696 84)⟩,⟨⟨Z334,Z4403,Z334,Z334⟩,⟨(R u71 Z1161 71),Z5630,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1986 7),(R u121 Z2953 121)⟩,⟨⟨Z526,(R Z4794 u12 12),Z526,Z526⟩,⟨Z1387,Z5848,Z1387,Z1387⟩,Z2210,Z3351⟩,⟨⟨(R u71 Z748 71),(R Z4988 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z7022,Z1606,Z1606⟩,(R u121 Z2541 121),Z3568⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3818,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1046,Z5438,Z1046,Z1046⟩,(R (R u100 Z1870 100) u108 108),Z2757⟩,⟨⟨(R Z386 u80 80),(R Z4579 u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u84 Z1209 84),Z5730,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2052 u36 36),(R u57 Z3032 57)⟩,⟨⟨Z599,(R Z4828 u12 12),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z6713,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2310,Z3422⟩,⟨⟨(R u65 Z849 65),(R Z5051 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z7135 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2593,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z5305,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1744,(R Z7628 u108 108),Z1744,Z1744⟩,Z2642⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5518 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z1922 u69 69),(R Z2850 u63 63)⟩,⟨⟨Z472,Z4679,Z472,Z472⟩,⟨Z1282,Z5777,Z1282,Z1282⟩,(R u121 Z2119 121),(R Z3095 u58 58)⟩,⟨⟨Z653,(R Z4884 u12 12),Z653,Z653⟩,⟨(R u126 Z1544 126),(R Z6898 u111 111),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2394 126),Z3473⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z5350,Z943,Z943⟩,⟨(R Z1787 u36 36),(R Z7833 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2663⟩,⟨⟨(R u7 Z315 7),Z4235,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5609,Z1129,Z1129⟩,Z1963,Z2897⟩,⟨⟨Z490,(R Z4774 u12 12),Z490,Z490⟩,⟨Z1347,(R Z5820 u120 120),Z1347,Z1347⟩,(R Z2183 u108 108),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u7 Z707 7),Z4950,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1583 127),Z6965,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u64 Z2474 64),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5406,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u100 Z1848 100),(R u84 Z2707 84)⟩,⟨⟨(R u7 Z339 7),Z4451,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5636,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u7 Z1993 7),(R u121 Z2961 121)⟩,⟨⟨Z540,(R Z4806 u12 12),Z540,Z540⟩,⟨(R Z1391 u92 92),Z5864,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2236 u108 108) u111 111),Z3357⟩,⟨⟨(R Z780 u12 12),(R Z5018 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u64 Z1616 64),Z7026,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u121 Z2548 121),Z3574⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3825,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1056,Z5462,Z1056,Z1056⟩,Z1879,(R Z2766 u125 125)⟩,⟨⟨Z410,(R Z4611 u120 120),Z410,Z410⟩,⟨Z1222,(R Z5740 u120 120),Z1222,Z1222⟩,Z2058,(R u121 Z3046 121)⟩,⟨⟨Z606,(R (R Z4835 u12 12) u120 120),Z606,Z606⟩,⟨Z1475,Z6872,Z1475,Z1475⟩,(R (R Z2320 u46 46) u61 61),Z3428⟩,⟨⟨(R u65 Z856 65),(R Z5219 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R (R Z7253 u92 92) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2602,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5320,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1751 100),(R Z7674 u108 108),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2648⟩,⟨⟨(R Z294 u69 69),(R Z3999 u12 12),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1107,(R Z5556 u120 120),Z1107,Z1107⟩,Z1928,(R u127 Z2866 127)⟩,⟨⟨Z478,(R Z4699 u120 120),Z478,Z478⟩,⟨(R (R Z1310 u30 30) u58 58),Z5784,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2126 121),(R u126 Z3204 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4889 u12 12),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z6911,Z1553,Z1553⟩,Z2423,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z5375,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1791,Z2667⟩,⟨⟨(R u71 Z320 71),Z4295,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5615,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1972,(R u57 Z2941 57)⟩,⟨⟨(R Z514 u12 12),(R Z4782 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1364,Z5830,Z1364,Z1364⟩,(R Z2188 u108 108),(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z716 7),Z4957,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1588 127),(R Z6978 u108 108),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R (R (R Z2505 u80 80) u108 108) u111 111) u128 128),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3797,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5413,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u100 Z1856 100),Z2738⟩,⟨⟨(R u7 Z343 7),Z4461,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z5644 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2007 71),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z545,(R Z4813 u12 12),Z545,Z545⟩,⟨Z1401,Z6030,Z1401,Z1401⟩,(R (R Z2240 u108 108) u111 111),Z3375⟩,⟨⟨Z811,(R Z5033 u120 120),Z811,Z811⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z7058 u92 92),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2560,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3837,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5478 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1898,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z422 65),(R Z4639 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5747 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2071,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z629,(R Z4859 u12 12),Z629,Z629⟩,⟨(R Z1495 u125 125),(R Z6886 u80 80),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2345 u111 111) u125 125),Z3445⟩,⟨⟨Z881,(R Z5232 u120 120),Z881,Z881⟩,⟨Z1712,(R Z7310 u92 92),Z1712,Z1712⟩,Z2610,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z5266,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1734 u36 36),(R (R Z7424 u80 80) u92 92),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2619⟩,⟨⟨Z265,Z3858,Z265,Z265⟩,⟨Z1076,Z5492,Z1076,Z1076⟩,Z1908,(R u126 Z2816 126)⟩,⟨⟨(R u65 Z431 65),(R Z4661 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5759,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2089 57),Z3071⟩,⟨⟨Z644,(R Z4866 u12 12),Z644,Z644⟩,⟨(R u126 Z1530 126),(R Z6891 u92 92),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2382 126),Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R Z5337 u120 120),Z915,Z915⟩,⟨Z1756,Z7725,Z1756,Z1756⟩,Z2656⟩,⟨⟨(R u7 Z302 7),(R Z4042 u12 12),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1121,Z5570,Z1121,Z1121⟩,(R (R Z1949 u46 46) u54 54),Z2884⟩,⟨⟨Z483,(R Z4722 u120 120),Z483,Z483⟩,⟨(R Z1336 u92 92),(R Z5799 u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R (R Z2157 u46 46) u58 58),(R u126 Z3209 126)⟩,⟨⟨(R Z699 u80 80),(R (R Z4898 u12 12) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1575 u63 63),Z6925,(R Z1575 u63 63),(R Z1575 u63 63)⟩,Z2459,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),Z5388,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u100 Z1797 100),(R (R Z2690 u20 20) u36 36)⟩,⟨⟨(R u71 Z331 71),(R Z4359 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5626,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1977,(R u121 Z2949 121)⟩,⟨⟨Z522,(R Z4790 u12 12),Z522,Z522⟩,⟨Z1384,(R Z5844 u120 120),Z1384,Z1384⟩,Z2200,Z3319⟩,⟨⟨(R u7 Z725 7),Z4982,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1597 127),(R (R Z6997 u92 92) u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u57 Z2518 57),Z3563⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3806,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1038,Z5434,Z1038,Z1038⟩,(R u100 Z1867 100),Z2748⟩,⟨⟨(R u71 Z366 71),Z4547,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),(R Z5714 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u71 Z2022 71),(R u57 Z3020 57)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4823 u12 12) u120 120),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1458,(R Z6362 u92 92),Z1458,Z1458⟩,Z2254,Z3388⟩,⟨⟨(R u65 Z843 65),(R Z5044 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z7122,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2585 u54 54) u58 58),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5290,Z897,Z897⟩,⟨(R u100 Z1740 100),(R (R Z7527 u92 92) u108 108),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2632⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5503 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z1919 u69 69),Z2826⟩,⟨⟨Z467,Z4666,Z467,Z467⟩,⟨(R u121 Z1277 121),(R Z5771 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2112 121),(R u64 Z3089 64)⟩,⟨⟨(R Z650 u69 69),(R (R Z4873 u12 12) u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1539 126),Z6895,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2390 126),Z3469⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨(R Z940 u20 20),Z5346,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,(R (R Z7764 u92 92) u108 108),Z1765,Z1765⟩,Z2660⟩,⟨⟨(R u7 Z309 7),Z4115,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1126,(R Z5605 u120 120),Z1126,Z1126⟩,Z1955,Z2888⟩,⟨⟨Z487,(R Z4744 u12 12),Z487,Z487⟩,⟨(R Z1340 u92 92),Z5812,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2169,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z703,Z4935,Z703,Z703⟩,⟨Z1580,Z6953,Z1580,Z1580⟩,(R u64 Z2464 64),Z3524⟩⟩,⟨⟨⟨Z87,Z3782,Z87,Z87⟩,⟨(R u84 Z1009 84),Z5401,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1817,(R u84 Z2701 84)⟩,⟨⟨(R u7 Z335 7),(R Z4411 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5632,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1987 7),(R u121 Z2955 121)⟩,⟨⟨Z529,(R (R Z4796 u12 12) u120 120),Z529,Z529⟩,⟨(R Z1388 u92 92),(R Z5850 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2212,Z3352⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4989,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1611,(R Z7023 u108 108),Z1611,Z1611⟩,(R u121 Z2542 121),Z3569⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3821,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1049,(R Z5440 u120 120),Z1049,Z1049⟩,Z1871,Z2758⟩,⟨⟨Z387,Z4583,Z387,Z387⟩,⟨(R u84 Z1213 84),(R Z5735 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2053 u36 36),(R u57 Z3033 57)⟩,⟨⟨Z602,(R Z4829 u12 12),Z602,Z602⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6775 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2316 u46 46) u61 61),Z3424⟩,⟨⟨(R u65 Z851 65),(R Z5054 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z7158,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5308,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,(R Z7630 u111 111),Z1746,Z1746⟩,Z2643⟩,⟨⟨Z290,Z3955,Z290,Z290⟩,⟨Z1103,Z5519,Z1103,Z1103⟩,(R Z1923 u69 69),(R Z2851 u63 63)⟩,⟨⟨Z473,(R Z4683 u120 120),Z473,Z473⟩,⟨Z1288,(R Z5780 u120 120),Z1288,Z1288⟩,(R u121 Z2121 121),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩,⟨⟨Z654,(R Z4885 u12 12),Z654,Z654⟩,⟨(R u126 Z1545 126),Z6899,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2396,Z3475⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R Z5370 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1788 u36 36),(R Z7838 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2664⟩,⟨⟨(R u7 Z316 7),(R Z4243 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5611,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1966,(R u64 Z2898 64)⟩,⟨⟨Z491,(R Z4775 u12 12),Z491,Z491⟩,⟨Z1349,Z5821,Z1349,Z1349⟩,(R Z2185 u108 108),(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z710 7),Z4952,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z6972 u92 92),Z1584,Z1584⟩,(R (R (R Z2501 u108 108) u111 111) u128 128),Z3533⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3793,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5409 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u100 Z1850 100),(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨(R u7 Z340 7),(R Z4457 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5638,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u7 Z1995 7),(R u121 Z2962 121)⟩,⟨⟨Z541,(R Z4807 u12 12),Z541,Z541⟩,⟨(R Z1392 u92 92),(R Z5866 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2237 u108 108) u111 111),Z3359⟩,⟨⟨(R Z781 u12 12),(R Z5026 u120 120),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1623,(R Z7028 u111 111),Z1623,Z1623⟩,(R u121 Z2550 121),Z3585⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3830,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1058,(R Z5470 u120 120),Z1058,Z1058⟩,Z1893,(R Z2767 u125 125)⟩,⟨⟨(R u65 Z415 65),Z4615,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),Z5741,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u100 Z2061 100),(R u121 Z3047 121)⟩,⟨⟨Z609,(R Z4836 u12 12),Z609,Z609⟩,⟨Z1484,(R Z6879 u108 108),Z1484,Z1484⟩,Z2330,Z3430⟩,⟨⟨Z859,Z5220,Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z7279 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2605,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z5321,Z907,Z907⟩,⟨(R u100 Z1752 100),(R Z7675 u111 111),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2649⟩,⟨⟨(R Z295 u69 69),(R Z4021 u12 12),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1112,(R Z5563 u120 120),Z1112,Z1112⟩,Z1931,(R u127 Z2868 127)⟩,⟨⟨Z479,Z4702,Z479,Z479⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5786 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2128 121),(R u126 Z3205 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4891 u12 12) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,Z6919,Z1554,Z1554⟩,(R Z2425 u63 63),Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5379 u120 120),Z969,Z969⟩,(R u100 Z1792 100),Z2668⟩,⟨⟨(R u71 Z321 71),(R Z4303 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5617,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z1973,(R u57 Z2945 57)⟩,⟨⟨(R Z515 u12 12),(R Z4784 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1365,Z5833,Z1365,Z1365⟩,Z2189,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 Z719 7),Z4959,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1589 127),(R Z6979 u111 111),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3799,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5415 u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u100 Z1857 100),(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z344 7),Z4463,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5645,Z1182,Z1182⟩,(R u71 Z2010 71),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z574,(R Z4816 u12 12),Z574,Z574⟩,⟨Z1407,Z6054,Z1407,Z1407⟩,(R Z2241 u111 111),Z3382⟩,⟨⟨(R u1 Z814 1),Z5034,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z7072 u80 80) u92 92),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,Z2563,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3839,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u69 69),Z5479,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1899,(R u126 Z2803 126)⟩,⟨⟨(R u65 Z424 65),Z4643,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5748,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 Z2074 100),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z631,(R Z4861 u12 12),Z631,Z631⟩,⟨(R Z1496 u125 125),Z6887,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2346 u125 125),Z3446⟩,⟨⟨Z882,Z5240,Z882,Z882⟩,⟨Z1718,(R Z7339 u108 108),Z1718,Z1718⟩,Z2611,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R Z5274 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1735 u36 36),(R (R (R Z7449 u80 80) u92 92) u108 108),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2620⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨Z1077,(R Z5496 u120 120),Z1077,Z1077⟩,Z1909,(R u126 Z2818 126)⟩,⟨⟨Z436,(R Z4662 u120 120),Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z5765 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2095 57),(R u64 Z3076 64)⟩,⟨⟨(R Z646 u69 69),(R Z4869 u12 12),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 Z1533 126),Z6892,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2384 126),Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5338,Z917,Z917⟩,⟨Z1757,(R (R Z7744 u92 92) u108 108),Z1757,Z1757⟩,Z2657⟩,⟨⟨(R u7 Z304 7),(R Z4043 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1123,Z5579,Z1123,Z1123⟩,(R (R Z1950 u46 46) u54 54),Z2885⟩,⟨⟨Z484,(R Z4723 u120 120),Z484,Z484⟩,⟨(R Z1337 u92 92),Z5800,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R (R Z2159 u46 46) u58 58),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R Z700 u80 80),(R Z4899 u12 12),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1576 u63 63),Z6926,(R Z1576 u63 63),(R Z1576 u63 63)⟩,Z2461,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1003 84),(R Z5394 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u100 Z1799 100),(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u71 Z332 71),Z4363,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5628,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1981 7),(R u121 Z2951 121)⟩,⟨⟨Z523,(R Z4792 u12 12),Z523,Z523⟩,⟨Z1385,Z5845,Z1385,Z1385⟩,Z2206,Z3322⟩,⟨⟨(R u71 Z742 71),Z4985,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1598 127),(R Z6999 u92 92),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2535 121),Z3564⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3808,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1041,Z5436,Z1041,Z1041⟩,(R (R u100 Z1868 100) u108 108),Z2749⟩,⟨⟨(R u71 Z367 71),Z4563,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),(R Z5722 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2030,(R u57 Z3021 57)⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),(R Z4824 u12 12),(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨Z1461,(R (R Z6558 u92 92) u111 111),Z1461,Z1461⟩,(R (R Z2267 u12 12) u36 36),Z3390⟩,⟨⟨(R u65 Z845 65),(R Z5048 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z7126,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2586 u54 54) u58 58),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R Z5295 u120 120),Z899,Z899⟩,⟨(R u100 Z1741 100),(R Z7554 u111 111),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2633⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z5504,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z1920 u69 69),Z2828⟩,⟨⟨Z469,Z4667,Z469,Z469⟩,⟨(R u121 Z1279 121),Z5772,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2115 121),(R u64 Z3090 64)⟩,⟨⟨(R Z651 u69 69),(R Z4874 u12 12),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 Z1541 126),Z6896,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2391 126),Z3471⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z5347,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1779,(R Z7792 u108 108),Z1779,Z1779⟩,Z2661⟩,⟨⟨(R u7 Z310 7),Z4227,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1127,Z5606,Z1127,Z1127⟩,Z1957,(R u64 Z2895 64)⟩,⟨⟨Z488,(R (R Z4748 u12 12) u120 120),Z488,Z488⟩,⟨Z1341,(R Z5814 u120 120),Z1341,Z1341⟩,Z2171,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z704 u80 80),Z4937,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1581,Z6957,Z1581,Z1581⟩,Z2472,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1012 84),Z5403,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u100 Z1845 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨⟨(R u7 Z337 7),Z4415,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5634,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1990 7),(R u121 Z2956 121)⟩,⟨⟨Z535,(R Z4797 u12 12),Z535,Z535⟩,⟨(R Z1389 u92 92),Z5858,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2230,Z3353⟩,⟨⟨Z773,(R Z5009 u120 120),Z773,Z773⟩,⟨Z1612,(R Z7024 u111 111),Z1612,Z1612⟩,(R u121 Z2544 121),Z3570⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3823,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1051,Z5441,Z1051,Z1051⟩,Z1874,Z2761⟩,⟨⟨(R u1 Z389 1),Z4603,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z5736,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2055 u36 36),(R u57 Z3034 57)⟩,⟨⟨Z603,(R Z4832 u12 12),Z603,Z603⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6819 u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2318 u46 46) u61 61),Z3425⟩,⟨⟨(R u65 Z853 65),(R Z5205 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z7163 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2598,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5310 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1749 100),Z7637,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2645⟩,⟨⟨Z291,(R Z3990 u12 12),Z291,Z291⟩,⟨Z1104,Z5540,Z1104,Z1104⟩,Z1924,(R u127 Z2862 127)⟩,⟨⟨Z476,Z4687,Z476,Z476⟩,⟨Z1290,Z5781,Z1290,Z1290⟩,(R u121 Z2123 121),(R (R Z3121 u92 92) u108 108)⟩,⟨⟨Z657,(R (R Z4886 u12 12) u120 120),Z657,Z657⟩,⟨(R u126 Z1546 126),Z6900,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2402,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z5371,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1789 u36 36),(R Z7844 u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2665⟩,⟨⟨(R u7 Z317 7),Z4245,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5613,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1969,(R u57 Z2939 57)⟩,⟨⟨Z492,(R Z4777 u12 12),Z492,Z492⟩,⟨Z1358,(R Z5825 u120 120),Z1358,Z1358⟩,(R Z2186 u108 108),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z713 7),Z4953,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z6973,Z1585,Z1585⟩,(R (R (R (R Z2503 u80 80) u108 108) u111 111) u128 128),Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3794,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1019 84),Z5410,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u100 Z1851 100),Z2719⟩,⟨⟨(R u7 Z341 7),(R Z4458 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5640 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u7 Z1996 7),(R u121 Z2963 121)⟩,⟨⟨Z543,(R (R Z4810 u12 12) u120 120),Z543,Z543⟩,⟨Z1395,(R Z5869 u120 120),Z1395,Z1395⟩,(R (R Z2238 u108 108) u111 111),Z3372⟩,⟨⟨(R Z783 u12 12),Z5027,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1654 u92 92) u128 128),Z7029,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,(R u121 Z2551 121),Z3586⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3833,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1060,Z5471,Z1060,Z1060⟩,Z1894,(R Z2769 u125 125)⟩,⟨⟨(R u65 Z418 65),Z4623,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),(R Z5744 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u100 Z2067 100),(R u121 Z3048 121)⟩,⟨⟨Z625,(R (R Z4856 u12 12) u120 120),Z625,Z625⟩,⟨Z1485,Z6884,Z1485,Z1485⟩,(R (R Z2342 u111 111) u125 125),Z3441⟩,⟨⟨Z864,Z5230,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z7288 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2607,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5322,Z908,Z908⟩,⟨(R u100 Z1753 100),Z7676,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2651⟩,⟨⟨(R Z296 u69 69),(R Z4023 u12 12),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,Z5564,Z1114,Z1114⟩,Z1937,(R u127 Z2869 127)⟩,⟨⟨Z480,Z4703,Z480,Z480⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5793 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2131,(R u126 Z3206 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4892 u12 12),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1556,Z6920,Z1556,Z1556⟩,(R Z2426 u63 63),Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),Z5380,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u100 Z1793 100),Z2671⟩,⟨⟨(R u71 Z322 71),Z4307,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5619,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1974,(R u57 Z2946 57)⟩,⟨⟨(R Z517 u12 12),(R Z4785 u12 12),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1378,(R Z5835 u120 120),Z1378,Z1378⟩,Z2194,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z720 7),(R Z4963 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1592 127),Z6986,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2507,Z3548⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,⟨Z1023,Z5424,Z1023,Z1023⟩,(R u100 Z1863 100),(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z361 71),Z4531,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R Z5647 u120 120),Z1197,Z1197⟩,(R u71 Z2013 71),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4817 u12 12),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R Z1415 u12 12) u20 20),Z6122,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,Z2243,Z3384⟩,⟨⟨(R u1 Z817 1),(R Z5039 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z7089,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,Z2576,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u69 69),(R Z5485 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1900,(R u126 Z2806 126)⟩,⟨⟨(R u65 Z427 65),Z4651,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5750 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2080 u120 120),(R u121 Z3058 121)⟩,⟨⟨Z632,(R Z4862 u12 12),Z632,Z632⟩,⟨(R Z1497 u125 125),Z6888,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2347 u111 111) u125 125),Z3447⟩,⟨⟨Z884,(R Z5244 u120 120),Z884,Z884⟩,⟨Z1729,(R (R Z7358 u92 92) u108 108),Z1729,Z1729⟩,Z2612,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z5275,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1738 u36 36),(R (R Z7484 u80 80) u108 108),(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2623⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨Z1079,(R Z5500 u120 120),Z1079,Z1079⟩,Z1911,(R Z2821 u120 120)⟩,⟨⟨Z440,(R Z4663 u120 120),Z440,Z440⟩,⟨(R u121 Z1274 121),Z5766,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2100 57),(R u64 Z3078 64)⟩,⟨⟨(R Z647 u69 69),(R Z4870 u12 12),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u126 Z1535 126),Z6893,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2386 126),Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z5343,Z935,Z935⟩,⟨Z1758,(R (R Z7755 u92 92) u108 108),Z1758,Z1758⟩,Z2658⟩,⟨⟨(R u7 Z305 7),Z4103,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1124,Z5582,Z1124,Z1124⟩,Z1951,(R u64 Z2886 64)⟩,⟨⟨Z485,(R Z4735 u12 12),Z485,Z485⟩,⟨(R Z1338 u92 92),Z5805,(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R (R Z2161 u46 46) u58 58),(R u127 Z3255 127)⟩,⟨⟨(R Z701 u80 80),(R (R Z4901 u12 12) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1578 u63 63),Z6931,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u64 Z2462 64),Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1006 84),Z5395,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z1805,(R u100 Z2695 100)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4399,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),(R Z5629 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1984 7),(R u121 Z2952 121)⟩,⟨⟨Z525,(R Z4793 u12 12),Z525,Z525⟩,⟨Z1386,(R Z5847 u120 120),Z1386,Z1386⟩,Z2207,Z3326⟩,⟨⟨(R u71 Z745 71),Z4987,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,Z7003,Z1600,Z1600⟩,(R u121 Z2538 121),Z3566⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3809,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1044,Z5437,Z1044,Z1044⟩,(R (R u100 Z1869 100) u108 108),Z2755⟩,⟨⟨(R u71 Z370 71),Z4571,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1208 u20 20),Z5723,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2044,(R u57 Z3022 57)⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),(R Z4827 u12 12),(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨Z1464,(R Z6562 u92 92),Z1464,Z1464⟩,Z2295,Z3410⟩,⟨⟨(R u65 Z847 65),Z5049,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R (R Z7133 u92 92) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2590,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,(R Z7619 u108 108),Z1743,Z1743⟩,Z2635⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5506 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z1921 u69 69),(R Z2849 u63 63)⟩,⟨⟨Z470,Z4675,Z470,Z470⟩,⟨(R u121 Z1280 121),(R Z5776 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2117 121),Z3091⟩,⟨⟨Z652,(R Z4881 u12 12),Z652,Z652⟩,⟨(R u126 Z1542 126),(R Z6897 u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2393 126),Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5349 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1782,(R Z7819 u108 108),Z1782,Z1782⟩,Z2662⟩,⟨⟨(R u7 Z314 7),Z4231,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,Z5608,Z1128,Z1128⟩,Z1960,(R u64 Z2896 64)⟩,⟨⟨Z489,(R Z4749 u12 12),Z489,Z489⟩,⟨Z1346,Z5818,Z1346,Z1346⟩,Z2180,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z705,(R Z4949 u120 120),Z705,Z705⟩,⟨Z1582,Z6959,Z1582,Z1582⟩,(R u64 Z2473 64),Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5405 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u100 Z1847 100),(R u100 Z2706 100)⟩,⟨⟨(R u7 Z338 7),Z4447,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5635 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1992 7),(R u121 Z2957 121)⟩,⟨⟨Z538,(R Z4800 u12 12),Z538,Z538⟩,⟨(R Z1390 u92 92),(R Z5860 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2235,Z3355⟩,⟨⟨(R Z779 u12 12),Z5010,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1614,Z7025,Z1614,Z1614⟩,(R u121 Z2547 121),Z3572⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3824,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1054,(R Z5461 u120 120),Z1054,Z1054⟩,Z1877,Z2764⟩,⟨⟨(R u1 Z398 1),(R Z4609 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z5738,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u100 Z2057 100),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z605,(R Z4833 u12 12),Z605,Z605⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6844 u92 92) u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2319 u46 46) u61 61),Z3427⟩,⟨⟨(R u65 Z854 65),Z5206,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z7165,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2599,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5318,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1750 100),(R (R Z7648 u92 92) u108 108),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2646⟩,⟨⟨Z293,(R Z3997 u12 12),Z293,Z293⟩,⟨Z1106,(R Z5548 u120 120),Z1106,Z1106⟩,Z1925,(R u127 Z2865 127)⟩,⟨⟨Z477,Z4695,Z477,Z477⟩,⟨Z1302,(R Z5783 u120 120),Z1302,Z1302⟩,(R u121 Z2125 121),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,⟨⟨Z663,(R Z4887 u12 12),Z663,Z663⟩,⟨Z1547,Z6905,Z1547,Z1547⟩,(R Z2422 u63 63),Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),Z5373,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1790 u36 36),Z2666⟩,⟨⟨(R u71 Z319 71),Z4247,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5614 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1971,(R u57 Z2940 57)⟩,⟨⟨Z493,(R (R Z4781 u12 12) u120 120),Z493,Z493⟩,⟨Z1363,Z5826,Z1363,Z1363⟩,Z2187,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1586 127),Z6976,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R (R Z2504 u80 80) u111 111) u128 128),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3795,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5412 u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u100 Z1854 100),Z2735⟩,⟨⟨(R u7 Z342 7),(R Z4459 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5641,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u7 Z1997 7),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z544,(R Z4811 u12 12),Z544,Z544⟩,⟨Z1398,(R Z5990 u92 92),Z1398,Z1398⟩,(R Z2239 u108 108),Z3373⟩,⟨⟨(R Z784 u12 12),Z5031,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z7032 u108 108),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,Z2556,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5476,Z1067,Z1067⟩,Z1897,(R Z2770 u125 125)⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5745,Z1235,Z1235⟩,(R u100 Z2069 100),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z628,(R Z4857 u12 12),Z628,Z628⟩,⟨Z1487,Z6885,Z1487,Z1487⟩,(R (R Z2344 u111 111) u125 125),Z3443⟩,⟨⟨Z869,Z5231,Z869,Z869⟩,⟨Z1706,(R (R Z7297 u80 80) u92 92),Z1706,Z1706⟩,Z2608,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5324 u120 120),Z909,Z909⟩,⟨(R u100 Z1754 100),Z7680,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2652⟩,⟨⟨(R Z297 u69 69),(R (R Z4038 u12 12) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1115,Z5567,Z1115,Z1115⟩,(R (R Z1945 u46 46) u54 54),(R Z2874 u120 120)⟩,⟨⟨Z481,(R Z4711 u120 120),Z481,Z481⟩,⟨(R (R Z1314 u30 30) u58 58),Z5794,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2136,(R u126 Z3207 126)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4895 u12 12) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1564,(R Z6922 u92 92),Z1564,Z1564⟩,(R Z2427 u63 63),Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z5383,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u100 Z1794 100),Z2677⟩,⟨⟨(R u71 Z329 71),Z4350,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5622 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z1975,(R u57 Z2947 57)⟩,⟨⟨(R Z518 u12 12),(R Z4786 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1379,(R Z5840 u120 120),Z1379,Z1379⟩,Z2196,Z3317⟩,⟨⟨(R u7 Z722 7),Z4964,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1594 127),Z6987,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u57 Z2509 57),Z3550⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3803,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1027,(R Z5428 u120 120),Z1027,Z1027⟩,(R (R u100 Z1865 100) u108 108),(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z363 71),Z4535,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,Z5648,Z1198,Z1198⟩,(R u71 Z2016 71),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4819 u12 12),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1419 u12 12) u20 20),Z6150,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,Z2245,Z3385⟩,⟨⟨(R u1 Z823 1),Z5040,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z7112,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2581 u54 54) u58 58),Z3595⟩⟩,⟨⟨⟨Z247,Z3841,Z247,Z247⟩,⟨(R Z1074 u69 69),Z5486,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z1903,(R u126 Z2807 126)⟩,⟨⟨(R u65 Z428 65),Z4655,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5755,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2083,(R u121 Z3059 121)⟩,⟨⟨Z635,(R Z4864 u12 12),Z635,Z635⟩,⟨(R Z1498 u125 125),Z6889,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2377 126),Z3449⟩,⟨⟨(R Z885 u20 20),Z5245,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1731,(R Z7384 u108 108),Z1731,Z1731⟩,Z2613,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31877 ok31877)
