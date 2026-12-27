import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s19985 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 105565330604086) (lf 548869) (lf 548869)) (node (lf 16040452263) (lf 9150666050922397696102) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 8781541999571487998020) (lf 48934106603593) (lf 48934106603593)) (lf 3293511)) (node (node (lf 95118293082253) (lf 136354743648356) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711688377) (lf 7010501415318493364236) (lf 16711688377) (lf 16711688377)) (lf 129757741613220) (lf 136348502523928)) (node (node (lf 100065692762246) (lf 8633977048683239768122) (lf 100065692762246) (lf 100065692762246)) (node (lf 125908377182341) (lf 855766399552307222) (lf 125908377182341) (lf 125908377182341)) (lf 16175194343) (lf 109960223178824)) (node (node (lf 11611185315) (lf 8855392028460266979400) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920104516) (lf 7969759141945038684196) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1933532) (lf 954873077803057176))) (node (node (node (lf 1335443) (lf 131953878499386) (lf 1335443) (lf 1335443)) (node (lf 1080961229026328720) (lf 693629116385280008) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 190221619183690) (lf 3424599)) (node (node (lf 1433739) (lf 7822320301741961707564) (lf 1433739) (lf 1433739)) (node (lf 1564735) (lf 828739304229896204) (lf 1564735) (lf 1564735)) (lf 1108012517094375590) (lf 13422878792)) (node (node (lf 102814874558611) (lf 8855473085556978401338) (lf 102814874558611) (lf 102814874558611)) (node (lf 126457193447558) (lf 1071939182069088278) (lf 126457193447558) (lf 126457193447558)) (lf 132507192107185) (lf 1080980468130512980)) (node (node (lf 1400875) (lf 8634112164368642523208) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 792726999885283370) (lf 5436465227) (lf 5436465227)) (lf 3178765) (lf 136347495612440))) (node (node (node (lf 1613957) (lf 125357748158536) (lf 1613957) (lf 1613957)) (node (lf 1515685) (lf 882780300735184904) (lf 1515685) (lf 1515685)) (lf 1712289) (lf 3178857)) (node (node (lf 10805715081) (lf 9150449851752004452406) (lf 10805715081) (lf 10805715081)) (node (lf 106115691323553) (lf 7969687076654419230742) (lf 106115691323553) (lf 106115691323553)) (lf 1630363545429098570) (lf 16107266160)) (node (node (lf 990879889489084556) (lf 9150503900445091135552) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166948361) (lf 7969903251635556663322) (lf 48933166948361) (lf 48933166948361)) (lf 2023603) (lf 12482723864)) (node (node (lf 26941055131685) (lf 9150666036628746534988) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 7969885249331675054128) (lf 132505178579089) (lf 132505178579089)) (lf 3391773) (lf 9150404801462079504412))) (node (node (node (lf 900799099506311300) (lf 128657088397396) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7010591510958326464662) (lf 7674521151578461880332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15504007331) (lf 3375481)) (node (node (lf 12013756563) (lf 1116992771199778870) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 7453250300183650320406) (lf 15235375299) (lf 15235375299)) (lf 15906726117) (lf 864793392365174842)) (node (node (lf 12953329809) (lf 9150620994035402981440) (lf 12953329809) (lf 12953329809)) (node (lf 972888033719779464) (lf 7674728328156437577760) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023607) (lf 954863182198259736)) (node (node (lf 1062946280693858444) (lf 136347495645270) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 7969885253729721565240) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3359031) (lf 8855464061865049227292)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (node (lf 11215908654132681342992) (lf 7674476113383164837896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106505241) (lf 7969930296323065118788) (lf 48934106505241) (lf 48934106505241)) (lf 3178833)) (node (node (lf 112711552966797) (lf 131957099724906) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 7453250294686092181516) (lf 34638576050203) (lf 34638576050203)) (lf 65428391780423) (lf 819740903416971292)) (node (node (lf 31338296188951) (lf 8633995063081749282874) (lf 31338296188951) (lf 31338296188951)) (node (lf 8412670170696942895236) (lf 882787997316579350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911023) (lf 1053952273296474184)) (node (node (lf 15369347237) (lf 1035937872303800392) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871749) (lf 792723701350400036) (lf 130305886871749) (lf 130305886871749)) (lf 1958079) (lf 1035937872303685656))) (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 7969732104954111623176) (lf 3959873587) (lf 3959873587)) (lf 1558295504352788506) (lf 3391835)) (node (node (lf 2214731789) (lf 8486403088396713525292) (lf 2214731789) (lf 2214731789)) (node (lf 12953575611) (lf 8781541968785162420236) (lf 12953575611) (lf 12953575611)) (lf 66527500755045) (lf 14228185172)) (node (node (lf 102264984453258) (lf 7527172407557188288576) (lf 102264984453258) (lf 102264984453258)) (node (lf 57729259987013) (lf 8781370839695903424538) (lf 57729259987013) (lf 57729259987013)) (lf 132507124990128) (lf 131950724382810)) (node (node (lf 96218878664867) (lf 9150639012831959007304) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 882798992432857130) (lf 7449731147) (lf 7449731147)) (lf 3162383) (lf 1080992560946429976))) (node (node (node (lf 319495) (lf 136352864600136) (lf 319495) (lf 319495)) (node (lf 34638441930775) (lf 7674755336560062316552) (lf 34638441930775) (lf 34638441930775)) (lf 14564335777) (lf 3506539)) (node (node (lf 14027071633) (lf 8412616117599299239990) (lf 14027071633) (lf 14027071633)) (node (lf 106115624206496) (lf 6789122477532624715798) (lf 106115624206496) (lf 106115624206496)) (lf 131407546245323) (lf 864785695783780396)) (node (node (lf 2080595991) (lf 9150539929242110165056) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874249) (lf 972862188887408666) (lf 57729796874249) (lf 57729796874249)) (lf 135255098540210) (lf 14227767320)) (node (node (lf 1351106279510458404) (lf 1080980466318360660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948497) (lf 909823888732012592) (lf 16174948497) (lf 16174948497)) (lf 3211553) (lf 9150449837458353291292))) (node (node (node (lf 106507) (lf 15301640278) (lf 106507) (lf 106507)) (node (lf 9076653869361651826838) (lf 6125012663782550487052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 3219847)) (node (node (lf 1745043) (lf 8855491097756464660534) (lf 1745043) (lf 1745043)) (node (lf 55531042054213) (lf 7231916392896497319958) (lf 55531042054213) (lf 55531042054213)) (lf 16175177933) (lf 900825487919087680)) (node (node (lf 11208532131) (lf 918844280918343752) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 891800694129475616) (lf 50033081294923) (lf 50033081294923)) (lf 8121032793) (lf 954865381221548056)) (node (node (lf 7449485359) (lf 1080992560946430038) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785989) (lf 7969903268128231079992) (lf 121510330785989) (lf 121510330785989)) (lf 3391803) (lf 100067101294636)))) (node (node (node (node (lf 1597573) (lf 105565599039546) (lf 1597573) (lf 1597573)) (node (lf 132503030849709) (lf 6272568599774962565128) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426865689) (lf 8781560015069509140550) (lf 66526426865689) (lf 66526426865689)) (lf 3342673)) (node (node (lf 7527046286980976582794) (lf 9150404810258172526636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1414162721943142426) (lf 7010555458514021908492) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 127008828350631) (lf 1080949681804935196)) (node (node (lf 48932092846103) (lf 8634031091878768312378) (lf 48932092846103) (lf 48932092846103)) (node (lf 56630687899719) (lf 7674755344256643710998) (lf 56630687899719) (lf 56630687899719)) (lf 62129856913489) (lf 954875280248963148)) (node (node (lf 10846928735012479320070) (lf 1026930672914874440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301325) (lf 972867686445547556) (lf 121510062301325) (lf 121510062301325)) (lf 925761) (lf 1117004865827602456))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (node (lf 1466515) (lf 7305739390291907379208) (lf 1466515) (lf 1466515)) (lf 14832804045) (lf 3539291)) (node (node (lf 3288473609) (lf 954857684774584364) (lf 3288473609) (lf 3288473609)) (node (lf 12819325103) (lf 972854492306014220) (lf 12819325103) (lf 12819325103)) (lf 66527500755017) (lf 1138778)) (node (node (lf 1279039888305635340) (lf 8412616123096857378880) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 44535120453641) (lf 6494019610548032061466) (lf 44535120453641) (lf 44535120453641)) (lf 974947) (lf 1117021359777448042)) (node (node (lf 129204361715875) (lf 9150539935839179931724) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396576851988690042896) (lf 7231952435987167510576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326223) (lf 109961632350236))) (node (node (node (lf 1368199) (lf 125358016593996) (lf 1368199) (lf 1368199)) (node (lf 93696104730989123407757334) (lf 972852293282758664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7181475939) (lf 3482023)) (node (node (lf 1812127763) (lf 9150485880549023481910) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 7969714098252183502870) (lf 13356277955) (lf 13356277955)) (lf 131407411962027) (lf 1116987274916986924)) (node (node (lf 87045020344130017658339344) (lf 1116998268757917760) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119311039013063) (lf 7969786161343779700768) (lf 119311039013063) (lf 119311039013063)) (lf 8121147447) (lf 16107044888)) (node (node (lf 130303739125901) (lf 8855464092651374805076) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 8781623053369664536624) (lf 6107603027) (lf 6107603027)) (lf 3260711) (lf 900805693421453340))) (node (node (node (lf 1269899) (lf 16643981398) (lf 1269899) (lf 1269899)) (node (lf 66524816023607) (lf 7010456379322219577356) (lf 66524816023607) (lf 66524816023607)) (lf 130307497681093) (lf 1138712)) (node (node (lf 116558702723204) (lf 8855301948771138011194) (lf 116558702723204) (lf 116558702723204)) (node (lf 125908377182403) (lf 792716004769005590) (lf 125908377182403) (lf 125908377182403)) (lf 15906480301) (lf 1026926277485690944)) (node (node (lf 11476983971) (lf 8633995070778330677320) (lf 11476983971) (lf 11476983971)) (node (lf 128656552321162) (lf 8781559994178788212768) (lf 128656552321162) (lf 128656552321162)) (lf 13872496543862660726840) (lf 918839882200645656)) (node (node (lf 11879702699) (lf 1080992560946430042) (lf 11879702699) (lf 11879702699)) (node (lf 14564368581) (lf 8781587028970692018232) (lf 14564368581) (lf 14564368581)) (lf 3522875) (lf 116559775957036)))) (node (node (node (node (lf 1597575) (lf 12482953274) (lf 1597575) (lf 1597575)) (node (lf 132503030833297) (lf 7969669054559328321544) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368585) (lf 8781623065464292442182) (lf 14564368585) (lf 14564368585)) (lf 3473749)) (node (node (lf 81605370723245044590002182) (lf 8412580083304722071596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104466155454618) (lf 7231952416195958210572) (lf 104466155454618) (lf 104466155454618)) (lf 135805189808295) (lf 12214951990)) (node (node (lf 48932092846089) (lf 1116994970223034426) (lf 48932092846089) (lf 48932092846089)) (node (lf 127007083520195) (lf 936831192845123606) (lf 127007083520195) (lf 127007083520195)) (lf 7584161873) (lf 116557292978260)) (node (node (lf 1035923583015338118) (lf 8486529204579442917448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 882796793409601574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3383707) (lf 1080980466318344216))) (node (node (node (lf 1155205) (lf 112163608428616) (lf 1155205) (lf 1155205)) (node (lf 12550824099) (lf 7305793433487435923464) (lf 12550824099) (lf 12550824099)) (lf 1810641) (lf 3391845)) (node (node (lf 9731940489) (lf 1116987273641672748) (lf 9731940489) (lf 9731940489)) (node (lf 35738356162593) (lf 6789095455934860443670) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642313) (lf 15436177510)) (node (node (lf 10537361549) (lf 9150485886046581620800) (lf 10537361549) (lf 10537361549)) (node (lf 48933703852101) (lf 7674638252865355120666) (lf 48933703852101) (lf 48933703852101)) (lf 811059) (lf 918820090991050776)) (node (node (lf 8633913991695816810634) (lf 8855464088253328293964) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432137) (lf 8781478938181588418608) (lf 14027432137) (lf 14027432137)) (lf 3277079) (lf 136349911810076))) (node (node (node (lf 79791760533807327459983364) (lf 14227783764) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015642841239) (lf 6493929530858903093260) (lf 105015642841239) (lf 105015642841239)) (lf 15369789635) (lf 3473779)) (node (node (lf 1728659) (lf 8855392018564662329398) (lf 1728659) (lf 1728659)) (node (lf 13624729795) (lf 6493992586751244533782) (lf 13624729795) (lf 13624729795)) (lf 1071986469458493610) (lf 100064886997046)) (node (node (lf 10625612834976674545680) (lf 8634103152771341254720) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 119311039013001) (lf 7674674284960909033504) (lf 119311039013001) (lf 119311039013001)) (lf 2040055) (lf 954857684640038936)) (node (node (lf 792728653582860428) (lf 8855491114249139077204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 116562394103954) (lf 7674728341350577111096) (lf 116562394103954) (lf 116562394103954)) (lf 3178801) (lf 8855337961075482624028))) (node (node (node (lf 42334217805837) (lf 16107044954) (lf 42334217805837) (lf 42334217805837)) (node (lf 1405189058262908952) (lf 6493974566855176880140) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 129757741859012) (lf 109960491499544)) (node (node (lf 84023517438318590189256710) (lf 900822185827434554) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111478853765) (lf 7969822184643240591382) (lf 117111478853765) (lf 117111478853765)) (lf 13503516619794991923246) (lf 1116998270033264704)) (node (node (lf 15235113123) (lf 954873078205808712) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 972865487422292000) (lf 44535388921925) (lf 44535388921925)) (lf 136905708208312) (lf 1053947873035026456)) (node (node (lf 11745452199) (lf 9150621013826612281444) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419557713788998) (lf 972881980096708670) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162439) (lf 128654404042796))))) (node (node (node (node (node (lf 155659) (lf 109963377180726) (lf 155659) (lf 155659)) (node (lf 16040583343) (lf 9150666053121420951658) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 7674755369545411149892) (lf 66526426882133) (lf 66526426882133)) (lf 3342663)) (node (node (lf 112710479126669) (lf 128658296356966) (lf 112710479126669) (lf 112710479126669)) (node (lf 136352328261814) (lf 7969732107153134878732) (lf 136352328261814) (lf 136352328261814)) (lf 1892455) (lf 10470121500)) (node (node (lf 10134634630) (lf 8855337977568157040698) (lf 10134634630) (lf 10134634630)) (node (lf 8412670172896167502018) (lf 7305793441184017317910) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175194287) (lf 109960223211592)) (node (node (lf 125905692565667) (lf 9150539933640156676168) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 765702103586127908) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023663) (lf 109956934729752))) (node (node (node (lf 1597587) (lf 136351925076026) (lf 1597587) (lf 1597587)) (node (lf 1080969475564880016) (lf 6789122469836043321352) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 190221619183642) (lf 3227993)) (node (node (lf 1433735) (lf 900814489246040108) (lf 1433735) (lf 1433735)) (node (lf 35738356244535) (lf 8781478918390379118604) (lf 35738356244535) (lf 35738356244535)) (lf 1108016365720617126) (lf 13422911560)) (node (node (lf 85772310036618) (lf 9150620990736868098106) (lf 85772310036618) (lf 85772310036618)) (node (lf 1646665) (lf 6789122479731647971354) (lf 1646665) (lf 1646665)) (lf 132507191877809) (lf 131950455947350)) (node (node (lf 58827831877675) (lf 8855473093253559795784) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 7969822195638356869162) (lf 5436465223) (lf 5436465223)) (lf 3195149) (lf 136347495645208))) (node (node (node (lf 13221798021) (lf 126457259802696) (lf 13221798021) (lf 13221798021)) (node (lf 12349489316) (lf 7674737322161552801800) (lf 12349489316) (lf 12349489316)) (lf 14832836817) (lf 3391851)) (node (node (lf 11879456905) (lf 7527172402059630149686) (lf 11879456905) (lf 11879456905)) (node (lf 106115288670369) (lf 693636812966674454) (lf 106115288670369) (lf 106115288670369)) (lf 1630363545429098538) (lf 16644104312)) (node (node (lf 2214846491) (lf 954868679890862144) (lf 2214846491) (lf 2214846491)) (node (lf 57729259970569) (lf 909811794104107034) (lf 57729259970569) (lf 57729259970569)) (lf 1859795) (lf 12885426200)) (node (node (lf 26941055131661) (lf 1026937269984608340) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948553) (lf 891809490222497840) (lf 16174948553) (lf 16174948553)) (lf 3440925) (lf 7379562406379015110684))) (node (node (node (lf 109960357789828) (lf 131955623329876) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 7969669056758351577100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772442819) (lf 3408249)) (node (node (lf 14161240211) (lf 1116992771199811638) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 7969759134248457289750) (lf 1613893) (lf 1613893)) (lf 15906726093) (lf 1053944576715079738)) (node (node (lf 105563922071696) (lf 9150639008433912496192) (lf 105563922071696) (lf 105563922071696)) (node (lf 972891882211819656) (lf 7969876233336327274528) (lf 972891882211819656) (lf 972891882211819656)) (lf 16577781943) (lf 100061329932312)) (node (node (lf 1433647) (lf 1117018059967332438) (lf 1433647) (lf 1433647)) (node (lf 186922681647172) (lf 891813888269008952) (lf 186922681647172) (lf 186922681647172)) (lf 3227961) (lf 9150611967044938924060)))) (node (node (node (node (lf 1138821) (lf 128655075131446) (lf 1138821) (lf 1138821)) (node (lf 11216124826914795126800) (lf 5682272789415183171592) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 936856481612562500) (lf 66526426882073) (lf 66526426882073)) (lf 3211601)) (node (node (lf 6346382602072256233604) (lf 136355146301546) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32439015923739) (lf 7969759128750899150860) (lf 32439015923739) (lf 32439015923739)) (lf 61029808136231) (lf 864776899690758172)) (node (node (lf 48930482233367) (lf 8855355991966666555450) (lf 48930482233367) (lf 48930482233367)) (node (lf 8412670172895966150788) (lf 7674737329858134196246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1080995317913796782) (lf 1080973870792310856)) (node (node (lf 125905692565637) (lf 1053952271081717832) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301381) (lf 7305793448880598712356) (lf 121510062301381) (lf 121510062301381)) (lf 16510730430) (lf 1053952271081603096))) (node (node (node (lf 2483101701) (lf 12885606464) (lf 2483101701) (lf 2483101701)) (node (lf 1499315) (lf 7969759126551875895304) (lf 1499315) (lf 1499315)) (lf 1810645) (lf 3440987)) (node (node (lf 3288473613) (lf 8633977040986658373676) (lf 3288473613) (lf 3288473613)) (node (lf 12953575607) (lf 8781559983183671934988) (lf 12953575607) (lf 12953575607)) (lf 57731273498697) (lf 1106006)) (node (node (lf 1286173) (lf 7822320312737077985344) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 6272631660065350516762) (lf 40136939708425) (lf 40136939708425)) (lf 1085498367919390896) (lf 136348770959450)) (node (node (lf 102816082665643) (lf 9150666034429723279432) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 7674755355251759988778) (lf 7449731143) (lf 7449731143)) (lf 3244303) (lf 1117021358502264856))) (node (node (node (lf 581639) (lf 116561923440716) (lf 581639) (lf 581639)) (node (lf 31339772698647) (lf 7969903241739952013320) (lf 31339772698647) (lf 31339772698647)) (lf 120960776274080) (lf 3539307)) (node (node (lf 14027202705) (lf 8486403093894271664182) (lf 14027202705) (lf 14027202705)) (node (lf 106115221553312) (lf 7305631311597431685142) (lf 106115221553312) (lf 106115221553312)) (lf 131407546245291) (lf 94567328825388)) (node (node (lf 4228112411) (lf 105559156768832) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745161) (lf 7231916398394055458848) (lf 57730333745161) (lf 57730333745161)) (lf 2023543) (lf 704536)) (node (node (lf 97318390292645) (lf 1117009263874195540) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823225868432) (lf 8781560002974881234992) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3244321) (lf 7527172387765978988572))) (node (node (node (lf 221195) (lf 15435874390) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 6272586616372495335436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603338648727339076) (lf 3416479)) (node (node (lf 1286277) (lf 9150666024534118629430) (lf 1286277) (lf 1286277)) (node (lf 55531042086981) (lf 7305703369191469744150) (lf 55531042086981) (lf 55531042086981)) (lf 16175177901) (lf 918839886428602432)) (node (node (lf 11476967587) (lf 918844281186779208) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 8781541979780278698016) (lf 50032947060803) (lf 50032947060803)) (lf 8121032761) (lf 102260353220632)) (node (node (lf 3154468903) (lf 1117024657037197398) (lf 3154468903) (lf 3154468903)) (node (lf 14832804051) (lf 8781560007372927746104) (lf 14832804051) (lf 14832804051)) (lf 3440955) (lf 102266124582956)))) (node (node (node (node (lf 1138823) (lf 109963645616186) (lf 1138823) (lf 1138823)) (node (lf 132504104607919) (lf 6493929528659879837704) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426767385) (lf 7969930297422576746566) (lf 66526426767385) (lf 66526426767385)) (lf 3375445)) (node (node (lf 7527046286980775231620) (lf 9150422824656682041388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015911276715) (lf 7674638245168773726220) (lf 105015911276715) (lf 105015911276715)) (lf 135805726941383) (lf 1116978478823964700)) (node (node (lf 31338296188937) (lf 8855392020763685584954) (lf 31338296188937) (lf 31338296188937)) (node (lf 98530627489893313900199942) (lf 7969903249436533407766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856913457) (lf 1080976070084001868)) (node (node (lf 127005875298467) (lf 1035937872303833160) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323533) (lf 7453250308979743342630) (lf 130306155323533) (lf 130306155323533)) (lf 3318163) (lf 116554004594712))) (node (node (node (lf 1122437) (lf 128655746220096) (lf 1122437) (lf 1122437)) (node (lf 12550856883) (lf 7674674271766769500168) (lf 12550856883) (lf 12550856883)) (lf 14832803997) (lf 3318163)) (node (node (lf 3288604689) (lf 9150539918246993887276) (lf 3288604689) (lf 3288604689)) (node (lf 12819292335) (lf 8781623033578455236620) (lf 12819292335) (lf 12819292335)) (lf 66528037642341) (lf 15301927012)) (node (node (lf 156132597514252) (lf 8486403099391829803072) (lf 156132597514252) (lf 156132597514252)) (node (lf 57730333745223) (lf 6789167515727921758234) (lf 57730333745223) (lf 57730333745223)) (lf 974931) (lf 1117024658043895920)) (node (node (lf 129205167022243) (lf 1080976068271849548) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901283135817486237712) (lf 7674674293757002055728) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162391) (lf 10469687324))) (node (node (node (lf 1630343) (lf 126457528238156) (lf 1630343) (lf 1630343)) (node (lf 105015777091751) (lf 5682272791614206427148) (lf 105015777091751) (lf 105015777091751)) (lf 7181492323) (lf 3359091)) (node (node (lf 1237139) (lf 8855355989767643299894) (lf 1237139) (lf 1237139)) (node (lf 13624713411) (lf 720658410730946582) (lf 13624713411) (lf 13624713411)) (lf 131407411765419) (lf 900819990092513334)) (node (node (lf 10625473221738958618640) (lf 1026926274868363328) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119310502125705) (lf 792721502327144480) (lf 119310502125705) (lf 119310502125705)) (lf 7986798679) (lf 16643981336)) (node (node (lf 97318390243469) (lf 9150611997831264501844) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 7969849224932702535736) (lf 6107619411) (lf 6107619411)) (lf 3162411) (lf 8412616103305648078876))) (node (node (node (lf 1400971) (lf 15301640282) (lf 1400971) (lf 1400971)) (node (lf 66524279136281) (lf 7231817308207136849932) (lf 66524279136281) (lf 66524279136281)) (lf 130307497681061) (lf 94567328481304)) (node (node (lf 1237015) (lf 9150449853951027707962) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 8781442895090918227990) (lf 117111747322053) (lf 117111747322053)) (lf 8855504637150434525356) (lf 1053947875249963072)) (node (node (lf 12013854883) (lf 8855355999663247949896) (lf 12013854883) (lf 12013854883)) (node (lf 1053954476615417994) (lf 7969930276531855818784) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 136905775325369) (lf 954868679756480536)) (node (node (lf 11879702695) (lf 1117021358502264922) (lf 11879702695) (lf 11879702695)) (node (lf 14832804037) (lf 972878681561825336) (lf 14832804037) (lf 14832804037)) (lf 3211583) (lf 11543429164)))) (node (node (node (node (lf 1204363) (lf 12482986042) (lf 1204363) (lf 1204363)) (node (lf 132504104607889) (lf 675614717875765256) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711885013) (lf 972891875701358672) (lf 16711885013) (lf 16711885013)) (lf 3490133)) (node (node (lf 1187979) (lf 8855301941074556616748) (lf 1187979) (lf 1187979)) (node (lf 104466155389082) (lf 7453313345080875483148) (lf 104466155389082) (lf 104466155389082)) (lf 1108016365720846534) (lf 12483387450)) (node (node (lf 10330573028833030774792) (lf 8634103149472806371386) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 109964519030918) (lf 8781587010278994346006) (lf 109964519030918) (lf 109964519030918)) (lf 7584161841) (lf 1026937272333533268)) (node (node (lf 1035927981061849222) (lf 8634103157169387765832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 972868785957175334) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227913) (lf 1117009263874179096))) (node (node (node (lf 11074117765) (lf 116561655005256) (lf 11074117765) (lf 11074117765)) (node (lf 12550824083) (lf 7453367386077380771848) (lf 12550824083) (lf 12550824083)) (lf 1810593) (lf 3424613)) (node (node (lf 10805715085) (lf 7379535399074901999670) (lf 10805715085) (lf 10805715085)) (node (lf 35737953509409) (lf 7010456384819777716246) (lf 35737953509409) (lf 35737953509409)) (lf 108807751488355205487820872) (lf 15704580202)) (node (node (lf 10805813389) (lf 918839882871832640) (lf 10805813389) (lf 10805813389)) (node (lf 57729796874309) (lf 882790196339834906) (lf 57729796874309) (lf 57729796874309)) (lf 1666396739890462770) (lf 85767678558232)) (node (node (lf 8633913990596238000266) (lf 9150611993433217990732) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579145) (lf 7453367408067613327408) (lf 132505178579145) (lf 132505178579145)) (lf 3326231) (lf 7379472334386467536924))) (node (node (node (lf 9740205138888510980100) (lf 14227816532) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617327796375) (lf 6789077436038792790028) (lf 100617327796375) (lf 100617327796375)) (lf 15369789603) (lf 3506547)) (node (node (lf 10403111059) (lf 9150539923744552026166) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 7969732112650693017622) (lf 14161600707) (lf 14161600707)) (lf 1062978719843958954) (lf 1053942377691824182)) (node (node (lf 106113677893777) (lf 8855464081656258527296) (lf 106113677893777) (lf 106113677893777)) (node (lf 972891882211819716) (lf 7969822190140798730272) (lf 972891882211819716) (lf 972891882211819716)) (lf 16712130791) (lf 94563771711512)) (node (node (lf 1062946280693907620) (lf 9150639019429028773972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 882806689014251576) (lf 1744981) (lf 1744981)) (lf 3211569) (lf 9150485866255372320796))) (node (node (node (lf 80999653353768227677749252) (lf 16643981402) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953526455) (lf 7674566187574735667212) (lf 12953526455) (lf 12953526455)) (lf 129757741858980) (lf 116557292929048)) (node (node (lf 84023517546404981246148614) (lf 900822186095870010) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125907571875973) (lf 828744801788035094) (lf 125907571875973) (lf 125907571875973)) (lf 132507192090855) (lf 918844284475113544)) (node (node (lf 8338730055520019054755) (lf 8412670170690432434248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 8781623044573571514400) (lf 44535388921869) (lf 44535388921869)) (lf 136905708208312) (lf 1080969471201902616)) (node (node (lf 12819226795) (lf 8855491123045232099428) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 7674737355146901635140) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211591) (lf 131952938975276))))) (node (node (node (node (node (lf 548875) (lf 116560447045686) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 7231754255613330292744) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 909834883848290372) (lf 48934106603545) (lf 48934106603545)) (lf 3457357)) (node (node (lf 112711552868493) (lf 131956831289446) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 738667311682322444) (lf 1531963) (lf 1531963)) (lf 65428391796839) (lf 774704906874748956)) (node (node (lf 12215050374) (lf 9150485882748046737466) (lf 12215050374) (lf 12215050374)) (node (lf 7822338331541218279556) (lf 7453367393773962166294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943847) (lf 1026930675532202056)) (node (node (lf 15369281699) (lf 109957203279944) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082885) (lf 7010555471708161441828) (lf 114912724082885) (lf 114912724082885)) (lf 16577847487) (lf 109957203165208))) (node (node (node (lf 1597603) (lf 109964048269376) (lf 1597603) (lf 1597603)) (node (lf 1080969475564863632) (lf 7969714090555602108424) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 190221619118106) (lf 3342681)) (node (node (lf 95667176423558) (lf 900814489514475564) (lf 95667176423558) (lf 95667176423558)) (node (lf 11732412989545260630046) (lf 7453367388276404027404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9076870067985174806694) (lf 13691314252)) (node (node (lf 102265051635850) (lf 9150639005135377612858) (lf 102265051635850) (lf 102265051635850)) (node (lf 44535120453701) (lf 7969714100451206758426) (lf 44535120453701) (lf 44535120453701)) (lf 132507057660081) (lf 131950724382806)) (node (node (lf 90067113590792198824411146) (lf 9150620998433449492552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 7453340383171314171946) (lf 7449747535) (lf 7449747535)) (lf 3260685) (lf 1117018059967332376))) (node (node (node (lf 73735) (lf 128656283091016) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 7969885227341442498568) (lf 1499191) (lf 1499191)) (lf 14832836769) (lf 3441003)) (node (node (lf 14026940553) (lf 7822320307239519846454) (lf 14026940553) (lf 14026940553)) (node (lf 106115624272048) (lf 8781343815899115896854) (lf 106115624272048) (lf 106115624272048)) (lf 1630363545428901930) (lf 16644137080)) (node (node (lf 2214846487) (lf 8412670166292385923136) (lf 2214846487) (lf 2214846487)) (node (lf 57730333810761) (lf 8781559990880253329434) (lf 57730333810761) (lf 57730333810761)) (lf 1859763) (lf 13422362648)) (node (node (lf 24741897609229) (lf 1035944469373567060) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399313) (lf 8781541988576371720240) (lf 14027399313) (lf 14027399313)) (lf 3522845) (lf 864776896133988380))) (node (node (node (lf 109960827576454) (lf 136353669906516) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653869361651925142) (lf 675616916899020812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15772442787) (lf 3449251)) (node (node (lf 1286291) (lf 9150611981338590085174) (lf 1286291) (lf 1286291)) (node (lf 46734412161093) (lf 765694407004733462) (lf 46734412161093) (lf 46734412161093)) (lf 15906726061) (lf 1116994971498381370)) (node (node (lf 2885984291) (lf 9150666030031676768320) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211803272) (lf 7674737335355692335136) (lf 972891882211803272) (lf 972891882211803272)) (lf 2039929) (lf 1116992771199516696)) (node (node (lf 3288719403) (lf 1080990361923141718) (lf 3288719403) (lf 3288719403)) (node (lf 186922882998340) (lf 8781541992974418231352) (lf 186922882998340) (lf 186922882998340)) (lf 3277113) (lf 9150638988642703196188)))) (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (node (lf 91882494649641645491191824) (lf 5903633718300100444168) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865737) (lf 972885278631592004) (lf 66526426865737) (lf 66526426865737)) (lf 3244369)) (node (node (lf 7526974222789667537028) (lf 136355548954736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1414164371814629418) (lf 765688909446594572) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407143526599) (lf 900805696709787676)) (node (node (lf 31337759301641) (lf 9150503897146556252218) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412670172896167501956) (lf 7969885235038023893014) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1974385) (lf 1117002667811340360)) (node (node (lf 15369281669) (lf 1080973869248593992) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323589) (lf 7674728330355460833316) (lf 130306155323589) (lf 130306155323589)) (lf 991345) (lf 1117002666804314136))) (node (node (node (lf 2483134469) (lf 12885639232) (lf 2483134469) (lf 2483134469)) (node (lf 1532083) (lf 7969786148149640167432) (lf 1532083) (lf 1532083)) (lf 1810637) (lf 3473755)) (node (node (lf 5435957261) (lf 8855337969871575646252) (lf 5435957261) (lf 5435957261)) (node (lf 12953575599) (lf 7969930265536739541004) (lf 12953575599) (lf 12953575599)) (lf 66528037642343) (lf 1138774)) (node (node (lf 18143888236557) (lf 900825484362317888) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852103) (lf 6493992588950267789338) (lf 48933703852103) (lf 48933703852103)) (lf 132507124760752) (lf 1080989264223535204)) (node (node (lf 102815948431523) (lf 8634031101774372962380) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 909820590197129258) (lf 1712209) (lf 1712209)) (lf 3260687) (lf 1117024657037197336))) (node (node (node (lf 1122439) (lf 13690912844) (lf 1122439) (lf 1122439)) (node (lf 34638307581975) (lf 7969930263337716285448) (lf 34638307581975) (lf 34638307581975)) (lf 1859683) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 8633977046484216512566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4765294659) (lf 7453205264187376533526) (lf 4765294659) (lf 4765294659)) (lf 130307900137643) (lf 94567328858156)) (node (node (lf 1318945) (lf 1053947873035206720) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 7453277327278972731424) (lf 114912455614661) (lf 114912455614661)) (lf 8121147495) (lf 15301640216)) (node (node (lf 130304007577771) (lf 1080980466318393428) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 8781587024572645507120) (lf 1728595) (lf 1728595)) (lf 3277089) (lf 7822320292945868685340))) (node (node (node (lf 352267) (lf 15704342614) (lf 352267) (lf 352267)) (node (lf 1515577) (lf 6493947545257412608012) (lf 1515577) (lf 1515577)) (lf 1603338648727339044) (lf 3383707)) (node (node (lf 1745053) (lf 7379562422871689527354) (lf 1745053) (lf 1745053)) (node (lf 117111478853827) (lf 7674638250666331865110) (lf 117111478853827) (lf 117111478853827)) (lf 15906676941) (lf 954868683447631936)) (node (node (lf 12013838499) (lf 8412634141893413404744) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 7674755349754201849888) (lf 58829979623499) (lf 58829979623499)) (lf 8120901689) (lf 1116994970222805016)) (node (node (lf 7449468971) (lf 1080989262411497562) (lf 7449468971) (lf 7449468971)) (node (lf 14295916741) (lf 7969930289725995352120) (lf 14295916741) (lf 14295916741)) (lf 3473723) (lf 105564659515436)))) (node (node (node (node (lf 1204359) (lf 112162668904506) (lf 1204359) (lf 1204359)) (node (lf 106114751766673) (lf 6789077433839769534472) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691760790363645214744) (lf 936857581124190278) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3391829)) (node (node (lf 385055) (lf 7379562415175108132908) (lf 385055) (lf 385055)) (node (lf 105015911211163) (lf 7969786150348663422988) (lf 105015911211163) (lf 105015911211163)) (lf 135805726941351) (lf 11543863340)) (node (node (lf 48930482233353) (lf 9150539925943575281722) (lf 48930482233353) (lf 48930482233353)) (node (lf 98531217785703672605851654) (lf 909809595080851478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211025) (lf 1117004867103031372)) (node (node (lf 127005875364007) (lf 1080973869248626760) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132676) (lf 7969822193439333613606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3350935) (lf 1035944469373550616))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (node (lf 12282388643) (lf 7969822176946659196936) (lf 12282388643) (lf 12282388643)) (lf 14832738461) (lf 3514795)) (node (node (lf 5436088337) (lf 1080958476085805100) (lf 5436088337) (lf 5436088337)) (node (lf 864796144299327662) (lf 6272586621870053474326) (lf 864796144299327662) (lf 864796144299327662)) (lf 62129454227529) (lf 15301959780)) (node (node (lf 156132798865420) (lf 8633977051981774651456) (lf 156132798865420) (lf 156132798865420)) (node (lf 48933166964745) (lf 7453250302382673575962) (lf 48933166964745) (lf 48933166964745)) (lf 974899) (lf 1117024658312331376)) (node (node (lf 6862972516324592599178) (lf 1117004865827684428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716465226540187664) (lf 7969822198936891752496) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211543) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 131955086458956) (lf 1122313) (lf 1122313)) (node (lf 105015777091735) (lf 6051207673089068548108) (lf 105015777091735) (lf 105015777091735)) (lf 15504023779) (lf 3391859)) (node (node (lf 1269907) (lf 9150503894947532996662) (lf 1269907) (lf 1269907)) (node (lf 14161584323) (lf 8781370837496880168982) (lf 14161584323) (lf 14161584323)) (lf 1071986469458690250) (lf 918834388870463542)) (node (node (lf 10625612834976808796176) (lf 1080969471202115648) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912455598217) (lf 8781442900588476366880) (lf 114912455598217) (lf 114912455598217)) (lf 7986798647) (lf 864785690750451736)) (node (node (lf 130304007577765) (lf 8855473099850629562452) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 7305793459875714990136) (lf 14295916739) (lf 14295916739)) (lf 3195179) (lf 8486403079600620503068))) (node (node (node (lf 1663115) (lf 15435874394) (lf 1663115) (lf 1663115)) (node (lf 66524816023577) (lf 7453178237092054122508) (lf 66524816023577) (lf 66524816023577)) (lf 125909316706469) (lf 105562444922904)) (node (node (lf 47832447000599) (lf 7527172404258653405242) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907840344261) (lf 7453313350578433622038) (lf 125907840344261) (lf 125907840344261)) (lf 1957999) (lf 1080969473014235200)) (node (node (lf 15235080355) (lf 9150503904843137646664) (lf 15235080355) (lf 15235080355)) (node (lf 128656485138570) (lf 936836690403262496) (lf 128656485138570) (lf 128656485138570)) (lf 16712122584) (lf 105558888153112)) (node (node (lf 12819243183) (lf 1117024657037197402) (lf 12819243183) (lf 12819243183)) (node (lf 990910679573217476) (lf 8781623057767711047736) (lf 990910679573217476) (lf 990910679573217476)) (lf 3350935) (lf 125355869110316)))) (node (node (node (node (lf 1335435) (lf 125356808634426) (lf 1335435) (lf 1335435)) (node (lf 864788446912544912) (lf 7305604282303086018568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885001) (lf 8781623070961850581072) (lf 16711885001) (lf 16711885001)) (lf 3539285)) (node (node (lf 1187975) (lf 9150449846254446313516) (lf 1187975) (lf 1187975)) (node (lf 102816283967642) (lf 7674674273965792755724) (lf 102816283967642) (lf 102816283967642)) (lf 1108016365720846502) (lf 12886007872)) (node (node (lf 1269787) (lf 8855464078357723643962) (lf 1269787) (lf 1269787)) (node (lf 1035937878814244998) (lf 972859989864153110) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129454063665) (lf 1035944471588290644)) (node (node (lf 1035927981531652230) (lf 8855464086054305038408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 7010555475006696325162) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260681) (lf 126450683002904))) (node (node (node (lf 13221601413) (lf 13422477384) (lf 13221601413) (lf 13221601413)) (node (lf 1515699) (lf 7674728314962298044424) (lf 1515699) (lf 1515699)) (lf 1777873) (lf 3457381)) (node (node (lf 11879456909) (lf 7379562420672666271798) (lf 11879456909) (lf 11879456909)) (node (lf 106115691389105) (lf 7453178242589612261398) (lf 106115691389105) (lf 106115691389105)) (lf 1925227) (lf 15704612970)) (node (node (lf 14832378013) (lf 8412634137495366893632) (lf 14832378013) (lf 14832378013)) (node (lf 44535120437257) (lf 891797395594592282) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 11543085080)) (node (node (lf 8633913991695749628042) (lf 8855473095452583051340) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174948557) (lf 7674728336952530599984) (lf 16174948557) (lf 16174948557)) (lf 3522841) (lf 9150359765465805717532))) (node (node (node (lf 79174032212100) (lf 125358553464916) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802505322663) (lf 7231799293808627335180) (lf 135802505322663) (lf 135802505322663)) (lf 15772475619) (lf 3539315)) (node (node (lf 12013723795) (lf 1035927976699150390) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 7969741119849947774998) (lf 15235342531) (lf 15235342531)) (lf 1071985919098699946) (lf 1080963975456096310)) (node (node (lf 10805813393) (lf 9150611986836148224064) (lf 10805813393) (lf 10805813393)) (node (lf 7969930299079227113608) (lf 828750299346173984) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16712130743) (lf 1116987273641295896)) (node (node (lf 1062946280693907596) (lf 9150666041026793046100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522516036) (lf 8781532985775163473976) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3309873) (lf 8855355975473992138780))) (node (node (node (lf 81000834017446539126980612) (lf 126459138850916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622839) (lf 7969714092754625363980) (lf 16711622839) (lf 16711622839)) (lf 125909249589412) (lf 9060401176)) (node (node (lf 84023517546408279848181766) (lf 8412616119798322495546) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125908377247941) (lf 8781478923887937257494) (lf 125908377247941) (lf 125908377247941)) (lf 16175194347) (lf 954873081225707592)) (node (node (lf 1351717) (lf 8486457146985404858440) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1071944679627227168) (lf 42336231399437) (lf 42336231399437)) (lf 16711876792) (lf 1116998268757737496)) (node (node (lf 16040452267) (lf 9150639028225121796196) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 7969885260326791331908) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227975) (lf 136350985551916))))) (node (node (node (node (node (lf 548883) (lf 12214550582) (lf 548883) (lf 548883)) (node (lf 62126769446957) (lf 7453115184498247565320) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 8781560013969997512772) (lf 66526426882121) (lf 66526426882121)) (lf 3490125)) (node (node (lf 112711552835717) (lf 136354877866086) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638576115739) (lf 7010528436916257636364) (lf 34638576115739) (lf 34638576115739)) (lf 61029942616135) (lf 774704907143184412)) (node (node (lf 18143619768329) (lf 7822338323837052616762) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412634141899923931268) (lf 7674728322658879438870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943791) (lf 1035937874786959432)) (node (node (lf 11611185285) (lf 1026930672914841672) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849541) (lf 7969786163542802956324) (lf 121509793849541) (lf 121509793849541)) (lf 2023615) (lf 1026930672914726936))) (node (node (node (lf 7158066364012550996100) (lf 112163071557696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 720650714149552136) (lf 1466419) (lf 1466419)) (lf 1558295504352788506) (lf 3359067)) (node (node (lf 1187857) (lf 8412616112101741101100) (lf 1187857) (lf 1187857)) (node (lf 106115691405495) (lf 891789699013197836) (lf 106115691405495) (lf 106115691405495)) (lf 62129454243941) (lf 13691347020)) (node (node (lf 837755303000948874) (lf 9150666026733141884986) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 48933166964805) (lf 720660609754202138) (lf 48933166964805) (lf 48933166964805)) (lf 132507124990160) (lf 128652189450330)) (node (node (lf 90068884532267569981440010) (lf 8855491107652069310536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 7453367404769078444074) (lf 5302214727) (lf 5302214727)) (lf 3326221) (lf 1117019159478976536))) (node (node (node (lf 188423) (lf 131954818023496) (lf 188423) (lf 188423)) (node (lf 34638441930791) (lf 891787499989942280) (lf 34638441930791) (lf 34638441930791)) (lf 14832771233) (lf 3457387)) (node (node (lf 11879587985) (lf 900819986804178998) (lf 11879587985) (lf 11879587985)) (node (lf 106115624272032) (lf 6493974572352735019030) (lf 106115624272032) (lf 106115624272032)) (lf 1630361895557480490) (lf 819749699509993516)) (node (node (lf 4228128799) (lf 8855392024062220468288) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852041) (lf 936833391868379162) (lf 48933703852041) (lf 48933703852041)) (lf 1728691) (lf 13690830872)) (node (node (lf 26941055082509) (lf 1053958868151484500) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178546321) (lf 7674755358550294872112) (lf 132505178546321) (lf 132505178546321)) (lf 3178785) (lf 8412580074508629049372))) (node (node (node (lf 1138699) (lf 737366) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 6051225687487578062860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8634112179769926238370) (lf 3187075)) (node (node (lf 14295474323) (lf 9150620988537844842550) (lf 14295474323) (lf 14295474323)) (node (lf 55530505183301) (lf 6789194535126662774806) (lf 55530505183301) (lf 55530505183301)) (lf 16175177957) (lf 900825487650652224)) (node (node (lf 2886000675) (lf 7822338331533634011208) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 7969885240535582031904) (lf 1663051) (lf 1663051)) (lf 8121147497) (lf 900822184887795736)) (node (node (lf 4228259887) (lf 1117019159478976598) (lf 4228259887) (lf 4228259887)) (node (lf 14564368595) (lf 7674755362948341383224) (lf 14564368595) (lf 14564368595)) (lf 3359035) (lf 9150666010240467468316)))) (node (node (node (node (lf 1335429) (lf 136351656640566) (lf 1335429) (lf 1335429)) (node (lf 106114751783085) (lf 6051207670890045292552) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972287513) (lf 1071964470836527172) (lf 48933972287513) (lf 48933972287513)) (lf 3293521)) (node (node (lf 7527046280383705464964) (lf 7379517379178834346028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1414164371814629402) (lf 6789194529629104635916) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407143526567) (lf 1053928084040663068)) (node (node (lf 48929945346057) (lf 954865381355978810) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 891795196571336726) (lf 1630279) (lf 1630279)) (lf 7584211049) (lf 1117002668079775816)) (node (node (lf 1026915284114751620) (lf 1117002666804428872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 7674737337554715590692) (lf 114912724033677) (lf 114912724033677)) (lf 991297) (lf 1080976068271767576))) (node (node (node (lf 4630618117) (lf 125357211287616) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 7231952413996934955016) (lf 1466531) (lf 1466531)) (lf 1810589) (lf 3490139)) (node (node (lf 2214731785) (lf 9150485875051465343020) (lf 2214731785) (lf 2214731785)) (node (lf 12819325111) (lf 936825695286984716) (lf 12819325111) (lf 12819325111)) (lf 62129454243913) (lf 1106010)) (node (node (lf 156132798865434) (lf 900825484630753344) (lf 156132798865434) (lf 156132798865434)) (node (lf 57729796874311) (lf 6272640667264605274138) (lf 57729796874311) (lf 57729796874311)) (lf 132506990543024) (lf 1080992562758418538)) (node (node (lf 129205167038635) (lf 8855392030659290234956) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 972870984980430890) (lf 62127843418185) (lf 62127843418185)) (lf 3293455) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 13690945612) (lf 1237127) (lf 1237127)) (node (lf 93694038668630720082395158) (lf 936823496263729160) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6913040483) (lf 3309935)) (node (node (lf 1204243) (lf 8855337975369133785142) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 7674566193072293806102) (lf 5033746499) (lf 5033746499)) (lf 131407411962059) (lf 1080958477897957420)) (node (node (lf 35736342732825) (lf 1080969471202082880) (lf 35736342732825) (lf 35736342732825)) (node (lf 110514274869385) (lf 7674638256163890004000) (lf 110514274869385) (lf 110514274869385)) (lf 8121147479) (lf 15435874328)) (node (node (lf 130303739125925) (lf 1117009263874228308) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 972874283515314224) (lf 5839167571) (lf 5839167571)) (lf 3195173) (lf 900805693153017884))) (node (node (node (lf 1155211) (lf 16107044950) (lf 1155211) (lf 1155211)) (node (lf 35737953558553) (lf 6789095450437302304780) (lf 35737953558553) (lf 35737953558553)) (lf 1603336999258325028) (lf 1105944)) (node (node (lf 1745029) (lf 8412580091001303466042) (lf 1745029) (lf 1745029)) (node (lf 125907571876035) (lf 7969786155846221561878) (lf 125907571876035) (lf 125907571876035)) (lf 15906676909) (lf 105562445135936)) (node (node (lf 15235063971) (lf 8486421118188385828936) (lf 15235063971) (lf 15235063971)) (node (lf 112163810721930) (lf 7969903254934091546656) (lf 112163810721930) (lf 112163810721930)) (lf 66527500640313) (lf 900825483422728216)) (node (node (lf 4228243495) (lf 1117018059967332442) (lf 4228243495) (lf 4228243495)) (node (lf 14832836821) (lf 936849884542795832) (lf 14832836821) (lf 14832836821)) (lf 3506491) (lf 109962706092076)))) (node (node (node (node (lf 1335431) (lf 116560715481146) (lf 1335431) (lf 1335431)) (node (lf 132504104607917) (lf 7010438362724686807048) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900403601361141784) (lf 972886378143219782) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3424597)) (node (node (lf 647215) (lf 864785692227010604) (lf 647215) (lf 647215)) (node (lf 104466155454634) (lf 792710507210866700) (lf 104466155454634) (lf 104466155454634)) (lf 131407143297191) (lf 12214919222)) (node (node (lf 48932092911641) (lf 1080966172667199546) (lf 48932092911641) (lf 48932092911641)) (node (lf 98531217821735768226848774) (lf 7969930271034297679894) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 62129856716849) (lf 116557292945492)) (node (node (lf 819750800901554310) (lf 1117002666804461640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8117504253868195217548) (lf 7969849215037097885734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3449251) (lf 1053958868151468056))) (node (node (node (lf 13221568645) (lf 136352327729216) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 828737105206640648) (lf 12282388627) (lf 12282388627)) (lf 1810649) (lf 3375461)) (node (node (lf 5436219409) (lf 1116987273641639980) (lf 5436219409) (lf 5436219409)) (node (lf 1581121) (lf 6493947550754970746902) (lf 1581121) (lf 1581121)) (lf 66527500738633) (lf 15436144742)) (node (node (lf 10805813403) (lf 8855337980866691924032) (lf 10805813403) (lf 10805813403)) (node (lf 57729259986953) (lf 765696606027989018) (lf 57729259986953) (lf 57729259986953)) (lf 811091) (lf 864776894657298456)) (node (node (lf 8633859947400709554314) (lf 1117004865827717196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716465226405969936) (lf 828759095439196208) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3227927) (lf 131951865233436))) (node (node (node (lf 9739988966106397196292) (lf 136353133035596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015642841255) (lf 6272568601973985820684) (lf 105015642841255) (lf 105015642841255)) (lf 15772459235) (lf 3424627)) (node (node (lf 1466515) (lf 954863182332723254) (lf 1466515) (lf 1466515)) (node (lf 15235326147) (lf 6272631657866327261206) (lf 15235326147) (lf 15235326147)) (lf 1071986469458690218) (lf 100064618561590)) (node (node (lf 10625612834976808763408) (lf 1116998268757950528) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 119310502109321) (lf 7305739403486046912544) (lf 119310502109321) (lf 119310502109321)) (lf 7986667575) (lf 900814488306286616)) (node (node (lf 130304007577741) (lf 9150621005030519259220) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 7453367412465659838520) (lf 14295916691) (lf 14295916691)) (lf 3457325) (lf 8633977032190565351452))) (node (node (node (lf 1155085) (lf 15704342618) (lf 1155085) (lf 1155085)) (node (lf 1405158271937331224) (lf 7969687071156861091852) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 130307497435301) (lf 109960223064088)) (node (node (lf 84022336846697872777953286) (lf 7822320309438543102010) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377215173) (lf 7674674279463350894614) (lf 125908377215173) (lf 125908377215173)) (lf 62129856929895) (lf 1116998269764829248)) (node (node (lf 12013887651) (lf 954873077937373256) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8781587015776552484896) (lf 1679437) (lf 1679437)) (lf 16712122552) (lf 105559156588568)) (node (node (lf 16040468655) (lf 8855473108646722584676) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 882809987549134910) (lf 48934106488855) (lf 48934106488855)) (lf 3547567) (lf 126455380754476)))) (node (node (node (node (lf 1597579) (lf 126456320278586) (lf 1597579) (lf 1597579)) (node (lf 1080969475564880044) (lf 7969687068957837836296) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136354006204616) (lf 1071975465952804952) (lf 136354006204616) (lf 136354006204616)) (lf 3359063)) (node (node (lf 1433745) (lf 7527172396562072010796) (lf 1433745) (lf 1433745)) (node (lf 855786745484361882) (lf 7969822179145682452492) (lf 855786745484361882) (lf 855786745484361882)) (lf 1071983720075411622) (lf 12886040640)) (node (node (lf 50031738724379) (lf 9150611983537613340730) (lf 50031738724379) (lf 50031738724379)) (node (lf 126457260597382) (lf 8781623039076013375510) (lf 126457260597382) (lf 126457260597382)) (lf 132507192107217) (lf 1053958870097805396)) (node (node (lf 8486322024707295297670) (lf 9150611991234194735176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898083468) (lf 7969786166841337839658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326217) (lf 131948912230424))) (node (node (node (lf 1351813) (lf 13422510152) (lf 1351813) (lf 1351813)) (node (lf 1466533) (lf 7969876220142187741192) (lf 1466533) (lf 1466533)) (lf 1777825) (lf 3506533)) (node (node (lf 14026940557) (lf 8855301946572114755638) (lf 14026940557) (lf 14026940557)) (node (lf 106115691389089) (lf 7674539171474529533974) (lf 106115691389089) (lf 106115691389089)) (lf 61030076604459) (lf 16107233392)) (node (node (lf 14832345229) (lf 8855355995265201438784) (lf 14832345229) (lf 14832345229)) (node (lf 57730333745221) (lf 8781541976481743814682) (lf 57730333745221) (lf 57730333745221)) (lf 2023635) (lf 12214255640)) (node (node (lf 1417261) (lf 9150621000632472748108) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 7674737344151785357360) (lf 14027432081) (lf 14027432081)) (lf 3375389) (lf 7379517370382741323804))) (node (node (node (lf 900799099506311300) (lf 126458065109076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135801968320663) (lf 7453160222693544607756) (lf 135801968320663) (lf 135801968320663)) (lf 15504007363) (lf 3252619)) (node (node (lf 14161207443) (lf 1080963973643943990) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 6494019608349008805910) (lf 14161633475) (lf 14161633475)) (lf 16175177963) (lf 1116992772475125814)) (node (node (lf 12953329821) (lf 8855473088855513284672) (lf 12953329821) (lf 12953329821)) (node (lf 936859236700815496) (lf 7305793446681575456800) (lf 936859236700815496) (lf 936859236700815496)) (lf 2023655) (lf 900819985864507416)) (node (node (lf 1062944631225090188) (lf 131948912263254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 186922882998354) (lf 7674737348549831868472) (lf 186922882998354) (lf 186922882998354)) (lf 3326257) (lf 1080949679992782876))) (node (node (node (lf 81000834017453136398098442) (lf 131956697071716) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 136902151184567) (lf 720652913172807692) (lf 136902151184567) (lf 136902151184567)) (lf 1062975421309026468) (lf 9060433944)) (node (node (lf 84023517546408279781031942) (lf 8486403096093294919738) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840311429) (lf 7969849206241004863510) (lf 125907840311429) (lf 125907840311429)) (lf 132507192090799) (lf 954873081494143048)) (node (node (lf 1315075282931302404) (lf 8634031099575349706824) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388872717) (lf 7010528450110397169700) (lf 44535388872717) (lf 44535388872717)) (lf 1941725) (lf 918844280247222296)) (node (node (lf 12819226791) (lf 9150666049822886068324) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 891820485338775620) (lf 1777753) (lf 1777753)) (lf 3260743) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p19985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c6634cf388ae11e2678c4df19df13f426c4ced8a4a1602675c21d044633a627581de99cf07d466a4ce589d230ea62ac0f101ae090a612c4e90b0117262d185c88cdb0b5c184427788ae136a0a9c12d02a5012613b8048827f02fc09f8391011919ae28180a48cd30b4418d4667804a0c1a332c16d031d18262d486088cbf309432ec5f10a75196e16882a4886310c42c0465785a20c722f2c42f0b011746166831484ef17442f282768ca30eec297464f827e1602326c4e503b90b5e16b82d50a91191e0198c4a8c7717340aa45dd815600b40e385dc834f00e40d3426981a6040a130c2610a8209a22eec0690bb916c603485b080b70d1c62a4045808a016a02bc04500ad0166022805880fb01a403e431580960c5203dc06900f50c4e0258312862f012c18b40ff808e03fa07cc04701f103ee02380fa81fb011c07e40f7808e03da03fc06900fd0176027805c8c6b199432b46218cca1882311c6650c75170633585c08bef197c31145e38cbe178a2d4c6670b5117c62fb85f08b8b17dc2e245bd8bee16f2317c6350c5d186e31a861a8c0f18d4303463d8ca2191a302c6510c091896328863c832319b40c845f58bea1892308c5f50c2118ce319864e8bcb19342f245cd8c9a17322e7c6690b9d14ee32e853a8cb3196c29d46538cb214ea0c8c6530a7501260248190997f014465f4c6d80e631b2633c07318cd31a60398c68812701bc049408f80de023a0cbc051032d0dce03a8372833f01440cf419b80a2066a0ccc05103310676028819c837b01cc0de41b580e606d20dbc073036d06e603981b8986f01cc61b41bb80e606ea032c04d00c90236037808c811701bc045409180de0242030c04d00c130ae0388c2a824701c4091412780e2049a18ec05306390c7e029831e99c7156c2ba4c4385b20c6a2f9c0351885069e09d81a68407080c052459b8b36197c2e581528baf118c01345d589c61602190c6510bad04160278104834f02ec037808d186a022a0b3c4f103b504060278100829701ac0a5828903de059c12681a6854b014c19041a7834e175433485f30549338603480ab038e00b403d4cdf80460c2a66ec07119a9336e0b4818e987301cc61c4cd9809a00d40304ca9806201346544cd7806a313262dc03518b5335606580a48b6316c403e4cd38a2e0eca668c3c30a5d07ae1b6883e832307ac0c84ccf80e607c4052437180ea0dc22d7c2190149026604c85af01f1333628b83b499970ef429746098c120eca2d4c5a90131195633586550a7516ce2d986670b8e055a664c59b0cbe172c0ab4cc7808a00ac02b4103809e040a662c0d304a9180e2fa86028b6316c404c4cc383ee149a660c58f11dd32b60b48cac9943014465041a580da06922f4c66b0bd132760268033193932f60268cbc996318442fa85a683a701bc05e81d3196132fe0f98196994307cc65046298cd618a230ac66b0c2932f6061805c9977057c1644cb98596329605d8ca484ab013c12a45d38cce174a65bc5cb196b197c2cd4cb3808e02642d780fe8bcf19b42f345a38cd2168a2ecc5d9041531ee29d8c7b0c6d32c601d808a8b6316a433385a08b2b180c04c85950b6116ae2d580988bfb197c2fe4caf9112068c41045dd80f608242d186690bb50176019805c8b5b16b404c45b78cbe16da2d7c5b70cbe16aa2d6c5ad0b7203da106c0990a2e16bc10685938b261772652c06f02763292656c1ff00a2094c0cb4cab857608222fcc6670bf104960388124995302e402e4c7b8cda194a617cc2f18f61912653c073194d0dd603a83748c8719ac321425584aa0402653c1fb037106460b381908bb302642ec86670b51329601c808a994701440ff8ca182d2065a031c04d00c5327e02881ff02d2066202fc03700bd3276060805c825301c40944c9b8a02162a0bac2f308620fd20b9c17302ea1522097c11f025d32660b680268bc319b42f04c9787a20f7a32bc6570a75170e2e186178cca185a313c6270cda16fa64ac5590b15324e2ac8576992315642ba45998b32189c2104c8f877a149a646c423051e322e31786350bdd32261ee8421190f184c642c66d0c4d320e2bf84390a4d32060af844a8b2f0fe41b686210842165c3154c7f885e050263ec53b0c5631ee332865698f30fe463bc6130c3f19b430f4c7585320a6c11c81b698e7086c10980a498e30084011846698df10d4041815d028131b60bc81fd036d31ae07a83fa98d307ec0da4c6783f206da632c40118c70f3c1ee4c61801a008c1824c5f85320a74039816b03f606da62ec2a90531316e02680c300b9316616c836e98af315c526832f1489315e62a8a4f0666290a62ac345065a291a2dcc64d0b71314e116824282db05b40b785488637014c18d4c5181b20f62627c42d073515ee2ad857a989b0304625c04d00b9312606980f0873f10b41cf457d883a15f2623c4f10b0131162ac857898870134061806086df01d41b74c41888e160261fc4390b010e1621d858086ab01d4169838480bf0134062835500bd0e161c2836e987b06340c28026987710d42c04c3983fa06e261bc171036913161b684c48c7319ac31c4c3589e230ce216858098630db42134c2f88a214ea616c3c5014930ae07181229853150c29f84a1093608040cb4c2787aa0f5c0134c2584520a8c1464c2387a61082610c2711019) (ReplayFast.packedGroup 6 0x29ce028804f05560982529ca53037929be22e84dc94d30b4c1b74a5d8ac2162a4d9c173032d03fe0a480d101fd22d6020830706160fc41b147df8282035409444cf899e0b841b947258c7a18b2391cd01189d14ce081826a8a6315342a785510a9614cc298858d0b1e22d4324862f11be253c391872513ca0aac2c589df0a1214142118421014a27a408e836d136631bc3ef811f122e294e1198298916b237c4a787230e4a2794155858b13be13d42848505014a27a426084c306da06844d98d3d116a068c5ca89168c4f013c081801b014904c63138130826b01e409a472f854a0d82396c03300c51ca6174871388a211aa36fc2e7096e11aa36ec45508f11b6e1c086070c7d1b6623d8479008634a2311c4510c46130236ac2ef05f6009a09ac1350b860f8a360c00d19bd00f601e80928d73299c35c85770ab21ae60cf8ae10d82163436246a3833e2b8436086d50d4612b435c46a38daa299c36286b9095e15f435146d58abe067c57086c10b1a299c2bb86c48d7b01bc03984ef0312077a0cfc19f0d3519ce309861f07f5067e339819e8d130f3c6b244d9834603d455a419f97261a2426c8a67198e1b44349819f0e561b445c98693014201cc00e8071023e1a9c39881a316662ad41258197165d1a9e21685d4833f331c050807500de01cc00e80710e2a01e435381a30e621cac08f86bd033e1ac622e850509b91a9e037807300e2359c53546918abe326a347c68f14c20de452e468f86f60df4583468989b21b7c339ca670ce61a0e20d8c448ce72e4c5d244d98ce62e4c26c86890db2047c037807300e2163436e87210db6068c53580790daa0e6e216839a89b3331c533867309b22e4c3418b931a6e1c9c26f84e90d1d13663398b930d221a0c5338cc709b216341cd86c089b31634050807500de007c039801d00e21a9c389872900f2047c53586bd0346067c397850508ba14d426c46a78e421a3e353872d0d1e068c358472d814201bc00e807100f2065c35e472189be33ba348c673172610b4348868303461a9c358c07500de01cc03c8a8906da1ac2348c673172610b42bf86908d7b29bc529824b14d11a4603a806f003e002c03980710b1a1af4348872f0e421ca43898277023e01e4185872d05d629ca35eccef0d7929c603c8a709ac70bac5c2c6590d9b186c1ee46cb8c361962363c4e70b0119ce3638a67198e1b34038867304e62e4c343811f157203d43654a6785021b145338b84873713a41cd4b858d2a2b843934b3588320fd2570c06f00e6085c6b14a678d36299c5c98ae094e3294c534824d14e12b862158ba4952307140e08a9095032a040e18b84873701d403783bd0735299e66382810d8a2e4c533858094db11442364a67803a02840cb8699048235bc5708b3509be1a9c3588a670b1a1a42533c06f00e601c408f807914ce29b40e08a6a966b01d403980710d061ac435386bd023e2cd2570c1bf013635bc05082bd0442137c353807500e61af457086b09adf13a4393c58d0d811a3e393868e9adb0db42604d6b86da10826b4c3cf080a0f7a6b3c11f0e5535962ab80f5080a31de1fd8c7707bd2e9600d800b01e12b860d1836d15c22e925c9c42f1ac92b86570824d172535960378071165b057c0a04b2b88a2068c1b684c694cf01bc039807114ce2cac0e18b2c966b068c1b68b349ac713ac0ee4d618c7a17b26afc62508d51c9e08f872699df01d40398cee9abb12cc3604d5b801600740c745f38be60b2a6acc1f902e206621f4c0c71ab205a465f856303e6063c10e822109ce115423c82c1045616042a4826507d204f46244d5983e6354a6abc85d10960b9c41d4d558a6214dc1fc417782ee05e42a44d5382d206626a8c295024d0e2621683890b01353e06380a49a9b07c40e58d4b82d606d26a0c0231a82309c0784d49896e12cc4d14d47895a12c4254899c88df114423745f59a8a0294038829c8b3f185c322453589ba138c1b742518bea167a127c24f0a6a094253ac36d14e9351603981fb0149038607081288133011c04c4d438086009a0d2c165038a06926a0c45f1a7f158c2a44d3d842a13c404281dc890f0eac24383149a77036c08042258aba09f42bc41d783ae02f4047421f844a027c10f4b95854e08cc14b4add8596339c2254249972a092456e4d39889e11b269bc42b0b0134d621583f49a67170c0994d318a8611e2697c4df0b0134b627785808c4711ac3118644861b139c297418388b6060c23d4303860600441864d2b817e023a694c2d30609349e2ba853d08f534962a2847e9a4708b414e4d218c2a18e4235853707b9347e1e1844a9a3b185c2f54d1b88ae135268cc15f058d345e22d80269a2b116c22c80268b5f08442d74d1382ba02922f3c217059116fe2f385be9a2306bc26b4d0f88ae11ea686c2170a55342e1e480a49a1311442634d0789d61602682c3d1084d172603780bb014905460a885c900f5340e01e808c9a030dc41ba82d3073d33fe22e84d4815702ac1be802f00f933f61be802f0b6133ee03880a5002a048a67cc043031e0094076830a815b02b4017837f00f909de27082768baf08f416b449388ca175a246c02301ae0364152848d0926152216ec2dd05b615221cac42d072933de16b8304864318d4315842083930c840e44cf58456090a663c01b0201015e01480568b37)) (q (ReplayFast.packedGroup 6 0xa9e153810304c137e614b82c903e202f4110429b80e201cc14d4df59bea009c6fbc1210c9537be6f48121020637ba6fac2390476009a63ac29b053201cc2a08c749be70aa4163439d86ea0e7263ac2a918ea0a6c6f8c1fd0b1537be11982af0ac2377c13544d1852e13442a44ded832637ae18d84a08dbb13b436e45338aba08cc14b829918ce04842994de984660abc14c4de784660abc14b4d738abe35ca6f2c6210c55378e6f184b30972266a6f1c9fb096e269a0f9c1f30a51378623085489bbf319c14b464b853a0a640fd81b6868b13a4218433f868a0cfc1998bfa8b8b192c2e2813380f204ca686c4eb1a19377638986cd8d9a18fa6edc3d11bb30f3c4f04dd78aaa31f26eac2eb190d18ce2a085768c0318cc3004dd3832e12926e8c2eb05d225c2690c2eb1a41373e1de83709b9b0f0c2964dcb834234226dccdb90c7d330e1ff8c908dfb005437e461d998614ba2dec56304cd046e30e85bd023537261dd85269b8f09b46494dc5883a15d26e1c3c30a4d370611982a7053136fe1e683de9b7b00ec0464dbb817e02326dcc61b07c936de1758c629b6b156c2524db3896221f26d8c4b3096a26a26d7cc8b052136b631e8d089b570b841ba4da98b5e14aa6d3c61b0c7d36962af84a48dbb0bd436e40db84ca036c091459f8b3e0f7a2d8c04b0b61368e0658222944731442a4405b9446016a643c3d11a0a321c1ee4609816e18226d0c6350c8a131a365c44f0d95062e0c5847e9b3f0eec17a835e9b0318d43224cab8be20a42548c17103f206f21a8c351093d1f7e21787de95032a445404b8d816632aa1d6c3ad1b0110e619b8b8c81f303e421c4d49895235226cec1f51a9d19462748650966b10ac59a4d9b81b6040a687c4e71a1d346e116829698db138468d413f807204fa268c4d118d930de0fc8c369b3310642254d9782d2065a6cac41d1921192611982628853192431784289b270aac52e4d9183e606726c7c169033536361b782769b17115c270847a8a6b14d426b4d898a8e099a6c3c22d0531361605f80909b070bac2374d7d896a35f24fcc4b5095e12e44fc4d8186622e2a6b8c56308aa126a62bc849095a210a511ca2318ad016e5118a4f00b62942511ca231ae135fe4208d7d897222026bdc2eb05d220e26bcc4a7096a12cc4d24d47933e351c4cc40e381c604a26bac16b031d35ce2a482d71acf11840134c6782e2319a69ec21d09d6088a694c42f1a0d349e008831a9a4b0f441ee4c3f888616020a8c0a902a12f561958c0a971f0f642a44b8b97160cf41a18c14971b0cbc6b34b8b97162fea5afc4e70db9292629885708d0310ac07845db86660cfc51c443988722ff41a58bfe88730d046b940f986560cdc19a8c0c802b0c8c00a80f90d020cc419583351492176c21c8c08949303e4340801514460cd419b832b0646160404e8c0c94470cd419b833118351a0600a80f900a635c400a80f90646014c21c8a23182e0d0c3408bfc944703e41a5834108720c8c0298bff0d03160404ec09d071a34941e540f9802a014c02680f918ae291c029804d18ae2944029804d18ae0cb452745db803200241f9842d060903e600a8053009e013422085db1462285451a80f91445176e00a8323013a014c026801900121a041e58a490bb60ccc19f8a39060e3494120847b1a4e1b0c22a84b10d6d176e5248b8d16bd173e2e785da971b0c8c04e83cb1a4a30fa5afc053009a2c0e52383271481292604e8323079610e40268053148a0c8c2c08a511a4a0ca451f4681802a1984029804d0d0228266ba8a448d03014c026868114720cfc5234681809a0c9c1998a408cc30e3461f44a3821605140ab40af8a0a162a00ac43d002a02bc2518323086e1984192804d0b0229041f88d788cc3005405784a3009a293a2cdca4906fa2822251c323009a0064004832f0652128c51e40af802a0c8c029804d0032002452180af0676128c51c40af802a01340298a46802b0ffc029804f16060cf41a1832b002a106c21e8b0b087e2d9408386810cfa153c2b886610c3e0fe41e9867e802b0cac19e82e3087a014c0278015001234f4585843f01e22d94120812b015e041c0a2859b171d2c0e21e832300a600640048b0309462f545ec4b03887a10fc5af84371a522c0c1f88053171a2fec19b8c0a971b014c1988b8b86922ffa581c0af0646014c0278015001203c4120812b0b0235e45c68331160635ec5c54b8d815e013c5838b8d1af705142cd4d798032002418484ed06092d7e1918053003200242518b5f06622d82251c3f1094534a61918019002a002469483f106120c140788d7789da30ea694c053009e35dc1988b03087e34a26bbc43d160e10fc0838b609aeb28fc1948a5089470c2418284ed094535ce1a18c169ae335c41a38349182d35c6609834b182935be2b881910cc103e608583f70cf9000e2ff85fd0b7216ac00180f89acf0ca451e4d6588aa11ea251c015001230ec078449f894614f424f4d3d97be0cac5ec4d29820e2d7a692c019001213a4273830680a3157c028467397aa28c21f0c557079e19cc1f04cef8b1209aa66fc4e708f1331e227846a9937085c1654bd586620cf45ea427f8aba09fc2bb4b338aba09f45994a0d941a0444511405180a6014428084a2988b13bc0c48d2504852cce028804f0456099a597c4550941) (ReplayFast.packedGroup 6 0x8c40134943846a08dc01346a1802a1a8245bc201033104e620781389163039c01347df906e1ea6407826f0ea51cfe13a82710e7d035e06b80d90a911e6662b8846810302040a047739a26029404087de827304e44a4440f881e100c20784110ee9002600b83ff0ee600223c9c1f104411dce0af8b9305520b2468d81f10f511d6e2ac82810af11d662058798881f250c205877280330064684840f080a263a373c9dd0f5a10144f5413992a210143be400999ca005c09c800888031034209879287270e4c20184110eb50e4e458840b0eb104e607683ff027216342c78937129e10044a3415d9256101c4a14139845a10bc1dc844b02ba04dc14c864b1a8a0a72004c42f0b0208b445b80ed002e0ffc6c1844b0726050400489e88033272c3cd84091305002600c8139001216443734d83845a03b46c18559026e384a6c1c8b701da005c4f4ce3b13d234263c684010f4122de6ca8d090efa16443d6475d916622dc202875c9a13005c0768d9513d338ec20289eb0b22254200ccdf71bf600624f0c92d117a03d43b746df88a21b7a474c53f07e911be2378c308f53360c2178e371c8517d61e485f48bc31144260401781da005a299c2a9052d0ff62558a00854f0f0c1b14083896e12cc423401793c214cc4f082a7002e020c2f0858d13d223a41fe87a8802f278429980169a0b198c2b8453382be10bc68285410a66160200bc22d13c231d409082a9052e057c16481f1036e00941ec8179002e068408e8def010616345c9842f0b0215242798df90abe38dc6e58dab1a1212a44424dcb91b227344e483e10f3137161e989c89b570f441e789de9b07005c0db4d059726057c15482970592084c0db801718e5278611689e0990f03d457c49e193c2020c2c78829106620b46438ce5104d278640380829137163c2c6889a900f1634381c58f1069185e1e883cf129517862c689d88b3f0bac381453385520b24290858a810708b404144f789e616021fec3cf07f3155c07a8c7680ff168c03f43e187a6360a127c2e9096a377209cc5591b95020e6fb8dfb085e04e40af8c75055237bc164829703e206dc00b802507b23914041858118e613ca041c11d06ea020c171824f1c82108c31586171a4a272c1fc88da849f273c4f088e31c4a1e8a09cc1390ab20f8427b8e4107fa222c2af85610ab2152c64389b511aa26fc127811d0ac21564403424f98be0a642cf8243054209b41ef87910c2603d42f0861f049d0ff62ac8864849f0ff4245824e89ef156443d43e18ab20ddc7168e4119ca38ec2af856109ee16441f0896289ef1564672888c87c32544460896512c213dc2cf811d1b061df209cc13907c221ec72085331c2604746d58def1a0936ae17586f69a0b26d4403c8d51b061e42381c2e912e914ce43d8e41139637bc70988db023a0fe66c1879a87c30f841fc83d107a621621fccdc51c2604741fc85331ba21bde1ee86d79c16184a299cdc51c2604746438533109a108c31586171a4a0ba44618d830efd0fe6299874910b2360c40243e1905a10bc2c084f31b8a0c0c37b85331bf60fe41f0885b0cff0f3c43343f98dae19fc381826f00290f866e28d0b10b61c2c43b83dd0c26187c6ee872d100e219c2ab83e107f203d421c87848e170bac6fa41398e1604e237bc2b10a06162a09ccce51c7637ec6fb8e13003237c4157811d1c72390409c85911c7d04e62a4844d1be20ac408e8ce51bf610bc4b286f712c638f471b8dab12c2129c27b8ddd1a0a04e47114e3b929216444ee4e3986ee38b64ab85911c591c2e6fb8dfb1c2600642178c251c8e16446e58009802e002402680531c7238ec136870a9c8f372c373c017001201340298e391c761b9c13680149c8b15646f84e439a26112a6fac2e912d5351600b8d449b5711846fa8dab0082020a720c3d107a6272a71fc9dd11d61eb44f583d11b0538f616b82e1010538ee0c782429c7310741dc83629be313442c54dcb8a9237ec6e58e37085e03ac09b844b083a36ac3368082803314fc1ec801905ae0b7c04182b11be20a5a041c42f1c6e0e5c04180a49c6f0efc05247258e4a30c271acc730595109626087250849359e22f8d669c67010c1838e31804a063a5cac36708410a9e1168df7172a09ec63382a69c5f14042948ce70a4d167e116829d0342167a716c9f519ca26da715c6290845176605b851703d21762714c61507bd360e2ab8d829c2f0a0c6294d099b4e0f7c1718619072e18f41b38d0888df385c2374d8381ea360a713c2eb05d225ca6efcc910c7e0ffc30d8d249b07379421145998b3218da366c2eb079e1b346c146498466377c3244df7804237da712c0f507c1388e1718367072d15762ae827d0aed388601f8cda8b3f167c70fc451098537966f283fa9a0b341470ec7250981386e01283d89b970ac464a81fd1a35369e1f18da70e25321e1b682eb1a4a321c30c811d0c7a372c14e4e1985ae0c1a709c64b053a00847094e17990a18da70ac2dd0549384e01283d902ed384610089b29c1f157c2c54e0d8502324a385c0150e15382e64284229c130bec23e4533855e14ca703c169094131d61548c7498cb0b946324c7d98fa30c2702c45508f9380e2738d649c03139c24043818702181630286189bff0f446184d3f88aa34fa6fec85f096220ea33bc0150ced37ee038801d0c95))) (q (q (ReplayFast.packedGroup 6 0x164215804f012a039c0a685810666045404e802d08960e345c98041056e0b241288ced06460bb417b8045014606fc03d85a50b9a05540a38145142d028e06584f301460882022c1070089028e05181f703e222c423284dc822b0534225838d00ee050423b81590592075467c40959cee0fc413480590b3a013c15b8389037e128c054802d00f616842d285d30b9a055404a8147028605142eb80d5024a0a140d285f7022a2b8c14a8afe8bef285c6a88a10871339dc1f8826900b216741c484a28b3b16742fb810b021228d22fbc59d142a045c50c459d822a044c0838af8871317dc215814d07e2112c12882b7015239dc02783f1029a10ac225826900b217dc0168679038a032c1c48d1f0b3a041c08587931455167602287931421011615b811502262be415e804515fe16740a3863a8cf302a4342868700f6339c2d285cd02aa051c0a28a17022a2bfa2fbc05904d20fc40278e77056e0f6c2fb8415013917de0a685dd84820b2a251c24101390e260a68e7707e209a402c842b0896013c19184a30cd20e221edc3db022a041c57743db87b6284a251c32304a10e261c4814d01520adc1658241013a33842d285cd02aa050c2eb841781aa048a04ec09d022a2b6a20ac0a919c217742d280950c750e261c4810707b7042c516409d9452042c50740599a6e01640a6809c87132bbc509833515d50d3600f8306813b10ac1f8844b04a20b24165809d071a0fb4020834d09ce0c1c00f8e82869b02741c680410796026c2c3834d0046035c2388306869b010411e82d70a92345c1834159855204a202cc389056e013c05481590b9632d4134814d08560fc42258e7706460bdc1a68059056e05642e585f7029a10ac68f85fd0ea20f6c19184150e9a12cc2538417148a3a1c52544159436294420a8a46871310ac0a683f106aa112a1a5c17703690cce1c48a68809f128c154804e80af05dc634404f885605341f8812b024a3a040278323015239dc09684a304a20adc1658cc50bae0d2c0a281570b9632d43348057066628721a5cac114160d2c56145d79d0a287c0838ac0894705342158e81009e0c8c12882c88667128c19a83331441128e50f8337169109462c0838d0bad013e740812d025639dc0a682b708560f6c1f88d37071a03a402782c7059209ec67680cb0bae0d3412881011d1202a465b84a314162aec02c8147199109460928ccf1a36028c0e68220809f03a47408d3707e239dc02782508baf33b412ac0cb0795094604e838d029a010409682b704a2040c74486790eae339c27785870596175c183425182560aa4092404f88560fc40748e811a6e0e340958e7707b60bdc1e2834d19f6053468f812d01520adc745804f196e128c505811500b2094420b404f809e0954080857d059639b467381d50e2a01e43684e8b825a040c15b8cb71d16128e054810b09453a2e5058ac3022a1d44259874c882b0fdc20a44a38946172c65a85f700b210541fb8a1c9d133a1465b4e87859e0e9c18a405980520162742c1150216282a65bc0a9143e2b040148145020e32dc0ab4e8399da0f2472382c88eff15442a788c68eaf1dfc03c87569d03053421583f1089539fe27584e9115e01e44ba4e7b801a39ea73ec229051d333e6678d1a99f70ab467d4e77829a10ac01b8e77018a112c20c80629cf7008c18345b3828a16cc07b4e77829a10ac73b4e7980be112a73bc03700be01841ab844a9ceb13942f241f982e207e40cb4d979b2e39ce01a809f18950b6616c82a49cc713847314e7189d6076a3aec20103390f96280849a8237046c1f2439387261d72737c45d093939b613d8cf49cd7010c1694c8b9916108a734c4e909e2087a669c0b719a5177e039806f03b21a521d9c0b704160ecc30885de9ccf0d343344e65837206d40bc84d49cc7115c26b4e6189fa14a272fc4fd09ad2b6e0838ada97a709345e94d1188ba3442269c4d306e532de65b80589cbb13ac10b85289b9f0f9c2a44d1189ca3442680c37109d2373c6804d41892e22da545c4df1515060e27781828b5b00946a04399808e16b2001c04700050e5e1cc857f072d396e0208c6101e1396624f849d08be0c6a72bc14f0b8539562af85090b15394e2738e519c5e1a42182c0410609393e1bc8b729c9b058472345c387a20f7c2e1812e9c97391c724c58b058e353e16281f71a9d391e15680a49c8b0ab42c581f7197539060b082c89c4b38941104a0981f2282205cc0b9011d384e22c82f108f12e7e7098480973b151429e8264892b12542a44b87846e04a25c0c1df03c208440de4b7f84e61d0a543c14101ca2a1a0aec15d080610344964a8b89f6135a543c071004d2a065408b9d150e071c5bf42d380ea0b4a541ca83173e2a540e28b8695072a0c0e081c715152a0e54181c3170138fe04d80a1043938960f881f709ad343e7128d0e9c7b07c40da4e3b83460a3271cc03700c538de273847a9c5b0afc6c34e2589ce115c36c8df485a70b4c0134e23842e0782709c30508b211ea705c21703b60b246fdc1fb03790b7e16f836e9bf3040c1334df783fe06626fac45709ce31b426d816b1b0537667208dd9139d250e2b189430a9137c616889ca9bdf099c6e5c0df0a9128c619783491461365623d85450485360e26d84ff0369351623d845908b63426072802693d30a0c12149cb845e) (ReplayFast.packedGroup 6 0x1a42214c4e70851321e2808d9298f331e4631465b86ca196c1b14add885e2b7468c40db8ac237a411982af01b532062178c8098f7102c6434a77823e29da63ccd5f0c3104d617583cf026929065208c129877141467f84dd09ca30da5e3c5611bf12b5e22e84610379295e1e1841e8f070bd466f44018f02101c20047818f02102c20889768f031e042018782890f2b5c2438a56945b09a4003c26504ce07fc00345bf850228b2097c11f029e0a8c09785bf1cf928b612185410af10f5e27083d507ae30f41f68a2c89830db439284c0974b047c73e41c38556070a5d0c4e318752e2e1548e48971313845164655845219525c3ce2713020b9c4d745218a42160211ac545046e08d436a8cde95bf0bd40d24adb80a637c251dca3d06f628ea428c68f160902ee05d8adb10a12b5e03b848715ae071c56f4b8385ba0c6a5b6c00f004203c25adc1ff05692cde04f816295c70dfc1be8bc695b7355c05d82e510812b6607580e51acd19b6020866c817735ec6ab409181760242568c375072d2b2627e8d92957700e40a04a8d85d6369a261c4c31ac20a32545c4e50b0129ee01c8dba946b2db41be8a7a93f302ec4fbc039011921f616e831c896b12d425384af108112d642184b510f90ff651a89f907fa12dc25889f687fb27e44ff846913f20ff22cac2cd07561652006c021001a063a544cd1508f92a162748c32950313f42c54a6f89d6085c29744ff89fe0292535c2eb08d5098e22a8e08838708ac736827b058a0b1c131803f07d107060e18a97150a07045464a5587720e7a526c233170d292e29f854704c9291610b82c494831bd419e8a448b3b13ac27883ca8233167408c41b389c206cc36a8cf2811f100c6db403b817a00ec0478c3b03a5071655c812d14b5070e0e18ba1038a2e220e1c1c703862e0a51acd471a9235e44d54a2b82d21c9a0b9c3cb1456311a003c1730331000e1d1814502160cb41fb8003000a001a001c10b065a05141fb800280c700d403145d187460c942e84a2d88ae11fa515c42d079528a627281e083ef07dc66a4a25870e160224cc4910932152224ac48f0929285e24583148627030c1af400380060c4a506c17703790b3e16783148c13145c30445a981ba372a061c04d018602920f3c14703ce16a2393c2d71a8502de05b851d076919262b082af0b1613f432446f58dea28fc1988c088deb0c941958a4c8de7090c378c03f01e1046608c8a2516b604345684119941a043c08c8ac8890f121c0e281c114b1121e52a81c315b10b3616684868ddf350424b8025054903f60a283f701f91bb6008831c8dd7010c18546e38b1e20c2370c9310d93163c4cf409989f639ba003c0990006001c1894065818a019235ac331064a2902351c33b18251a7e36c83028d2b137c64884fd087a149a345c4531ad90f9627384550a02157c50b849a87371a2c364427f8a8614fc1f24055879e100c1ef40138e4e09fc005805500de0074009801f085e2a1a13fc27f07361ad450987210b1e1a7c34a86a30d171b8434546a380160074351818f1cd91b8637986ef0dd601d4370469f95c21a7a03ac1a300e91ad65d2867589ce34da03ac07500de01cc0388079151229ac1b6811f0dc515ae20c8d1e827b0bdc6988b34823701bc0398ce880ab026c09e8163085e1ad4363809b027a058c07686b50736053413f801f00160c2c2c7856b0ad219d437686f10dd612dc17586e902360f0c02a843f06c91ad609e827f0d03163c2c686f4827b1a8c09e86b51cda16046ad84e70e4d04f600d800b027a1a02393c72704fd1a8e50986a28d6b2b8435e86b51aba09fa510c27b0556099250fc36d1c3a108250ec4e91b912866050809b1a7a160250bc01f0a02149c1e1831a942b01d40398a6e8d3715042a2849a850b0cdc5c5427f8d8a157413f8a130d3509fe6498241014209fc14282b50d3e1a64151809b00de01cc6758a150bbd09fe13f8a130d712856037807315011cd6050819f05691be637c85910e69284e03980711a4528462c4849e8aeb157c22e8574941f162424d447989da11e2505c55f1bc1275e039807504ed062e2778301031522c60ef80bd01191e4e629803f0bad1d5e2c6894e8d0f0bac38946858182336233cc58d0ef5199e15980a48c772b840cf45f7889e14de63d846a898b26042c68982871f0e3c6814429878e14ba212c42506da131429b8428884b0db421245d7835e06cc0c745d38eba364429445cf85020aa464a8d4f1be5173628284d6894b12942d282570a9116960ff89b28b43035c013459984ce37bc0814395861e0e520cbc173032d15d6282849a8947003c333419783fe095c0cb44658072024a104c4ef031235920bfc4ef08f505962af8505093902c61d183a5178900ae05881e502ca00ac0e082090b9e05fa05cc57f028100c601880b8882b073410f43db87a21144175846b06da16621cacc63079e31e21c4c3d31ad50cce22e8a8a834b13b42404159877a0e520aac4fb19fd04564f387a7080a275a073c06d00d62cda051c1ff032d02760fe81bc812b106c2ba406180220182022c04511022234253888680f7163443f4045808a21fc256887c80b31634406404f8b1a2082022c4a909662212016c2b7085639dc02783f104d201642ce809501ce160408a809d005a0af420a83da805b02a473b83f104d2)) (q (ReplayFast.packedGroup 6 0xec4658807c815313ac66840978b1a20d203fcdf7116e2972038c809110209c4417406b91d625941518926800b09a4120800480d31a3c428806914bd0016002804b9b2e08ac6cb80351896027c6a9856301360134132804b01aa359a025c0351896365c04f8d530ac6026c0b485a10632283a002cd97006a312c04f8d530ac6026c6548cd702d20134002848f0456125461380d718fe03c2002c05f000a365c01a8c4b013e354c2b180011ae2336c0df804b08be126a034c37f1621012e6cb80351896027c6a98563018a029c04d8ca918b6335c0b485a108ba2c2458c8af114ca2b4c5618b21161e01a40178143074a07a42d840059b2e00d4625809f1aa6158c06280a7013632a462d8cd700020c8c026805f1ae2126c0028cdb08ba117c6b381bf00d20394025406986ee1a3c1b98b0506fe297a02fcd97006a312c04f8d530ac6026c0b4849106321682025cd97006a312c04f8d530ac603140538ca918b6335c00083230936117422f800500be2b441b9804a80bf316c66b82ca800b29840348004809714b403f8071076218342fe804b0a3a20d43c7814f0fb9012e5798aeb059a2ba2002cacf16362bb45858abf160e07a402581430b29000e2788a5480030c8c01a804d00be0d3c1ab80050026335c62d8d97189632a404f80a71aa6158c1158a2b0002034c06b80d508aa123c66d82410a5a06fc07280e90af61b041bb84f103ba2b5c6e08003159e2bb458b80b315ed000e03f800315822c7c5868aef00d6050c0f4804b03c9000e001813880ff33645638acb15aa0e8c0f483b28007000c28e82bb076e296c0e2807f0c15000e5798a59156e2b9c288812d0ade1f9a000cd97000a08ac1a78357064603cc6cb80351896027c6a98563090609146548c5b19ae004c02f804d1456033c06b80d508aa123c66d82410a5a06fc074857b0d8213c40ee8ad71b82000404b80a9016a0e94058800317ca2dac15d883481530e8c1d58bcd183a2fc40598b7680030ddc068800107ee0c5c2ff85b901fa03fc07d811116450006023800114fa2c945bd8b5116e601a40a485d88003011c0a280e7021203dc2da85bb0b46180c3088315000202a45568ab308d22a52073cbf5176a2a7c5f681e900d20792068c377014e02d41d8860d0c1e16dc2f1859301a230645f08bc116ce07a45c640d181a22d5c088856f04f103460a2810b01ed02d65b28bbf18262f7c059c2bb027101c61d183a507423042001ccd90a3a14445e8851d0a222bcc0018bc480cf22343fe8207106d01761d28ccc800b0d5c1a7805f14fe01740338071000a306c60a83f701aa2d1c6548aaf025a039439d40718212042c036c24117e5001603380d5019e29fc02e81451b2e09141ab834f064603dc2db85cb000a2cf40a98ca9154d00160678145048a03dc2dd8603016a036406a823702d20e8c0388483062e0c541fb800500da125460f8c5b03d22f3a038cd5901ce078a033cd97006a019c625406d828a0e8c001839901a22d22033c169009a026c04f81171a2d01766cb8169009a019c036805d01a6097c04d8d1680db316c57840679b2e29fc1a7805f064600d40b4804d0166019c0a38b19161e2c041d1804b195a37dc12e825715f6120c15d806d01aa03645618d3f092a01ac0a18cdb164206fc0f4820c80db012c0598e6b0e4e2c540388073059e2b0c57285fd028601b20a3c04d028d019e6cb804d00ce051e02e80d304b6097c04d8a2a80cf0d3c587824100be2c6453f8d9706ae05a4026804b074639cc03381178ac6354a033c2b9028e0a840598b1d173a2bec06b81171a2e055c03381e70b8d29fe1a78c9d16d2017c5ba83a306ae2de401a8169009a316c6cb8c4b19522d4c122809b013e029c53f8d5300d2158c68b80cf046e034c06a80d915a62c9c24a83f702922df40f48cb29a2f08fc39342dd8ac635c422a82dd0b41340e1f68c509653104c203879e958b0f2429548d791ae2b540a18ac491af05240a28b288c9b06bc326475988061d623b1c4a91bb9168602680330b411d8634489ea8c1301e453245ab8b5618243b284030ec51826202841111c116ae3b088d70816236a0f2c3a50c1101b603681e50b5533fe1628e4d059533ee155827b1c9129ae1758db914d533e62a08545093933ce1598e5499d7141467f434d80160d32674c82f096e2092645cc8b1cf9292e52581ff068102a6054807c99c30a8c73e4cd999b22d3c2898b7699b314742888b54941b15042a38a0c81bb03740804cd38a8a15042a381771522027424e45358a0a14d22cbc3d30b2d054e0a181529877117461d4ccf8192080a001c0b5000503f608580fc94330a0450c46b5865e1ad2510c5611441173e50985ce88d30e94669400988d2002200bc469002d1006200869082b313a40ac416588ba0592664c2171ce1331626f8e5e993313ac71149f9827627e25fdc137082d2e062708cf282ab137c0aa438f817e0e3a2d6c01f0b5929062758e0a947b137c6c147a989d62e022ecc3a50bb110060288e2e8033100400c473f8e7e1ea237ac4b71b650d1e01f8c9882a702a40a941e38336066412281e307310b3619482cc868314fc6c4433586821bd419a832d064e28f21a0ca41068e0d0419c8a42868f2fec1a38a38948329045fe46738ce62f7a65bc53d0a8a21f263cc44f0952100c63c4cb596b6) (q (ReplayFast.packedGroup 6 0x8360108e1a815f03ec0574197848a240a0abc8f7080623e207dc57502ca316461d40af8416131403b83fd015e0f3418181e905d62cec01a80fb1356268c127854d089e2fdc29b82ab0452233a07dc27901a218fc30d83e2815f23f410688f680ef01dc2bf80af01f611746758c59032d03ee057826f015e097c057828905d603ec0ab899481f70a2417582a701f6264a153c4b500ee02bc14482a705d60c0c6488b3b07fe047c69286190c4a034421787d4857310dc64842a785d623ec48188ff1bbe0342144c257015d07b62c8899c815f01dc2bf80af0abe11742828ceb0b16316425240af841601dc26283fd060607a41758b3b015e2654481811f085e1f62057c1fd05d62cec106811f0b1a10bc3ed4077815e0d9c62c81ed0ab20dbc1708549044e065c03b896b12e6259c4b6896f07a2113c2c889290b0213246c988c3050f375c21041978ab215242828db5032e325203bc07704bd09c62c8898080ef0d9c1388991132a264c38580d10c7e181c1c180771516229403c87d10b222cb4497427186ce081c12b4157934632441ff8d250c3218940ab8cc6840f0bac1e88c9107fe32220f6c20b015e31642ba80af18b2081c26281ed07fa0c0c1e88271120626ac4d1899d170e15342278b3b17520a2c29b427187a207b41fe830303d20bac59d8bff17520834145827104f316344d24271889e14dc24485810992303a0f6c4cd0b0102be05781ed04b609be4b985911c1a24a212dc6b104b626444bc899513261c2c07dc0d10c7e186c3c280fb1309096e358825704b6097e4c0859104bb3834495425b85d6211c1e8825b19220ffc69286190c26189430f80d1002a26243c487070ab233ec465855718d5096e25a85911266377c6634257933a1644706893083db02bc10586b10606081c1fe81e9098a12f41e882eb17522cec6028369041a0a241458bf70b121374607844d08c607b429b831d17fe122412b8e86841b0bac48288ff18f223e2057c20d015e32540f7c4cb0b0102be105820d1516081c0f7855f015d07be18183fd03d2131461b84bd05d62fdc6028b9906d20dac0f785810996303c18f8bff0916285c12bc60109f1093e48189ab13460a1c2a685f6848b163448242378aa6113c32e420d83f6160427285870695082e4ba858d12e5081e4ca81fd8b1a265a0f4c99f0b1a26720f3c58f0f8507964c1859f133d078e00a849283c3141468841c58a0e162a0adc46306dd055e25a884682a7137c730414989d20e7a0a3c01501d634220a1c1430f1a09bc468414384e209d43af41178b52040a089ca3b1409044650d811315a504260868109144d03f60c484ef1b2903de2ce822080a713b46194051882229aa00ac01504da03dc5398c930d861a5c139866e809b0f3c12740158d420054361858d0d7e005436181110d56033c07e81170d5e014435b83c3009a014c1af82e309521aa43598c631b3e139c30c86a50a4e18f427a84fd0d161aea08bc0150d860f0c026805306be0b8c02881110d56153c06780fd0ae2198c31c86150c86318c38e8719198e1c6c6cf84e70e22149c27a84fd0d161c7a07ec0fd0cfa100c33d41118786014c026843f06c5005608b857d0cee044437e80150e020f3c2028b3307f21b4a08bc28101ed044607b810b88361d6a07fc22d0a6503ee2028c6281ef1a742c786c30216107464880f701f609b400a870d0d3a164407f8732821703ec13686a081ff014c02682a68113022427881e081fb1044205871681f71a742c78c930d8503de2c7869c81cf0bac63c40d1889e129c23540cf885615aa040c15b01010316154829b171502de42488810956221a053c0a7149e2f5460a40ad8a8a15042a384a11c221a6a055c4d509b607f41a540a983f62832053c3ad0d6a291a041c0d707da0d1a03ecde313fa36c4501405f80be020c6bf887e80bf22346be884880bb0ca4351404b9702175a023cc0d182e0c9460d4035806a24dc2c68938806b163c2c889aa805f000403140058d021be2001c95d0b2227fa000c03518960314001800100be0d6a001c00501e600d40b48c5b1b2e312c04f8d530ac608fc120826501ce336c054803502d2000464e8d971896027c6a9823f04820d4c62d8563000a03cc13280e719b606fc24180a701360914654835906460134001804b015600bc27a849b08be359c56c8373019e011c02e807d028a02dc2d385bb01ee04245d880ad151d02de1d286030c220ed42888bc31d0e2f2203ecb4d14f201f45a5405d83d2145c02e860f0b26082a023c047016e07a40688b5917ce2f6454e8145075233f2068c0fb16c2034451a885481f70aec08485b2816f2d3c5d98b39177a2a4c0848ae3025a1ce2055c563009a117432680ab0b4100be00280f302d2000401a8c4b013e354c1208d970ac6012c64e823f06a6316c13280e719b632a400181bf013609141ac8323009a00bc24785a1055e02ae3b985ac805f120c079849b11ae117c6b38373019e03ec0558b3f178a30045b58be5005e2aa2055c3a71d0e17ec2ff85fd0b4616e430680f7016e04240558bdc816f2ddc5aa80b716f902ae5dc80ab154503ee07988d71796301c5b88aab17d62d14017c2bb021200bc096815081cf026c2c482dc81a3144c28b8b74816b27ec4f689d11bfe26e2059c36d1ba902c664b811f0dad01f601783a106f6) (ReplayFast.packedGroup 6 0x1a24401401783ca330c00b41e5930e34a43c38689119209f43244135832e01dc09a893112722a143b7892905d624b463c89330d220abc34488bc802f10bc6948d2f002d04d6364819700ee2a14181825b0b1e1e344ba81e50fb6053c4c7841f003204d45b188af0876341a12dc42f1a5234bc00c801683d707ac4224257802a390a004cc4717420022127c8950b1e22ba122cd211a09089e22782290aaa089632e8ce0837b15042a2822f150231a4662415d837a02740fd858a80ef057454280768417022c0088374840f34cc64b41f7877a13a427e852683cf079c3ed41ed87fe112a0f4c4e30b99070e08f8c971a3a39f20aec15d1c1a065e423859110490576262803500ee07a40cb80b1132e1c3c06888d104520f44216858109c626a4228898f0032155c0c88613192d02c62c6884680fb15840e1407780fa383403e8077016225ac4b3896d07a207b44b884510aba24a447a8559118605744b78501196a39620aec2a3045207dc2aa815d097e197a0fbc2290aaa14ec26185f10346338444f8d29023e1f2a0f6c6fb0ab213f426f8a8102b607ec0dc81d7802a342c6d441b983f6399416f8056816302c441d415d84520a1a058c07d00ee0c0c0588695107e075c42240b1802a1594286899111fa1c141e880b10906338c728869102aa0ffc27583711336229c653836d034610845d68ba70c5618b425d843d0c4218f432089871756131c2fc85d11aa902c600a88fd13220f4438289990162266c1b6845302ba3254210862d0c7a131c4c381a30aa6229c19084eb0b5e08a456286671191057627a8a1e816326644c8815b034235640588553130d02c627e855915020a8426f88fd07a205740dc80b1051a11342f784d50c5e2e520dcc3d1044e089413e83ff04ce03cc63b898682b733c40ad8cc482bb0a8447e88c9056a08a40fd80b1089a331203ec07700fa25ac4ba88f512ce25b41e8815d125206e40f685010d2205546c982a112e2230c22885510c6a17ac72e8e3b113d07b60dc83d112da25d44b7844f0a9a196430d805512d106e637d822901a2230a0aec58f12e9055634885010abe11740ab815481c7054c0408526816318d419085eb06ce0a340d08cf080fb01dc181807d016221040f6855f0a021a446c982ad01c60dc441f85011b2605744bf8983118a0db422882290aa207dc190415d8a020f440dc89a906da10843168e5d0c7a05720dcc3d105d61a4415685011b2639740dc884506da11442108ba70c56068c44781fd8452154431a40e388ba055462c80e306dd07b642081ed12f2265c385899318f226120f6c84103da07f44bf898312fa12a42a682071b26231411481f708a20db431a86530c8a18942638b2b1a720684450817d1991081e4bf845109ea07dc50f41fd87a207f44d489a508a20f6c10384f5090a364c72e88d1115e08a46c08b2a840f114450f41fd83de0f6c17589a118f2262a0f6c83b15920bac1e881ed134a234422782290aaa02dc29b41ed9592137c27e81ed03df12a442141ed87a20bac0f688cb0452154429b844d09aa0d9c4c4808f0c26321461141ed85d6113c2a68c790a6e08a446340e3804a374a058c0b1132e163c49740b180fa01dc37080b103da0f4407181ef126a1ba41b684210c5a100431e84eb165622520f7c3d103de0db42c784210e1e18b4200863d09d6057659588ae81c70f4417580e3127224d4499815d0ec5038e07181fc816711441b683d105d602cc6db8b850c320a2c6d641fd87b607be2c789a8816302c40f6c9830b1e24aa058c07709fa02c42af845d02aa1a440abcc5905be1292058c6e105d602c449c893318f224b2058c0b101c7163c05b40e1802a137c27e852702a61c8426a8ce70a7a2a02058c2eb0b1e2694663863f0c3600646924081802a339c52e407d80ee23f447b88fb120a0bac1e8807d12020db40ab8c8880fb23dc1e881571a4a184c64288f918f223fc5ca815480ef01dc03e808112d61bec47a896703de24a407187cb01620ffc3ad40b187a202c2040c83f01c201dc03e8813010211440eb86ff1302164449580e30f9a047c0f681f787a625da0f6c4c1186213d43188c951b2617c41508e7d1189075e1b682068103038403b881312fe269c6e883d10b2224d404086d707c5038e00a85590bca13cc722877281031c2408e811f01021f5a070c07700fa204c4c8897b133607b449880e11bfe18c42f880e309ea32546c982a11cfa2322071c0151bfe18c42f8855907a21c142608539051e0a841408e4881c31c1408e811f0fa602062f2808109e501f603e820a81a300542b08cfa80fb131403b81e900fa26544d3805f07b501f60fe801500ee0c0c0f482eb01a2004c03e836d06e2146428d850f18062eec0fb8c0681a30bac057836d0e26188c28a86da815f16344d44081802a10bc2c0815f01022aec05c8e4703ae0b2203bc0af04de02bc03b825d04e201de03b80af01c2038c1758245132a264c068863f0c3632441ff8db71309091607182eb00ee02bc08e83d119220ffc37b40e384ae02ba070c55908ba0382057c077015e11742af80e181c603842a440af8416131403b83fd023a07a412282eb132a268c0578cc6848b09e4175811d01a207f4057c637190a0f442114077815e01dc13741ef8b2225ca03bc0af057201dc05782df04b62a2c0f78c9518d2))))) (q (q (q (ReplayFast.packedGroup 6 0x7ca1a7c34f005e2cba260cdbd03b911ee009848108f60c041a944bb80c638e424044b58e8a12c43a744b39cba29bc1d08a4487830f0405244ab94de0e2c36342338ac2379c6338232894b00f4018836487330e644e2840b0f290e6620884030f39038e00984df09fa038a041c01301050a2e1cc84a505160e6425486e2894b163c41744a1804a00440c7439985560e6400980771b25126637a81ef83de1bd442044939c42122e13482668913065c2a44099866613ec04c8e5d186d0a2e1cc8c8705150d5e0cb835685f30be40198364800300041af4485878e0292241c31907b21262147c011051d0a2e1cc850105150256115809504d50a2e1cc84631b8613ac145869104a6388467a428b88c60e646e1857f0786287426f828b07fe127c187858f08d711ac2a7882a88d720ac413882d0b2e20ca145c52d0ac6004c225828b0b15118e2c78ce88887101c209874a853f03bc14f4421930e100c4bd43fd89d2089c05e872287f315fc221852687ef13a464743d78afe14a21ccc399002603421ccc39909661c0a14fc0e9004d08ce11982af04d6366c081829f0042294a1d8c58d0b1e256a1ccc0130b1a163c068895a86f715fc1fa429b81aa03c213ac46b0ecd089e2748cca83fb047c1e98c8a83ef057c5c9839882b708a40d1812a82631d1407a883c812b366c6c3409189fa137c0ad4017802e118c04a8017012207dc09841e78bce13f42208d0c826304c4482870f0122025400b842b03ce341c46888af04520ec43ed898f08562a1469789751352068c0958996826302441fb813083ef07dc154829b085634bc63a825d06f507de00b809502ab13ac69b413182aa0ec409881f683cf364c15580768263005c04a809108562a14697883f1a0e01f43bf81fd044e04c43e789691316047c2e28b2a826308a41e981e7023e04c413a84510346120a13ac78b1342102c139844f095235ba0f3c7cb03ce1f5a127c1a31b41089e1fc88c71186233408f83d3091107f63dd88a3113e22ac447811f07a630c422881fd0c5507de0488017012a10ac68388f900fa2a146978767117623d448088fb01ea102c2a783d306da379421041e7985e2caa0aac09111fa0ff41148095002e10ac5428d2f1a0e261c4b6899b114e068c07687d3132204ae1b683d3023e36bc2134091812204ac3c64143882e317a098c11f0d220a84646412b8122163c3b74091802e10ac0f380951a0e050c5428d371a5e055449c8e7f029e26a44ba898f0256265c1e9836d026204746f48091037303d446841318262109a048c22d0c960414012837314be0244566415582aa09d441241558856341c0958a851a5e163c0aa8561055e37a40918a5c82ab24d4497892906da2784082828306e22bd20a1c6e10286079c48283d7131e22bc04a899707a605544d48489150a25d20aac98f132e0f4c4828939012a07dc0dc81550ac2269411388d082871b840f38095049e1214139814304ea158449688ed037224d4497811f07a612245428928890b02540f386e10b1e24b42a7840b11da1ba4127892f023e0f4c2428935091224a42748e2b0cc615c42548401126512263928b2a890b24b449783d311da025427e84df03ee06e40aa853d0ac224cc26b88bd089e06841148483995614ea235c40b11f111a613883a8837313f426f81f702b72a040dc815a8287050c45e41e78762079a04ac017012a118e20d8c9087fb1c1406888c887f31a3406887be812b211c2c6870f012a03441fc83b10fb624141eb898f0f1a234407a805f020a049456143f9812a0fde1d883ac87af047c4cb437f900609cc3a2437d8a16162a1bdcbfb05910de672a80a482272d8c7278b6e821b01a4089810d06fa0dfc1bd837915310dfe5eb837f1535044e089859b06f20dfc503437d953a2f9c1be8bd8876f0aac39a8322876b29440868b1c8767211c2c68848876303b400b43298446076212fc9970f0a102c4c24095806a156404a801681ff0ff45f9407784ba390418b401781fe005c194807681ff01dc00b825f098a01dc00b80ff04bf097c1d6c2a9082e361a1d5c5e7188229ba12fc2a90536057c164821304bd08ee2c688ce824730ac091823b09a1097e20f825f075103fe03b801705520a6c06880ff1b0e107c00c8d3b075610b46198c4709c6319c02f8b9b17f22c7412688cf0b1a23421d5c01700ee0aa414d80d1083e00646c38d3b075603fc181805f03f230345cd8bf9163a0bac12688c28757261c464878701ea017c58e43a9885e095a00bc0171075020e27582890a5d005600a8082874f005472540c5802a03121d2c01519fd0e8e00a83d6874300546674399802a2b721bbc0151c9106ce00a81b286eb00545444235802a08d21b5c0151acd0da600a8ad886b3005427f4357802a250a1a9c0151a290d1e00a8e52865300542e74323802a391a190c0151c990c5e00a866a862b00546a242d3802a0b4a170c015150d0b7600a89ca859f00542fa42cd802a1dca15dc0151c690ae600a8d72854f005436a428f802a16b2145c0151b390a2600a85ae850f00542e44279802a344a138c0151a15080e00a820284df005466e425f802a335212ec01518e5096e00a8c3c814b005405241e5802a30b2013c015004d065e00a8c26826b005461440db89d6100200bc077032e04d400b883d03ca09f406d41e58e8a) (ReplayFast.packedGroup 6 0x1d644e484110f3d0bd601d880c85130f141918e5503c9050e215801303ca142472a81ff0286127c2a18e67166908762a7855111bd07ce2b2858f027105fe2a38541136633e20a1c49f06a2127473388e8810701dc01a8143078e020a0a1c07709d6004c14483170a5101de03b84e70bca01dc01a803b0aca004c1ca8283062a05fc0a18c5282ff00ec01a807709ce33441ca83c302fe041417a861d043a02f42e982b5024a163c3d781f30fda209c5388800872b00d403b84e707290e9603c811f14e90bfe229836d049d0bd61dd8adf05ea1e0c32881d308b22b4203bc17f05fe00d41e1801304ba01dc29642ff8b1e0bfa1d0c25d07490e561e1801304ba14ba03bc58900ed0e0e1bb832105750d3e2a68382862b15141178231054e337a187c81d0952207a17fc82f095220c213fcc53045a050a11dc023002203c2113c5010939081e121800d0de108162808691055a12140f7c25d0a5907ae703813483170f5c162852f07420b2a0bfc03b040a163c2b4855f0a021a44113846b061e09fc2d2849e810336142524035806a0204263412b85fe0c52040c0350256062c01a817f047607bc27387b1010220e44228551069e114c3f780790b1e15a44128d371bfa20fc0f583d1049e204c63a811d040d093e114824e869f062c11d803510721ec40bf81ef09ce22a403c858f0ad224cc69b8dfd1326081c08e811f18ea23fa11dc1ef09ce30ca113c3f70a06089c1de83fd043907be0f7818b806a05fc11d818a82ff00ec2b2801309d612640c4818301fa05fc700845900820a7c5cf84ab0505062e1a7842b03150e0e2a7855111b90d3e54284b1006a37f43fb87b510a615a444182e500f221d41b68d250c0a0e0a0f7c03503dd04ae217812a851713040ed423b885e062e3638035093104ae3638498810300ec4014035806a0d3c01d84550102060c009818b032e13bc70981238abe152418d80ac806b0a2c2b283fb006a0204076808105160fec00b8395047616344d389730fb2048c4c684fb12062654114812a84770a2c01d823b07f7004c1a3834f802e0a2e1458081085634b41a743dd89e210c2145c3dd051612e438143dd810203b4091808101da0a2c1ee84b900762034444885509f620843db822910de04ac43c43dd851612e425b8081072a21fa091c55f055231d4091858a872b115423c434f851612e425b887e866f0bc4117829e850b0a1421c8a390676290a150ca3114660cdc5ef428b869e0a2a146c89912b2068c477428b88c6081600985010d220726156825d04e214b2040c28b041216340408395108d02060e48395010107261458395097200ec009820502fa20342af82410391081601d80131c0a35942768c61060a004416a82d1015a0ae20e4c7fb06ee03141508321104213e41658229051a08140e485ec872b0a2c1a7c013068d0a2e1a78013080213a400b83dd096e00ec145885d0aa21a442af85011cb207fc43480bb13660e5413f43dd896e0d5e203840d13850d3e2b2805e851700ec404413d89de04f201dc28b00760d3c1ab82f700260df60c2818d032e2cd21abc2f709a10d3e1a7803b0516004c1ab84c7045606140c684c486af0d3c01d828b0026139c7098185053d0d3e145803b06ae131c27380e908f50c4e6cd8a4d04d5053669580b881e7163c478403b807603cc009837c8227077c0ed80bd13ed03ce009828b19e611542b080f30626079408b811308ee0d3c1fd82af051603cc189801319e607942b08209014a00ec068821f031a1b740898477069e16042178093019a05342b483dc87f708ac2b0858b04d61bbc1b183c1886e1602089c28b08aa158467980130626079408b822b1a7e044c1e0858909390f762c787af0b1a23c44a385c312a90f0622a800106323142089c5610b16044c13543138076004c0688080812b15841578de71ab2025211ac0d701e1044e377800081e708ac69f856109fd038e1ff83610031037e6d583de8103163c41a84b9104900ee14584e7010208ac079803b0b12004c1a385611c2a142c07180df0c4e121418984288077004c145834701e61594261841f0516139c04085890516004c2b084e7068e08ac25d84b501023854068850b01c6045c23a86c7007628242678839104a09c4234843b0226053c3d840f38516139c040858901e507ce3d78811023e20b2079c0130516139c70083c11c6e0d1c22d81f305c608ac068850b0ac209ac0798627090a10a4061865b07fe08d42c78828846b163c30b83dd0ace184c30f83fb1055037e2b08475002608d42a4850b068e038c06f810281c7354c13540818026149c04085288077142c07184e719be116401d43c18516004c70084e71c6e142c07180a5079214bc05e8d01189e3184081850b0026158405283c90516139c293834708b607cc2a28cee86fb03441e042018ac20df42c5820104d50f062c784c88077004c1e080830a5e00ec568450b8566140c52e447985fa11e227fce0505ae314227dc4f909721fbc42281a3102513e665787fa895b217c256886286f711f4240854306f51326264883489a3004c23e845908b60a7a266c53d0a8a150c51644c9895a20c2263c4c70aca1e62263c4b909622212000c00108f913160cb8d3e821b1d14086883886af11542b180131c0a0c041788ded06ad130e3c084b1080e21aa0f9c199116e)) (q (ReplayFast.packedGroup 6 0x132024cb1d1736092c02443438a820e9a091c3af018a09b420f801908260d0c0c6872d0ea60ed411f80f1004603640298c6102460c745048c571355048e22a8d3f02450d0e062826d06860ebc02680c504da104c00c841f08d7017c1da4413820a08ac1b3404d803201343c6440f814e005a19ac31b066901363d6804d0f351026115856309150ebe6e380c486871a142f9428584aa042e22482ca814f0a1405340f7818a042c18080f6867b0c6c19dc0f916050c063a9840910e105ce334805a81ef031408580f702e60c0411e872d067a0b7419d433d863e0cee21e8a08862309ec5098a6683d7150c29f81ea860310ac13d8e6701d2040418082f1111a0fb42c084710246104c150430184f603a40808e670856017c2c0838d054202b42af842885431d4c438880f054203d458742a190e20c444434173818a042c07b872d02e60a84053823d063e029c16ec55f17050a8602f824109a105ce334872d07e2016a07bc42b0b020a840b9831b1cce0f541fa844905960b1c06581f501ed05ce39682dd1412112416582c7019607d40b9822085bb10ac2c0838f05ba017c5f98aa1089200b45ae42dd88ee0bc4180824319ea314c35c82dc85431cb4150866906860cf41a4833b145d0cf651b833d17b50cc66508cbf045e090a150c2a1146e2fbc1988be2865739b41158492818b03141ff875b0031031670680c510910b9607a88e4818b103c706841f018a09ec08288650656014c1b882e5075e108640780f510e10ebe1c08b12865735f40268b1d075e03d419543af880e23921c0c85706da21ea172c7a10f221e8c1d782e518ca0db41c0432b880e278a026c7a1009a1e92062c40f1c1a107c210855f08d60cac03e80c488d735f45f940c5818a2db419580530376067c1b88ba306ee2fa425f858917e910865f98413895e221a207ce0d1119101e1748db90e510d9e121803f1891099e248826684ff314c116841706ce09fa1dec3bd11150d46144844b057e0d42200c55f05120ddc190844a877b0a042be4367839e0a721abc8331c1a222a1a1cbef14660d0c5ec432b988a0624231432595fa2bdc28b8ae685f7129c2278a6a85df0ef439142e38fc2047c4f64291994a022c1df844a850f15c47148662847323dc203890e83e70d5c21041ad83121af4622824305de0bec16e41a788a214da0b1c239035a030620b829c80e303040388290821f10ac0ba82f307720f5422581a715a101c6038840b08d603062c780c1081e01c2060c58f018215b403840c1818201c4200876f03e61d542b280ed0e6e16343bd80cf166e2a1414383710eee1dc41b6807905c503062c780c100e2104c20583ff125a0bdc69a854319be1d5a060c58f00e2104c20581f30eae005c06780ed166e058c14380c1021d0b8e1418a9a821f1f1444b8105150a252c1b8893b06da01e452f810f140d07ce0f982e30856163c2c68d070ef50b8e17181f383e601c2171c58f085601c42058d070ead0a462c7877880e3163c0388832851b0a3462240718b1e01c4400428d866e090a105c0f50fe505662c7867880e3163c03840978e9209143a3407180e2025a046c947048a24fa038c58f00e200d42a8808d0ae2139c33186151a6e20a464b882c8267139c2f2408d8aca1cfc5bf40718aa215941418035011a01c42b886630bd2082c0ac81330b1e1f1c477828d04520a4408f8952826700d42a885710cc617041168c53150a317c08e858f0f8e2264099893c82b300d4046858f09d615442b280710ae2198c30a8d3702b1082e2c780350aa2159404680710ae2198c30a80ed02b3251464b8952811b163c04684a50aa200d45bf85710cc618e4321871305c60c9424c84e902920ef40ac83670bc213d429580bd04150c962a88b7f0ae2198c31c856505061c4c17184a9002e12240a483bd02b232a46218673064a0cac51944a988322fca046c58f094a15442b28283006a2dfc2b886630c7229b40be824318a608bc3d4803918aa12a41ee808c895313ac04f8219141a076a252c58f0aa200d45bf80ed19ca12664148245104d122641386df104911ee2c7858d117d11e648d8245121111d6032832b146d11ae2c7894c87cb041458e43b78d7a13bc7098183053d0d1e15483b6801310d400440b7893202da0a4c3bd02910b5616a8d0285270f941a3425984562882054c2930151037612c80dc873308ac37941b380e606ca08ac39902290e8e4eb83a288d32f6c5f1832517dd118e0208c548803104c200443b8876100c208876a88771da4205890e8873163418b443185ae0c2e020830a87af157c1eb442981de38621cac58d07290bb61768b3485cf0ba417389068803101c3ba43fd879e08a46b743d786d612221e3c3d30ca901265d78bf300922e6a1bec9c701ea1e5a176c2ed053d0c8e0af842f01aa0502000c1e500010bd66df8548806b163401a80ed07ad0b6e40682730ea1020e01282db026900d601a80130646020c17b837d09a1020e04182f507fa100404183c70959100619180350076115413183bb0abe152406c80f087fb020c3a84323810600d4009856507ae01142c7883502861064215832287f7256c254895e87ef09cc63d43d781060bd44318751078f1a2443743bb80260de2131c18d04c50e56610883486f302b418c82dc86a305841bc4323889605841908378862f) (q (ReplayFast.packedGroup 6 0xa407e810d02221b1c719411189d20bba086c02301fe10ac36380290046043469a853f0655043601180ff005203f40a480e91c421284204831d06e6042c05381030219042e124810a81ff00a401180ff022204d40318029004603fc1f8842b1c6616041c6812d82e6005a07fc023005203a407e80ff1a6a0f5403e813504b604b209aca13033d04b669a853f08561604077818f023213cc00e83bf074d03fe07f802307ce106c01480fd047e04b405483b2825b00a4011842b023211542af85488233160427983971886103a088c02900f903fe01484490596032e16380cb03ea088207ec1d3197101260248bf280c70614015c2f1053d00a601182b7005239b41218111020a08bc031819b085634dc61a8d2d075e02dc00b80c70056073404c83f1019100ae162802b0595032621e80a9863e029a031c029048608bc6298e6d186a334c03182cb13f20762031c5450a82085465f8deb003e0d0a015c9f901520762014c02b004600a40c3818103120adc34180b71a6e073c0ea82c5193e005c063806304d20262031c02307e2018a063c4430601026607f8049876a0122045c58d05b5018e165802304d210fc69a8197068209fc35c402b8496326a014c187030206240118029005613c41a68e7b032e08fc15c4029805206040c48023058a08fc0318d350a7e2e0c155813480c70b2c224823f002e0b74053402b9a6e008a014c02303aa34da011c72d004600a40a980290056018c18883af0046362c26f821b01160d64293408b8032107c07e4063875e006420f80231b16118c1218c530a82005c62a80990dda2822015c023005234bc26f80c700560b0c223852e8057031c011802909be092c015852f01920b12015c0c7011600a412580231a5e137c1098d4d00c60ccc015841f063e148c02d812c818f17740118029042e086c10980c705020c4415e8359023104b600b8b811a1e0e1c6fa411989be149c08c826f1b0d046600c841f1a96398c07ec247002d031e014802309fa031a031c0630aee352c35385410a7a136c36c8206818f00a410b802309be00ac6f98d4c8057398c26b8545040d00a601182b7005239b4063841f0032362c02f8a51172203f45bc8119057e0b0c5fc8bcf00562ebc0fc8b9b025a09341f2412d80b2203a08cc029018e006420f80231b16017c231848b002e30343a482e90e9903f6063841f005200640118d8b00be294473680bb820a2c7408380ba818f0ebc014c0290117008c031c22d007e03c435380d51cb6012c14e4029848200a4011811901fa061422b84e1018e018c04540c7818e389208cce0d0032107c02f848b017703143a94029848200a2045cb8109c2115c045402980520b2c0118b8109c2115c6a6808b84ee289434f402986fe104c08c8e0d0032017c5288b7905962c740a282b703a635345588029011600341cc8ca10091022e0df818702a204b414d8b4880c731a416240238e5a018c09f802318a62fec7164023827e008c04580bb09ce310418640bb8046018c1d7808b0032107c05d8016813b1fa4105873c8117008c0318b6d027e0274161808b09ce365204eccc9013a397209fc063075e107c00c8b6d00460b041168c53027e192c0db830501aa0b24078829500722a0c3f787fd00ee063209fca6f193204fc68342c18046018c5b683af0032107c5208305002e022c05dc2c10a5e13a418180bb06910b06011830505820c0c1a38c248583018c1d7841f00320c14160408b80c60ebc011821b01150c16031802309ce120471b845900a60c12045c019083e005c123805b0cd2016c621834901760e5c693808a869330346048349147d091e676824708d50ebe1408470836f084c15e81b7052d028e65f80a305910e2e020823486130c243fc84530fed0d1e1c58e5a86131ff43f987eb0fd21fc41a783fc85eb0104184418d8fea1fe420387f08223332452280a90485018e03180230922124c222811105860634186823b0636098602d8016831b1244011818d0922124c222875b0032008c13082c1875e282400b426180860bd40c6c4e71881032606483468223124424984450046126408884e7094d044624c84130922124c222875b0032008c29782c1094e06341f48261022212a402d88d10ebe01dc24544a986360c7c1688b5e894f081c117818f002e0044252c31b00b512662488493088a1d6c00c80230932139c274851f0a4a081c18182c50a8e150411585a5002e33e4019449998821242222c023083e0a042bb84450a821b1c10344938922008c53784eb188112460118241007e03c400d82ba84972b8425942498a4a30fa123c38b06050446088824717a62be2123c24b048e2bfa088c249172d042608481108047008c15b80b106ad122e2098489876a2fca057c0af134d11c6319824286ff383420f42f59c620c22058c58d111101b66508ca30589008e396802280670c7c504402380460bd40298e5a80470bd401985650032107c011847d1c0a32dc50480b080470bd40198565003200d420f818d031201f4011837f00d9008e504831b004603c217ac0330aca107c00b82f50066159400c841f08d728241d7c31f0636157c22f801104690bd61818c33071a05ca091c23d05e903162c68750809301245f9404d8b1a234a019c0c504da0ebc09182430a8a315420f801908260104019847d08d6) (ReplayFast.packedGroup 6 0xac72d41c5836a31a40e2417f899605fa0dfc59112c2250417d8948837316444a041b785ae2e3a0cdc58306de13520cbc35f14ae0d820c6c561178e31c42cc409d86c202720a8c467144503e6048836f01f1023e4de89e5011e2752046c58d0b1e14c404683b08297052c1ca8150830f163c2c6847b127e25544a3895f04520f4417585f681e71634079415180e205441d841838a0a157c5ad858a82ff015c2c5417982a638f4012836e82e716342c7877b0816253a0b0c3df122505462c685310b1e023407d83fa8297163c2c6877b0822251a0a4c55f028b1174511413b818205e409ac4170c9504b618b86e682230fc4088412b871a13ca08cc7a513a627bc48f87e31cae257207ac0f50f59044611d82f4821b0f1422540ff81de03fa02ec64f03bd011e023833f021a302c1968bfe808f011c02e8c09065e2ff2086c339064e3052085c8b103b503e629e80f8820f0ee4271839e81ff065c17640f591d603d44f540f989be28f426a40f793ba1f9c4fa85c3124d03264ee876111d5031e0848a3716ba041c57d40bf97362ebc58e8b4902962fe205dc22b046a0d9c13340b98b1a1fea057c129017102b607280eb047a0d4c2a440a987e2396a04ec089002d025e1c0888a8113282407c85db067500a63a680970ea5008e3968e0d001e00a43ad800f004607da016c2690911008e120800f03ee003c0768019005a39b405480230622027402f8088813b13b4095408994a2041405d8b79058604ec044809c8153003c0fb800f005a03b42178c8104a203ac11e8cbb0b0e33da03bc455099900b600781f7005a003c6bb800f005a008c03b8c80813311f422d8459028d01de18883cb017e0c8c075824106e900b600780ed004600640af81f704f6017c52880bb16f1009e21984350605008e007802301da1b1c0138c250605009e013800f005a0a040af8b93057500b6007802981da107a013c00f03ee003c3ad80ed0032008c3638017141208f416e831e804710bc007c72d0132009c01183f1005a008c014800f08560a0436380c7002d00b6014802301de003c215827b01d20404013831105020d140568d370d8e341c049829f05a204b43638d2f04a200b404e81f900ee2a0c3fe402d8a3e33b424f80b70139009e0148241001e00a418882810046009c01683ff085634d429f854307aa160400b83ff094a147c18d849b016e0cea016c02300520c440078027002e00b4054843d027d02a60148023005a0324074802501de08f418883d6805b00a4011802d001e0c4401383f507aa02a400b402d8856008a013c02d004d02b61a284a307e61b1a055c4210ea500b6273845b08fd009e273847f08b20a7a007c027005a03dc056802d004600a413d8027045e0a0400b83f107e60084080800f03060bf46c58093015e03fc12f841718ba02ac48288d10fb6263c4ba815b115d03fe07f80350f1a1f6c4c78975115e01e40dc8a6281ff02741618255089502b60168027015a03de0c28016815b00a4010800f06220dd400b40ab84ea16344678973115a1f640ad898c805b00a4120802c8093198402d402d804e00b405580490cc2128a024c02d01560e3c0118029004e0fc413d80210202060c17e8d8b04aa0124056809d0b1a2ca204ecab1179e2e4458e81c7013902ae016802307e205ca016c027004a0084007802906220a041ba805f005a0cf4054c31b141100b6064802700460f9c1178a0a804f009c0558016804f008c07780f7004600a418880e901520a04055805f004e0b4402d838f00b6031c5588441005a2de207bc02307e202a2065c58d110902b601a8048815702a4011802905e20c4414f40a980520c44011809901d202f400b802900460c4405680ab019202a205ec0ef06e902a601183f50afe02a2056c02900460c4407480ef047a0f5a055c3d5053d02a60118d3500460fbc2c04099848200a2031c017087a029a024c02904da0adc07b835680531cb4014802300c6008c02480ef048608bc2a285410a8e39b40828c5301d200a415b83af1b16017c00b80a905a60fc4021813501562b6c27180ad00b603fc12a82c5018e31a404c40a98092090c2a380231a6a012473680291b16005c12185410a8e1a9c14280ff014e059418f40498092008c014806389be34da024c029004602a40658049026a018c05e40cb804602a40148b810196010c25086a7063604340858144821b10ac5c081eb07ea042e142840e81971a0c01140bd8d4e38ca054c07d009300a4011804389ca34da014c04318a639b40118029026a090c054833707e216fc00b822f053e0b440dd85410a8e041415b80ff015a031c05b80488153008c02182430a8e34d40148e6d026a02a416582c502c2112405e82030a5902f601180430486151c69a80a9059611240148ca50a8a10ac08540a98046010c12185471a6a10ac0148e6d019602f436382130a42005c0bf80a8817b00a40218e6d0046090c2a38d35019615142a0813508560ddc1568221017a042e23e81188197092422480ca81ff0cc42d282c480db068c08f8ab4808700a4086813501fe008c03683f100c6010c2158e3305220442036c10d00da03fc011842b021634d429f854307aa15e43638deb028b005c0638032821703fc0148023021619d400b410b8856042c36384a08217042c09fc31b014d043607f80230856)))) (q (q (ReplayFast.packedGroup 6 0x10c0638061008a219444080151bb2084c06e85911181037611481b905d614dc22781da818f208c05fc09300221a9c02180bf00461ae401e80dd018d01360798245009903ce2c688d881bb0374070c58d10a903762c6808f90c621bc073888480d3185404789cd00d22722063c6b9004600f403d40c5902e207c40c80e71029030e2b8858d0cc6244c690890a817f018406380c30d4e010c06e80c480c3024c00884e50b021a9c02184fd017e005c181831f01c2054c1fc8061011103761a78186818f024c0218011008a02fc05b40c58126004427285810d4e010c1d884fd017e005c18181f301c2054c1fc803300c30864030836e8187024c187801109ca16043538043198203cc27e80bf002e0c0c17383f9181a103411c40bf89fa1a9c27283c30a560844110853d09aa08ec1b74093802206246c5404380860042040c24303020a7a034c44f078d00f60f384fd00630ab42428d0c802b0054470855311cd00562aa855713cd004605f816f002a00443538a85006208c40808045045e06ec011827f077900c60088a85011605bc05f8011150a0114011819f002a08bc2a382ed04cd0046008815b002202fc0cf8023002a08bc2a382ed02de06f40228231024e008c080817b01ea00c41ff808103fd00c642b888705f62192008c015017e067c011816f0a82030c06283c306e20e0c117819f0046151c1768231024e09b406383ff072601a4018803d01260d7400882a4818f00d41a785710612198c30a8643018e03741228c97109d037643082851095031e42e8c9710e5031606180bf033e008c00a822f0a8e0bb40b040c3869e02fc0cf8023002a08bc2a382ed02de15040de804501fa0ddc15680dd06420b2c06180c7018903f6022826d0b1a21540968863048a21fa05fc0fd150a00540b780bf00e220dc022822f0376041413f812e82df014c0b9815b02de067c00a80230a8e08c411782a7166a05cc18a816082e700540b7819f0462008c11782a7170105be02980fd84de02fe00a81bd0053201c12b4015805200540cf83a1031600a4103818b008a04940148015048603f40118237020a07fc0118419033900560c58029040e34dc00a8a8509be09ba00ac19b0052062c1038d37085600fc0c7816f003a35d42508d8f020a0494022821b083208dc086872f08ca13cc00a81ff017e137416c825106c502fe25e80450b0a05cc05f421b831601140cd8029094200fc0828017063a0a8403886a7060e0e54123419b8052090a0c5c19b0046067c0148243030a03fc029823b04360994273858104ba062a132c15b02c3022c0b0421b88ae1384132821b09a6363212bc2571119066e029819b04df01c40ad419b89c2115c6c5803f1a6e08ec0cd823482f709bc3d2402982f604141368283004609d454283c308ca0494140823b16da0c2c07c815106e6152c014815a829f35a40a782eb136900a6014839300d309ec20584030e9100a601a85710cc618543218309005209ec6b4885d109601a4142c8171656216a140c28300460f0c077842b0832043432d427b90ce1ecc436884d074a206213ac17b0506008c15b810504da011413a86a7046e2db40dd827b06ae09fe05587fd1046068c572427b808a099a11bc419046d09d60bd8283008a0414232827503fe05ec022826d04cf099c13bca490cc618542c68055192e218a13ac465008a008c20c8125033a07fa137c7e313de247c0f5826e83ff02ac42b87fd0c121ee20cec58d0ea2215443c886f10421fec3db8079081629da086cc9d021a312a0bdc24100a60a0c188802302f6067413a826d02c2056a0cec23b00a6115c2708b8903360e2a0bdc0230622090407480ef1a6e03fc17b835309c22cd429f81c702f606743ae81fe82b71ff443d888b0f7221c4407882302b6215a0ffc1ff0b1501a640589ad06fa01a213ac4e704ba334207ac92713ea1f9c07a826f823e2b0a0b0c16104cf16340964161806a0d3c2b886630c2a18a42c6816100aa325c4ec836d135d058602a8161192e27220b0c3d302c2109c08f87b680ab277c02a89cc84cb13847318d4d18d20e14164425f81ee095e2c8883684ab019c5db425187720dba0e1c55f020a071c09280f70386094412441c38726070a097c92510161eac3f2812f13e509462c887c90efa23044a8895712c6047c26c40b38aae02ca126c55f1c1e2d6c24e418383060592125c36b1b9d032606487ac82a308ec5b68150836f06dc23f424991e616444934213940227ac49389dd13fe23ac12483cf042509263f3892700d623ac5d289f4829f376c1f140f792ca1f9c37387ad029e03da105c63f0c361644105877c848f2f8c5ed847508d1041e21682f30832043c1488106847f258c3f2892513e6276c72b87aa846f1a9c08741c39122224c3de88b3113a22e415181c284430ad4540421b89b613542838d4a842b1584081826480eb1cc434986e50da21c5403a872a8233278c3d28119080a274a0eac923121a245448f82fb124d04de21783ff03aa0a7414b81370562074a101c7650eda08a41014213845208da057c42f03da34ac057420b92a235a44a442038eca1e443d387a10f36155422783cf1ac507de175846e82f3038404881790a7a33120f5c2e513c5076e2c8896083ab01cc0d581e504ad074e0f281ec839b27e453d844a838f30e4653858a8057) (ReplayFast.packedGroup 6 0x284c07780e907ad003e277818908aa003c06b81b680cf385c0084059845a04d2027c4eb0b12075a026c941151a2522025c8650ffa1ee442b8097110201e41758aa48057087c3fe87b910ae019c03c8a96804b0044116828318a60304012802b0356073c0e5852f00860b3c14c404380220a0c629803f1a6e0a6a015c0110506314c11680c102d600fc6ba813509ce13f4636804b06aa149a012c0110506041411680c118a600540c481af008a01c43ef804c802b00441418c53045a03040b5803f1aea04d422b8015046a0e8c2a4401580220a0c629822d018200fc6ba816b026a005402581b301aa0a642c28a6918d900560b5803f142600ac025401180220054407401180220054076802190ca1d4c3448870802b004400a802119ca022a010c0430022005421a85d5006a339401183b902be03140f68276802b013c0218023002217945c980ed002a009414482cd004213cc28081ee802b0044076804f0b1a0054694803c802b013c00a804502f200d200ac0110086013c076802317260d3c217815f002a0f0c69781ed057609b42b886630c7218543148055192e21dc427868710e500560088043009e03b42c680150bca057c07280eb015e0b6c52486630c2a037c1a789d100d2236201ec87f011e215200ac34f085e0c3c02c8d2f002a10ec01e881d102e20541ed881a80b3247448b890b1226039c490404f8086008c008804f0abe082422a819f00da1524041854901da035c1ec405590b22184425838910b5013e00880ed0bca138427384ef009e032c070834f00aa016406e834f0172163444482ff10f1015643087f1100a216c42c845306da0f4c127404380f6004403580ed19ca010c038805480f70044099806a80ab208c43888650ea62204202805480d7010c030404d81562bea021c011008610bc697404383060a0c00885e50d4e138427280ed008a087c0a587df04a900c60bb815c804b0ab472a40158ffe09cc3a040118022005401286910a02341c02182b50c7600c2021c4eb013e08440fd828b03ba0e44295402580860094026887110ca10143a940438022005461a80a3004a0134411804300ab222c407887110ca21ec0598856808700440928015014630d41b88209009a27f43f189ef1376047c1b681050f4a07ac55e4025802200540268c350146003c012804307fe015403d8093010227d447587e713d601ac0fe4081802a30d400880a30b220202049c011085602c401140818126230202ac12506e20152021c04d002a30d400880a3001e0dc4012812500aa02d403d89f511d61f9c4f58a031382047c1e982290aae114463e40258856004c02f84190286010c17c80ff07760a0c0128080816b013400a8c35002204940518371001e015403d8011024a00540518c3506e2164405a880b0f82238c46a88c1023e0db40118419168102d62158011002a028c61a809300461064058c6c50085024e11481b90f9225444b189570aae114408f83d318f901ee21586e5049201ec011405593fa247c3f189ef1376047c1b68b42809b024c21c8015186a00440518209012600d42c6821d05b6292433186150c5202c4061804d016a114432a8dab1b8a015205ac9d9192e27c2051cc350abe1174272850519d6055c7074093802a00442158d3709ca01c401184190086299c69b84e500e2008c20c81050856010c34c867107ee1ab200ac0110126008c0cf8205002901b61318378802b00442af80a3038e041409280150ffa222c41187b9015601b443d4015814600d400a858d0a620b6c18b886301ba0a1a058c91d05c602d2051c093002a0044010c55f0a0a162c22e819f00460c8401080250632028c6d240938022024c34882b503ea157c5ad85011b9a3962010c45d0abe14d40e281b1069600841ec4093802a00440c180710385005600880150d22140439a81c9024a02c414187df020a208c3dc887b0156047c55c4015802210ac0498014818b1064087401581620054008855f038e049405fc21f0ffa222c41187b900ce21ec0d1811f1661005600a801081630044215801500e2024e011819f00f71064021c3510801005622e8505049a141450a8e0f0856008c14483211b31004600880150126085c2758cd1004500f601a847912210056021803d00f600544458887101e208c438886508a608a41e781910c2635a43a9407b80b200440498c35007a010c0588035069e008c07980c500f6114405f80c710a601443a740c7818e0f3c2c6886e818f08a40d380c705d609cc3a340c5818a2072079c0b1006a06b4136804f017e037406380ca81bb0f4433f40c788a619542c68663062e292205fc58d10c5024e021803d00e200546ec80711116221c40788230f7220dc43d84530452047c112406180e2095a021c01102aa00440218257002200f403880438d72010a018c4eb00620eaa021c3dd004610ac20c81cd01de03fc0868025045e0604040804303b206a40f2865a8087083c16181e50895003e35e813d0312003c141828c806300c4011403d808600443538093017e018401186b9007a0114063888101ba236c47388eb11aa16ac17d40dd802a376411480dd022a113c0c885370c262194175814f0f21037611480151bb2080c43280dd136e26fc3658c9681bb08a41758537089e1a244f340c7923224543b6840503a9018605f80930d4e)) (q (ReplayFast.packedGroup 6 0xc2c02580350b1e20a4417874300a2209a010c50119061602008c0090006003c2b0822b150a142c00881510e42054c04882190149004600180090ac2142c007822b150a0044078801b014a0f2427386c7086e120467b830d197a196a008c4e700821202007c003068a0024001822b00221a4400782530485003e004800300221a441158561001e03bc0748e6d044e0dac03280ef1a0e13ac08583eb02ee37ea008c009045615840018d371c2a00442a18021193a033c396402189ce03bc00485610456008469a82d7060e0f0c45a402189ce0fc420c8062802334dc273842b01de00242b0822b0a92373c1ea83ed00f601aa007c0ef01d21c8426f81e30b020fac2a44003801215841158011001e000c01f824101e208d405d836701b2113422e845504b216f4332802f186a05f411d86eb01c601a4010803502b200b421f81088007003c00880090ac208ac7368003005606540198a91005213c401240298012049411585610022003c019802b152200a2019c23b028900ae00180091cda003c0088b6d0ac208ac0b2802b006613c40b381df010e0214078822301a601c2019c00f001208ac2b0812500222db40b2802b005339b402740038012003c008823b0456000c67a82530033383c6288494802b11740408548800700240088019002a33d41368e6d001e082402180030076097a001c08d1bb2000c07b823f0b22013200cc0150146003a00ac0091cda003c008822b02ca15845b68015047609a462885bd1a7e00ca00acc690051003e00880090ac208ac007803f048203c41b380d9000d003e004800f002200542b0822b186613b40a840158d4e003e004800f002208ac00a8018805737ec014c26904d500665b6856102ba05442778112802b0024736823b0ac208ac2728015005228a40ef81f1197a368c70a801908ae0e2c5c44029847600242b0822b195229ec01c82351c2a115c00cc30b06ca006200ac4e50781003e004801116da01fc0048e6d0ac208ac00780d901a609ac02b801501aa013a00ac0090ac2003c06c822b01a609ac02b800704da035c2328e6d043e00445b6823b08ae01140e0839300c1003e23280091cda004400a8045001e00aa00ac01116da08ec078804100ce06ec0048e6d024e013a008c00904560044147801501d200a40c08037053d00a60048e6d00510126039806f013602841944037820609640024011802a30d400a83b701de03a40048561045610ac69b810309ca096410082b3009200440e6807b1a6a001c0188429048200dc32d40499a6e139411580e90206080415982590ac20fc41f38419000e00c4396887d002e09040538a7b006f368c0ec401181de00242b0822b07aa0fb401b872d002100de02c872e802b005400480ef0ac208ac215807b00ea00dc0838b83002e0124044403780ea00dc21580fb09ed01d6004822b006e0a3c215801501de03a469f82d500ce01d414884ed073901d60748009045600dc1478d3f05aa019c03e8e0504b601961cd858f00e900de0778015085601ec004856104563854032803705aa0f540354037801215841158e151a6a34dc01b8175071a098201bc465006d01ee086872c806f0114215800900fa087c07780e90ac208ac2a48d350cca0b5c18380370cb634dc095817f00be078a032c0530012158400a822b01d2040c07780650a860b541ea806704020dec1208c9f0b31019e4eb825b17110196004807d0ac208ac2a4845700f60d4a02fc1c10bbd0056004822b0ac20f9c2a4807d043e03bc0748419002a11745058d3f07ae071c0c7805f00de011e0e086cf0b1a1b4200ac4190e5a00241f88561045621f400a805300c500561f380090ac208ac0748103000e34dc12084190a920fc403e821f01de119402384f3016e00540f181c111361b42023c00900fa115c03d80bc803f006c00f83d8806709b403340198032005c02380650065011e1818047002d020616f86b080f71a0403a40798a8608ac2cc8a4b033101c6159826a80d3010c034406d866a005a033c04300cd018607c806080d70d84008406980d200ec0104069811a03dc08c820b08d9019e0928067007602fa033c125011a02fa030c045011a03dc0df811880b3312c1e28e1506b500de01b8c4d1cf1013e40380be808704e42c8812c807b158408b8cee802b158402b834b0a0e2972008c017063a0222004c011045a002462e803d055204742998023142610bc0af8cbb04ba07c40e9801510f21d4440683e110dd005601e80ed0b1a005201ec011075a0022012c16703be021411140219116215c44088650d9a21c2007c58d007900260108011045a003c4f48a13001234a40124009801e0084021801100121a9c03880028087004400785e5004208b44f4817d0086073c272829d00e204740768dd91116215c440886503ee21ea021c011001e008411689e91426009625080ed01d6051c6288d7502da161c14b4021801e04cc00785e509c2018200ac021101d003e0078c35002a004411680c1004a01640b58e16804b00441418792802b014c007c011045a284c0128015018206ac007804f0d21003e008822d0182005403381cb039e090401f802503c201c40b180690abe003c0d581f901e21f7c0218299002208ec082822d0abe10c4509806b03ca284424680c901560c92035c01700be0c6c1234069845a) (q (ReplayFast.packedGroup 5 0x14c054400380460a0c648872d087a008c1418559020a0c7c0018b81014e08f41208099090211f40d28e0109de150c09d8465043e1fbc01884870262200a001c0230506156420d823d0082014c67b4001800e00240018561045610bc2f28cf30002284c1578de91bce034413c80a50d22383c189811d0242068420a821509ea141424a848f02e2125c11983cd01d630d469681d107ae10c4002872d026e003400881230c32184c31e8c850042108c70f89f28023273c4d8842513b500361368035149200543314005819a10f404e4001800600046948007001233cc1668b93000900060008007001233cc001801100260034094803f18de063c00e80a48027002400180e50ac2179400380010022138c0e3807d1cd23394679812918de02940378013008d00462b080110942003407683d9007e1992008c07d0bca10bc2b0822b048603b40758431002213cc348850104a6089c230836908be01bc04d8e3f05c2191c6e68441087e01b2008ccf30ac211740088549041a06d2000c007000617940048561045603ac076845500a6035c0128477048213bc69f8cf3178e006422a801f09060002012c0090456001c69f82d51c09006620f8129003e09e40a683a8800f001c120800301d603940128019001208ac61a8cdb178d00660048003000e0064014850b1aa608ac21786c704820632014c0250032001c004800304561794279818101ca09045e38df7042900960038185000600242b0822b0bca11cc2a4824104d201e200cc0030012001c2b0822b0bca1394270800d01d6090466d8df8800f002404a8003001203b42b0800700320094275805d02ba08340184025800600247368007003208ac02480e50206080415982cc8033000c73a8007801239b40038e3f001d001e0038003001208ac2b080ed00323394218842f0a16039413c8e1504e204a41d48141083e32a40cb402193c627bc4fe83891375006600185e5000e00241158e6d043e003c00c84f301ca040c10082b3025231bc0524019845603942b080eb03c6152421785d501da08340e282df09ba22dc01e40078012158400185e509c2071c73684e7043e001c0048561000608ac07280eb048602b41a982d508f9005630a862902460152008c45d03d20052007c073000f004c037805e800700242b0822b0006284c04a82af1bd20a3c6cd826b03260a7c00c4003801215841158003001e00fc120801101e208d41b3801b01b201dc33280db000d0046120803f0a16158411580e91bf2354c0b4842b0526341c0c7400f8006004401084eb0006003c11d80090ac208ac0088a851cda31442a48149089a0dbc70184650476) (ReplayFast.packedGroup 3 0x23244649841d04fa008c14180030ab608f4120800501da001c004854901063142004c54306d202844d940078046001c0068368800f15240418dea800b0904001802305060014005801b01e200246714005847a008c14180030ab6001c002800f01d203bc125400f8222005c21e823b0e5a04fa002c241000a3812001c02300060904006c00f0142026c71f811b044500261f78a19001d000e00680030012008c14180171c72195c013823d01da19b418185730b020e3402d400d80060024011828302223242004c0070006008c1418573047a1cb443e8062800f008c6488282800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19985 : (runProg 6 (evenMask 217) (s19985,get4 s19985 0) p19985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h74 h76 h84 h90 h94 h111 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19985 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5089 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1174 71),Z5866,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z7802,Z2244,Z2244⟩,Z3649⟩,⟨⟨Z287,(R (R Z5181 u20 20) u84 84),Z287,Z287⟩,⟨(R u90 Z1433 90),Z6950,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R Z2612 u116 116) u122 122),(R Z4042 u76 76)⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5528,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1758,(R Z7263 u116 116),Z1758,Z1758⟩,(R u127 Z2856 127),(R Z4478 u107 107)⟩,⟨⟨(R u90 Z895 90),Z5669,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7508,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5112 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1231 u84 84),(R Z6777 u116 116),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3719⟩,⟨⟨(R u71 Z325 71),Z5248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1553,(R Z6999 u116 116),Z1553,Z1553⟩,(R Z2663 u116 116),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z631,Z5578,Z631,Z631⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z7292 u116 116),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2908,Z4580⟩,⟨⟨Z1023,Z5698,Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z7641 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5132 u20 20) u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z6861 u116 116),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,(R u112 (R u111 Z2489 111) 112),Z3793⟩,⟨⟨(R u71 Z365 71),Z5441,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1640,Z7184,Z1640,Z1640⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R Z702 u94 94),Z5606,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1833,Z7384,Z1833,Z1833⟩,(R u121 Z2957 121),(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨Z1077,Z5750,Z1077,Z1077⟩,⟨Z2072,Z7714,Z2072,Z2072⟩,Z3452,Z4964⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5153 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1388,Z6912,Z1388,Z1388⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨(R u65 Z430 65),(R Z5479 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),Z7232,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2803 126),Z4372⟩,⟨⟨(R u112 Z804 112),Z5645,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1868 u116 116),Z7463,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4803 u76 76)⟩,⟨⟨(R Z1128 u94 94),(R (R Z5794 u107 107) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2160 u10 10) u58 58),Z7750,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,Z3572,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5096 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1203 u20 20),Z6726,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2251,Z7808,Z2251,Z2251⟩,Z3689⟩,⟨⟨Z293,(R (R Z5187 u20 20) u84 84),Z293,Z293⟩,⟨Z1461,Z6976,Z1461,Z1461⟩,Z2630,Z4064⟩,⟨⟨Z552,Z5538,Z552,Z552⟩,⟨Z1762,(R Z7270 u116 116),Z1762,Z1762⟩,(R u127 Z2869 127),Z4500⟩,⟨⟨(R u90 Z908 90),(R Z5675 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1956,(R Z7520 u116 116),Z1956,Z1956⟩,(R u127 (R u111 Z3257 111) 127),(R Z4844 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5117 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),Z6802,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2321 u47 47) u61 61),Z3735⟩,⟨⟨(R u7 Z336 7),Z5253,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u127 Z1583 127),Z7021,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2668,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5587,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1821,Z7306,Z1821,Z1821⟩,(R (R Z2926 u116 116) u128 128),(R Z4640 u109 109)⟩,⟨⟨Z1050,Z5703,Z1050,Z1050⟩,⟨(R u7 Z1993 7),(R Z7665 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382,(R Z4898 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5136 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1347,Z6869,Z1347,Z1347⟩,(R u112 Z2498 112),Z3808⟩,⟨⟨(R u71 Z369 71),Z5448,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7192,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2748,Z4204⟩,⟨⟨(R u7 Z716 7),Z5615,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1837,(R Z7393 u116 116),Z1837,Z1837⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5758 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u112 Z2076 112),(R Z7721 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3470,Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1392,Z6919,Z1392,Z1392⟩,Z2560,Z3868⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5503,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1726,Z7240,Z1726,Z1726⟩,(R u126 Z2812 126),Z4424⟩,⟨⟨(R u65 Z840 65),(R Z5654 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,(R Z7472 u116 116),Z1873,Z1873⟩,(R u64 Z3088 64),(R Z4816 u76 76)⟩,⟨⟨(R u7 Z1139 7),(R Z5811 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2167,Z7755,Z2167,Z2167⟩,Z3591,(R (R Z5058 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5102 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1212,Z6752,Z1212,Z1212⟩,⟨Z2258,Z7822,Z2258,Z2258⟩,Z3696⟩,⟨⟨Z297,Z5220,Z297,Z297⟩,⟨(R (R Z1472 u30 30) u61 61),Z6983,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2655,Z4112⟩,⟨⟨Z556,Z5547,Z556,Z556⟩,⟨Z1773,Z7278,Z1773,Z1773⟩,Z2884,Z4514⟩,⟨⟨(R Z938 u20 20),(R Z5681 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1965,(R Z7562 u116 116),Z1965,Z1965⟩,(R u64 (R u62 Z3279 62) 64),(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5122 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6841,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u126 Z2391 126),Z3741⟩,⟨⟨(R u7 Z340 7),(R Z5268 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u127 Z1594 127),(R Z7032 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2674,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5592,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1825,Z7332,Z1825,Z1825⟩,(R u57 Z2939 57),Z4716⟩,⟨⟨Z1062,Z5715,Z1062,Z1062⟩,⟨(R Z2052 u48 48),Z7689,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3390,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5142 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1366,(R Z6879 u116 116),Z1366,Z1366⟩,(R u57 Z2512 57),Z3830⟩,⟨⟨(R u1 Z398 1),Z5452,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z7198,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2758,Z4248⟩,⟨⟨Z779,(R Z5623 u107 107),Z779,Z779⟩,⟨Z1849,Z7440,Z1849,Z1849⟩,(R u57 Z3022 57),(R (R (R Z4765 u20 20) u76 76) u84 84)⟩,⟨⟨Z1112,Z5776,Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z7729,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3503,(R Z4994 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1401,Z6923,Z1401,Z1401⟩,Z2592,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5518,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1746,(R Z7246 u116 116),Z1746,Z1746⟩,(R u126 Z2818 126),Z4448⟩,⟨⟨(R u65 Z849 65),Z5659,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u103 103) u109 109),Z7478,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,(R Z3095 u58 58),(R Z4827 u76 76)⟩,⟨⟨(R u71 Z1158 71),(R Z5832 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u74 Z2177 74),Z7762,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3596,(R (R Z5063 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1224,Z6760,Z1224,Z1224⟩,⟨(R u112 Z2279 112),Z7829,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3712⟩,⟨⟨(R u7 Z317 7),Z5241,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6993,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2659,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z566,(R Z5557 u107 107),Z566,Z566⟩,⟨Z1794,(R Z7285 u116 116),Z1794,Z1794⟩,(R u64 Z2895 64),(R Z4558 u109 109)⟩,⟨⟨(R Z966 u84 84),Z5693,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1973,(R Z7610 u116 116),Z1973,Z1973⟩,Z3341,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5127 u20 20) u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u121 Z1279 121),Z6856,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 (R u111 Z2482 111) 112),Z3776⟩,⟨⟨(R u71 Z361 71),(R Z5290 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1614,Z7178,Z1614,Z1614⟩,Z2683,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u74 Z683 74),Z5596,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1829,Z7348,Z1829,Z1829⟩,(R u57 Z2946 57),(R Z4740 u76 76)⟩,⟨⟨Z1073,Z5740,Z1073,Z1073⟩,⟨(R u112 Z2067 112),Z7696,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3427,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5148 u20 20) u84 84) u107 107),Z163,Z163⟩,⟨Z1379,Z6906,Z1379,Z1379⟩,(R u121 Z2541 121),Z3839⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5470,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u65 Z1698 65),Z7204,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2769 u125 125),(R Z4340 u109 109)⟩,⟨⟨(R Z784 u48 48),Z5639,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1862,Z7448,Z1862,Z1862⟩,(R u127 (R u121 Z3045 121) 127),(R Z4774 u76 76)⟩,⟨⟨(R Z1123 u94 94),Z5783,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2131 u107 107) u109 109),Z7743,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3545,Z4999⟩⟩,⟨⟨⟨Z267,(R (R (R Z5169 u20 20) u84 84) u109 109),Z267,Z267⟩,⟨(R (R Z1418 u20 20) u26 26),Z6935,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,(R (R Z2607 u116 116) u122 122),(R Z4004 u76 76)⟩,⟨⟨Z515,(R Z5523 u107 107),Z515,Z515⟩,⟨Z1753,Z7253,Z1753,Z1753⟩,(R Z2851 u63 63),Z4464⟩,⟨⟨(R u65 Z856 65),(R Z5664 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z7484 u116 116),Z1925,Z1925⟩,(R (R Z3120 u122 122) u128 128),(R Z4834 u76 76)⟩,⟨⟨(R u71 Z1167 71),Z5855,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u47 47),(R Z7792 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3642,(R (R Z5069 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5090 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1175 71),Z5869,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z7803,Z2245,Z2245⟩,Z3651⟩,⟨⟨Z288,(R (R Z5183 u20 20) u84 84),Z288,Z288⟩,⟨(R (R Z1445 u76 76) u84 84),Z6955,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2613,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5529,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1759,Z7265,Z1759,Z1759⟩,(R u127 Z2860 127),(R Z4482 u109 109)⟩,⟨⟨Z897,Z5670,Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7510 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 (R u111 Z3254 111) 127),(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5113 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1233 u84 84),Z6783,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3727⟩,⟨⟨(R u71 Z328 71),(R Z5249 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1554,Z7000,Z1554,Z1554⟩,(R Z2664 u116 116),(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5579,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1818,Z7297,Z1818,Z1818⟩,Z2914,(R Z4610 u107 107)⟩,⟨⟨Z1032,Z5699,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z7648,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3373,(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5133 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6864,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u112 Z2491 112),Z3803⟩,⟨⟨(R u71 Z366 71),Z5443,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1649,(R Z7186 u116 116),Z1649,Z1649⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z5608 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1834,(R Z7386 u116 116),Z1834,Z1834⟩,(R u121 Z2961 121),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨Z1079,(R Z5755 u107 107),Z1079,Z1079⟩,⟨(R u112 Z2073 112),(R Z7716 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3454,Z4979⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5154 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,Z6913,Z1389,Z1389⟩,(R u121 Z2550 121),Z3859⟩,⟨⟨(R u65 Z431 65),(R Z5486 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,Z7234,Z1712,Z1712⟩,(R u126 Z2806 126),Z4408⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5648,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1869 u116 116),Z7464,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u121 Z3059 121),(R (R Z4804 u76 76) u107 107)⟩,⟨⟨Z1129,(R Z5805 u107 107),Z1129,Z1129⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z7752 u116 116),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3583,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5098 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1205 u20 20),Z6748,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2252,(R Z7810 u116 116),Z2252,Z2252⟩,Z3690⟩,⟨⟨Z294,(R (R Z5188 u20 20) u84 84),Z294,Z294⟩,⟨Z1464,Z6978,Z1464,Z1464⟩,Z2632,Z4072⟩,⟨⟨Z553,Z5539,Z553,Z553⟩,⟨Z1763,Z7273,Z1763,Z1763⟩,(R Z2874 u103 103),Z4502⟩,⟨⟨Z909,(R Z5676 u107 107),Z909,Z909⟩,⟨Z1961,Z7539,Z1961,Z1961⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4845 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6825,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u126 (R u112 Z2386 112) 126),Z3737⟩,⟨⟨(R u7 Z337 7),Z5254,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u127 Z1586 127),Z7026,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2669,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z652,Z5588,Z652,Z652⟩,⟨Z1822,Z7308,Z1822,Z1822⟩,(R Z2928 u128 128),(R Z4644 u109 109)⟩,⟨⟨Z1051,Z5705,Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z7673,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5138 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1349,Z6870,Z1349,Z1349⟩,(R (R u112 Z2506 112) u128 128),Z3809⟩,⟨⟨(R u71 Z370 71),Z5449,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7195,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2749,(R Z4220 u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R Z5617 u107 107) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1838,Z7436,Z1838,Z1838⟩,Z3018,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨Z1103,(R Z5759 u107 107),Z1103,Z1103⟩,⟨(R Z2079 u103 103),Z7722,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3471,Z4991⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1393,Z6920,Z1393,Z1393⟩,(R (R Z2581 u54 54) u58 58),Z3875⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5506,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1729,Z7241,Z1729,Z1729⟩,(R u126 Z2813 126),Z4428⟩,⟨⟨(R u65 Z843 65),(R Z5655 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z7473,Z1876,Z1876⟩,(R u64 Z3089 64),(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R u7 Z1141 7),(R Z5814 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u74 Z2169 74),Z7758,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3593,(R (R Z5059 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5103 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1217,Z6753,Z1217,Z1217⟩,⟨Z2262,Z7823,Z2262,Z2262⟩,Z3707⟩,⟨⟨Z298,Z5233,Z298,Z298⟩,⟨Z1484,Z6987,Z1484,Z1484⟩,Z2656,Z4116⟩,⟨⟨Z563,Z5548,Z563,Z563⟩,⟨Z1787,Z7279,Z1787,Z1787⟩,Z2885,Z4544⟩,⟨⟨Z958,(R Z5682 u109 109),Z958,Z958⟩,⟨Z1966,Z7572,Z1966,Z1966⟩,Z3326,(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5123 u20 20) u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u121 Z1274 121),Z6843,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2393 126),Z3756⟩,⟨⟨(R u7 Z342 7),Z5275,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u127 Z1597 127),Z7033,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2677,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5593,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1826,Z7333,Z1826,Z1826⟩,(R u57 Z2940 57),Z4722⟩,⟨⟨Z1067,(R Z5722 u107 107),Z1067,Z1067⟩,⟨Z2053,Z7692,Z2053,Z2053⟩,Z3422,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5143 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1372,Z6901,Z1372,Z1372⟩,(R u57 Z2518 57),Z3833⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5461,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u65 Z1692 65),(R Z7200 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2761,Z4322⟩,⟨⟨(R Z780 u48 48),(R Z5626 u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1853,(R Z7442 u116 116),Z1853,Z1853⟩,(R u57 Z3032 57),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z1114,Z5777,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z7737,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3517,Z4996⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1404,Z6924,Z1404,Z1404⟩,Z2593,(R Z3984 u76 76)⟩,⟨⟨Z493,Z5519,Z493,Z493⟩,⟨Z1749,Z7247,Z1749,Z1749⟩,Z2821,Z4456⟩,⟨⟨(R u65 Z851 65),Z5660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u109 109),Z7479,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3107,(R Z4828 u76 76)⟩,⟨⟨(R u71 Z1161 71),(R Z5833 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u74 Z2180 74),(R Z7764 u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3608,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1228,(R Z6762 u116 116),Z1228,Z1228⟩,⟨(R u112 Z2280 112),(R Z7844 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3713⟩,⟨⟨(R u71 Z318 71),Z5244,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6995,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2660 u116 116),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R Z572 u10 10),Z5573,(R Z572 u10 10),(R Z572 u10 10)⟩,⟨(R (R Z1813 u103 103) u107 107),Z7286,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u64 Z2896 64),Z4566⟩,⟨⟨(R Z967 u84 84),Z5694,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1974,(R Z7628 u116 116),Z1974,Z1974⟩,Z3353,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5128 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1280 121),Z6857,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u112 (R u111 Z2484 111) 112),Z3778⟩,⟨⟨(R u71 Z362 71),Z5419,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1623,Z7179,Z1623,Z1623⟩,Z2687,(R (R Z4174 u20 20) u84 84)⟩,⟨⟨(R u74 Z689 74),(R Z5599 u107 107),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1830,(R Z7375 u116 116),Z1830,Z1830⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z1074,Z5741,Z1074,Z1074⟩,⟨Z2068,Z7706,Z2068,Z2068⟩,Z3430,Z4925⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1381,Z6907,Z1381,Z1381⟩,(R u121 Z2542 121),Z3840⟩,⟨⟨(R u65 Z424 65),Z5471,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z7211,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2770 u125 125),Z4356⟩,⟨⟨Z798,Z5640,Z798,Z798⟩,⟨(R Z1865 u116 116),Z7449,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u121 Z3046 121),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R Z1124 u94 94),Z5784,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,(R Z7746 u116 116),Z2136,Z2136⟩,Z3546,Z5000⟩⟩,⟨⟨⟨Z268,(R (R (R Z5170 u20 20) u84 84) u109 109),Z268,Z268⟩,⟨(R u90 Z1421 90),Z6941,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R Z2608 u116 116) u122 122),(R Z4010 u76 76)⟩,⟨⟨Z517,(R Z5524 u109 109),Z517,Z517⟩,⟨Z1754,(R Z7255 u116 116),Z1754,Z1754⟩,Z2852,Z4472⟩,⟨⟨Z859,Z5666,Z859,Z859⟩,⟨Z1928,Z7485,Z1928,Z1928⟩,(R (R Z3121 u116 116) u122 122),(R Z4835 u76 76)⟩,⟨⟨(R u71 Z1169 71),Z5857,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u47 47),Z7798,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3644,(R (R Z5070 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5092 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z6723,Z1182,Z1182⟩,⟨Z2246,(R Z7806 u116 116),Z2246,Z2246⟩,Z3675⟩,⟨⟨Z289,(R (R Z5184 u20 20) u84 84),Z289,Z289⟩,⟨Z1447,(R Z6957 u116 116),Z1447,Z1447⟩,Z2618,Z4054⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5530,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1760,Z7266,Z1760,Z1760⟩,(R u127 Z2862 127),Z4492⟩,⟨⟨(R u90 Z899 90),(R (R Z5672 u107 107) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1951,Z7513,Z1951,Z1951⟩,(R u127 Z3255 127),(R (R Z4841 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5115 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1234 u84 84),Z6789,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3732⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z5250 u109 109),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R Z1579 u63 63),Z7010,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2665,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5582,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1819,Z7303,Z1819,Z1819⟩,Z2920,(R Z4612 u107 107)⟩,⟨⟨Z1044,Z5700,Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z7654,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3376,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5134 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,Z6865,Z1341,Z1341⟩,(R u112 Z2493 112),Z3805⟩,⟨⟨(R u71 Z367 71),Z5444,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7187,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),Z5611,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1835,Z7387,Z1835,Z1835⟩,(R u121 Z2962 121),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨Z1082,(R Z5756 u107 107),Z1082,Z1082⟩,⟨(R u112 Z2074 112),Z7717,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3458,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5155 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1390,(R Z6915 u116 116),Z1390,Z1390⟩,(R u121 Z2551 121),Z3861⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z5497,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1723,(R Z7236 u116 116),Z1723,Z1723⟩,(R u126 Z2807 126),Z4416⟩,⟨⟨(R u1 Z817 1),Z5650,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u116 116),Z7469,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3071,(R Z4811 u76 76)⟩,⟨⟨(R u7 Z1132 7),(R Z5808 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z7753,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3585,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5099 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1206,Z6749,Z1206,Z1206⟩,⟨Z2256,(R Z7813 u116 116),Z2256,Z2256⟩,Z3691⟩,⟨⟨Z295,(R (R Z5190 u20 20) u84 84),Z295,Z295⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6980 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2651,Z4076⟩,⟨⟨Z554,Z5540,Z554,Z554⟩,⟨Z1764,Z7274,Z1764,Z1764⟩,Z2878,Z4506⟩,⟨⟨(R u90 Z910 90),(R Z5677 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1962,Z7541,Z1962,Z1962⟩,(R u64 (R u62 Z3275 62) 64),(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6835,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u126 (R u112 Z2388 112) 126),Z3738⟩,⟨⟨(R u7 Z338 7),Z5255,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u127 Z1588 127),Z7027,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2671,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨Z654,(R Z5589 u107 107),Z654,Z654⟩,⟨Z1823,Z7309,Z1823,Z1823⟩,(R (R Z2929 u116 116) u128 128),Z4684⟩,⟨⟨Z1054,Z5713,Z1054,Z1054⟩,⟨Z2030,(R Z7676 u116 116),Z2030,Z2030⟩,Z3386,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1358,Z6874,Z1358,Z1358⟩,Z2507,Z3823⟩,⟨⟨Z386,Z5450,Z386,Z386⟩,⟨(R u1 Z1663 1),Z7196,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2755,(R Z4224 u109 109)⟩,⟨⟨Z758,(R Z5621 u107 107),Z758,Z758⟩,⟨Z1845,Z7438,Z1845,Z1845⟩,(R u57 Z3020 57),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z1106,(R Z5765 u109 109),Z1106,Z1106⟩,⟨Z2083,Z7726,Z2083,Z2083⟩,Z3472,Z4992⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1394,Z6921,Z1394,Z1394⟩,(R (R Z2582 u54 54) u58 58),Z3881⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z5509,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1740,Z7243,Z1740,Z1740⟩,(R u126 Z2815 126),Z4432⟩,⟨⟨(R u65 Z845 65),Z5657,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z7474,Z1879,Z1879⟩,(R u64 Z3090 64),(R Z4824 u76 76)⟩,⟨⟨(R u7 Z1145 7),(R Z5825 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u74 Z2171 74),Z7759,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3594,(R (R Z5060 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5104 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1222,Z6754,Z1222,Z1222⟩,⟨(R Z2264 u48 48),(R Z7825 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3708⟩,⟨⟨(R u7 Z314 7),Z5235,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1487,Z6988,Z1487,Z1487⟩,Z2657,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z564,Z5549,Z564,Z564⟩,⟨Z1788,(R Z7281 u116 116),Z1788,Z1788⟩,(R u64 Z2886 64),Z4548⟩,⟨⟨Z961,(R Z5684 u109 109),Z961,Z961⟩,⟨Z1971,Z7593,Z1971,Z1971⟩,Z3328,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5124 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),Z6844,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2394 126),Z3763⟩,⟨⟨(R u7 Z343 7),(R Z5282 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1600 u79 79),Z7176,(R Z1600 u79 79),(R Z1600 u79 79)⟩,Z2678,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5594,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1827,Z7337,Z1827,Z1827⟩,(R u57 Z2941 57),Z4724⟩,⟨⟨Z1070,(R Z5723 u107 107),Z1070,Z1070⟩,⟨(R Z2055 u48 48),Z7693,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3424,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5145 u20 20) u84 84),Z141,Z141⟩,⟨Z1373,Z6903,Z1373,Z1373⟩,(R u121 Z2535 121),Z3835⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5462,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u65 Z1694 65),Z7201,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2766 u125 125),Z4328⟩,⟨⟨(R Z782 u48 48),(R Z5629 u109 109),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1857,Z7443,Z1857,Z1857⟩,(R u57 Z3033 57),(R Z4771 u76 76)⟩,⟨⟨Z1115,Z5780,Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z7741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3519,Z4997⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1413,Z6926,Z1413,Z1413⟩,Z2596,(R Z4000 u76 76)⟩,⟨⟨Z503,Z5521,Z503,Z503⟩,⟨Z1750,Z7251,Z1750,Z1750⟩,Z2825,Z4460⟩,⟨⟨(R u65 Z853 65),Z5661,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z7481 u116 116),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R u71 Z1163 71),(R Z5835 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2183 u122 122),Z7765,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3613,(R (R Z5067 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5109 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1229 u84 84),Z6772,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u112 Z2285 112),Z7845,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3715⟩,⟨⟨(R u71 Z319 71),Z5245,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6996,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2661 u116 116),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z599,Z5574,Z599,Z599⟩,⟨(R Z1815 u107 107),(R Z7288 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2897,Z4570⟩,⟨⟨(R Z968 u84 84),Z5695,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,Z7634,Z1975,Z1975⟩,Z3355,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z6858,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,(R u112 (R u111 Z2485 111) 112),Z3780⟩,⟨⟨(R u71 Z363 71),Z5431,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1637,Z7182,Z1637,Z1637⟩,Z2719,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R u74 Z691 74),Z5602,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1831,(R Z7381 u116 116),Z1831,Z1831⟩,(R u121 Z2955 121),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨Z1075,Z5744,Z1075,Z1075⟩,⟨(R u112 Z2070 112),Z7707,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3439,Z4935⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5151 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1385,Z6909,Z1385,Z1385⟩,(R u121 Z2544 121),Z3841⟩,⟨⟨(R u65 Z427 65),(R Z5476 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),Z7223,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2771 u125 125),Z4360⟩,⟨⟨(R u112 Z799 112),Z5641,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1866,(R Z7451 u116 116),Z1866,Z1866⟩,(R u121 Z3048 121),(R Z4782 u76 76)⟩,⟨⟨(R Z1126 u94 94),Z5786,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7747,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3550,Z5009⟩⟩,⟨⟨⟨Z270,(R (R Z5178 u20 20) u84 84),Z270,Z270⟩,⟨(R u90 Z1424 90),Z6942,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z518,Z5526,Z518,Z518⟩,⟨Z1755,Z7256,Z1755,Z1755⟩,(R u127 Z2853 127),Z4474⟩,⟨⟨Z864,Z5667,Z864,Z864⟩,⟨Z1931,(R Z7488 u116 116),Z1931,Z1931⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z4836 u76 76)⟩,⟨⟨(R u71 Z1171 71),Z5858,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,Z7799,Z2213,Z2213⟩,Z3645,(R (R Z5071 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1197,Z6725,Z1197,Z1197⟩,⟨Z2250,Z7807,Z2250,Z2250⟩,Z3677⟩,⟨⟨Z292,(R (R Z5185 u20 20) u84 84),Z292,Z292⟩,⟨Z1459,Z6973,Z1459,Z1459⟩,Z2619,Z4056⟩,⟨⟨Z551,Z5532,Z551,Z551⟩,⟨Z1761,Z7267,Z1761,Z1761⟩,(R u127 Z2866 127),Z4496⟩,⟨⟨(R u90 Z907 90),(R Z5674 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1955,Z7518,Z1955,Z1955⟩,(R u127 (R u111 Z3256 111) 127),(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5116 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,(R Z6791 u116 116),Z1235,Z1235⟩,(R (R Z2320 u46 46) u61 61),Z3733⟩,⟨⟨Z334,Z5252,Z334,Z334⟩,⟨Z1580,(R Z7020 u116 116),Z1580,Z1580⟩,Z2667,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R Z650 u109 109),Z5584,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1820,(R Z7305 u116 116),Z1820,Z1820⟩,(R (R Z2925 u116 116) u128 128),(R Z4636 u109 109)⟩,⟨⟨Z1049,Z5702,Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z7661,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3380,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5135 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1346,(R Z6867 u116 116),Z1346,Z1346⟩,(R u112 Z2495 112),Z3806⟩,⟨⟨(R u71 Z368 71),(R Z5445 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7191,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z2744 u54 54) u61 61),Z4196⟩,⟨⟨(R u7 Z713 7),Z5614,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1836,(R Z7390 u116 116),Z1836,Z1836⟩,(R u121 Z2963 121),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨Z1088,(R Z5757 u107 107),Z1088,Z1088⟩,⟨Z2075,Z7718,Z2075,Z2075⟩,Z3469,Z4985⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z194,Z194⟩,⟨Z1391,Z6918,Z1391,Z1391⟩,Z2556,Z3866⟩,⟨⟨(R u74 Z473 74),Z5501,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1724,Z7238,Z1724,Z1724⟩,(R u126 Z2809 126),Z4422⟩,⟨⟨(R u1 Z823 1),Z5653,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z7470,Z1871,Z1871⟩,(R u64 Z3076 64),(R Z4814 u76 76)⟩,⟨⟨(R u7 Z1137 7),(R Z5809 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u74 Z2166 74),Z7754,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3589,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5100 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1210,Z6750,Z1210,Z1210⟩,⟨Z2257,(R Z7817 u116 116),Z2257,Z2257⟩,Z3694⟩,⟨⟨Z296,Z5210,Z296,Z296⟩,⟨(R (R Z1470 u30 30) u61 61),Z6982,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2652,Z4108⟩,⟨⟨Z555,(R Z5542 u107 107),Z555,Z555⟩,⟨Z1765,(R Z7276 u116 116),Z1765,Z1765⟩,(R u64 Z2883 64),Z4508⟩,⟨⟨(R Z913 u84 84),(R Z5678 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,Z7547,Z1963,Z1963⟩,(R u64 (R u62 Z3277 62) 64),(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5121 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6840,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u126 (R u112 Z2390 112) 126),Z3739⟩,⟨⟨(R u7 Z339 7),Z5256,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u127 Z1592 127),(R Z7029 u116 116),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2672,(R (R (R Z4158 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5590 u109 109),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1824,Z7320,Z1824,Z1824⟩,(R (R Z2930 u116 116) u128 128),Z4712⟩,⟨⟨Z1058,Z5714,Z1058,Z1058⟩,⟨Z2042,(R Z7683 u116 116),Z2042,Z2042⟩,Z3388,(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1362,(R Z6876 u116 116),Z1362,Z1362⟩,(R u57 Z2509 57),Z3824⟩,⟨⟨Z387,Z5451,Z387,Z387⟩,⟨(R u1 Z1672 1),Z7197,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2757,Z4244⟩,⟨⟨Z770,(R Z5622 u107 107),Z770,Z770⟩,⟨Z1848,Z7439,Z1848,Z1848⟩,(R u57 Z3021 57),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z1109,(R Z5766 u109 109),Z1109,Z1109⟩,⟨(R u57 Z2086 57),(R Z7728 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3489,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5162 u20 20) u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1400,Z6922,Z1400,Z1400⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5515,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1741,Z7244,Z1741,Z1741⟩,(R u126 Z2816 126),(R Z4440 u109 109)⟩,⟨⟨(R u65 Z847 65),Z5658,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1919 u103 103) u109 109),Z7475,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3091,(R Z4826 u76 76)⟩,⟨⟨(R u7 Z1146 7),(R Z5826 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u74 Z2175 74),(R Z7761 u116 116),(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3595,(R (R Z5061 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5105 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1223,Z6755,Z1223,Z1223⟩,⟨(R Z2268 u48 48),(R Z7828 u116 116),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3710⟩,⟨⟨(R u7 Z316 7),(R Z5238 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6990 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2658,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z565,(R Z5556 u107 107),Z565,Z565⟩,⟨Z1790,Z7283,Z1790,Z1790⟩,Z2888,(R Z4554 u107 107)⟩,⟨⟨(R Z964 u84 84),(R Z5685 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1972,Z7601,Z1972,Z1972⟩,Z3333,(R Z4864 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5125 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1277 121),(R Z6846 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u112 (R u111 Z2481 111) 112),Z3775⟩,⟨⟨(R u7 Z344 7),(R Z5283 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1606,Z7177,Z1606,Z1606⟩,Z2680,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u74 Z679 74),Z5595,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1828,(R Z7341 u116 116),Z1828,Z1828⟩,(R u57 Z2945 57),(R Z4738 u76 76)⟩,⟨⟨Z1072,(R Z5730 u109 109),Z1072,Z1072⟩,⟨(R Z2056 u48 48),(R Z7695 u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3425,(R (R Z4918 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5146 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1378,Z6905,Z1378,Z1378⟩,(R u121 Z2538 121),Z3837⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5464 u107 107),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u65 Z1695 65),Z7203,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2767 u125 125),(R Z4338 u109 109)⟩,⟨⟨(R Z783 u48 48),(R Z5630 u109 109),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1859,Z7446,Z1859,Z1859⟩,(R u57 Z3034 57),(R Z4772 u76 76)⟩,⟨⟨Z1118,Z5781,Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z7742,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3531,Z4998⟩⟩,⟨⟨⟨Z247,(R (R (R Z5168 u20 20) u84 84) u109 109),Z247,Z247⟩,⟨(R (R Z1415 u20 20) u26 26),Z6928,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,Z2605,(R Z4002 u76 76)⟩,⟨⟨Z514,Z5522,Z514,Z514⟩,⟨Z1752,Z7252,Z1752,Z1752⟩,Z2826,Z4462⟩,⟨⟨(R u65 Z854 65),(R Z5663 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z7482,Z1924,Z1924⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4830 u76 76) u109 109)⟩,⟨⟨(R u71 Z1165 71),Z5854,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,(R Z7774 u116 116),Z2198,Z2198⟩,Z3620,(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5110 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1230 u84 84),Z6775,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7851 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3716⟩,⟨⟨(R u71 Z321 71),Z5247,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1499 u125 125),Z6997,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2662 u116 116),(R (R Z4140 u20 20) u84 84)⟩,⟨⟨Z609,Z5575,Z609,Z609⟩,⟨(R (R Z1816 u103 103) u107 107),Z7289,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,Z2907,Z4574⟩,⟨⟨Z969,Z5696,Z969,Z969⟩,⟨Z1976,Z7639,Z1976,Z1976⟩,Z3359,(R (R Z4873 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z6859,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,(R u112 (R u111 Z2487 111) 112),Z3782⟩,⟨⟨(R u71 Z364 71),Z5440,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1638,Z7183,Z1638,Z1638⟩,Z2735,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨(R u74 Z696 74),Z5605,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1832,Z7382,Z1832,Z1832⟩,(R u121 Z2956 121),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨Z1076,Z5745,Z1076,Z1076⟩,⟨(R u112 Z2071 112),Z7713,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3451,Z4954⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5152 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1387,Z6911,Z1387,Z1387⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨(R u65 Z428 65),(R Z5478 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),Z7227,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2800 126),Z4364⟩,⟨⟨(R u112 Z800 112),Z5644,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1867 u116 116),Z7461,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4801 u76 76)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5793 u107 107) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z7749,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3551,(R Z5026 u107 107)⟩⟩,⟨⟨⟨Z271,(R (R Z5180 u20 20) u84 84),Z271,Z271⟩,⟨Z1427,(R Z6944 u116 116),Z1427,Z1427⟩,(R Z2611 u122 122),(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z519,Z5527,Z519,Z519⟩,⟨Z1757,Z7261,Z1757,Z1757⟩,Z2855,Z4476⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5668,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1937,Z7503,Z1937,Z1937⟩,(R u126 Z3207 126),(R Z4838 u76 76)⟩,⟨⟨(R u71 Z1172 71),Z5860,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R Z7801 u116 116),Z2242,Z2242⟩,Z3647,(R (R Z5088 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19985 ok19985)
