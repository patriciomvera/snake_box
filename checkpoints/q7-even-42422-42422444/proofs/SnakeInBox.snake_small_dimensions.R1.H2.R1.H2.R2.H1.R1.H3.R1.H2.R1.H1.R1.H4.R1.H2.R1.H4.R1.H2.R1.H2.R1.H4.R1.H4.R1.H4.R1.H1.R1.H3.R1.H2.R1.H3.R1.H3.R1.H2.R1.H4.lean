import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s32524 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 7453313350578433622038) (lf 90117)) (node (lf 10625612834976808763408) (lf 102258474024984) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235326147) (lf 9150539918246993887276) (lf 15235326147) (lf 15235326147)) (node (lf 15906726061) (lf 1103490773510832196) (lf 15906726061) (lf 15906726061))) (node (node (lf 79791760605869320014209030) (lf 1026906486276390940) (lf 7674737335355692335136) (lf 79791760605869320014209030)) (node (lf 129205167038635) (lf 1117009263874179096) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 1117018059967332404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781943) (lf 7231871349203642138632) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 125351036878859) (lf 8781505964177399201848) (lf 11879456905)) (node (lf 12282388643) (lf 8486457122796149047324) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 8412634137495366893632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3375389) (lf 7969669056758351577100) (lf 3375389) (lf 3375389))) (node (node (lf 31338296188949) (lf 116557561364552) (lf 31338296188949) (lf 31338296188949)) (node (lf 16644571321) (lf 112155958018088) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 126450683035734) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 6125039689778361270292) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597573) (lf 85771235328024) (lf 6789122479731647971354) (lf 1597573)) (node (lf 12013887651) (lf 1026915279751708696) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 100061329932340) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958119) (lf 7674476113383164837896) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 9060286504) (lf 7969822193439333613606) (lf 1155085)) (node (lf 130304007577741) (lf 954848888546983964) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1026920777310076982) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162371) (lf 7674638242969750470664) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 100064886964278) (lf 7453376422963449479230) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 94564040146984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 9150611986836148224064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309863) (lf 6789149493632830849036) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 1117004866834595916) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 136347495645224) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 1103489669972656136) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 7453250299084138692628) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 116557561364504) (lf 7969822186842263846938) (lf 1409392645)) (node (lf 56628540153895) (lf 954863182198259736) (lf 56628540153895) (lf 56628540153895)) (node (lf 56629748359235) (lf 1026926274868150324) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857723101360) (lf 8781316786604770230280) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 7527046286980775231620) (lf 94561490010123) (lf 7453277332776530870314) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 864776894657495068) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132620) (lf 864793387868880954) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3293449) (lf 8781532959386884407304) (lf 3293449) (lf 3293449))) (node (node (lf 83418980840614172431630340) (lf 102263641784378) (lf 7969930299621600002122) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 136347495333928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 6040502344) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424565) (lf 8781478918390379118604) (lf 3424565) (lf 3424565))) (node (node (lf 10477894764999764770828) (lf 125351037190155) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911309487) (lf 1053936877918650412) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143526599) (lf 1103496267847827476) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375461) (lf 7969885233938512265236) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 85771235524636) (lf 7305703374689027883040) (lf 581639)) (node (lf 31339370061863) (lf 1053947873035026456) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166964805) (lf 116554004594740) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 7010456377123196321800) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 100064886702132) (lf 7305766433879904206896) (lf 1187857)) (node (lf 11215908654132681310224) (lf 864776895194464284) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1712333) (lf 1026922976333447226) (lf 1712333) (lf 1712333)) (node (lf 3227925) (lf 6789068428839538032652) (lf 3227925) (lf 3227925))) (node (node (lf 84023517438318590189256710) (lf 105562176667712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542185) (lf 918839882200645672) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832804045) (lf 9150539935839179931724) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 6272568606372032331796) (lf 3277119) (lf 3277119))) (node (node (lf 990878240020267148) (lf 1117021358502264843) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288670369) (lf 8412580083304722071596) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545429098538) (lf 1103496269055787046) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3162479) (lf 7305631311597431685142) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 7969849206241004863510) (lf 155655)) (node (lf 12953329821) (lf 116553870016536) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 1053936877918928940) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 1103496271203270726) (lf 15906676941) (lf 15906676941))) (node (node (lf 9195012228) (lf 94560953106443) (lf 7969930276531855818784) (lf 9195012228)) (node (lf 8633859947400709554314) (lf 125351037190168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 864791188845625398) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712130745) (lf 7969741112153366380552) (lf 16712130745) (lf 16712130745))) (node (node (lf 14027202705) (lf 136348502523956) (lf 7969876246530466807864) (lf 14027202705)) (node (lf 3825639445) (lf 1026906483659030556) (lf 3825639445) (lf 3825639445)) (node (lf 1531270608053633044) (lf 8412670166292385923136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522845) (lf 7231817308207136849932) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846101) (lf 9328869448) (lf 48932092846101) (lf 48932092846101)) (node (lf 1414164371814629418) (lf 116554004594728) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772459235) (lf 1117019159478976598) (lf 15772459235) (lf 15772459235)) (node (lf 3391821) (lf 7231844334202947633172) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 94567328481304) (lf 7453205266386399789082) (lf 1204363)) (node (lf 6778363939) (lf 4832264216) (lf 6778363939) (lf 6778363939)) (node (lf 117111747289283) (lf 1116992771199516724) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040943791) (lf 5682263782215928414216) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017446539126980612) (lf 112159514787880) (lf 7453367402570055188518) (lf 81000834017446539126980612)) (node (lf 129753983303820) (lf 1053928081825529884) (lf 129753983303820) (lf 129753983303820)) (node (lf 121509793849485) (lf 9150503894947532996662) (lf 121509793849485) (lf 121509793849485)) (node (lf 3252619) (lf 7305739390291907379208) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 1026920777309929483) (lf 7969903271426765963326) (lf 14161207443)) (node (lf 105015777091751) (lf 1116987273641295912) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 112155958018120) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244331) (lf 6789167508031340363788) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 116557561413716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 1117019159478976552) (lf 34638576148511) (lf 34638576148511)) (node (lf 13208400242012121219142) (lf 1103500665089097736) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473751) (lf 7231952420594004721684) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630683653) (lf 9060433944) (lf 7674737332057157451802) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1116992771199516696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151012419) (lf 116553870278708) (lf 56630151012419) (lf 56630151012419)) (node (lf 811091) (lf 6272568599774962565128) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 94567060275244) (lf 7969822195638356869162) (lf 647185)) (node (lf 16040468655) (lf 85767678754844) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 918836583665827898) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 8781541966586139164680) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 1026922978950807610) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 918834384642424872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 136347495612488) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3359031) (lf 7969876222341210996748) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305586188) (lf 136348502523994) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144299327662) (lf 819749695013699628) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 135805726941351) (lf 1103492969447112726) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 7969930269934786052116) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 837755301926486044) (lf 7453313356075991760928) (lf 1630343)) (node (lf 3288670217) (lf 5771952152) (lf 3288670217) (lf 3288670217)) (node (lf 48933166964745) (lf 1053958868151468084) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007253) (lf 7969687068957837836296) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 105562444922932) (lf 7453367408067613327408) (lf 5435957261)) (node (lf 106114751766673) (lf 864776896402423836) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 9150611983537613340730) (lf 5839167571) (lf 5839167571)) (node (lf 3211543) (lf 7453151215494289850380) (lf 3211543) (lf 3211543))) (node (node (lf 10134634630) (lf 1026926277217255488) (lf 10134634630) (lf 10134634630)) (node (lf 66524279119913) (lf 1026926274868150312) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810641) (lf 9150611993433217990732) (lf 1810641) (lf 1810641)) (node (lf 3457347) (lf 7231799298206673846292) (lf 3457347) (lf 3457347))) (node (node (lf 4228128799) (lf 85765396856856) (lf 4228128799) (lf 4228128799)) (node (lf 869299194036617376) (lf 94563771940908) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407411962059) (lf 1103492971191943216) (lf 131407411962059) (lf 131407411962059)) (node (lf 3482023) (lf 6789149499130388987926) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 85771235328007) (lf 7969876227838769135638) (lf 286739)) (node (lf 319523) (lf 126450682626072) (lf 319523) (lf 319523)) (node (lf 42336097181763) (lf 1116987273641672748) (lf 42336097181763) (lf 42336097181763)) (node (lf 61030076833839) (lf 1103512764549021776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 106507) (lf 9328558120) (lf 7305703377987562766374) (lf 106507)) (node (lf 1417261) (lf 1117021358502264856) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 864791190053584950) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007261) (lf 7231889363602151653384) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 864791193073483830) (lf 7969885253729721565240) (lf 1812111379)) (node (lf 34638441930775) (lf 9150620974244193681436) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330785941) (lf 1026926274868330560) (lf 121510330785941) (lf 121510330785941)) (node (lf 3277089) (lf 7969687071156861091852) (lf 3277089) (lf 3277089))) (node (node (lf 84626873552489231146975240) (lf 136348502523976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105015911276699) (lf 1117009263874179112) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442819) (lf 9150621013826612281444) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 7969714097152671875092) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 100064886702104) (lf 7305658335394219212826) (lf 1597587)) (node (lf 6778429481) (lf 6040223768) (lf 6778429481) (lf 6778429481)) (node (lf 1026937276964839618) (lf 102260353220660) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040960177) (lf 6493920521460625080328) (lf 16040960177) (lf 16040960177))) (node (node (lf 95118293082253) (lf 125351036780555) (lf 7674737338654227218470) (lf 95118293082253)) (node (lf 3288719399) (lf 774704902646890524) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 8634031089679745056822) (lf 114912724033677) (lf 114912724033677)) (node (lf 3350935) (lf 8781478916191355863048) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1116992772206690358) (lf 7969903274725300846660) (lf 1220629)) (node (lf 135802102669479) (lf 4832264232) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1053954470104891464) (lf 1777753) (lf 1777753)) (node (lf 3457325) (lf 7010555458514021908492) (lf 3457325) (lf 3457325))) (node (node (lf 102265051635850) (lf 6040502283) (lf 102265051635850) (lf 102265051635850)) (node (lf 11732417495893667069982) (lf 864785690750517292) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007367) (lf 1103490769752735756) (lf 15504007367) (lf 15504007367)) (node (lf 3359067) (lf 7453340371076686266388) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 126452897726488) (lf 8781559990880253329434) (lf 13221568645)) (node (lf 819750800901554310) (lf 1035930175722176536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 126450682888244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007267) (lf 7231799291609604079624) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 94567328858156) (lf 7674737340853250474026) (lf 647215)) (node (lf 12819226791) (lf 1053928081825628188) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 1026922976333332538) (lf 7449731143) (lf 7449731143)) (node (lf 3162383) (lf 7969930263337716285448) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747780) (lf 1116994970222805003) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339772813337) (lf 1026920777309929512) (lf 31339772813337) (lf 31339772813337)) (node (lf 190221619183690) (lf 136347495645256) (lf 190221619183690) (lf 190221619183690)) (node (lf 3391803) (lf 7674755338759085572108) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 1053967664244621323) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 9150404810258172526636) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892581) (lf 1103492969715548186) (lf 1892581) (lf 1892581)) (node (lf 3457383) (lf 6789095455934860443670) (lf 3457383) (lf 3457383)))) (node (node (node (lf 22541666230281) (lf 918820094950866972) (lf 7305766425083811184672) (lf 22541666230281)) (node (lf 58827831877675) (lf 954875276826345496) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 126450683002932) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 7010483398720960593928) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 116553870114827) (lf 7674737344151785357360) (lf 3288604689)) (node (lf 864788446912544912) (lf 1026906483658915868) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 105558888218688) (lf 6107619411) (lf 6107619411)) (node (lf 3408153) (lf 5682272791614206427148) (lf 3408153) (lf 3408153))) (node (node (lf 31337759301653) (lf 1035933474257109003) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524816023577) (lf 116553870278696) (lf 66524816023577) (lf 66524816023577)) (node (lf 1712289) (lf 1053958868151484500) (lf 1712289) (lf 1712289)) (node (lf 3162439) (lf 7969669061156398088212) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 85767678558232) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1053936877918814252) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458690250) (lf 1103490772705525816) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3473779) (lf 6494019608349008805910) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1106053) (lf 126452897726475) (lf 7969903249436533407766) (lf 1106053)) (node (lf 6644097059) (lf 864785690750451736) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021443) (lf 864791188308672564) (lf 55531042021443) (lf 55531042021443)) (node (lf 13503516619794991923246) (lf 6272523563778688778248) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155211) (lf 102263909990440) (lf 7231952430489609371686) (lf 1155211)) (node (lf 3288702989) (lf 837755296490520604) (lf 3288702989) (lf 3288702989)) (node (lf 1495237412451287052) (lf 918834384642572342) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023615) (lf 6789194527430081380360) (lf 2023615) (lf 2023615))) (node (node (lf 3422740499) (lf 918834388870463542) (lf 8781560007372927746104) (lf 3422740499)) (node (lf 34638307581975) (lf 94562832187432) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 1026926274868363328) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162407) (lf 7305631306099873546252) (lf 3162407) (lf 3162407))) (node (node (lf 84628054252200188107194376) (lf 112159514902604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 104466155454618) (lf 128649974693928) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789637) (lf 1103469878763061256) (lf 15369789637) (lf 15369789637)) (node (lf 3391829) (lf 7305658332095684329492) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 9328721944) (lf 7453250302382673575962) (lf 872488965)) (node (lf 10773348923201055637508) (lf 136347495333912) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 8412670172895966150788) (lf 918839882200645684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941713) (lf 7305577260705321746440) (lf 1941713) (lf 1941713))) (node (node (lf 6346382602072256233604) (lf 128652189450280) (lf 8781559997477323096102) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8412490002516081475612) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1116992771199811638) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178761) (lf 7305793433487435923464) (lf 3178761) (lf 3178761))) (node (node (lf 46732801155093) (lf 102263910105146) (lf 7969903275824812474438) (lf 46732801155093)) (node (lf 105015642742935) (lf 6040223784) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 1026937269984591944) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260721) (lf 7231952416195958210572) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 136348502523990) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 94563771777068) (lf 12953575611) (lf 12953575611)) (node (lf 16040911015) (lf 1103486372243030036) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 7453367392674450538516) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 136348770959384) (lf 7674593220167616217120) (lf 1105927)) (node (lf 8486322024707295297670) (lf 954868679756480536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126457193447558) (lf 1026932871938015284) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023635) (lf 7969669054559328321544) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1116987274648551468) (lf 7231952435987167510576) (lf 1433745)) (node (lf 26941055115281) (lf 7527091322972686172188) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396576851988690042896) (lf 8412634134196832010298) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293455) (lf 5903624713299868942348) (lf 3293455) (lf 3293455))) (node (node (lf 47832447000599) (lf 105562444988480) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524816023607) (lf 864793387331960872) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558295504352788506) (lf 1053968763756265544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 8781623033578455236620) (lf 3522875) (lf 3522875))) (node (node (lf 121506572181645) (lf 1117019160485757030) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362477601) (lf 7527136367765052981292) (lf 4362477601) (lf 4362477601)) (node (lf 16644882660) (lf 1103496268653133856) (lf 16644882660) (lf 16644882660)) (node (lf 3441003) (lf 6125039690877872898070) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79790579942186610048679940) (lf 85767678558219) (lf 7453367399271520305184) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 116554273030168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033081294923) (lf 126450683035700) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040055) (lf 7674566185375712411656) (lf 2040055) (lf 2040055))) (node (node (lf 10805715085) (lf 9328836660) (lf 8781560002974881234992) (lf 10805715085)) (node (lf 3557187619) (lf 9150503880653881835548) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 1053947873035092032) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 7231799293808627335180) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 112159246352456) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261814) (lf 126450682888232) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564335777) (lf 9150611997831264501844) (lf 14564335777) (lf 14564335777)) (node (lf 3293511) (lf 7305604288900155785236) (lf 3293511) (lf 3293511))) (node (node (lf 87045020344130017658339344) (lf 1116978477548142616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97322144410151951708749891) (lf 954857684774584364) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1071985919098699946) (lf 1103512762938409016) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375481) (lf 7305703369191469744150) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 7674674279463350894614) (lf 155653)) (node (lf 10625612834976674545680) (lf 105557411561496) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 13624729795) (lf 94564040491052) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 1103496271069052996) (lf 1941733) (lf 1941733))) (node (node (lf 79174032212100) (lf 1053928084040663068) (lf 7969885240535582031904) (lf 79174032212100)) (node (lf 102816082649251) (lf 6040502296) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206375243971) (lf 1053968763756265524) (lf 129206375243971) (lf 129206375243971)) (node (lf 2039929) (lf 7305658325498614562824) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 125353654517812) (lf 7305793459875714990136) (lf 14026940553)) (node (lf 12282388627) (lf 8634031075386093895708) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522516036) (lf 9150503900445091135552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3391773) (lf 6125012663782550487052) (lf 3391773) (lf 3391773))) (node (node (lf 48930482233365) (lf 9060401224) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 1026932871938015272) (lf 1531963) (lf 1531963)) (node (lf 6778806339) (lf 136347495645270) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 6493974571253223391252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 9060024344) (lf 7010483408616565243930) (lf 1204359)) (node (lf 15235113123) (lf 100059182432280) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 100061598367796) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911023) (lf 7969624018563054534664) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 4832165899) (lf 8781478932684030279718) (lf 42334217805837)) (node (lf 96768634470540) (lf 85767678656540) (lf 96768634470540) (lf 96768634470540)) (node (lf 121509793849541) (lf 1035927976699035702) (lf 121509793849541) (lf 121509793849541)) (node (lf 3187075) (lf 7969786148149640167432) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 100064618561590) (lf 7674737351848366751806) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 1026915279751708712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 9150620994035402981440) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326247) (lf 7305658327697637818380) (lf 3326247) (lf 3326247))) (node (node (lf 32437673615379) (lf 1117004865827602443) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738356244535) (lf 1035953265466703912) (lf 35738356244535) (lf 35738356244535)) (node (lf 56631493189671) (lf 1103490769484300296) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 7969759133148945661972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106501) (lf 9060401176) (lf 7453340374375221149722) (lf 106501)) (node (lf 30239724199971) (lf 100061329932312) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 1053947873035026484) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 5682272789415183171592) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 819749699509993516) (lf 7969786166841337839658) (lf 139275)) (node (lf 11879702699) (lf 85766739230748) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 7822284280641524072506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3326217) (lf 7453376393276635529224) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 102263910219834) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 837769590141796392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 125351037157448) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473717) (lf 7453340366678639755276) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305635348) (lf 126450683035659) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325111) (lf 1116987273641361452) (lf 12819325111) (lf 12819325111)) (node (lf 131407143526567) (lf 1103483073842315286) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 7674755343157132083220) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 819740897712504843) (lf 7453277327278972731424) (lf 1122439)) (node (lf 26940786663433) (lf 1116998268757737496) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 116554273030196) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108019663920054450) (lf 7305604282303086018568) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1140957193) (lf 102263909990452) (lf 7453340386469849055280) (lf 1140957193)) (node (lf 106114751783085) (lf 7527136358968959959068) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432081) (lf 1026922976333479994) (lf 14027432081) (lf 14027432081)) (node (lf 3277077) (lf 7010429357724455305228) (lf 3277077) (lf 3277077))) (node (node (lf 84023517546408279848181766) (lf 105562445103168) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 954868679756480552) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803997) (lf 112156226535500) (lf 14832803997) (lf 14832803997)) (node (lf 3309887) (lf 6493929535256949604372) (lf 3309887) (lf 3309887))) (node (node (lf 990879889489035404) (lf 1117021359777448042) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624272048) (lf 8633941012189639344172) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545428901930) (lf 1103492970789290026) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3285391) (lf 7453205264187376533526) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 7305793441184017317910) (lf 155659)) (node (lf 12953329809) (lf 5771690008) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 1116987273641639980) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 1103500669249847366) (lf 15906676909) (lf 15906676909))) (node (node (lf 9664798854) (lf 94567328481320) (lf 6789167522324991524902) (lf 9664798854)) (node (lf 8633913991695816810634) (lf 136347495645208) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128656485138570) (lf 7527136373262611120182) (lf 128656485138570) (lf 128656485138570)) (node (lf 16711884985) (lf 8781397851398063046664) (lf 16711884985) (lf 16711884985))) (node (node (lf 7674638256168252833928) (lf 136347495333899) (lf 8781532985775163473976) (lf 7674638256168252833928)) (node (lf 1387139475112869908) (lf 1026906483659063324) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522401300) (lf 8486457142587358347328) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178785) (lf 7305604284502109274124) (lf 3178785) (lf 3178785))) (node (node (lf 31338296188937) (lf 125353386082376) (lf 31338296188937) (lf 31338296188937)) (node (lf 1414164371814629402) (lf 116554273030184) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 1117021358502264918) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 7305631310497920057364) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 9060122648) (lf 7674566195271317061658) (lf 1335435)) (node (lf 6778429475) (lf 112155286732824) (lf 6778429475) (lf 6778429475)) (node (lf 125908377182403) (lf 864793387331960884) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911023) (lf 5903624711100845686792) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136398098442) (lf 9060401192) (lf 7674728331454972461094) (lf 81000834017453136398098442)) (node (lf 129754184654988) (lf 774704901304713244) (lf 129754184654988) (lf 129754184654988)) (node (lf 130305886871693) (lf 954863182332723254) (lf 130305886871693) (lf 130305886871693)) (node (lf 3260675) (lf 7453313342881852227592) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 1026920779927552054) (lf 7674737355146901635140) (lf 12013756563)) (node (lf 105015777091735) (lf 100059182432296) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788998) (lf 112156226453576) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260715) (lf 7453250294686092181516) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1117021358502264872) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012121219110) (lf 1103463281961631756) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490135) (lf 7305739396888977145876) (lf 3490135) (lf 3490135)))) (node (node (node (lf 565253) (lf 9328869400) (lf 7969885237237047148570) (lf 565253)) (node (lf 88859811120685952419553286) (lf 102259413696536) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687883331) (lf 5771952180) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 6493929528659879837704) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 918828887084204043) (lf 7453340383171314171946) (lf 253963)) (node (lf 11745452199) (lf 85767947190300) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 954865381221662778) (lf 7449747535) (lf 7449747535)) (node (lf 3260685) (lf 7674755336560062316552) (lf 3260685) (lf 3260685))) (node (node (lf 116558702747794) (lf 1035930178205564986) (lf 116558702747794) (lf 116558702747794)) (node (lf 1515577) (lf 954863182198259752) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 125351037190216) (lf 16711885013) (lf 16711885013)) (node (lf 3408183) (lf 7453376395475658784780) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 136347495645195) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1103496267982045206) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 8781587009179482718228) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 864776894657298443) (lf 7674674284960909033504) (lf 1122313)) (node (lf 3825541129) (lf 125351037042712) (lf 3825541129) (lf 3825541129)) (node (lf 48933703852101) (lf 1117009263874179124) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023543) (lf 6125039683181291503624) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 9060286516) (lf 7674728336952530599984) (lf 2214731785)) (node (lf 12953460909) (lf 8412580074508629049372) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 9150620990736868098106) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 7674512144379207122956) (lf 3227927) (lf 3227927))) (node (node (lf 12215050374) (lf 1026926274868150283) (lf 12215050374) (lf 12215050374)) (node (lf 66524279119897) (lf 1053947873035026472) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810593) (lf 9150621000632472748108) (lf 1810593) (lf 1810593)) (node (lf 3195205) (lf 7305586274501646270484) (lf 3195205) (lf 3195205))) (node (node (lf 2080595991) (lf 819740897712504856) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 94564040376364) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407411962027) (lf 1103496269726875696) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359091) (lf 7305658333195195957270) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 7674737329858134196246) (lf 548883)) (node (lf 352291) (lf 128649974317080) (lf 352291) (lf 352291)) (node (lf 46734143692867) (lf 9150611975841031946284) (lf 46734143692867) (lf 46734143692867)) (node (lf 13503516619794991923246) (lf 5460866824533992112136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221195) (lf 100064618266664) (lf 7453277330577507614758) (lf 221195)) (node (lf 3288703019) (lf 774704900767809564) (lf 3288703019) (lf 3288703019)) (node (lf 42336231399437) (lf 8412580088802280210486) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941725) (lf 7305676339897124077576) (lf 1941725) (lf 1941725))) (node (node (lf 3422724115) (lf 100064618414134) (lf 8781541992974418231352) (lf 3422724115)) (node (lf 31339772698647) (lf 94561490010152) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1035933474257289280) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178789) (lf 6125039685380314759180) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252200188107210772) (lf 136347495497739) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015911211163) (lf 6040502312) (lf 105015911211163) (lf 105015911211163)) (node (lf 8634112179769926238370) (lf 9150639028225121796196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244369) (lf 6494001592850987663380) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 102263909990424) (lf 7453232287984164061210) (lf 1597603)) (node (lf 6778429485) (lf 125351036878872) (lf 6778429485) (lf 6778429485)) (node (lf 954875284410613892) (lf 1026922976333217844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958097) (lf 6789068426640514777096) (lf 1958097) (lf 1958097))) (node (node (lf 112710479126669) (lf 125353654517800) (lf 7969885243834116915238) (lf 112710479126669)) (node (lf 4228259887) (lf 7527046286976412385308) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 9150539923744552026166) (lf 121510062301325) (lf 121510062301325)) (node (lf 3514795) (lf 7305766411889671651336) (lf 3514795) (lf 3514795))) (node (node (lf 29139004465171) (lf 1116992772475125814) (lf 7969930296323065118788) (lf 29139004465171)) (node (lf 135802102669463) (lf 112155286732840) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1117004865827602504) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178801) (lf 7453277316283856453644) (lf 3178801) (lf 3178801))) (node (node (lf 837755303000948874) (lf 9328869462) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732412989545260630046) (lf 94562832252972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007335) (lf 1103492968776024076) (lf 15504007335) (lf 15504007335)) (node (lf 3391835) (lf 7674701299961603538964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 128652189450264) (lf 6789149504627947126816) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1053944574500093976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 128649974579252) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007251) (lf 7305586267904576503816) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708683) (lf 7674755355251759988778) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1116978477548339228) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1035930175722291258) (lf 1712209) (lf 1712209)) (node (lf 3211535) (lf 8781623031379431981064) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 1116994971498381370) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 1035927976698888232) (lf 66524279136309) (lf 66524279136309)) (node (lf 190221619183642) (lf 1035953265466703944) (lf 190221619183642) (lf 190221619183642)) (node (lf 3440955) (lf 7969903243938975268876) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 1117018059967332363) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592305) (lf 837764093523214380) (lf 4362592305) (lf 4362592305)) (node (lf 16711999717) (lf 1103483074513403936) (lf 16711999717) (lf 16711999717)) (node (lf 3539303) (lf 7010456384819777716246) (lf 3539303) (lf 3539303)))) (node (node (node (lf 40133852274697) (lf 918820095219302428) (lf 7453340377673756033056) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 1035940071326973976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101460473106039095364) (lf 128649974693940) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7986798679) (lf 7231844327605877866504) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 116557561364532) (lf 7969885249331675054128) (lf 5436088337)) (node (lf 1466419) (lf 1035913683047874588) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 105559156654144) (lf 5839151171) (lf 5839151171)) (node (lf 3490073) (lf 6272568601973985820684) (lf 3490073) (lf 3490073))) (node (node (lf 48929945346069) (lf 1053947875249963072) (lf 48929945346069) (lf 48929945346069)) (node (lf 66524279021593) (lf 5771952168) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832836817) (lf 1117009263874195540) (lf 14832836817) (lf 14832836817)) (node (lf 3211591) (lf 6125012668180596998164) (lf 3211591) (lf 3211591))) (node (node (lf 18144022470681) (lf 1026906483658555416) (lf 18144022470681) (lf 18144022470681)) (node (lf 5033746499) (lf 1116987273641525292) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458690218) (lf 1103492971728814136) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3506547) (lf 6789167513528898502678) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 136348502523915) (lf 8781559988681230073878) (lf 1138821)) (node (lf 11476983971) (lf 94562832187416) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 100060390408244) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943847) (lf 6493884492663606050824) (lf 16040943847) (lf 16040943847))) (node (node (lf 1269899) (lf 105562176487464) (lf 7305739406784581795878) (lf 1269899)) (node (lf 1351106279510458380) (lf 864776894657396764) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920055308) (lf 954863182198407222) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1958079) (lf 7231916385199915925512) (lf 1958079) (lf 1958079))) (node (node (lf 5570224147) (lf 954863182198259723) (lf 7969930289725995352120) (lf 5570224147)) (node (lf 65425170161703) (lf 918828887084204072) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834406084) (lf 1053947873035239488) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211559) (lf 7453205258689818394636) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 1026932871938015243) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 136347495612456) (lf 104466155389082) (lf 104466155389082)) (node (lf 15906676933) (lf 1103473177297993736) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 7453232284685629177876) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 112159246352408) (lf 7453277323980437848090) (lf 1409359877)) (node (lf 10773348927599102148612) (lf 864791188308672536) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 1026937276964839556) (lf 954868679756480564) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1941681) (lf 7453151213295266594824) (lf 1941681) (lf 1941681))) (node (node (lf 7526974222789667537028) (lf 136348502523944) (lf 7969930279830390702118) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8633850931400998748188) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132676) (lf 9150611981338590085174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3211529) (lf 7453367386077380771848) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 918836587625283642) (lf 8781560015069509140550) (lf 46732801187861)) (node (lf 135802505322647) (lf 125351036878888) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106505241) (lf 1035944469373550664) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309873) (lf 7305739392490930634764) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 136347495612427) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 94564040212524) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577781959) (lf 1103489670777962516) (lf 16577781959) (lf 16577781959)) (node (lf 3539291) (lf 7969876226739257507860) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 85771235426332) (lf 7969741125347505913888) (lf 73735)) (node (lf 3288670247) (lf 105558888153112) (lf 3288670247) (lf 3288670247)) (node (lf 15436669062) (lf 1035940071326974004) (lf 15436669062) (lf 15436669062)) (node (lf 2023603) (lf 5903651732698609958920) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1116987273641295883) (lf 7453313364872084783152) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 819740899860201500) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396576851988690042896) (lf 9150503897146556252218) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223))) (node (node (lf 47830836371475) (lf 918839886428602432) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772715033) (lf 102259413696552) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810645) (lf 1117019159478976584) (lf 1810645) (lf 1810645)) (node (lf 3162431) (lf 5682272796012252938260) (lf 3162431) (lf 3162431))) (node (node (lf 720662262378037388) (lf 1117019159478976523) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389105) (lf 7822284272944942678060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925227) (lf 1103483074916057126) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 6493974572352735019030) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760533807327459983364) (lf 85771235803164) (lf 7674728328156437577760) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 1026937269984591896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50032947060803) (lf 128649974726708) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130743) (lf 7969714090555602108424) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 9060433972) (lf 7969930285327948841008) (lf 11879456909)) (node (lf 3557187603) (lf 954848888681562140) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 1116998268757803072) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 7305586270103599759372) (lf 3244315) (lf 3244315))) (node (node (lf 31337759301641) (lf 112159514787912) (lf 31337759301641) (lf 31337759301641)) (node (lf 136352328261814) (lf 128649974579240) (lf 136352328261814) (lf 136352328261814)) (node (lf 120960776274080) (lf 9150621005030519259220) (lf 120960776274080) (lf 120960776274080)) (node (lf 3342663) (lf 7453178241490100633620) (lf 3342663) (lf 3342663))) (node (node (lf 10625473221738958618640) (lf 94560953106456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13356277955) (lf 8412670155297269645356) (lf 13356277955) (lf 13356277955)) (node (lf 1941739) (lf 1103490773108179006) (lf 1941739) (lf 1941739)) (node (lf 3408249) (lf 7453277321781414592534) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 7969822184643240591382) (lf 286725)) (node (lf 106113677893777) (lf 4832165912) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 1026915279752052780) (lf 14161600707) (lf 14161600707)) (node (lf 1941709) (lf 1103500669115629636) (lf 1941709) (lf 1941709))) (node (node (lf 79174032212100) (lf 1116978477548142603) (lf 7674755349754201849888) (lf 79174032212100)) (node (lf 129205167055019) (lf 125351037157400) (lf 129205167055019) (lf 129205167055019)) (node (lf 112163810721930) (lf 1117019159478976564) (lf 112163810721930) (lf 112163810721930)) (node (lf 1693419988264353848) (lf 7453232278088559411208) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 11879587985) (lf 128651921014836) (lf 7453367412465659838520) (lf 11879587985)) (node (lf 12550824099) (lf 9150539909450900865052) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522515988) (lf 954868679890862144) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))) (node (node (lf 31337759285257) (lf 9328836680) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576050203) (lf 1035940071326973992) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 1035953265466703958) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 6789122476433113088020) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 2684551179) (lf 7231844337501482516506) (lf 1335431)) (node (lf 1017911383730471075) (lf 102258474123288) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 97926090784102505085681668) (lf 1026920777309929524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958063) (lf 8781280757807751200776) (lf 1958063) (lf 1958063))) (node (node (lf 80999653353768227677749252) (lf 9328721960) (lf 7453340380972290916390) (lf 80999653353768227677749252)) (node (lf 129754184655018) (lf 85767947091996) (lf 129754184655018) (lf 129754184655018)) (node (lf 130305886871749) (lf 1053942375476953142) (lf 130305886871749) (lf 130305886871749)) (node (lf 3195139) (lf 7010591485112017682440) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 100061598367755) (lf 7969885257028256448574) (lf 10403111059)) (node (lf 101717107957927) (lf 1035922479140667432) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 9150639008433912496192) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162411) (lf 7453232280287582666764) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 1053967664244621352) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 1103492968507588616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 7453277320681902964756) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 5771558923) (lf 7305793443383040573466) (lf 4630618117)) (node (lf 56628540203047) (lf 1026920777309929496) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 1116998268757737524) (lf 56630151028807) (lf 56630151028807)) (node (lf 974931) (lf 5903633718300100444168) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 837764098019508268) (lf 7231952432688632627242) (lf 253969)) (node (lf 11879702695) (lf 918820090991247388) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 8412580091001303466042) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3178765) (lf 7674737322161552801800) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 102263641817146) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 864791188308672552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 126450683002952) (lf 66526426767385) (lf 66526426767385)) (node (lf 3506485) (lf 7305793435686459179020) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635340) (lf 128649974726667) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325103) (lf 6863008545114027376684) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 1103489670912180246) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424613) (lf 7969903248337021779988) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 819740903416971292) (lf 7969786161343779700768) (lf 1237127)) (node (lf 31338833174537) (lf 112155286896664) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 1026937269984591924) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040053) (lf 7453178234893030866952) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 105562176487476) (lf 7969849220534656024624) (lf 2214731789)) (node (lf 11879702701) (lf 7822284264148849655836) (lf 11879702701) (lf 11879702701)) (node (lf 1712273) (lf 8486529196882861523002) (lf 1712273) (lf 1712273)) (node (lf 3326229) (lf 7231790286609372577804) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546408279781031942) (lf 105559156588555) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023605) (lf 105558888153128) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832738461) (lf 1117004865827684428) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 6789077440436839301140) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 85764591550488) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272032) (lf 918828887084433452) (lf 106115624272032) (lf 106115624272032)) (node (lf 1630361895557480490) (lf 1103496269324222506) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3309935) (lf 7969714098252183502870) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 7453367393773962166294) (lf 286731)) (node (lf 105563922071696) (lf 6040125464) (lf 105563922071696) (lf 105563922071696)) (node (lf 8338874188302428700867) (lf 1026915279752085548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 1103496271471706186) (lf 15906480301) (lf 15906480301))) (node (node (lf 9664798852) (lf 9060122664) (lf 7453250308979743342630) (lf 9664798852)) (node (lf 8633913990596238000266) (lf 1117018059967332376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 7822284278442500816950) (lf 1679437) (lf 1679437)) (node (lf 1121531563521802424) (lf 6494019600652427411464) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 136348770959412) (lf 7453376419664914595896) (lf 1204243)) (node (lf 1499191) (lf 1116978477548650524) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 8634031095177303195712) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211553) (lf 7453178237092054122508) (lf 3211553) (lf 3211553))) (node (node (lf 48930482233353) (lf 125353654517832) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414162721943142426) (lf 1026937269984591912) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772475619) (lf 1117018059967332442) (lf 15772475619) (lf 15772475619)) (node (lf 3490125) (lf 7453205263087864905748) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 9328558104) (lf 7969714100451206758426) (lf 1597579)) (node (lf 3557138473) (lf 116553870114840) (lf 3557138473) (lf 3557138473)) (node (lf 125908377247941) (lf 102259413696564) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958125) (lf 6124985639985762959368) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017453136196747268) (lf 9060433960) (lf 7969876236634862157862) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 6715389547731715719196) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 954863182601158710) (lf 121510062301381) (lf 121510062301381)) (node (lf 3293443) (lf 7674674271766769500168) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 135802505339063) (lf 102258474123304) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557713788950) (lf 1026932871938015304) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3309867) (lf 7969759128750899150860) (lf 3309867) (lf 3309867))) (node (node (lf 102814874558611) (lf 1053958868151468043) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935570974) (lf 819749693805723692) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 13208400238163494748198) (lf 1103475376589717516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178841) (lf 7453313349478921994260) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9463472261) (lf 125353386082328) (lf 7674755346455666966554) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 954865381221548056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 6040387636) (lf 56630687948871) (lf 56630687948871)) (node (lf 1666396739890462770) (lf 6789077433839769534472) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385055) (lf 954857688331354156) (lf 7453367404769078444074) (lf 385055)) (node (lf 12819226795) (lf 1026906483658752028) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 102260353335354) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 7969903241739952013320) (lf 3293453) (lf 3293453))) (node (node (lf 116558232961156) (lf 1053944576715079738) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558581) (lf 100061329932328) (lf 35737953558581) (lf 35737953558581)) (node (lf 16644776148) (lf 126450683035720) (lf 16644776148) (lf 16644776148)) (node (lf 3522871) (lf 7674737324360576057356) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397517) (lf 136348770959450) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356228145) (lf 819749696221659180) (lf 35738356228145) (lf 35738356228145)) (node (lf 135805189808295) (lf 1103483074110750746) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 5903651740395191353366) (lf 3359079) (lf 3359079)))) (node (node (node (lf 22541666164741) (lf 85770967253020) (lf 7969822190140798730272) (lf 22541666164741)) (node (lf 31339370061833) (lf 128649974579224) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 6040502324) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 6493974564656153624584) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 9328721972) (lf 7969876242132420296752) (lf 3288473609)) (node (lf 11879686289) (lf 8633941003393546321948) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 918839882200711232) (lf 5704933443) (lf 5704933443)) (node (lf 3277079) (lf 7969660049559096819724) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 1026926277485690944) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953443865) (lf 1116998268757737512) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777873) (lf 9150639015030982262860) (lf 1777873) (lf 1777873)) (node (lf 3227973) (lf 7453160227091591118868) (lf 3227973) (lf 3227973))) (node (node (lf 4228112411) (lf 864776894657298456) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1026915279751938092) (lf 1597507) (lf 1597507)) (node (lf 131407411765419) (lf 1103486374658949176) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391859) (lf 7453232285785140805654) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 112159246352395) (lf 7969885235038023893014) (lf 548899)) (node (lf 2886000675) (lf 136347495235608) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 9150620983040286703660) (lf 55530236715075) (lf 55530236715075)) (node (lf 1648378493627121710) (lf 5682227753418909384712) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 352267) (lf 100059182333963) (lf 7969786164642314584102) (lf 352267)) (node (lf 26941055131661) (lf 85765396955164) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8633941017687197483062) (lf 44535388872717) (lf 44535388872717)) (node (lf 16376496348) (lf 7453250292487068925960) (lf 16376496348) (lf 16376496348))) (node (node (lf 5570207763) (lf 100064886849590) (lf 7674755362948341383224) (lf 5570207763)) (node (lf 34638307680295) (lf 819749693805658152) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510599237829) (lf 1053947873035206720) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195173) (lf 6789122472035066576908) (lf 3195173) (lf 3195173))) (node (node (lf 84628054252196339615170568) (lf 136348770959432) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 125351037157416) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 9150639029324633423974) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 6789149498030877360148) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487448) (lf 7969741122048971030554) (lf 7158066364012550996100)) (node (lf 6778429445) (lf 126450682724376) (lf 6778429445) (lf 6778429445)) (node (lf 1026932878448541828) (lf 1053944574500094004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958065) (lf 7010429355525432049672) (lf 1958065) (lf 1958065))) (node (node (lf 112711552868493) (lf 126453166161960) (lf 7674755353052736733222) (lf 112711552868493)) (node (lf 7449485359) (lf 7822194192156302082076) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323533) (lf 100061598629942) (lf 130306155323533) (lf 130306155323533)) (node (lf 3547567) (lf 7453340364479616499720) (lf 3547567) (lf 3547567))) (node (node (lf 29139004497941) (lf 864793392365174842) (lf 8781587035567761784900) (lf 29139004497941)) (node (lf 105015642841255) (lf 116553870114856) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 116554004594760) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211569) (lf 7969786150348663422988) (lf 3211569) (lf 3211569))) (node (node (lf 102264984453258) (lf 125351037157387) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115691405495) (lf 918828887084269612) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577847527) (lf 1103496267310956556) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 7969849205141493235732) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 136348502523928) (lf 7305658338692754096160) (lf 13221601413)) (node (lf 1035927981061849222) (lf 105557948629016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 136347495497780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 7453160220494521352200) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 1035922479140667403) (lf 7969903260431649685546) (lf 1187979)) (node (lf 16040583343) (lf 7084369465202851627036) (lf 16040583343) (lf 16040583343)) (node (lf 44535523156041) (lf 1053944574500208698) (lf 44535523156041) (lf 44535523156041)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 30238650343447) (lf 105562176553024) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558569) (lf 1053942375476805672) (lf 35737953558569) (lf 35737953558569)) (node (lf 190221619118106) (lf 1053967664244621384) (lf 190221619118106) (lf 190221619118106)) (node (lf 3473723) (lf 8781559983183671934988) (lf 3473723) (lf 3473723))) (node (node (lf 121506840682645) (lf 1117018061242564708) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592289) (lf 837764094462738476) (lf 4362592289) (lf 4362592289)) (node (lf 2040039) (lf 1103490771094913056) (lf 2040039) (lf 2040039)) (node (lf 3359083) (lf 7453178242589612261398) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134926016521) (lf 954848888546885643) (lf 7969849211738563002400) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 1117004865827602456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460469257547055112) (lf 136347495612468) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798647) (lf 7305631303900850290696) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 9060401204) (lf 7674755358550294872112) (lf 5436219409)) (node (lf 3691421747) (lf 1053928081825792028) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 1026926274868215872) (lf 5839151123) (lf 5839151123)) (node (lf 3522841) (lf 6493929530858903093260) (lf 3522841) (lf 3522841))) (node (node (lf 18143619768329) (lf 1116998269764829248) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184567) (lf 6040387624) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832836769) (lf 1026937269984641108) (lf 14832836769) (lf 14832836769)) (node (lf 3227975) (lf 6789095454835348815892) (lf 3227975) (lf 3227975))) (node (node (lf 35736342749213) (lf 1035913683047514136) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570617411) (lf 7822338316140471222316) (lf 5570617411) (lf 5570617411)) (node (lf 1071986469458493610) (lf 1103496270263746616) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3539315) (lf 7453250300183650320406) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204357) (lf 85770966892568) (lf 7969930271034297679894) (lf 1204357)) (node (lf 12013854883) (lf 954857684640038936) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 918834384642424884) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958123) (lf 7305541231908302716936) (lf 1958123) (lf 1958123))) (node (node (lf 1400971) (lf 105557411561483) (lf 7453313359374526644262) (lf 1400971)) (node (lf 97318390292621) (lf 85766739132444) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 100061330079798) (lf 114912724082885) (lf 114912724082885)) (node (lf 16510730430) (lf 7305703361494888349704) (lf 16510730430) (lf 16510730430))) (node (node (lf 10134659219) (lf 954863185889493046) (lf 8781623057767711047736) (lf 10134659219)) (node (lf 65424633159703) (lf 954857684640038952) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 1116998268757950528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227943) (lf 7674566187574735667212) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 1053954472319729740) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816283967642) (lf 125351037190184) (lf 102816283967642) (lf 102816283967642)) (node (lf 1099008066820260036) (lf 1103478674856214536) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 7674593213570546450452) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73733) (lf 116557292929048) (lf 7231952423892539605018) (lf 73733)) (node (lf 56627600613411) (lf 100060390408216) (lf 56627600613411) (lf 56627600613411)) (node (lf 43435608825923) (lf 105558888153140) (lf 43435608825923) (lf 43435608825923)) (node (lf 15906513073) (lf 7674512142180183867400) (lf 15906513073) (lf 15906513073))) (node (node (lf 7527046280383705464964) (lf 136347495235595) (lf 6789194546121779052586) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 819740897712701468) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 9150620988537844842550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3227913) (lf 7674728314962298044424) (lf 3227913) (lf 3227913))) (node (node (lf 83417800140907063963435012) (lf 954865381221548043) (lf 7969930297422576746566) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 126450682724392) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882073) (lf 1053958868151468104) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375413) (lf 7453313345080875483148) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 136348770959446) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 1026915279751774252) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 1103490770289606676) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 7453376399873705295892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 7305676353091263610912) (lf 188423)) (node (lf 3825541159) (lf 105559156588568) (lf 3825541159) (lf 3825541159)) (node (lf 126457193447558) (lf 1053954470104891444) (lf 126457193447558) (lf 126457193447558)) (node (lf 1859795) (lf 6125012661583527231496) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 7969822198936891752496) (lf 1433735)) (node (lf 11215841098488869093392) (lf 8486322014807327686684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513254010252525584) (lf 954865381355978810) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3178773) (lf 6272559594774731063308) (lf 3178773) (lf 3178773))) (node (node (lf 47832447049751) (lf 954868683179196480) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279136297) (lf 918836583665713192) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810637) (lf 1117021358502264904) (lf 1810637) (lf 1810637)) (node (lf 3211583) (lf 5903633724897170210836) (lf 3211583) (lf 3211583))) (node (node (lf 990879889489084564) (lf 1117019160754192486) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691389089) (lf 864785692227010604) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 1103490771497566246) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506539) (lf 6789122477532624715798) (lf 3506539) (lf 3506539)))) (node (node (node (lf 79791760605864921497911300) (lf 85767946993675) (lf 7969876233336327274528) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 1035944469373550616) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 136347495645236) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023655) (lf 6494001586253917896712) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 6040223755) (lf 7453340390867895566392) (lf 14026940557)) (node (lf 3959873587) (lf 954848888949997596) (lf 3959873587) (lf 3959873587)) (node (lf 116562394103954) (lf 7822338327135587500096) (lf 116562394103954) (lf 116562394103954)) (node (lf 3277083) (lf 7453160222693544607756) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346057) (lf 116553870278663) (lf 48929945346057) (lf 48929945346057)) (node (lf 16644513974) (lf 136347495497768) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 9150639019429028773972) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 7674539170375017906196) (lf 3408201) (lf 3408201))) (node (node (lf 10625612834976808796184) (lf 3489988632) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 13624713411) (lf 8486457131592242069548) (lf 13624713411) (lf 13624713411)) (node (lf 15906726117) (lf 1103492972131467326) (lf 15906726117) (lf 15906726117)) (node (lf 3424633) (lf 7969786155846221561878) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 7453340372176197894166) (lf 548869)) (node (lf 10805813393) (lf 112155286634520) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 1035922479141011500) (lf 15235342531) (lf 15235342531)) (node (lf 1941677) (lf 1103492972668338246) (lf 1941677) (lf 1941677))) (node (node (lf 79174032212100) (lf 1116978478823964700) (lf 8781559994178788212768) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 136347495612440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128656552321162) (lf 1117021358502264884) (lf 128656552321162) (lf 128656552321162)) (node (lf 16712130777) (lf 7674593206973476683784) (lf 16712130777) (lf 16712130777))) (node (node (lf 14027071633) (lf 128652189450292) (lf 7674728341350577111096) (lf 14027071633)) (node (lf 12550824083) (lf 85767947468828) (lf 12550824083) (lf 12550824083)) (node (lf 12544182333624451366932) (lf 954868680159297600) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3490077) (lf 6789095450437302304780) (lf 3490077) (lf 3490077))) (node (node (lf 48929945329673) (lf 9060433992) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 1117004865827602472) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024067) (lf 1117018059967332438) (lf 6913024067) (lf 6913024067)) (node (lf 3342667) (lf 7010483405318030360596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 9328459800) (lf 7305631313796454940698) (lf 1597575)) (node (lf 3557138467) (lf 105557411659800) (lf 3557138467) (lf 3557138467)) (node (lf 97926681079912863791333380) (lf 1035927976698888244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943847) (lf 5534689829625983565832) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000833945388945089052676) (lf 112159246352424) (lf 7305793449980110340134) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 1026906483658653724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 1116992771199664182) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 7231952413996934955016) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 100064886997046) (lf 7674755366246876266558) (lf 12013723795)) (node (lf 101717107957911) (lf 1053936877918584872) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 954875276826345544) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195179) (lf 7969741114352389636108) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 116554273030155) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 1117018059967332392) (lf 34638576148527) (lf 34638576148527)) (node (lf 65427854647335) (lf 1103496267042521096) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424599) (lf 7969786154746709934100) (lf 3424599) (lf 3424599)))) (node (node (node (lf 172037) (lf 9328836632) (lf 7453376403172240179226) (lf 172037)) (node (lf 88858040197222780681601030) (lf 1035927976698888216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 112155286896692) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 6124994647185017716744) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 864785695783780396) (lf 7453313361573549899818) (lf 385041)) (node (lf 12819243183) (lf 954848888547082268) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 8633941019886220738618) (lf 5436465227) (lf 5436465227)) (node (lf 3195149) (lf 7969885227341442498568) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 102260621656075) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 100060390408232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457864) (lf 128649974693960) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522869) (lf 7453367388276404027404) (lf 3522869) (lf 3522869))) (node (node (lf 1279038238836817932) (lf 128652189450330) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 135805726941383) (lf 1103490770423824406) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 8781559987581718446100) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 837755296490422283) (lf 7305739403486046912544) (lf 1368199)) (node (lf 3825606697) (lf 116553870278680) (lf 3825606697) (lf 3825606697)) (node (lf 44535120453641) (lf 1035944469373550644) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 7674539163777948139528) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 105557411659787) (lf 7305793455477668479024) (lf 3288473613)) (node (lf 12953460911) (lf 864776896133988380) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 8634103149472806371386) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 7305577262904345001996) (lf 3162391) (lf 3162391))) (node (node (lf 100065692762246) (lf 105562445135936) (lf 100065692762246) (lf 100065692762246)) (node (lf 31339638497305) (lf 105559156588584) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810649) (lf 1035940071327088716) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 7010438369321756573716) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 774704900767711256) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 954857684640268332) (lf 106115624206496) (lf 106115624206496)) (node (lf 13355938164155175485482) (lf 1103490772168654896) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342703) (lf 6494001593950499291158) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 9059893259) (lf 7674728322658879438870) (lf 548875)) (node (lf 1335331) (lf 125351036780568) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1053936877918961708) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1103500669920936016) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3489988619) (lf 6789194543922755797030) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1117019159478976536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 864791189785149494) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007277) (lf 6789167505832317108232) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 7674737348549831868472) (lf 1543675923)) (node (lf 34638441930791) (lf 9150611967044938924060) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 105559156768832) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244321) (lf 7674539165976971395084) (lf 3244321) (lf 3244321))) (node (node (lf 48932092846089) (lf 128652189450312) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015911276715) (lf 1035944469373550632) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 1117019159478976602) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 7674566191972782178324) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 6789149501329412243482) (lf 1335443)) (node (lf 6778363945) (lf 5771788312) (lf 6778363945) (lf 6778363945)) (node (lf 125908377182341) (lf 954865381221548084) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960209) (lf 6272559592575707807752) (lf 16040960209) (lf 16040960209))) (node (node (lf 86321394720901) (lf 9328869416) (lf 7453376409769309945894) (lf 86321394720901)) (node (lf 3288719403) (lf 7084324429206577840156) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 8486457137089800208438) (lf 130306155323589) (lf 130306155323589)) (node (lf 3318163) (lf 7969822176946659196936) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 1053942377691824182) (lf 7674755369545411149892) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 105557411659816) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1035940071326974024) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326251) (lf 6789194529629104635916) (lf 3326251) (lf 3326251))) (node (node (lf 85772310036618) (lf 1117009263874179083) (lf 85772310036618) (lf 85772310036618)) (node (lf 11732417495893935505438) (lf 837764092583641132) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16040911075) (lf 1103483073171226636) (lf 16040911075) (lf 16040911075)) (node (lf 3277145) (lf 7674674278363839266836) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 125353654517784) (lf 7969903251635556663322) (lf 10000343173)) (node (lf 100617059360931) (lf 102260353220632) (lf 100617059360931) (lf 100617059360931)) (node (lf 98530627489893313900199942) (lf 125351037042740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 7010438362724686807048) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 94567328825388) (lf 7453376411968333201450) (lf 647199)) (node (lf 16040452267) (lf 1035913683047710748) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 102260621770810) (lf 7449731147) (lf 7449731147)) (node (lf 3326221) (lf 8781559980984648679432) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 1116994971229945914) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813353) (lf 100061598367784) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 128649974726728) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359035) (lf 7969885229540465754124) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682651) (lf 1035953265466703883) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356228129) (lf 8412535047308448284716) (lf 35738356228129) (lf 35738356228129)) (node (lf 9076870067985174806694) (lf 1103490770692259866) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 6125012669280108625942) (lf 3408231) (lf 3408231)))) (node (node (node (lf 40133852209157) (lf 85771235688476) (lf 8781478929385495396384) (lf 40133852209157)) (node (lf 1400875) (lf 136347495497752) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 125351037157428) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147479) (lf 6789122469836043321352) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 112159246352436) (lf 7453376415266868084784) (lf 5435957257)) (node (lf 12953460881) (lf 918820090991411228) (lf 12953460881) (lf 12953460881)) (node (lf 5704933395) (lf 954868679756546112) (lf 5704933395) (lf 5704933395)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 1035933476472012864) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023593) (lf 112155286896680) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777825) (lf 116554273046612) (lf 1777825) (lf 1777825)) (node (lf 3342661) (lf 7674521155976508391444) (lf 3342661) (lf 3342661))) (node (node (lf 4228112407) (lf 954848888546885656) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1035922479140896812) (lf 4765294659) (lf 4765294659)) (node (lf 129207851638955) (lf 1103489673193881656) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424627) (lf 7969741119849947774998) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401163) (lf 7674755344256643710998) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 94561490010136) (lf 3422871587) (lf 3422871587)) (node (lf 46734412128323) (lf 9150638997438796218412) (lf 46734412128323) (lf 46734412128323)) (node (lf 1648378493358686254) (lf 5903588682303826657288) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 614411) (lf 100064886702120) (lf 7010591501604692099110) (lf 614411)) (node (lf 3020251149) (lf 819740897712603164) (lf 3020251149) (lf 3020251149)) (node (lf 1495239061920104516) (lf 9150449851752004452406) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023663) (lf 7969759126551875895304) (lf 2023663) (lf 2023663))) (node (node (lf 1812127763) (lf 918834388602028086) (lf 7969903268128231079992) (lf 1812127763)) (node (lf 30239992635415) (lf 864785690750451752) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 1116998268757917760) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227941) (lf 7231844329804901122060) (lf 3227941) (lf 3227941))) (node (node (lf 84628054252200188107210760) (lf 112159246434380) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 104466155454634) (lf 126450683002920) (lf 104466155454634) (lf 104466155454634)) (node (lf 195719848542276) (lf 1103464381204840456) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375445) (lf 7231871355800711905300) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 9060286488) (lf 6789167515727921758234) (lf 1089541)) (node (lf 10773132750418941853700) (lf 128649974415384) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 1026937276495052932) (lf 105557948629044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040730801) (lf 7231790284410349322248) (lf 16040730801) (lf 16040730801))) (node (node (lf 112711552966797) (lf 128651921014824) (lf 7969903258232626429990) (lf 112711552966797)) (node (lf 3154468903) (lf 774704903586414620) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 1026920777310224438) (lf 121509793800333) (lf 121509793800333)) (node (lf 3383707) (lf 7969849198544423469064) (lf 3383707) (lf 3383707))) (node (node (lf 46731190542357) (lf 102263641669690) (lf 7674755370644922777670) (lf 46731190542357)) (node (lf 105015642841239) (lf 5771788328) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603545) (lf 116554273030216) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244337) (lf 7010591487311040937996) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 126450683002891) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 954857684640104492) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040911047) (lf 1103483073708097556) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 7305793440084505690132) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 136347495104523) (lf 7453232291282698944544) (lf 13221666949)) (node (lf 1035927981531652230) (lf 918839882200645656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13356253318) (lf 112155958018100) (lf 13356253318) (lf 13356253318)) (node (lf 2023651) (lf 7674521149379438624776) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1053936879865249836) (lf 8781559999676346351658) (lf 1187975)) (node (lf 1450033) (lf 819740898920677404) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 1116994970222919738) (lf 44535388905489) (lf 44535388905489)) (node (lf 3260687) (lf 5682263784414951669772) (lf 3260687) (lf 3260687))) (node (node (lf 47830836387863) (lf 105557948629003) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 1116992771199516712) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558295504352788506) (lf 1117018059967332424) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506491) (lf 7969930265536739541004) (lf 3506491) (lf 3506491))) (node (node (lf 121506840682637) (lf 1053968763756265483) (lf 121506840682637) (lf 121506840682637)) (node (lf 35737953509409) (lf 864785691287486508) (lf 35737953509409) (lf 35737953509409)) (node (lf 2040037) (lf 1103492970118201376) (lf 2040037) (lf 2040037)) (node (lf 3391851) (lf 7969687076654419230742) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40134926082057) (lf 954848892238331932) (lf 7305793446681575456800) (lf 40134926082057)) (node (lf 90068884532267570048622602) (lf 116554004594712) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 125351037190196) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 7453205256490795139080) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 5771788299) (lf 7969903263730184568880) (lf 9731940489)) (node (lf 3959857203) (lf 1116978477548503068) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1035933474257174592) (lf 6107586627) (lf 6107586627)) (node (lf 3162395) (lf 6789077436038792790028) (lf 3162395) (lf 3162395))) (node (node (lf 31338296188951) (lf 1116998268757737483) (lf 31338296188951) (lf 31338296188951)) (node (lf 12886417590) (lf 125351037042728) (lf 12886417590) (lf 12886417590)) (node (lf 14832771233) (lf 1117009263874228308) (lf 14832771233) (lf 14832771233)) (node (lf 3260743) (lf 7231817312605183361044) (lf 3260743) (lf 3260743))) (node (node (lf 35736342732825) (lf 1053928081825431576) (lf 35736342732825) (lf 35736342732825)) (node (lf 6644359235) (lf 9150503889449974857772) (lf 6644359235) (lf 6644359235)) (node (lf 1062978719843958954) (lf 1103500668310323256) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3252619) (lf 7969759134248457289750) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 85763786211339) (lf 6125039693076896153626) (lf 1335429)) (node (lf 15235080355) (lf 94563771711512) (lf 15235080355) (lf 15235080355)) (node (lf 42336097181701) (lf 954863182198259764) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040943791) (lf 7453115184498247565320) (lf 16040943791) (lf 16040943791))) (node (node (lf 1663115) (lf 105562444922920) (lf 7674674288259443916838) (lf 1663115)) (node (lf 130303739125901) (lf 918820090991149084) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301387) (lf 100061598515254) (lf 121510062301387) (lf 121510062301387)) (node (lf 991297) (lf 7453277314084833198088) (lf 991297) (lf 991297))) (node (node (lf 10403094675) (lf 100064618528822) (lf 7453367415764194721854) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 94563771711528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 8634103152771341254720) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260711) (lf 7969714092754625363980) (lf 3260711) (lf 3260711))) (node (node (lf 32437539397651) (lf 1117004865827602439) (lf 32437539397651) (lf 32437539397651)) (node (lf 855786745484361882) (lf 128649974726696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 1103483072902791176) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7969741118750436147220) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 116553869885451) (lf 7453313352777456877594) (lf 4630585349)) (node (lf 30239724216359) (lf 918834384642424856) (lf 30239724216359) (lf 30239724216359)) (node (lf 47833655337027) (lf 105559156588596) (lf 47833655337027) (lf 47833655337027)) (node (lf 1712305) (lf 7969660047360073564168) (lf 1712305) (lf 1712305))) (node (node (lf 7527046286980976582794) (lf 136348770959400) (lf 7305703380186586021930) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 837755296490618908) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 9150639002936354357302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3260681) (lf 7969876220142187741192) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 954865384912748602) (lf 8781623065464292442182) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 128649974415400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 1117009263874179144) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391797) (lf 7674674273965792755724) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 125353386082394) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 1035922479140732972) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 1103492969312894996) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 7674737328758622568468) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 85765396856843) (lf 7453250305681208459296) (lf 319495)) (node (lf 2751782921) (lf 1026926274868150296) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 1117004865827602484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 6789095448238279049224) (lf 1859763) (lf 1859763))) (node (node (lf 95667176423558) (lf 100064618266676) (lf 8781478938181588418608) (lf 95667176423558)) (node (lf 11215908654132681342992) (lf 8412553052910864777244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252492816) (lf 8412670162993851039802) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3195157) (lf 6493920523659648335884) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 954868679756480523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136281) (lf 954865381221548072) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810589) (lf 954875277229064268) (lf 1810589) (lf 1810589)) (node (lf 3244351) (lf 6124994653782087483412) (lf 3244351) (lf 3244351))) (node (node (lf 990879889489084556) (lf 1117021359509012586) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691323553) (lf 864785692495446060) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630363545429098570) (lf 1103492970520854566) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539307) (lf 7010483406417541988374) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79791760605869319544422404) (lf 85771235835932) (lf 7453376406470775062560) (lf 79791760605869319544422404)) (node (lf 129204361732267) (lf 1053958868151468056) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 1053967664244621364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023607) (lf 6789149491433807593480) (lf 2023607) (lf 2023607))) (node (node (lf 10805715081) (lf 9328869428) (lf 7969849224932702535736) (lf 10805715081)) (node (lf 12550856883) (lf 8412670146501176623132) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 918839883140268096) (lf 1744981) (lf 1744981)) (node (lf 3293467) (lf 7674521151578461880332) (lf 3293467) (lf 3293467))) (node (node (lf 18143619751945) (lf 116557292929096) (lf 18143619751945) (lf 18143619751945)) (node (lf 136352328261814) (lf 954875276826345512) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 125351037190230) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 7969687075554907602964) (lf 3457353) (lf 3457353))) (node (node (lf 10625612834976808796176) (lf 100059182333976) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 8634031084182186917932) (lf 14161584323) (lf 14161584323)) (node (lf 15906726093) (lf 1103496270666399806) (lf 15906726093) (lf 15906726093)) (node (lf 3449251) (lf 7231952421693516349462) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p32524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4405252c98212037a948d2910d914b1e38c80a8811b014404646e38fc61b8a962c3d103f14b0e23e8b74a58316e412952bf812a48da95ec7710d711abe02d80970d5e4a6a95dc1b704194a4e03392928b5316a43f687ce89030fcc240424b8496034a95cc2b723c91e164048784a56f027416180de890f027c24352b581f6037a959c2ed01bd4ac61f0820ca433034c90c8160a55f019c16280dea55b11b426c52a783da024c95352ab87a22b82954c3190e414a9e08b8319246d4a6613d8011034d122e94c848aa54b169436c52a3807202a236cc0d30db24a863de87e50c2d4a7e91d8728a537131c02d83f325354a7602d929b88ce114236ac6d501a54a6601380dea52f138c06f529581fa0aaa36ac6d5247601f2949c5bf08b51b6e36d80d2a5231fdc353528f80b605d40b044818bba1202946c3a303f14a2e91d8792a4cf05d493346d18da2034a944c46709bd4a1e14882dca3d347a412447ed90161fb4326528580b6097c01e8078a5070bac1f35281870a0eaa93fd23b0e6d115e1fd8456a44b05d4075826305621c828fec3d105c11c8602d92170f7a1c841238011000a47f290bc05b0d821bbc912424ba42e092a3b0c7e30ec149f614882f0a4f7045c0f58095070a0c640d3926b24361bea901c01701a6480c35252798f7a1cb20b4c06502d11db63fb876ca4ef04748f5477b8eca1dea38cc71901a549d636980d2a40b0e140699205034d48f691e81f8a4e70474938c06502cd49be02d80e3014a01ec936d23b0d9149ae08b815e84e70e141395269812a09ca3a8c80b0ea1499e02d80eb03ce07e40af921b0e1d49963f1872aa4c7013c042518780c6461a930c68b0701497e3ca87650d9d2c0e39687bd0d9927de4fb813502722c0a4fbca7f027627da92ec72d002e1ef4356525b858a094292cc68b06f91ece40587b2a4af486c39447fd8ffe1ff292ac6d901a51e664058798a4a70bdc185525185ee0e2a8c3c10101051c96392918705b548ce10a923323c9493e10483e6a49b138432051dd81f2477236fc6df10121aea925c309046d1ac607b86b0a3d701948f5524987ba45f2923c275248b034c9018726a487201c392524180c6040c045523f8fee1c7291ec70f24771fdc35e523580be098c91a408980c6013c044523982ea07e291bc05d01a648640b2474f901a1d3a910c72724420b7291ac03b00f11b1e40486c6a3c3478416e51f38c9a47cc3e05227812a017c10a9227246709d438d923190121c9a90bd2170e3948be10483eaa45b017c913521383ca06ec06980a70e331b4440386c48d63026402680b88d5f1dec06986b10db51a8e38c87210d461abc35c8779242548ae36a80d2a427484c03e47758fee1dd2914c719244f085412446a980ba03b4136817b01a61b4436a86a30d521ae4375922580f2000c0af5223814a0b6c363922190121cd2041c04f0105487e0279174a43b027c06f5215a42a034a90dc7f70dd5486637592178fee1b5290ac6d7230a057a39dc6af0e75484e0038450a3bb02640e991dc8dcf201c373521180ba00f40758175241f01e48efc0d323be1ae2906c2d100ce0ca4128520b8fc61bf28fcd1f90e3148260f5815ea40f201c38c4771900e1dc2902c6f924072024369520183f2034c8ef870a8363026c0d851ff81a61b44351870b03f51c7e07b80828ddb1bb43f1871ea3fb057c03c91fb8dce47e640386b8a3ef1c348fac8090dbd47ce40687eaa3cf02748f351f1813e122a8f7c6af0e4147b602680828faf202c3eb51eb8656059a8f4c72101a61abc36c51e7859a0a2a0dac09b0369479610a8246836b04940da51e385b64786069873323bf201c36851dd80a602e28afc05122bd476e04d81b48e9b188434e46b58d6a1d328e8d1d10e9d476610e821f0cc5131605984c4a3af06840e1473f90161cfa8eac673088e14aa8e9c67b0cca0dd43464749901a1d228e8c80d0e79473e2758504a39b056419047ef8fde19328e5c4e30c814726382879b8ffe1e6a8e3c7b1101a1c028e2c6790d391bce31a83e28d671acc37951c380ee14ec72c46b78d6e1ec42a851c187b60f7432086930d1615ea8dfc55307161ee43df8756a37b140c2a891bb8f2e46e640687b0a36f08242bd51b58aa619343da87ff0fdd46ce29591b18f2e1e8e40687a2a35f0e641cd8305051146b62c98662a3570c2c8d4c7050e831ffc3a051a787ce469617782e701bd468e31686948b2700bc0188592a3431594059820703bd467e11182cf051146761668286a3370b2c14451998a66465e2748502a32b00740188432a327018c0445191880612128c7c09f0806122a8c6c11d028d462e16e91898e32461e40387328eb7201c3ad408581fe02128c2c7e30dd9460e22c91818b6216ec331517f80d2115a8bec0ff041945ee09184fca2f315742605177898e13728bac0ff22d145ce08e8148a2e31574262516f8c1a1a528b6c6650cf21a328b5c0630202021a8b4c063010d121604f8484a2cf15dc34a51658ad21a528b1c56b0d29457604f83fd22b9458603483fb08b1457e03181030109457624e8484a2b7159434a5159859e0a2a8abc21b050d455623e85e2a2a71fec3e1c80b0f85194e32991518c1a453e2ae8694a29b11f42ab514b825a06ba8a4c4f909f600d28a3c2fd07460e228a2c21b059609628a1c4f10aa1) (ReplayFast.packedGroup 6 0x1d9e40387828eb31d9c3ac47478ece1d1a384c7670e111bd63b386f48f731efc3dc47ab8f7e1eaa3cfc7bf0f3d1e363df878c8f031efc3c047078f7e1c1a1fcc7e907f11f6e3f487da8fa31fa43e8478b8fd21e2a3bfc7e90efd1f1e3f487c68d5b203435647d5901a1f523e6c80d0f991d963b287e68f2b1d943ca476f8eca1dba3dec7bd0fc91ebe3f187ae8e231f8c38846a590121a923b5c8090ed51c5640487148c9b1fd432647eb8fe619323b4c7f10c991ab63f5864c87f31da41fc40178d5a005a355c6ab002d1a9e35380168d4b1a9400b46a18d42005a91ec0eb00b648f2989c38503da0ae41d5531180b60794076817f04c600ec0dc923ca61f0b3430e83b9051d4ae602f92b8a413045c02e9208a6030794980525b80ce496a8cfc09d233d466e04e919aa33b02748ce40c18132030205ec0990179094603382508913027c244425980ce096212ac06704a9094e033825284af019c12b428f813a0a3a143c09d050d0a2604e8288851702741455157813a455a146c09d05191476334851c8117018c04540bb813202ea05cc099017102fe04c80be8b3b199c2ce45238cd2148a28fc6690a3d146e334851a8a4319a4290468d8cca1a328a5c09b229506be04d81ae8367026c0d9445b80d2116a986c40322fd4c2e0289174a28b019c8a2530983a64542983c2d501bd4c169398fb08e4b1c9413a46bd8d7a1fdc38781faa46b07941ec9234810b0194042523da47a01e2981ce3b037a387a980c093022206e40d3416780ca059c00e810d024e04741cf8c34a46b03b40bf81b9247a48d297fc5ff0d291cc63f48730a5f7014c0a352ef84c647f2974c0ed246936fe25a9166986b03e404c83850e3a06dc05d80b90c1a157434a86690ca236fc2fb89f71869034e069816b80ca05aa8a8c0f9013202ec8a880b8a5cf043408e871d25334a640dd81b91dd14a6678d81bd1f191cb6159872ca4c741a40dc8fac8e5b03c41e882da8e3b02540f6838525ce069a37cc0950e221c343f188090e561be494c40d381a61c7485290e32086432c1588093042a498c83980f10e3e3d0c14a81bb04ea1cb43de86cd014a4b7601b9192a4c74b347a182b10126085414a82750e5a1ef436680e7008602940de91e5a43e3ec2042c04d01091ec614891dc8e3b1c7481d909321823fec04981ed070a0af410a831925dd1c76159871f24c61c747fa8f2b06321c9e073805f0422096c14c918b048d1c761598095042a47947ea8efd070a09ec39487270fee202438e87350f620a54073825b05b649ae1e58376a3cb0c6410a809500be0acc9358f0d052a09d439487f70e3a096c8f2526b863207bc10a809505660e1497752638566018c84690331fda3c9404a81ed070a045c14a82770e5a1ef437f81a7037606f482b92631f3548a630684ba8f63017c1598311200209848f2445d83da017c18c926a81a7034c85290e32086432c75a80ed042a024c13182b105264ba222bc05f08ae117435c859f100e48a222bc079007e115c88f46fd8f1e1372375c56f22511166011803108b1034e06992dd2126423474290331fda0acc04a838503da045c37e81ab034e1bac82b83d10f624be639388090eba0eba3d8c09505664bea375c0ed00b60acc05081f125fa1ca43fb86bd0dd64be40b084f10aa215bc2b887b1216e42d440684710e0201ec01d81c8a5fb025497d46fd870a025415986fd0fc61cac97dc21304f54be60be92f18ade42da972c76307654b7606982bd25ba0c647ea8ffb1caa3fd4049826301da0e1410a827b0e4e1cb440487bd0e6a1d7437f92e523fa3f8a972c1ed01f24b941e5820d25d7024c0db81d3034e04447b652e5857a0eba96ec2bd00be4b74732903b20723f540768263012a08540f7922523ca1c84814871d02de1fdc7bd872923ba0a4413a52dd857a024c0f692f103da0af404c90c11fea3a546f1922504c603b482f872101f205f40b790d51f42074c02991dd01761834369c5750d29034e97580d30da6424c8468e8520663fb479282b3012a0e1402d80ed00720a5413b87290e5a1fdc3de86bd0d9a02940dd90570ade15c485b90b502fa11c403d42df85660b7a919c579216d1b4e18c92dd1fa9034e975923325d6024c0f680d32126423479282b3070a0a54976827681a707b4049805f057a4b9474f90c11ff63ccc1c28215022e038c01c827b0e521c9c3fb88090d4e1c743698017049a034c97bc3ed08924bd62cf90ef25e701a422e52e5857a07b404992e525e30e1410a92ef84f64bb639388090eba0eca972c2bd03da3fd474a922504c64b92975d0a521c6410c8658eb51e860ac4049821504c603b414a92e9a44209d2919d0331cca40ec786903900be0af41318091052a48ca973d26504f54b9682f80ed0e4205f4971c56f21a9499693286fca5bb024c15e83191ff639547fa8efd04c603b41c28215052a488413d47638f7a1d8a940c2bd00be07b494092dd23c94b6e13092daa5c307ac96fc3130e414b7638e87f70ebd4b6e1328e9e86234b647f6831121394b6618c830f20011e1e3b287868def201c37b52d78122039c14c804301494b56087816d02bd4b4e0188438a5a3026c96452c180ce4b02967c10123d94916922827aa2b302748ac46d78dae034a966c04d22e91c7e02680630e3d4b2e026916aa4f7017c93d5291802e)) (q (ReplayFast.packedGroup 6 0x4e3e06f82d521f14e3626580df05aa435a9c5c7590c994e26280813ea69f1c5c9c280f1269d4e1e26484cb1d863b3c0349306a65f0794997872aa70b1c5c12d934ca7070a4405e5381842a481c921824704f64dfe186937d87060f229bdc0ed25d201e401c8ee8a6f3167c1f6844925e63d2a9bbcee9030a3cf29a6c717269a03b49a753758d160dea932c1a724ca09ea9b9c383034d4dc62b08694a6df4214265869b210d4db62b79116a6d715bc80c536982fa15bc7e253678cca0dea9b1c29326c54d96356873ca6c703b41579336a69b1c5c10a80d3269a4d8c78d829501ce48829b1d34f01ce387c9b18f3d0dfe487c7745363842a0abc1ee829304ea1ca49b0d23f048e0c341bb5317842a0abc149931704ea0d5c951d2a30e514d7e9af93231ca94d7e0b9935d8ade3b3237ec6d10df94d6e1f78450a6af492490f932aa69b4d3406987170e3e4d5a9acc6151d9d36fe6df80baa6af369410a82af052609d4394923f048e0c349ab92271c754d5e37f8eab26ab0f741bb5353896a02f29a8cf3d268e3bf29a7c215052648829a6c71f1ced48861579220a68f0c4c935d2b90dda482238bc71720ae49ac9a3934b84d23a123d5c7ab0fd54d261fd917ea68f0abc078871f1e4a0a540dd9324a68b045c0f286c90d8a1b2c90d86f70e22057c0d381f9061a4d0e1c1934187960f2299fc0a50d964cbe38881faa4d71c5c82b80d3265e3a14078926b213a4cf61eb9316a66b07940dc803b247949ae99a8f9b24ee49ac7f6533b87f610d2935c29324d54ce607e84b101794c7e1fd8436a4d70abc0f280f102ea4c7c1868095267201e4002926b0e494ce615780f10d821cec1ec82daa66f084c01e8275253e01e299ac1e5037205fc01d933387b248f2997c71720ae1c7c79281bb055e415c0788f25052a4c92993ca13264e27ea992c04326492c0e0528b0304e94c9e30082a6a62f025414982130e491c5e15780d30e2e3c9414a80e7262e4c9c742826d265e4272998c13f0a660582997c3dd1e4a00e402d8095265e49dc7f68377070207ac186868b216e05f490486e9230a1b1c35f86d7014a02a403d81b709aa083408390b4a65f0f7479280391f3606f405286c90d8a486c921827707064ca41e480d9265b0834995c55f03c14ca6186832b1fda05bc9045327a43e3e6c0de8041264b02943629243042609d298bd3171e494c8e195816aa64305ec98ed2251fd94c5e0738295055e084c910d22104e91c5e38b8269259a3a1238bc717262e034a200c40107fe198a98bd31d262d4c7e90b920924f2461413a86bf000a01e298ec30d1bbe0cac9138fed1f364b3474280ed02de00ec8fdc07923f6482238bc71f1d0a09a438b531b8c0a02f238bc717262f4c5c84e531989721a5298bcddf0dfe4c5a38bc71f1d0a034c1ee8716a62f489c7cd50e38e921cf238bc0ed1bbe0abc01e8293042609d4394923b00f2489c1bd8f9b0d16061c85b46ff855e0a4c023843d84260c2413a82370e2e1ca2069c0d3061a1bfc21e90e2a62b013c8b45309837a0d1a976c1bb255b0ac412d91eca44705342b181dea3db039c021829923d910f606986ff244610f49568f2aa5cb477c97452e3a44a3e8296ac57121a54b1e07382b10086084414c82470e36481c3638733014a0b6c0db83cb22f94ab618682b10e4d4a8e91f92b8887b1bfc069843d25454a9e0ba9208a5470c34871d0e3207607b4860838505720854908443d8e3e1bfc06992232072432c74a843d20be0f449888fa1061a1f9c94ed2251fe910f686581ed0126378c18692271f420444108843ca51f061c971443d9bc6489c7d0803b01da098c158805f048e1c6c8f786c124aa01f435283ed087a45fc867526f81da098c6f192e900f23e8401b9308a44f014c98452238dfe488c0695225823a05a23aec27b24621d72911c30d04b6085415892b90e3648c4909c29304e94846976827a868f044438e433f867e196c1a346ff81a60c3481990a5211a424c1c282b903da1bfc792829525da09da37fd033214a07b484682b9070a424c069830d0dfe415c1e883ab0eba48c497e46ffa06607b41c292110dfe074c7cd46ffa0660e140f686ff242303e415c820d25fa0f2c8fec72b0ec20eaa37fd033022207b415c8385036e069c97286fe8e4b0abc39251ed8122488a8f4c091258d460e02f91e88497017c125480d81ca484a405c06923051abe26686ae8d470184351480983ce484238ec2b90e3909ce04a8272900f03bc95647ff856647f2240c09709011fde15e92a68feb024493747f383ce4b523f8c06323d9021e03480868fdf01a496447e983ce4a3a3f3c1e724491f96264929c8fc7024495147e1856e489a03ec05b00f901e602d807880ff016c03f407b80b601ea040c05b0101069e04981a6848f017c12340a9812202a2056c091015909e604a827884eb025413a41a9812606a20d5c093035511460308450814b0244052447f812e11fa227c061089d1156030845488a70184229424d80be0932124c05f0491059602e816482c301740b0416380ba058a0afc05d02bd029e04880a681570244055427b812a09ea13bc09504ed020e03280828f8b1ffc3f747a78ffe1e9a3dfc7ff0f891e2640587888e07202c38146a78fee1a9a38bc7f70e2d1b863fb86e08da3201c36846a1900e1a823c1c8070fc1) (ReplayFast.packedGroup 6 0x1da482f915125c63a52972c039037648f2971c2b104c203c41eb92e11fea4c44971526f89624e0a8a8d0c720be0f5c81c92ed0e3e3caa87bc31324111da637f876901ce03b479592cd1d291da638b80ab0dfe40e487b87691e56431c1308e95007201e435c920705624b847fa9151244f084412351519d2a00e403c86bb23ea431c186927124e604347d081bd02791da637f8717207202ac87b915087f30fe43b45151a18e098474a90cd1bc649bc91391510d763e840db91f5022200ec09ec309027948862c485f6a19b024c02f803700a6015403c8fa1219a1aec0888211061247d438a86a50282106411d50f781561bfc8639039259a3cac8ba8037009e3e8408881bd0532435e18480a5027a37a637086c88e4b17ec2fb46ff8e2e0ac40558095042a1bfc14a80e704ea1ca491f8de921ae40fc130872506ae4ae286bc717042a0ac437f829501ce0254055938503764884581803721ae09841eb8724a1af464c7554de98e2e085415886ff052a09d4394923f2476039c0508095015637a481f82610e4a4ae41e583d7061a0c4c8148fd524e63dec9bd80411cca435c0db917c9bd31c5c10a82b10dfe0a5413a872b0e22039c9c281e51ba306ec0fd46ff8e2e02ac6f48f0d207e098487b86ff269a03c498b46ff84c2374491386ff1ef543de38b80ab1bd240fc13092e51bd23c348148717015640fc13092cd26c639926f4c71701564e1487b8de8a5ef48947744de99bd23cf2972c0f1267943de9c2871701561c7c87b92e502fe062c0ba92f71f5944de8979161226d4bde9129000a5cb098c9b150f79d5637a60788261267902ae0698de90156424c81d90c11e660adc87b90630376039496ec297264943de860903b1e660f749ab8e9f01c600e496e8fa524ee3fec0f5825f25ee05f487b52dda5ba05bc97252dd856e085402f83dd25ba4b969918ffaa5bb044404981eb25ba43de93090f6a5bb00e407192dd0ae243d296ec4712721433e91d86e124364cc403d4b038072038c58140ab9bd2034c38b82b1219e03c405590391e1a085414a82750e5248ec91a8f7b24ee3f5496e8e6504c600e40ba8078a5bb0ac481c8f0d042a48d40448f7aa46b03c40df804121ad02ae05592351e564b740bf81751f4249dc7fa52dd807206ec13181e52665492617b8388a46b0ac410a92350072488291ac263246a3ba493b939f1df902ae0558e9524924b740b680891f414b769d18ff4a493096c9245259892a029a924c0ab1e560a6499340aba4924b9401b80ab23264962055d2e5006e085407882b102da05e496e8e1f1c763b3414a81bb008a09d475d92790a2e1b340a680ab0062123421952e5842a0ac49108e1f25ca3bf49d1d1eb26c300748c952e585620854910816d01123ba2924c25b24914b562b0851ca4b3387c72a804124ee38ea924c293054627ea910c0f10376435e14a8b02a19f1c5c1588de901a6433c81c8f0d2052085414a80e721ae39941319220a1af49240db9324a19f1c5c158805f1bd2034c9c28f2b20be039c1ee92591d2a098c96a90cf1fea0cac93b8fa1030e4dd486a50cf812607ac0b7817d1f4243542bc8f2b0072434c86b86d10d7201f42368467219a433c02b83fb0a2e10cc21b860922f14b5692c8e9504c60f7407382b125aa3fd41958376a5ab00e403c86b90126017c0f586d121ae4b5292cc3dd01ce0ac492481b704220a6412d8043014a4d843644717a0661c5c8464de981a61c7c97290932076430474f8de920c64e8c92c90f504be4e8c07581e501260adc10a805f06960e849d280790d721aec37b9207248647d495c922d04f60bf433a92f71ff60c8493b874b1f4a1ecc08881b9027e1a840d484ed0aa14bde049811725ed4e9607e82b7042a017c01b803f21d212c405e829104ea1f8439492310b3e48ec93a91610102111487752f7856e085402f80790d72481c36886a125ee48b29d1c17f02ea3e9493b8ffaa4b303ac0f2809924b23fec93b8fa504be4d3e01d80eb03ca024c15b933500f20f2c35c934f01b24e0292cc25f24b14e4603d86b90da21a8426484cb07da43bc87c92f58b6e4bca92cc117012649ac18692f5007e43a49c886b9010211c492c90f6a7230adc02f92070da248b4264859f22c243ba97ac2b7042a017c03c86b9240e1b44350922d09920fb497a4de9a07643046f49323244e3fec7d2816f0076024c0f5939107ba37a49d081d727394e8607c820ca73b18e434a539187ba03e404c90f504be4d3a9c6d391099201a4877534f81de0adc02f80790d724e0436880dd27214b9638f80d3269e42346f190391d2a0ac4049826301da4b947d092771fea07ac08b922720be05d402f8211250a00f435c86bb0d4a1b9c90383ed02c20924225859f25e6433a972c0ed20724b9482f81e5037205fc35e92e8a5cb4b54076903901260ac402f92e520be07940bf92e90d721b4486bc4cb0d36435a972c0ed2072024c158805f013203e49c693231fea07ac0b792e4a71b4e342648069219d4e6607e81d9096602ea9cac3cb27021ae29c9c6d10db61ae43bd9398a69b4d34814534fa726096c38f80d3272a4d3c732939d1ef649dc7ea939f82ea4d8a9cec17f26c54e6e345854ca73301f4003844ea72f199434a53958e3e034c9a68dd11cca40a49138f7b26463f540b79362a7271c5c81953918996))) (q (q (ReplayFast.packedGroup 6 0xa5c12e8275061e4a8a130c13d0156098493d91e501420adc10a81bb253239dc839838504f61ca490d845d01063f8a93dc4d523c947f618683b2a3cb0adc96e44d581420adc10a81b7037a43bc75a9303070a09ec395876109a943be8f282b7042a0e140f6827b0e561d848be83cb07c21ec41d5830f1f59098609e82b704c247f487c90ef1d6a39dc1c286f8a3fb098409e82b7042a02ac8fe8eb51c3e0e1438e827b02221cac71d876103a613528fec26121df04f410a871f1e861c7493d81111dfa020c7744261815604f415b821504c247f496d82b7042a4b2c8778f42a3fb098409e82b7042a47f496dceb51c3e0e1404c827b0e52486c22e8e55248f019406f51fd80c64b347a1838501be0e6c41947f1a00e43dc87e441983da07ac8034261836e04f405582c904c21fc475a8e1f070a4234150839b08311fc63f89315253143e60f681e520e543be94c8385010609ec77e8729215f486c22e508d836e1ac405c8e7700a606e471d42618156083415b821507960b8c1f082611e863cf41c281ed061e09de8fe827a84c31ac475a8eab04ba0c3c940413d81564234130813d1e4a42bc13b50b78c7a1a52857d0ef20663a1485780e325b942be0db81bb20ae42a6082932484f30aec915427784c23a1484690a5057204f479280e325ba40cc85281ed211a0e1415c82611d0a04f479280e30072024c055827704f201ea26ac7b1041909e6071805b04260a5c13d923124f249d436687e309aa43e213bc1bb20ae04140de8f9b214a07b41c282b901c6016c04986b924861d6c3688277052209e417887b187960f84989830d24e60c4213cc2c92172132c2b890b4827b098474290330126423405580fb027a09e482b81e501d642a4163805b04d6084c84e83db0f620bc2854d033211a09e482b90a5057242a41308e8501d60e140f286f98df207ea13cd0a9015603ec84690331bbe09e40e981d71f364cc485282c707be3e967d282f0a15302ac07d82611d0a016c8198093211a06dc109827920ae079407581b91f36014c05c87b1852218d431f90b9216a0aec2659246883317d4529427984c23a1409e80ab04d6427407d92b0827b02ac1308e852066423409e905704f200f407581e521e909e607580fb00b6024c0db81b91f36014c109803d017202ec03c82910d721aec921871504f208e40d0819f0d420a846ef86950ac212dc5c58419215104f605580fb01320984742908d20664c9c994909d25fa429416383df007a04f406380ef216a1fbc85787b103a63e6c93e843c8f6300f4109805b0af242dc234807f0d724b6c9218f9b0f6209d209ec0790d7647d410681d31f36044409e53318222084c38e5329a64e02641308e85211a40cc055933103a63e6c088803b26521ae403c807f01de42d4109871d214a0b1c3f790af08d248ca994d03302220f8484686e70dee4d3c85282c726464ca47f683c903d64dca9a7c38503da069a993c0ab01f609848469033036e4c9a96dc6bb0e2a47d435c809302220c24350823704760504148841925b54cc605580fb206642341309327a5fa4294992c3df04194bf6742803d05720e1497e8729247601e407790f8a6233e6c8ee805327323e9296dc0b900aa42a2130d08d206602ac38f8f2504c2415c0dd92daa5c70bfc1ce52db81ca4b74877c2bb0c6a42e2130cf25211a487c7cd8111037a43bc84e826101d243e631f90b4a1df487c7cd8f25020242341f0821326124294874c2c705e2435e30382a8a0c70b1c9644ffb8c0a456a7d2c2a10d291c5e020931084c3010414b90d681a7181434a40ab8156098481d90db01a61c5c74f817b030a4c947fd4717a1b6424c12e90db21261c5c07090e920c6060498a8fa4a1d3430415b871f21d11c5e84990c1056e1c7c799871720c606ec96e4717a1260adc97140d384c240ec86090930156436c06987171d3e4b6c9a38ffb21f2418c0f280eb21de3ccc01c81bb21eb1af403c50ef813243bc07e90f5269e4c969128fa4a1df026407581e500ca024c15b805f264e43bc99286d10d7201e404093a508ce43d2993c09901d6079404982b700be4cc487a93a500f21ae499386d0a66303ac0f28093056e017c9a7938d1f4a495408e91ef25720c3493850f9a1824d1c7fd82b72662038406480e31e66026496390f9270643bc2d2937aa707026496390f921820adc22d859f26f748b49b1c72326af1d943095331842a0adc9988f33269b00e403c86b924864cf614b8274a663019404c80f92662167c983845b21f216948775331856e1f84916829123de47743608fa5007601e2993c2b7019e4e9403c845b0d72167c903922ca58f0194983471784c21c5c83190c1258e038407287f11e654c96268938ea58f424c81d82b70e3e3ccc9639192a62f05a4976c03122fd1c5e13090930156436c12e82612182424c15b80ab21b64bb438b90e99e6603a487a915f21d2011490f8fa526230a5c21e52ed84c24304849903b056e1c5c79992e3a2ea4b1e0278fa50ed306f496e471784c2430405590db212640ec9a380851ff51bfe023813c84c302ac38b86ff218e1da41308e95253b05ec0c28726a2a3100421b4261a18e098482f818102ee1c9e94e8fa084c31c7c79590c704c240e43938ff5258e0c341ab92731f4206f4956472785620c4c39347698e2e02ac37f90c72072) (ReplayFast.packedGroup 6 0x91a7a5d1fd266a417a22bc3cb07c2417c01e923c889303ec0db92b120be06e47d0805323190e9605580871d2a068e080808a833f18fc869415382221bfa043c13d0156021c0a9819f03463c3412f8039056e01e435c9207257248b4186859f074a40fc1898fd50d3641442d2904708b249c21d2c2b7058e0f6c9c041a384be067c224903f23ca03ec04c82c7240e4ae418992471fa9067e12f819f03ca0adc10a809500be115c1d28f1b007201e435c9207248648b413d859f03461a8434d83ed210e1694429d2f320fd0e9622b84490749115e0cf80fb01320b1c15b92850d724e041ef924724f5112616382b707b64e048f2419f84be067a1d4c4cb0992446497a910c866718fc842432b8c7e18d47a884cb1ea9067e19982c70656115c42981090752067c01c803b25ed067e10a82b7089209ec04a805f00f21ae435f92070da24e04388922d07964dbc97281f9033e4de435043a9856e4d441d4803925ca4e5403c485386560b1c94286b9240e4ae41868853248e36ce014927090a70adc94286bf0e224d446e883a888af0ccc19583a5858e0adc08283df27021ae403c803926a236cc42992468657085415b844904f60e0c16383db06564e041e486b9061a01e493580391df90cce199825f058e026407d82b7250a1ae49238215248609d4148827b07061afc38892070dce4ae418683a507523d2c22b934e9e970b1c07d8053017206dc9a081f887533f8c9709068874b4a1435c82b7042a490c13a829101f60b1c1ed82f086670b1c15b83df250a1ae412f938082a7021c09e82b7042a02ac0a990431e9607a40f790291faa041494286b9248643d413d827504ca0e941d48291207e0f841788a3b05920ccc34e4f4b810e054c055813d1e964a32982c02f028d4a3612f8f0d056e0854224933ca3fb0f845014f4ba0863d2c12f90f523cb1ae494250f5856e0854903924325720ea413d4f4ba0863d2c814825f056e085487a92850d721afc90392430e224ae4946827aa1eb03ec15b809500be06dc99b928505221ae405c92070da20084916859f21ea448631f904ca1eb132497990469e97410c15b82151e9640fc132830f25721c6c8f792310d8209d403c8291007647747bd4f4b84be03ec82182b725523f5495881d31ef600ec03c86b9240e3d1e95c84f7861a05aa0a9c087027a02ac0a980fb020a13dc7a1907303764792767c03908da125403d8587a4da029a27bd0f9056e08541c2827b04be11220a9c087027a097c0a944ed88e201ec20cc6c30f2a137a1fcc63b0d290e1e8fe927283534cac958419d8bae0e020b1c4191e79054e043813d056e0854055816302a606a40f6819d269a3d0a0cec1ed21f20adc10a809500be3b3c8ee8fb1022200ec03c86b90d76481c92186a123ea4ae4916827b0b0e19d41c3819d027e13b432686b50dfe0c820d4c0ab027a021c0b182b7042a025402f83f9089209ec1c283871e8600e403c86b90d76481c36886c723ea4ae4916830d0cea4c1437b81a888930adc04a805f0e5248c491d923f24ea01e4040922d007e00e4222859f1e8e45847a543f9815604f4043816307f20adc767844920e6115c7d88053017206dc35e928488af00ec0dc90f48893019415b8215012a017c8ee8fb1022200ec03c86b9240e1b44350922d07da112422b912087f30adc10a9372835304440de86a10352029c09f8587089213dc20b83f8a5030854940830f061a3cf49398419a6123eb20b1c2b7042a4e1415b92e108321c8418c90fd061a0ddc15b821502c64e168039373870a09ec9acc729266348ec942416387960adc9708721063243f41f09073266a3ec49728f4302c63b3e148933682c737f402980b9017a06dc0ec923d0d2a00fc25c911e810f04f4055808702c63b3c732532f892a136a767c10126e5058e15b809500be058c0808105021239dc76581e51d9e49543de863526b13b3e26586351d9d4ca693b832b1c760e0c088926482c74cc40b18e5500ca4ca2429c3df041a214c2af92bb8bf61a526dfc3df2575058e15b809500be07ac0b18eab21ee461436b86350c7e3b3c2658eca82c70b1c15b821507b636fc70f932f1cee06ec0b1532f87b6423695d844c9b7f0f6c16382b7042a36fc73b908d02c74cbc0b1508d87b636fc73b809903d6369415b8215012a017c84681b905220a8471d827500a648c493a93871d964e6434a4dbf83d60b1c15b8215012a017c22681b71b7e0986130927482c7058c1784dbf81323694163938701be3b2c00c8dbea44317ec91051eba3d64e0e00e9168a6e7018c9b9801b22d14dce16380dea69f3db487b8faca1d30f7c874432b858e0f6c19583c8a663018c994c2c701be214c993c5fb260718742fa52fd84ba400293dc1e503d63f8a37cd2cd1df911361ef82c7056e08540f5811724ca0e0c1e4830d24121ba4130c2f12462058e1488274810f04f415b80ab010e040407d81051cca3ad473b8e1f21f20e140dd86f8810f04f415b80ab04c2410c732927b20524b2c78680871faa4b740df80831ef5021e9658f0d24f640a40f4805f0632021c7bd81bf0fe61b9c38583d503f1021e18c92cb1e1a49ec81481e9009e0adc10a809500be0a5c13a87292462486c91f927502c609342268087208d49ee15b927b036e4b3496dd2dd1e1949ee15b8215259a3c348be83e1207e)) (q (ReplayFast.packedGroup 6 0x101c21ed2dd1e85101e38e811125ba3ba20cfc2151d9641347e18105259a43a47a89309224d021e00b80871d0a067c82b817f02ea4c747cd4311880e1014331419f810e3a146ef80170156067c07780e3216a3c9498881872465067e0438e85002e067c7cd831126424272188c0871d0a02ac00b819f1f360c4479283e1020a377c106855f036e1a5496e82bb0c6242e2188cddf061347741509162833f061c9784153812a0ae49024141812a0ae41c29244810f02ac0809315010d04f62ae84ba810f02ac00b8213020240cc7cd8111010e415c0c0816d037242747f6871d23d64292043c0ab1f3640cc10981010e3e3c9498490a507be4cb200bc0ab010e005c09e8e9501de067a09ec4d5010d01fe25981d70175005e04380ab002e03bc8908087002e038c07780ab00fe18fc7a840ad82c609946f1407f810e005c07780eb01c204f4055807f04be02b40fe8332815b01fc0298087002e03bc075813d018e038405580ad1bae294c84240ad842a477414882a104ea1ca490d923f25720c3493980ad01860c443f840c387c24d9c8b340ada24e117480b407f810e005c09e80ab015a097c07780eb06660b1c0778215018e03841ef93810d721b7438980c30c7a00ec03f8141058e02643f780c707be4e0435c803b00fe044436e8215018a03840a981b7089a499437f813f20020e0c6f9910d09fe0f24231833b066e214c882415387be03841064141822244540a98309087a06dc0a0823b0522108405c8055225d18f616380991f863eb43f793471f7a3db401e92c700fe3f1c23185a51f721f8402a926e8187026431e80c290a701542588401086518f616386370c7a17d445b80de81874c8c1ef908d202d02b6043801701d604f410a80c3018e017c05690731f1a0e14088803b04f61ca491d923f0d4e0fb412f807f245a11042cf8852815b005c09e825f010e005c09e80ad01553d5610a8fb121a63eb20b3c215070a059c13d8dbf861a4a8a056c0e1018e03bc31f8215224e3f0c1c2811104f61c7439481b7247e4ae418792b12229005e0438017010b13547324017810e04f40558085002e36fc8c380ac9b7f005c9658da500a603840fe8e7701e63b2c529d3990d631a54279c2a126a507f60e99324802f294c00b80ad9c3e03a42794017858e03140638017015a4a6486686b11b7e039479e81530dba47d49c0870d079607f26dfcf1b0e2e41a2358cdbf01ca1ac26dfc25d20d1105e20b80e501e63d4220bcf1b01d24212056c3df265645f200bc2c7042a032406380e100be0f6c8f590e905e24a6486681db0522181c08882750e521cbc93c86e124361d946df801701ca03cc77e8f51241218dc12086131ea9005e36680c31e3603a402080ad210a04fc00b841722be41e26dfd3031551294e06380e10e3e38ec52982c707be43bc755825d27021b746df8152a1df0f7c991908d1ca90e963e287b50aa1021604380ab074a021487791871c3e039473b50ef810a021c05592cb14a739dc07984f38c7e3b2a042c3a5015604f404380c701c202148c38da51d6a387c1c280e91d960e6c8b385fb14a5021609881d3256243bc279808521e943367c680e51dd142a66f18fb11e861c5c87e4de3842a0e148668162874b04f410a80ab010e038406383a509aa0d1e75a83471c751356070808a874b0e94854444984ba3eb21d2c3a5036e13549588449010a1ac612e8f3c810b021412e8eaa889308542798449042a1ac414882750e52486c3f8845d25f911267a184491df913ce10a8eb51caa11261c2845d24ae09ea1d2c4f3074a08546f1838504f61ca491f92b9061e498a1d2c4f321ea06dc26a83a5089245f41e5871f25023d0a87ac2151d6a3aac869c385219b0c3c857d2a304f5112610a844926a2011c358829104ea10f439490fd215e4002279c4f321534a649658f4b9c7606e473b4de39f6206e483944f3836e4ac2224ceb51caa0c6493543a5a1de38ea043c087015604f41d28449207213cc86382651bc63cac01c807921521aec36380a505221afc38890cb1e96417a865c2c7020a0f7c1784de3a152432c7d090391bc6074c82f928503ca1af2854d039036e378c79581bb2152417a6f1d0cb1f4213cc86382652072378c07d90cd017202ec15092850d721b9c87b8ff5023a4dc40a750cb89e6431c1329039007601e435d91f502a6099401d80790d761c540db81bd1e5603ec86680b90522084492544f384be13ca7a5c1e503f513ce1ed82c720723d2c7d092771fea07ac08b84f31e5600e403c91fb0d720c3437b90d307b606dc0dd905f020a0832279cfa124ee3fd408b81eb07b60d2c163809300be03ec0298211007a4a148fd86b90d760c3418e83170dce1bdc350871502c213cc86590d3a6fa069a865c1b701720a4411b82390616160c9b24f4b87b60b1c81c8f4b1e5606f48654f4ba0720f6c1638f4b2197432c9918ff4a19700ec03c86b90dee04440f591fb26fe069a7a5c0fb07b606dc0dc820d20bd11261d28087027a432c15e8449218e099418790508893021c09e83a50156097c81c90cb03da0af49548ff508923cac01c90f51e963e84939830d20a13d2e03c86b90dee0af40f681111e96434c0d350f5836e06ec82f8457820a4ac2224d0cb057a40e40f692a91fea112422b8a0307362804869c3a320a308449429047a3f2) (q (ReplayFast.packedGroup 6 0x4a3c7d04037802e02ac043803701c2021403880eb01de038c19981630186059c786903f0f6206147bd41678186059c3d88f3d031e06220b3c0c303524ddc1878579056e09847aa871d030e445a061c1671e1a030c7bd81870af2413a0b3c2b7042a059c061819f1dfa49dc9398f43061a0e14857419f82fa06262bc8f5281870adc10a91dd05220a8413a8dbf0185059e0c4857902ce3ba40c38f5282cf0adc99181671f62061c89441898af21baa0b1d04d1ea2058c38b81fd033d058e7068163202e05bc0be8fc32282477415086d282c7413415b932302ce449a042c037015602140b18e652052018c07292cf1e19058e0428037010e005c0558163031203848c38e7701ca387c0299399230e36943584189856e085426a86fe82c7021401b8087002e02ac184816303aa062473b41d581c2020a0cfd1150e26449a0c4c0f31d95058e20b82b7042a1c7c37f408582c6021490f8e64810b058c042803701c2021c00b80ab080e0f7c10681d50312487c6d290b6831300dc07080ab002e021c0b18085080e0f7c10681d3243e387c0748eca82c7021404382b702c611747324163810a00dc0708087002e02ac0cf857902c60f7c106855f03c21c7c71d8eab03123b320b1c579056e09dc38f90a902c618f4224419f806e038404380ab033e03a419582c707be08342af83471b4a3e9470f434781c20f7c22b820c865700dc0438085056e0cac226825d21510cae00b8087010a1c7c13b4085806e031404382b7042a02ac042832b068e49cc93b9187061a3ad41c29210868f02ac01b80e1010e085419592b1036e4c8c045834686570c2431f80aa861300dc055830903e203cc20b92cb1d950c261848037015615bc1954309806e021c00b80ab070e0c24195444da22a03a479e4407a43e09da184d1871b4a3b2c07483091c3d0e1e195819f01d20e1c20381731d9a4b347a944078df239521c3ce3b259a3ba2195ce772596105a01bc017080e00dc195902902fe05d42268f7a865700dc0558017010e101c31f832b244a0e1c15b805f012a49ec2e092550f7a171c0ba869b0c2a406a2e3c2b7012a017c92a87bd0d36185484345c1a6de05d434d87e0870f0e1c195443d8b82171c3314387a44a1fc487c838707aa085415b838504f61cac3b0843d1fc51fc68398175200d0e1e15b8215070a4be413d432b8c7e017c10a82b70fe20cac99190f9070e0504195806510a605fc98490851e36132c04c80fb210e0b2406f4853865601947e184cb1f8e05a41648029256a4b9a3f8c7f1030a05fc83447f19f1a062c7d643879f6205fc839432b86563f8c0bf8f6c865705bc0ba8f8c806f101c04382b7002e02ac01b832b1ef60e1c1f0903f02f611369128fd4870f041410681b703a64b6a195c1870ade413a01bc0ab0c7e00da130d0fd031e44a201bc0ab002e021c2038037070e098419592252002063c9b5432b82f605f49b64261806e04141ef820d03a606dc16382b7042a017c04a92770fe207ac13083df058e0414106803703a606dc15b821506550e1e22683868e3b0994389443d86320eca1c3c105056e08340db81d3087a041415b821500be0e140f681410e3a09ec08b872b0ec20e1c164832b85e20a44581832a8fe34b7477e4387856e0e1c3f0d0170996406a226c2b7042a0f8422690fd02f6489480347b1820a47740e98053054202ec0a8875d8ac21ca63348694806f15c401b46eb8dd605bc0c390188dd73db40be8fc4815b02640f04037820a00dc05683df041a157c37581e08e2f3f0c0c291148dd706a4187c2c70132491a0d4c1a9200206147b640ad806e0adc10a86eb015a00dc375830f042a0adc082820d036e1c7408884491ea90c3e10a82b7070a09ec395876103da0f2c1d5839b061a0c3c96c8fad24e2044400e8c348dd743f40c28fb0835305ec0b78fac806f04141f0820d0abe078408283e1006e0b1c106855f26461bac6e48fa4806f041401b81a88dd705bc9b4403787c20414375801d006e015438b91271f62447c0b7825f08da401c03e92710d720c3490392b88e2f0adc10a838503da09ec394872b041a48fc905871725d6097c0b346eb87c2041415b821500be1bac3ae8dfd2562075c34a82a126351d7615b8215070a07b413d87290e5648fc90587170132083406f806525d51c5e18c825f25711bae164839b0e2e3ec40c386ea8e2f07b40a08c3502223f0c2658fc6880f021c15b8215002e02ac20387171cca39dc37f875d1cc91da62b186948ebb1d7475581770ed11d763ae8eb507b649dc72a817924c23b323aec75d0ed3489472a475d842a0adc1c2827b0e561d8408b83190e3a07dc98946ff9cee079471d8f4b030205b437f83468e2f068c0554713856e085486946ff9d564ca472a463da1fa062489444078156041404382b7042a101c90f8e650c7a08340db81d325ba387a13bceab056e085475a90f5070a07b4187836d04ed18f61ef8eb5089b0e143ae87b0880f02ac0438017080e113471d8eab03124d72226c0ab002e021c20382b7089a11767bd903f04ba1c5c38f8f0c889b02ac00b8087080e113422bc71f26551136082871f264a0adc854844902c61da47a14163842a09740b14407856e101c73292cd08ae3c340db92dc880f0f8408282b7042a101c71d820d036e4d7c1a34407820a4b348748457036e) (ReplayFast.packedGroup 6 0x26404e82eb20e5245617a8135061523fe17a830a91f3133c36c447b8f7a495223cc47908f6480a476c1bf1f99238e43981a11331238604f809909c213020c8c19106f9225e814888283230644430c209210d0c8623e85508323036c01582511b6606441908861112e20c409a88e0912f00a400d814701aa45a444b8833104e212c0d0884711da152c47148ed904e035400d916901363f3c12f8e4291c7035400d9169005a026c471825f206a41e429283dd20624bcc2db91c491c7026404d8e5d1c2a0c640df8e6107ba396a44bc13511c6224447f81a1112e056447c48978136390c03b88ec90c3006c06a916910ca208442d854b10f605648e1886e864300a400d8147069636cc04e809b112e2194434882110c20bf4185873d0e9221ec17e8320912f00a400d814701b600ac128834b1b66225c48a90d31065245644b80290036051c06d802b04a203548b48db30132026c48a8899128605647af8e2721d2098c1f08f62922b43bc44bc1910052006c0a380d522d20d2c6d98099013a026c487883111c2225c7c182f706161d143598707124224540ba854b1c7d24560cc8077122924860bc8f8683230d2c49c8191121e20c4470891d05ee0c2c3a2879f219a24827c3c1c30342249a7c1d0ed21d20f747b3493992723e0c416813b10813e0e09b813511e524e64108861027221da0c8c1910052006c0a3893f21ce21da190c67702b243b419041918052006c0a380db0056094406a9169069636cc04e809b127221a4410886110b60bf4185873d0e8a1d243cf81911f063e1c713815910f53e1e17e8175031a43b419086450a093e0e7c08e2b1eba0c641318f8707b63e0a0c8c2fd0696218418587450d66216c41080290036051c06a916903e20f740c8807710dd24e6014801b028e036c015825101aa45a41a58db321de20cc471889905ea0c2c3a286b321ea07c41ee89390323064471a83191c5943d604c809b21d205644a1493980ee24e2877c0290036051c87350e99eb63b540dd8f5ca1cf36cc1a580db0056094486982fd013a026c874830b0e7a439c8768159063226cc0d08f72a1db3d841c28f5aa1d3026c47f88f9034205647ad50e785fa1d243a7838b034226cc86ac6772399434e17e809b105a212c18581a10e7a3d6c7b9874f06320e2a866c4e90a6e141285cc67702b214dc09b852d2362141285ac58104e211f42f250af8a0a42a6185908d8e8e1e82843c0990052006c04d922303b5421634981de8b5f16bc33150798132026c80f8f73037e3c0a839c607054d41363e38596a05306844e3501b813e027498150178ea21d2a803c0990136408478381bf1ee93fd61ae885a9fdb00e403d926d0fc53c3e0df81b91e1d3f8e30e86409f8f06f478f4fc58596086c1294fc380aa02f27decb8d16fe10745b846438c8619242954fb98442088c3314fb18cc6088c1ce4fa5812a0abc92a4f8d80be08443504f7b899e0fcc2d284549edb097c10882369eab03ec14e80bc9ea70e4c0d94f518bb60a22252c55d094a1a527a5c10501bd3d0e7d7846d1f513cc670f80df01360e7278dc491091e3b92745c3770d19067e0cf844e9c4b017404b85dd1c4a3b247458e4101ce010414a83f3042a043c9484f0d9dda05f476a4efd8bf217fc2424eb5820e03e47754e77807212440534e658bba11fa0d3c1eb022e069a72ac049271118562ee86149c3f027416680de9bfb463c8c885ff0be51b7e23785010dbe01ea6f9c10f022e3b5a36fc6df027d12d625a86070179378e02e92189bbf4a7c9344dd7852a372610a92689b7f0abc1099212986b04949384b0387260b341e44a53872646724edc2a101f602f24ebc3b505fe0e5a4e7c565016e078a4e1c3eb20c615ea4dbc55b0d2905462ad851a8297054400e814a92e347240e348d588064bca429c5970f7e1f6221dc6010d2910c62188021087520663cc87c30b2e192428147f1885a16723f0d1d124a51cc6140839c8e5716242f8471d84120f922e0c093012e1124275844d8f6a1e6c282429b889a0a6a26ac2e525650a6e38e829b0b821eda14dc71d0f6e1f6c26a87311032023c04880950ad2190416b91a512e21cac34e82c701be0bb414d88d48e5719e4395444d8e3a1edc3ed844c8f63189406f472b8d3e276a393c20701bd1c760498097138626dc38bc4f10ab11c4e09d81c68dff0a042f946f985020e5a375c78b0f6d1ac617586408c7b0bdc1c645e3812e025422e45c18fb6206404784d50b82199432789db0d3e25c4226869d077e171c8d286408b8f139406f444d812e0254307861d089917063ed869509ab025c04a86030bf6273c4eb845d8b02179222bc6070d2911362f189d6889313ac2ab441780be1de43ba91ef080f48ac00682488767025c26786d0870f026407c80de868f015405d4333870a0eca195c48723e20ff48b8430f88a24af403e4309856a0b047984277820e037a130c58d0be107f615983d124aa1d8c1d541d58abe078a0d4c03f08c611440cfd2bd00f506260b390f308de439a0b3c46308d243b20b1c55d035e007405d40c3809a02ea055c09b01be008c0d740878c1a130a042c3d103d248f201bc1ef0632057a00bc0ab002e00dc0d18e95010a417c0bf81750e4d02160d18e95010a4a74863408583463a541f08085244a0e047fa868b02fa4352042c1a31d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x19f434c9079125a3ada714ce151c56384c0dd8e289c2b385470b81bd1cb538560df81b91c29448634a911f804e0064302859b086937a60538de9027d444e30285fb091120c687b8ea88a0f19dc27488310a0d0c3e00a8005061d442e01f807b084e1dac35d51038afe165a87cc2eb07d543de233846d22053ede03280631d4e05c47284e3780d238dc233846d1f6d38de03480631c72117c71b4fdd80ca018c7ee50f5804e00642cd8436a1df1e5426d492d863224b2876c60b0d2943a612f8f9e848b4a1435c82450da106a61f781a8a1cf01a403380631d0642461349090a1a701a4033806308ca11c474150b984b6097c751507980d2018c76985a51d8d41ce72581731c6140de33d868c9fbb3d947ee90371c6640f60bb8e26a06f01940318181206305b47264fdd80ca3d940318e451c5605c47374f659fba062c0ba817f1ec93f767ee8f8502f63d727eec16f030a3f72803c24d0dda05927fac18502de400a7f9c17502fe3dba7b4c4ad0d293d8e2b1856508653d861dc83e69eb704e492987450f3e433277cd08d24a5237e033806507860bfc1a4485190a220dc22388429127019c0318e7f04d2423a446c263104520ae7828ef911262234411834f105522361a8835b1119224e417889306ce237a782cf051eb6226c1b1888c9eb70db41b388e49e0b20ac411836110693bfe223842122053be60338065077a0cfa778c53911413ac635f877708ce113c003807a9b670ac48c14aff82f64b7a351c6a3049129ee32e8661044927ce14789c785fe0e624d9c3ef08c2113a4d4c211133b0afc12449998ac6146a4a9c0512325252e0108027005a00cc8a4851e9293129c4a1c3fd090924fe0f483cf240124e633f869c925f4764128492b83d6045c0b249278816198a48ec2b704990b6603085a5012e177410a82d926c6092216cc2d9123309d49ab872e85b30b6423dc47b0c25243e1b68363168123b6217859c91c7077c0ea811f23b523763ed87b691a30cac8bc48cf82d20d22402c747100a1a12466c8cd119e27cc09c8afe919f04d409d8a7a919b28cc566813718c9231603382530056037a457c2fd034246d2439c0a310e522a631691c49133147429184f90869220e21088818b02165a322c6450c8e42ba43fc41d0b2d21ee34981df03ba014c05e48778b1209fc2f948538b02214c2ef487383924724284486f803a4b4a434c055018121768858eb108c6444a419d08b213a177485148299242005e0c880171052254c462890f01b600ac128889906ba20cc120894b0ba208bc4a44833918a026404e908b052e3c82414c017105120c63cb87a30a5920a6487886110d2250c414854b127e212c4194829832245b200bc191106221844398017119e45b442e854b119a20a4425c4e92171005e0c888611b66005c43d884b110609c48b680d50052006c04e854b029220848b481591ec23fcc0c28e48909721ec06a809f005a00a400d809d24422464440868d0a9621dc0a4882110de45a421b815908423da472881851ffd005e0c888a910c236cc00b81a122da00a400d854b029215bc4684017832222a4430809f013a026c47188dd04e2005c4e389190d1a152c04f809d244236cc04c802d003610dc43f855d0ae626cc4cc884b02b222ba43fc87f11d9246604f809d0cae1c92476cdb3013200a400d8149136626a44cc884b014604dc0ac8ed491c70e8433c83e50ade1a3246ec2fd07121d4c3cd86790d1a26cc2a589a91096221e09b90cc90e721844188873032223744438e611b66036c04f8099013a00ac04d89a50146238c13889e3139a068477882590b1a189c2fc48e38132027404d8f0503422732069c5610cd2034a3a6c67d0e99238631f83ea91a3026c04c8ef120f2401c18988ed1eb5230e3a9838a915f22bc77f848f1df122be2488493201d22a606d889780560942418c873126606446d98927106221962a5916c9063218443281a11186027c04c802d0036027404d891d1062157448c80a31e0a09c44979221125610e48184831923a218443281a10cca230c06a80290036026c44b8831029245a409b8e2902f63d6a439c8d110c221cc43289270342026404e809b203624bc1388f050146398448c48978132027404d90371e0e09c4051892f25fe2462439cdb3032223444578861112e156c43948978cd2218444b86950ac222a244bc5fb0c0a225a457c8d110c23d8c49c81911b662384454d01b112f22a47fa889704e222ba454c09d0136238c454899d04e240da7fac0db013200ac04d80a304a23bc243fc09f013a488404c802d003621fa49cc19110e521fe2ff893890e72384439887f1fea220c80dc5fb20353fd604f809d04e23fd27b1c19111a2218404f809d0aba3d8c138903d10fe21cc7fac47d1fea431a81ec271013a026c45788e3206e22a61ae88a8915f027c04c809d01463cac794847d06ba22ba7b1c8610aba1a4c7b14ef19e0e3bc41898f02a063108c7844f639ec6406c44b4f638322406c4ce8f6306ba22e2814c4230fd71fac7e8c79f0a053f3e04c80290036026c0a681e09f0f180c34a4f838aca13027bacf851eea06ec7704f63813e0264016801b01363c1c81f8493086640f2730c55d11c1234646181911b66234404d882906be218442e81a11fa205644674e5d8e7e494a470c60511c124e621b84c29243) (ReplayFast.packedGroup 6 0x394422f89171cad1f9e18c87e681530a6405449178ae64e7247dc4b7263123d6138914691df15cc10b91209037085c88f8f688e6b38cc7d584671f5d11e60318da90d290fd6034873507ea11a4233911a87eb4444238910e8477382c2378e00823738242368e008233046408d84790476119c231846907ea206c2b4913287eb11e411d811b07e921c610a918287eb118c2348643273a0fd2321c2171c090fd6234846308ce383c89091328477046408d847900d2019411d83170c8611c4809817d07e9190e034913d1c1611b4438912c87670adc916423b88f2046c03280690c8640542b8908302ea03ac03390b3047644b401f83b300f2098c31f81888767019403490150ae2420c0f3817501d6019c85980dd01ae016401386b90d7e1c440fd8201036e18fc87982b107a2449434d80ab227e412c1d981bb22723d3c25084848477046c03280690c86405423c85712106019c85984d3081e11cc3be825f0f861cfc31f823b21e5213612f90508c8711e423785690c8615a40348e01273911e608d811900d2018c23c884d1d8e3b142358eb900c601a440d8da322412136031884d1b523b4422f8ebf10e3206c890484d80c611942308ebd1036018c6d391209037009c00c8519102f1574219473580d2018c7548eaf08ca3ab223cc11b0ad211e4321c2172739168e38a873488f311e49ce452b88c23a72222c2b104220a648f480a9088a1b2491f824888f301a40318da91b4611846d042d984b636ca10bc027003219a43338436823715b408d4149852a47a208dc119023605242b78567042e117c16c806700c6168c74042d985b2107e20f869485b31324032806308f2394473981e70a563a4415b862d1cb618ec7608ebb05b23a6a295c0dd004a181c2fd828888f3145c87a441f80460064334814c842f159c08d80631b4e1a54302811b00c6046475691630a2e3af4345856f1cf2019472b8531004e12147658217083e20ec4cb852b02b219fc48b441f80c6009c2428ecb012e019472b81e700ce3a1c06b80590032107420f84931c4207444ed80bd1cce3a843058117056203c44df821108f114ae41d89a1132e23bc0ac866f122e1a1446f87fb1cba24ea10bc0dd01ae018c00c80ab0176399c71081bb092621c20a4c11b00d2018c76281490236018c0348ea90d1615bc73a80f300ce3a0c0328e530a62016401190790a56206c42a89c91212056427889310cfe237c8ed894f1cc6494c17b87430e7a1f6c3a787a30c8647544ec88170c1e132c34e8217074208541c4481780d2018c764869b0c4e3acc4ef83850bc114ae33786850ff61fe439f87a30a5613c442488fb02b2494c4918945063b19fc46f41498236018c0348ea90d1626e408d806300d23aa434580671d060194729853102920c3418e83190d0a3acc3fd873f11ea0dec92983b91281052603180690ade39d407980651ca6079c0a48eb300c601a40328e53004641e434d8699102e247c76488df0996476c91b81171cc5052603180690ade39d407980671d06019472980dd004600941d0891f127219fc46f894123b6398c3fb8385098e3a4c76185ed051d046e298811900d2019408d846d08c6458c334854b0ab64e74809856f210205d442a88430cde1a143fc87a30a5613c4424411b823215b4034811b0b4643dc883411b823215b42b78e390ace052429891630cd2152c28b88430d2a2154337880f01d601a4033806500b22134895900f2156111c22185270d0a1fe408d8217057e18b489a484d8cde119c34287fb0ff21f0c3d186430b2e180c4264e3980d2168c71bd07708ce41ea2d1c51722c5052601380230032168c28b8437086605242d3c6670c12456a2d1c06900ca168c233900b0ade44a22d1c56d201e15bc0ba907a8a5318842e743f78632448a18bc06900ce42cc86990b08233046403480631c720c5c7df84711f8201947b5856f1f1605d403480631c72019c7cc83f584be208a18bc069023236f410cc5692739046608c846908ce019410c8faf1f921a2c2b78f8f01d63fcc0338f9d1f5e01947b780591086203c42a84470a4e14a422186850ff2046c10b82bf057a3f2c34d8fb2843301942b685711ee23e440ba806721d2208a08cc06300ce38b40328e271c6601648c38e2b03ce46c471f856d1c7a38dc26480f30d1604642238219062e085c04880971c26252471d431780c6019c71682bf0562390431a8e30842f079c36b92550e2247bc10b421980c6019c1088e2c842f079c126830d02b20dfc1e582008237086410b86ac8233018c0338e2d00ca389c02c881713720c5c1fa82bd063248ac91b87750026046408d84550b4e168c8da43f580c645f472043178b4a0afc915877508aa004c1fb83f5246e0c7418b91b58d0a1ab43fc51b182f246362928842a30f15bc2b88e3f08ca38f28bec69b1c69458e011801902992036049880c84770844158803d01d605d43f38079062e1ae435d830b240e1c5411d91030491450615e92a8895b12b49ce502788c6441a449c25f112537a60df8de89e173c2c81381bd1e313c2e0df81b91e1544be373815ea25305d483b4f878cce3e1a893c59b0d29444e03480651fc205bc7c5507980ce01a40318e83057e0af4764869b1d65396e01391128db3019c0318e8900b23b4c83c82bf0db124b603380631d12019472c867f0d2e)) (q (ReplayFast.packedGroup 6 0x3e320a4c11b0ae21ae437386bb023200ec01b846900ce019402c880f047623bc8369005214245743f981e7021e445c26683f3029108ee08c8065101e1ae437386bb006e119c01d806700b241ac801909f0fe6079c0878161087e110c0a4c1490d49080e2b986948293090c368411b806e118c033909908ce441c360873b0d721e0c90380dd00d2018c01286330c7e217486c84d10b4a0ad413182dd245a184c1488f51218900de01b814900d2046c11d820321e611c42b890f0840708ec1018217006e04640a4803b07ee05bc087841107b20c5c97486bb23ea23ec209c0d7004e006405d8433036e194a208c3f702de03b408d803b00d2104418b826325d21aec363871508263d342388f4e88270844013801901520a6424682390b2a10d2208c069004e006488f881b086a18cc2eb859922ba20ec2f888ab114e22ec45688b71de211f489c43f781da00ec034806700ca3fac80a826308e2061c80980790d821cec1ec8efb00ca01a40338feb05620a6416e43d9842e035c00c807f27390a8614c80a4847715bc01b4203829201a401b823b0ade080a11dc06904760a7631c9166847715e411d411b80d218ec14e82170c7e046a14ed14f0c6a18fc14e857507f10a76034802700320c5c101840f086a17442cc84850be2097c45b88a7115a11f489b84712271080e101847108de44aa101d12d08da44f201bc149023201a41019067006e418414e83f705420f6406b8019017601a46ea89be87b30fdc15080691baa1a5425984b707b10fde0348dd501ae006405c80bd0aca0fe214ec06900ca3f84087806720aa04c4889803b00b2009c00c8f190122038c14e83f70d92029c246928504221aec35291f5082204fc83b84ff08650fde0348f1901c6019c82a813122264cc21ecd07708da420214ec0691e32038c0328fe100ce41540989113036e3c2c14e907103de0af412f92a8853b008c0d9838301ba035c03483db1ea6417493e806700d2415410a82b701c64d649344037823201a403282031fc2043c033905502620524889802325d20ac435c92430dce00dc838829d036e0f6478c8f0b1ea606cc82e83831bad0f6608c8149040601a414e81b70262444c033905525d21b0439d82b104c603b406b8019250e02e214ec06900ca3f8408781312226019c82a92e90d721b9c01b90710d761c548fa86c701da00ec09f84ff053a42041ec90770836104c0538f191f1a025c40a84a120fd0f660348027003210cc24684b1014e3c6214ec06700d2415413180ed01ae009c00c802509a611b471b8433086e12342ca8211014e08e478c8291052612dc05c905d14a60772101c119029201a4033806501d605fc14e83f70dc6079c7f58ff925d21afc38883d904051b8e0a4811902fe03ac01d81fb0e1e48ec41d80788ca713fc09f43f7903a05241fb846d13b204644ef810f053a05fc075803b0ca613fc09f86e30d7e4a12329c11902920a741fb846d0ca620744ec89df13920f2c034813101ba035c013801905e2181c4e78433023626fa4ecc06900ce009c00c8ddd13b2429a4efc06900ca009c00c8dc7201627667b183f8939305fc01d81e704be48f21fbc81d053a194c0a4811900d2019c032910f2162404c08789c907960f6c1fb92669393037406b82f10c0e01a470489bf8abe1a5240ec29d029204640bf881c853b194c0a4811902fe03ac06b806900ce01940118019036e06fc0dc89bf2162404c7a6904903ce02e40d982910706272414e90d1250a084415b8dde9393008c0d9838300ca01a48098067216243c44e492e904c64aa435c912324863d4c6e490d0937f008c0db8119029211b40d789be939301a401182b1057a0adc8708f53217d26fe0dc81b700d2035c00c8dcf1e16411447d80ba91af4ba415891de8ca7194c0f3806500d2371c10c489989664e7241dc25f21cd194e0a4811911321c3c41d8653247605fc075803b00d2019c03288d71fd6377408790cf122e42ca46bc17f01d64a1241dc149023205fc09881d51076207244cc149023205fc07581fb107706dc01180690232194c0d78f0a8ca706e40db80d70046006405d855d035e01a46e7939c829301a403181190292194c763883b1cea2264762857300c601a46d1939c9133018c03480651ca6079c087816d02c2486c3878da301ae006407981fb036e06fc0dc8e1d1cc602ec05c816322dd20f60df80e5014d20ee03180690ca615bc763465380c601a40328e5302e6210a0a4c11900c601a441e8ec510763b1c2358eb9102e019c03480631d0601947298da30262037406b8019004a1a5431d90f50b363a7428e88990562194c2ff84a5097205241448ec31c3a07bc0f58e931d66398c14a869b0156235c0db8e24902f009c00c855b102d052603180691d8a368c09880dd00b2006401286950c7643d42cd8e9d0a3a226407a8653091a17fc25284b905123b0c70e8e93098e01040a4483b80c601a408c80651ca620ec0b6856f1ce920ee03180691d524e6c2ad806300d220f47628da30d2a181441d911f1cb63ae42478ec2937301040728de8907b0464031806900ca394c2b88e7502da368c098891709c2018c03480191d8e14e42998855107a15a42eb889893431974290499780d2018c4a7ce731cf2117c73a49459ea6397a4a0c06500c6394449dc45f1cad247e03280631b2e) (ReplayFast.packedGroup 6 0xd0c4ecc125035d273e3fd873f0f320c2c32585049393066c1cc499d9e8638ca4cdc4eb089246ec2814997827604e44f6494586c20d945d54941a38e1c4a496c36b06d2284a48fc7c50fb2179248ec4212331245e2238fc0921f0d3447f490186a60dac1b489fe91f7086c165828e91df047c0a748e38abe238a46fc0e5267d054e0f68152828307b40a0447981de11e2055c0f10155235e0778eb09197099457f42e181ea0b82199c2b9066522ee15792348d5f03bc35748b78cbe0e62241c0990905085e30082168153010c054482b869620aa456c371121d12d607e84b4915700f47b648a781d24962449c2c71e95058e2af816290ef03a47674273857209ca3ffc0f10ffd120626684808feb00e43fa46d9843a1b6241ec04110792176300887690ab04940b444f381fa13ca03fc0f900fd1f8e07187e28e5717f439541678b66059a428c5eb233d20ee1659156848717ec121482f8b4a0c3a411c093012a18f2121c815105e090c31d8095012e024479586031046181c24690c1107603dc74a826910a120ee0488095012e3cac04990390002032c05f80bd036e07340e8804d20be3e8474a817f04d24cca121c82f102a181c208885d01b20a24145801f0c76180c04b80911076224c121483b8c06208c2468093012e03dc060885503a20e4c41d485d902a181c208882f10ba18ec04880970486180c449cf3304b62142446c2cf01bd21762088603104612340498097017e02f400f804d00a60a2416682c31076215642a9032907706dc04b81cd107621564218851916208cc444484384b6097c74f483ba14a3e6c84990571d0a194e1348652905f2054411848d090d208e30188230c0a266a411c6050c0e08cc465481d85fe0d0240dc1392199205e11888888ab31ee42ac48158c0e2304301880f920208bc44747f38c1e1ba61de89388dc70b1412b46d9864a0952351cefd0be5194e0bf803b0109190e07e80be861f0c3c3514573842a247211dc23b1f8e40b2294c55b0a39145628a8c3706d6295228ac36506e228a225bcc4f1a7204ec57844b3884610845b744a5825a476a241c06301ee4c1a23cc47109bd10fe10882bd048d030e07b80c28827013c8b944118436466a203c25f21210fe607f808a87ef17fc2c884830be10fd61fa83f7155608c455c43f7845a08bc56643f595262a9c1198a948543041410682f1047f157c22b421785020a920b3c6570ca219748ec8149858a094a08dc093022e07ac9014119a32601d6010917e80b316944ce403780ca01d40338059006e046408d84691fde119c80e863f1ffa098c2b88fe502fe208a08dc06500c6365c72c84610292394206ec56503c502ae0df82a080eb016401b80750156118c48b8065042e3712055c07500ca018c02c80371b2e080c88f891e80eb016401b8075223e00dc02c811b00eb01944a0846308ce403a02cc03700d202ac06e807508c60fd402c856f1c6d0166055803700ea118c23380dd07ea059c03390ab023205bc02c823f21d618ec2b3869487eb15b40554075823202ac06e807502da15b42b7899687b3073405d4075815601d41ec868b10a90f6606e80ab006e0464098806900ce1a0c428854d0ab6148432c865d0a510cb6275850285b3084416c411b842e046a18bc1e701e2378a14ec30d1605090e04880971e4908fe0f380eb021e4ba413182b10d7248ec37392070fd2111c221840682cf085c70140ab806e02ac233846908c6059c89988170c86046411f83f921f508fe03390bb02de22320b3c119015605bc4218119015605bc01b8571101e118c234806700b2110c11f90ad0c7e41f40b380eb03ce235a11fc037015611a42318643223e459211dc1bf03723c42055c037015604640b9918c81bb085c0a440ab806e02ac06e844310850376055806301ba203c73d823b00c600dc768845f1d7e205c2bd423b83ce018c31f8ea301e218cc36c40dd815600dc08c80630ae23b4422f84c91d7e037440b823b04860a740f7823f1d6d0a76087806300b2057c90a86e90122025c00091f51c463b3425384128487018c6d480f507f23a8a11fc075047e0cb4031802303d639a446f91da847f08ec055882e8477046405580630ae23b4401b80671d120c6475b845f1d7e205c496869b026201a442884790b9e43d432e851c81bb019c0318e8905620afc75186351da502ae0318da9006e04640b68e7b01563afc22f829d1da102ae40b911f08f101d608c806300ea02ac06e816f02e63aba06ec0ab006e01940318e4d08d24012055c119026201d47ee8063006e01940558e4d08ce15e47fa40ab823201d40b780ab00c6046409880751fba00dc7db845f0af23ab2055c06300ea04640b78d9f029101d603a823b0ade0fd203ac07500c608ec7568037099204640328e4d01ba035c02c8e6f101e079c079824324361fcc11f86d70e2207ec0db81b90156397a11fc06300ce39fc11f88228487018c0328e4d03ce019c73f805900461c3c91581fb057a0adc0db81b91d4a2514747423b8ae2018c03280751c9a00dc73791b10ada3aba0a4d11f0237205c34a4075823601d4411411b806e119c033811b02924a1484f4149823200ec08d80790c7e224a08dc11b029208ec1fa8217004e00642528433086a1454893423b823200dc23380652006043c033909f0d7200ec88a809707e6))) (q (q (ReplayFast.packedGroup 6 0x1fac77e85811df613ac1198c0b17ee248c5e847eb98be321c6148c7d0846160427587eb0cee31d2375c55f272e1bac2af9397060e24c48258391115124c617f865b0ade3a2a491c42321cd24261178b8689bb497c26e48d984de1efa424c93112111bae10483b907ce18c48e24507835a377c2af86eb04123e341dc8ecf07ce0e5c1618289003e009401984fd1962141c7aa814d03c5141e0cd820901be47c4059913101ba103c0988507226e154c3da879b065a35cc4248cb28a0f35dc6c18cb90a0e2a2a375c6eb0cf223646018bf50cf2236460189230cf23006600822f1721300e33c911a973f13a474948d98c9e3fea375c8d90dd6446c5cf8bf597ea3bf422e823317ed2fd61198c00973f2364375911b124631aa4c3c4211a65248e62f845d1bad212686c8a808dd7212437584eb09e2261c75946eb8cca415c0cd8f51186a121c37589231d3e140c53fd0330f2d248e332905703363d4461a8bf508ba3d44491822f1701248e2a987b50f360cb42108c9921b22992375c4311ea21bac53f8f511246261c86c822f1695261e1178b88924708bc5044849a0c2157c21891470cca415c7a88c351bbe21245cf85c70e4e15ec7ff84e9180608bc5c94849924621244c38357006d2e7e2af85c70e4e15ec7ff900d1c7a303c1178b9ea01b108c89c4fff9ade32b46af8d3714f210741ab81590d163ffa46ccddf21563fec347900d228e454c11988d8a2a7138406f914d816623428a3c3c50c4a1a72806cbc3045e2d02658c6650cf221425faceb308623d442438a7f08ba3ac45f24a7f97962fe45f38bf5083a11f450e815920191bae6b88cb10cee1bac53f513f8e4e15ea89cc4211a5524c649889749d6713ac759513789d613c46b95135806e2552428c8510d393dbe1e28f6f072d44c62af9297097a02cc06f51298ac6147246ec8dd229944968d283eaa247177c890c8dd0aa943ae33890ea9ec7103c7b14fd18c96154a64bcc971fa222b4622511b964231f2889c4770aa143d692f84d88f7f1efc2f050f181ea0ad48f050eb85ea0d4c8da50e98ff21a12873c6770fd543863d187f8a1b319dc375508da11a1422869d0330e791bae0ac86ea9ed318948d28f6901bd1e9e17a83511c991bae3d38552892f1bac24b50d1933630e235bc6b70f813c961858f250a5906b601781ac8917027c245450782b2141a867c2f506a2431609c830a964308c459050c185ea19dc3e250bf83360772857cc3524e200bc1838ecc9f433e841b1834d06c227fa2f0c5810bc13ec67d88ecca15719947fd50a9845e27f2852c0ff03c5424616791c48de31cfc3785081848216aa3d3c7a70a5941fe49391f0a0f723742ef5079806613f26d9c5091b66220283bc47d092d266e1198bd888bb11f4211832d13361e740cd87db08ba0e72838c401086941ae33c8e8aa0c32f7c82ec22f16cd415e766839d005e00cc27e8fb89e93106c899913109223d22828c2f509d642ba825c1dd03be4126029814ca08b04a493850398cfa1a7225dc477081e12ea7fac19b1fe940ce8dc8552a05b0ca41cb4e4d827239327a8c3c31ea13e361dc8f8ca007106c8cc4ff98cb61a72355d20b0d5507860ee81e101f202f27fac4eb22993fce00f8033086533fe679841b19fd395e7f983591cad3fce595836f183132be338866d195d145628a8c5514de0d8c67d4feb86ca0da45014fdd86c228527e8cc971446289c1ac8a38906f00dc41b4283806e23aa112c025044a0a0c06f4ddf813600ac7664c979f36377c64b4fcba00a428475790dd20da1f9c87f4fc982d20cfa7e3c6710cde30827dfc09b013a0e6a7dbcfb3006a06b60d68ecc9d9f3ccc0d681691d9d3ece1828307006902b604d80ac9f433e841a8836716893e8651d834f1405323e338866f191d3e361cd8399013a196c7c64ddf86ca0d341b18a48992f377c64b4f9b86a60dac1b28a3a9f1b0ee48d7839b1edf0b3c34e4ecf85fe0f0c33f8ecf069121461cb88510cc504fe09f91f703f53db61fe84889ed7158c7c34f69840a0f9a7b1c4e70a353d4633d82ff1e9b0e5c1cc8411035a233a799c2ff07860e62795c2ff07860e5a792c73f0f491e9e3d387b49e33014c05c4f119b263bf61198c16928b25146924efb84663042778c0310042051a769c58f0cc53b3e20883969d9b0e741cc82cd05112c861198b209d970bd409a83512356071a764d1530d093b0e02b84349d8303c416c4ebb8a621472759c4f117f11ac630386b09d6310844418fd10f913aa62748d82962f08cc1188b16898b15942624ea584a2173a74fc423084234c274ac1390a09206621188189d27108c71ece3d0f3a140a748c03305113a3e27084869d0b03e405c4e7986ca2da222ec26f08b9399e854850a9cc70b6476d4de39bc61f2272fc4230b2d397617a9365121d396e17a86750d59395e1af8a2692ff00dc4bf4a1986ce2862726d0a9103539063d086f5032538f63e38880924f10244934e3b8baa354a71cc0a3093138de17f83b50731389620583fd0b393886219859c9c3b00dc4364de98c9614226f1c79f0a15377e1a78b6c9bbb0d941b48b6a9283250422447bf8fb21efc440444581ce1112498c99112620d3401b4dd7990e373e34f8c429b9300c4010814c9b8f0d941a98c929b8b13543204db38f3e1f2257fc8dd0aad27b633e85ce93bf) (ReplayFast.packedGroup 6 0x3a6604f8e989d673acc86182971e693ace14982991e593aae06a80db05e13aa616182c90be53a7e1388388914f01144534c2986b60d9c6144e9987fa00d2712ce250911388600f80331c41395e72b8f911c7e05d47b84e9382c2002c3684e91821e058273dc2eb0555395e7288e5902fe3f92728c16d02de39ea6efc37d21f1375e319857a9b070bac15283e71aef0b3414742758bba09d26b9c409090935c60b48344997f0b441294cb39212289c1b98b2e996344dc7548d7694c7298c7da4c978d02303c3314945928a321a647c345191704a43314c0f8602303a622c05526712f6e87091d4915b2f6c4564c0f860600d2601c2d304a52f6e134825b1cfd2f462b19149006a050c28e4b93816e3e0a531ca6320112db687f90dd07a241b2548c3cd079e4192531c16f1d6d22b6847825f1d3106b60d68a63115a3f72531cb6d06ce298a543c8ad06de27f24ffc9ff06aa0d5c50a49ff94920db45ab499b86e20d641b789fe93233e845958b2f06ae27f2488c55f272d159609081230cc50d061818340810f1594043490986d63faa0a0c215028123e605881de91c71c9c06f80b111c523263558c9690a318042c48281109318742f946ab9f36395a329c3b701bd18c630089be8c5f02c417482a6891718bc24585410a66296a317cd0519de14ec52c45078a0e14d4283854314b5117622e85350a862a0a245ca550a6e33c222eca790a7a35ba206c45d081a150429b8d4883c3012c298855f09c215ec7fd8655040e193c2708605228e122c0f081cd22f1156629f854514ed143e287853f0a6a351a287cd3d0a7235c2283ccef0a7234121cec5330a8228ba0f0c3991d9a07841ce445d9ae62a0429d8d3e881b29bc2998a86871f403c728846720150c161a783511429012e283830505fe012c22e8669215e3fec2878f9b0d3e244434f8c8f215e1a0c1bd8581090e418420690d120020e3c6788c8902b22952287ce570d060dec34f8dd7187e30645138c3d081a121c27cc1592001103623e90d0871f3b2443f430588ba0c143348ffb00962f447cd869f191e1a143fd87c3133624442c0887f061308cc5eb43058096377c5e88fc70d06395c34287fb0f861a7c6eb8bdb186e160443f4225806e232208dc26f023507860128e1e835b31144568a38823711dc2f240af846608c4594404b88ba19a42af8695015e012c0d686610cb60c1428e91470d3a0a24317811b073506b62af86690d2a012c45481ad07320e5c5e892710822078432c851d0a36072c1bd8c970af642dc8af8fca83c30e5c6ef855f228e1a74144862f004a44fa025c6691ff60f0c835804b060e0e3c938869b090e0892025c3c50abe19a434a8ddf0096078428e8309039615ec88f85c686131a647d841e180960f0c0d692710cd241ac7fd84f90a26122434d81e1072608961bd8c97200a447488b90c90bba32fc6c58159152107862af8ecd003e0782025c55f078606b49388ddf078a19a47fd851b0a46196427c84891d160dec64b9005222e442404b83f10096072c2bd88490b8d012e02e81b707063b34820820f034e045c02586aa8237072c2bd40af8abe11743348695036e152c767884906f6325c7fd80af0cb60c148a3828902361d3434e839b1322116c2b786310136121c11281e30e3e322c7d68eab21b643f43299068844b197c33081450a2e10347d9411b815e157c1c8811b0ade077208dc0af07220c1432d91470512198432f845d0cd23fec2a5855f1d9e325c1bd8849215e1a540a28517172615b42b7869b090e421c43d81df1f66038407d871f07da103422d85bf1916445475590db223240fc84e9001218e132c02d803d055e084408d40af88ba19a47fd854b0abe3b3c64b837b109202bc1cc83970336264413782250ade078c28783090a41143e02a8fc3086a0364748430989ce196434e860f0bc21f7488d8c8b0ab108963348ffb1bbe121c3a6845b0ada0e5c20883990abe3b3c857854b0d2a06dc0a2850f0a2e072c0e888510cae1a5c2068fb7044a038431d8c0f18060c2448484930922441a184c0971dee3c8479d8f37061201740f785a511f1300e86f906f21463d046019100981f3cf486d90fd213a41a4601c3d1255902be22e86691ff6152c2af8ecf10920f14601856f03ba078c1c986990e3e3cc405780fb181e41c42904c0f890e152c64b837b09f214348bf8b93181e322e88d847d121324245fb4c0fa21a3aac86d9105218e118c1498bf29807152c2af8ecf10920f1460086690d2a0514287856f0d323cc47d881d1232618ec0854c0189ca3cc25f1c03325e52e4e60b8233190d2a2e2c085de93233c446434923806e264222ec45d0a0f08242af85070caa196c4918694930f13a45c9450790c208241dc839707ce0b9c1448025234911762838a8b08ba0bfc32a82f30a0e16044c3869f1ff62f8c60084eb17ea08cc5e34c0184662f7a5f1cc3f183230e4275867120511176283898708ba2a2e34f8c43122308cc5f1445d8d3e2f4422e8bb117be2f1c2758bf488bb2f446ef905d09d611745ed8bf512222a2c6454bf58b0243aa5edcc3911ca2a2a5e8c67f07863d324c3c5070d3e261a545cffb0c0a193c8a39152930f30ec1198bda8fd71fec34246eb89d613a468745078a0e1bac3f549318846261a491c3b907ce18c434e47eb8caa3fec17f82f31802)) (q (ReplayFast.packedGroup 6 0x2c02260c66505d60e040d6863f1be908e60df820d1ba5061630382a9007a409434886670cca19a417582910c7e18d42ec859f23fa36d470880e30472378403385bf043638242318e030862123426087e31d321b2402b923b1b82061403c826b23f1061633281848473038c01e86670cd2097c10889a90e36481c36387150d721f8c05288ab04724a1424681b7026a1074218814b1b7547f6332866905d611c41c081ad200137be3328dee9fdb038c7f64daf8cca0e040d68dae9bdf0e040d68dee830b06148fcc3811be9136e1f884da829f014c0a744a780aa199c33484a689b7123c26d85dd0f221e1423f51f78bb647c2253c3fd094d136e24784daa04b008c01484d49b9b373433386691ba640940dc88cd13d208c44f251f58cce19945becd5716fa08c462a48c98cca0de44648df6a3e719941c081ad1b6d13b607784eca3db33d48f5c69f1aad3d967e282a89b3f19941c081ad1b3d2c06334814b041a0e040d68dd302fe36da30ac2bb0c292b3e4fa8b0102722b3a226c4eb089a1542737c12b036506065978b1716d105c67b28e6f030238ac0b88e44a3d3128c4a150438342410a8f2c4e90a6a14127bfc4eb026e141211dc23b1efd25ce34f901b12e5435e04c809d21ad41ee23e907b0aa1456e306915aa3c7028c24d4f73813202741514f13837a3c4a785cf0b1ee5386e04c809d1c33386414b82931c35474606d801707913a3604e809b25c51c9604f809d0e49386670c82991d19473630393969343158421689a10fe13b4e33e8ed2842f0a0410b82fb855203ec05d413385f604cc18551c98d3e289a8e3c3c701bd470e1b48a0e8fa703bc0768dea8d6b1ad43e951bba57a412a8d9d1f30b2d46c6363883c894f129c21c51af89620d1a748c1ef1d21455607787e8960b1a7c2834ad3960a04e456951238cca2a3c09c8c84a08301248204aff8d020d22324d12308fa45543248afea24711f4891438d84e20e328d5c6010b1a17ca840c6752101467e08f81ae925f02c415547698cd21da219ac5cf125e0cd4331492f85a224ba204c40923e1466e1dc83e28287014c01a8143018146362b0842d0a35462e12082fd063d168e02d85a285f30be418545a380ba0184729423781da0abc109803d052609a416d85a3046d461e1e882b323d9446e88b8269223504fe08781e7027d3d362af81ae809b01347a646b789d61604211859708fa1ada810c0570a353e468cb84e923650c86278832091af163446b4f079f223c1c0de902081cf0a64073918a827b138409e517d8c360982812c69103b93e460df8f069e0706fc0dc8f02905f13444174f81859e0a3a78bc5610a453c2678481bd03723c5a784cf09037e40927b9cf731dcd3c5678a8eda9eff3bb47bf81bb1f213de67bb81bb1f113dce7c581bb1ef13c567b981bb1f013c1e78a81b91e0d2ca65d38b4104662ca28b9c22d045e32025e7d173184a08b45e75173846208bc5d651678bba263a44bc89701bd445e01e9116a2c700f403d41ff83fe1c4439c5157a2ae06340ba8ffca2af392c0bc8ea2a2a7095c129833123b11ca62ad8728a27300b421a41618072029208bc11702c144de2b28146a2633ee4143511f84364b0288ecfb92339446e93f82da9fa707a47e95119886a00c40a3511784d201e22a4c5250a91442601c807aa20319c43378c9ca07b007487e4181830240f287fcb8501462c9281ec1f11eca40f473750fd806210d2873c16d02ee3b82872c095055e0a4c8f150e18dd2005a86fc6011221437610d82cb04a1436e027814c801f003c00a9182a1b3059c2ce50d188ca1362819c5fd2065432630382a4a18f0b4c12b50c3827623fa85ec2f506a6393226dc4c709b542be18f832303de0582844c6f50f4141c61379248a0df03d426d506d83a206ba36ac05b0da941a68ec82549117027404c82a3111541762df91609367132429289b2a0af027416580dea09713341f9844e84470a2c14382230be11b7e01d86dea0830fbc2308501084940fe0108484a06716242f9477d8f321df2818c0ed00f914b62c686fe89eb043c27a852ca05304e47b8500f85ee1ab2805c26f05491bfe30086fea00b121c3028e8f06553b362e58c028157010405542e1856a0b82199c1ed0665235e2fd8ecc810f02dc04347f18c121fc2054c0e70151091602f8244888b018422244bf80ba48520fec1e903f90ea626383a8897b12fc34984bc8fd311b401f807a833f05d446b8467230a1fa40098003033d0ba617482e301bd20164029252a00315346fb42198cca0862315c67d0c561a727ffc13b24a53fae02b84329fbb06e424790889edf475c8d4925287371a741678f6f07363f2e09581ae9f6f199445486949f6b082c7d64fb389d604dc28291c923ad0f9634e83e507c63ec61648f4a9f5b0efc06f4f9b877e1a74164924e9f07082c1f34c958d3e32527aac2ab05520b8c147483b8be620ec2e74f518132027c261412f8cb2196c0974f4d81ee02f2548ca9121ca0f5c83a4f418d3e248a79bc53d0a8a26122e4c5c90cc53cc610481d49e5b13ac2844f2989f6476a659c05702992a1e18191da9213162c71041ad835a32cc4848a869e230d7c5014ea98c3e3aa43204e6f9eca39bc8188e329dfb01dc23a4efb9872106c61b4ecf8c06199c4df4ecd8c3617ca710c6031c413b2685e82991e51) (q (ReplayFast.packedGroup 6 0x49c0638dab242e0c3419e8339065e198c7718ee103da0984773806102be170c2c68eef1be623ec2688edd0b9249543b1931307960f341e78edf05423b622e4c0230052171607080de84c3485c09381291b560cf4331802f0b8a094a0d4c5c50b9a198a063c0c70b923bba0afc02f04a5031e88b875f055a00bc30780c704a617ec13040c78ebe0ab40178251056a3b7c1608ee325da3b9c3af80d1019a031c156810d005e0c3419c83291daa3b84129859f02be068c709415f82f606a40af8ee5230a457435f8eeb08ce458a90bc02f04a1445e3af82ad005e09443af85c91dde0aec76e88fb05820f0c7714df38606049419c83988b931d7c156802f2581170e2e185c88fdf36ac2d7475f9db60eb615e8ee3057e4802136c4cb09a2133c7758ee71dd2027c3f740039db2079c18680e101aa3b7c03581750216000c77083291dc646241e883b10ebe48ec88b400382ea079c186826d07ae485c3b183ad0006367e0af91850d7e445a001c17503ce04340018df31eea48f23f2c1ef247601749328f5d1dba1ae400586d1057a0b9676d85b91f89004e0f7805d24ca05d401e91f30d7248ec3b886e702be002c00991e11dde0b9477384c90fca3d742cf8d9ea3e749946d587e91dca100403d846723e63b9a8f0c4cb058248aa878cee31deb07bc76a81ed1de940c613190309f4b0cbc0b54f0781d6063403d4275857609d2204c3f91db23b44774809f08123b7c08092af0c6a3b6c2d28eee8813167c204825b1db6022c8c980d91f4910261fc8ed91e0e3b3416b859f07f23b647688ee90992499403080631b5643c48f08edd08123bbc2d28fc51db5102606c862d0bda102434b8fb905560a22878c09f0992499403080df21e23b6c2d28eef260e0b3c7718edd07a24392878d05705a63b747778095052643c28f0c09505264782731c3f91db203c47838e62a4d347bc2b952678c6a3bba932c0ef01e64912931d1611dc9497e3198eeea4b303b492bc63f1dbd492e7dc828ea48f03c407692459db20fe4709523981da445a91acee72467167c22d522d89a2133c7738ed3a61a3ba22c7d0dd012a3b720adc30d04a1009610d8edd012a3b5491682d1041e167c6d5869b1dde1344012858f1dd2056c7758eb502123b6476f82691011163e10d821d0b1e00cc76986a308110096015802501bd056e1f98061007a4a6c357877302b61a92916c21b1dba00ac01282bb1dde4c1c911c2bb1dde0abc76f85b9240546261598edf02124aba803c63f1dd53e9600f82529beb167c1658edd058a3b7c1698eef00ba0ab49508fa4802307bc02e83191bea48ac91b923f002209326fac00b001a401a495c0f5055a0b441668edb1dba096c1d991891be91bb615682c5058e3b6c771821506320934376892aa44345a4709521985460a4c1348b18a42b079c0f492059daa0ce47714c8b824e322a901c1091dd6484c07081011c26042477581051db2481476d80d924063b9c5f1cbe304a5480e0828ed90202384c0ba81e7012a016c0848eeb01c2119c8b186b924761b447ae82bb2405484e26384c924233ba446a8ee6a40b02540ba81e7056e097c40491410996480e77192018d363bba8fec1751c5d47e6157829322364d0c93451f5861a0ce44958ed49d271e4c3c7921b1d2547ce2df92f2a267006c06a9168a23f018c08080dea0930c3419483391daa439c90443ad861a0e0c1e18ee3079e0eb2812c46708d23bac2b68eeca0030e0c7bac1b703653d960f482b30da13d7604a82b924553c6e75a84c9098e132c7738ee91dde16dc46a4ed183463b7c7688f0783ce079476a8ef590aa3b5a768cecd00c2025c26380f30da2131c04b8e631da23b9a731c45b0b3e16fc7314ed1898e1e3c4a98ee51e36117c26c4ecd855a0abc15882b51dba3b6c88f8eee9d7f0a4c76e4e4981fe3ad47098df904d200f47084e2fa4e23b52710c1a31dbd3846077807c9bf3119c22f8e1326163b926fbc5ed090d37d6149825b05b91e0e07a87830f1e134494446158bba36fc39787650c29246615d891890e302544384df19dba2c0c76b4de181ea0afc1318dd388ce20ba6e6c613091a176c2444dc39b561a526d7d0dd1db9367e7e28edc8e5b16941f784d108a916d63f0925083ff1cb41e881e903fd16be2da85ae96db02c40f1487b8c0a21ea1b8c3711d7e119c899437188be118c768436586ca0dc41b583631a050dc661c837118bd2c067838f74952305f40c3818d1eb92876075923893cf38bc0b98e4891570a5c1498ef48feb1fd44558ab502722aaa455c135026e2eda3faca1d13ce04ec50b471589e241ea2e5c57f20f510e65488b6c86cb29d4515836514ad087e019821f1c4210e2260c4c9265d0b9676685cb17c506160c282eb1b3e0bb404542398992119426f41858cca0bac1c0818501324094332866905ca0bac11c845323e606b40b48dc30c7e05bc01e8df50ade37dc2768f4b099201a46f8445383a6053a11cc185204a1a44332866905ca0bac0d690491ba647cc0bf8dcd047215ec41b92d0847319a4332854c830b0bac6d7818508a60bb417582910fea06dc3328669070206b40a5823923e5114e26080ef030a181c01e86650cd20bb41758291070206b46d78715014a1b243ba923b00fa097c6ed86351eca16fc6fc859f1be2132c8fa84530a7a400238ac665036e) (ReplayFast.packedGroup 6 0x7bc368870b24aa1d8c086802f02823b641e8807103de08040ac83b08283016476a92ed1dce057c292814082bf05241628edf248e016476a82d11dc607bc1658edd012a031c086802f00e1052602f8ed7025a00c400e8023005200bc6d5825104a616cc64b412f8062025404b8edd1dd217b48f8400f882e003c22a405f829204bc777805f1db6016476a81eb01264bb477380c7021a008c01482c90b92037c88f81050212384c76c8eeb02ea132425f83190635052602c8ed500be3b6c0a4831902bd052676f814902bf3b8c097920082930524923805f1db6016476a81eb01264bb4773805d018e057c92a87f70ec61494776856f07620f4476c415fa5da3b9c02c8ed5004600a426480df1dd6040c75a8e130fce3b620a4d247025e3bbc02f8edb00b23b549768ee700620b541678ee31dba0c641e684cd1dd218a48f8412f80be3b6c02c8ed503d6024c9768ee709a204bc19c8ede825f05249768ee700be3b6c2d280591daa0b0c1638edd1dc61bb418c8525025e3bb40a9d2650ada3baa0a4c5c900b23b5402f8edb25da3b9c26881eb018e024c02e92a4825f4bb477384d100b23b540f580c70126017492a91ef00be3b6c2d2824c80bf00bc097805f248e052476f405f825e054c017815f05960b441628edd1dc63b7c02f83cc82bf04bc0af4153a5da3b9c02c8ed5004600a401784d109923bbc77582d304ee4b2412c80df0206000c709412fa5da3b9c017812f05a217240a98edf04a20c34194831509a2480218acee100b23b540f58093018e043425f86a921ce49120a9c02f24b6024c02c8ed503d6031c09782d10b9201749768ee70c7e3bac26486d7230a47d482485251db205062b78eec825f0c542cf85b30b7205049768ee71dde134402c819b025e3b540f58093018e0434018801d004600a40178dab246e149477681531dbe496c1818c97068645249cd415380b23b542cf8ee30b723bbc2d9814100ba4bb477384d103d6031c04992550f7a0f3476e83af0706054c47d43afa5da3b9c02c8ed5012607ac08680c7246e1494776805d075d0f369768ee700b23b5404981eb021a031c91b85251dda01741c283af83fa0cf62b78ed882834bb47738eef09a2016476a81eb012601740638031061a050476f924721ba495476e87bd0d4647c477485dd0c310cce8c98e1284c33b8c70f8edc8353016476a80230052418c0848ee3255e0c6476d415b84c640c4002824682830b14017815a80e348dc02fc30d04a90166018807100b24bcc77340598282016477782d31db6017c1678edd003a03641648edf1e8e098c910405f8282016477782d31db6017c0928ed705aa3b8c1678edd070a08541648edf248e098404980c700621c6c91f9231245609ec26685db0b8501c602c8eef0252049c3f7405984c205040928ed7012604a409380c71b5606a476f82c50666016403891811dcd01c676d805f09a249d4932900680b30ccc38d814103523b7c1628edb00be049476b82c71dc60b0c76e8385042a049c1cf82610126031c6f9927508b23b9c2d280590346384c0388a508667049476b814103523b7c1638ee305863b741c282c51db608540638031246209ec2ed85cc835304a409380311b560ccc76d833d1dce06a4979433d824a3b5c0a083331db60b4477182cb1dba0e1413092470126031c19e8e1300b6134436b87611f4a3b841e683ae867b050406c93828667096c1994339a48e169416c433380620f3c9238261024a3b5c04980c7006245fc77385a5067109860a080d9024a3b5c0948127018e00c40118029018a07940f68ed91dc64c1c1fc889305a23bbc7098edf1db6098c21e8ee7105e37842348eeb0af23bb20a0c14125da3b9a0a0c3331dde0504014802301be03841308edb024a3b5c06385a509a213dc76c81e5067913de07083f91d6a37e44178e12887b36ac405433d81260ce627b824a828304a409380311b5605044058ee6828300a401180df01c2050477182611db6017c0928ed70126031c01883331dde169412d84d11dbe447c44981091c263b6477581e524aa1abc3de8ee923ee1862199c14106371a6c7714315a4ca3bac18a92591c250c561fc8ed901e238820a9c5db0c25050619e8129024e36ac2d780290046037c19e85c9024a3b5c1308edb00621ce40a08ee9222e47c20a0c031067a17240928ed7018e07b41308edb00be049c09480290046037c39c843d0ec2482c1d0810d005e36ac0a083391dba1a5c1c281530666198c0d583af06360c542be854f0f8a1c141ea81c88283017c6d585db0d2e198c2f58140a22f017c2ed85ed0283050476e4739a5e63b9c2648eeb0e721334774473989c61874244443d867a17240928ed703da098476d805f012604a409380c71b561b5c39c84c9098e3b9c774843d11a91ce606382611db61724014802301be1ce47758eb52592040c76c8edf25de384a2e2c6970cc50cf601180290b8a3bbc19e8df300624bcc773816b04c23b6c2d2805f024a3b5c04980c703da49548f7830d049b08441264df389a2133c908433d867a1a040b5433d9dde049476b81ed0742098476d805f0252049c0638031005e36ac331858d06723b7410a8385067a09ec2e6c5dd0b8747c477443cf89a245fc773433d8126031c918927509a2133c773918f1dd10ce61cc828e84c3049476b80930252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c02c812f1c2648747748269025a3bac033847720ae037c76e86331dde177431986390bea22e2096c059025e384c0968ee7099223142cf85b91dde0ad43c1861682930abc0a4412d8b7e2f8a02cc12f1c263b7c02c81651db60b142df812c82cb495c7758edf00b201a40b284cb098e3bbc77482c92439059676f92671dbe05940b38edd056e495c7759265025e384c02d81a5012a48ac91f8573061a0164034800f047a3ba404f80df058e09dc771423d9dbe05940b38edd056e495c7759265025e384c02d823d034b059c76e8215025e384c0d282651dc23b7c02c806902ca033c87882c707b6037c31a82f1013e3bbc1488ee90bba246211ec5dd012a11ea0d2cedf00b201a495b92571dd63b7c02c806902ca3b741d9923f047a037c76e809f116a0694774423d9dba0254932812f1c26016c16482c71dde3b8c87891e0834b16c42db85f91dde177445c41679dbe016403492b680b318fc773812f1c263bac02c8edd013a4abc11e8eda80b33b9c0b2812f1c263bac1268ee925361de48f7827500b23b6c2b98259061a05ac76a405984ea09bc7738165025e384c775824d1dd24a6c3b9878500ce059c162889700b24abc2fc89d71dde026c15d85dd09023b5c35781a5129909d6137824d1dd23b9c0978e131dd6119c13a8edb02ce016495785f922ce3bba13ac165025e384c94d87732462085415b86af0c6a3bbc8788275058e49f215fc30d04ef0c647174259899204bc709846724ca016c15b830f04ca3b841ed8ee321e20c647ae923f0ae5093604f92af1db63bac773812f1c2608f631a8eef057e097c0978e1324ca374a0d4c4671c21059680386351dde059476d85a51dce01a495b81a8847347f476c41a9a4ca18d477781651db61694773859f11aa3ba40978e131dba498c0c5c4cf08da136a0b2c59f058a23120afd1d904a5052614982dc82830ad4915412f825e3bbc0a08ee725ea00848c94141825e3bbc0d18edf1d9a4904775926507f23b640a98ed503ce017426489531dca117c0a0922b0eea10240a44141812a228c76e825b05c904be0d18edf1d9a4904775926507f23b640a98ed503ce0174265815f1dce04bc776817904721494749412f9dce490477581411db6096c097415f82be025c769415fa4823bac26581a31cc63b7a0a9c00f02d10526264845f26b505061fc8ed91da23ba426481a30116254c8c981411dbe0364772801f00421de43ba82b508be094c3de879320de167c6e6412f9dce0fe476c812f1db616944d4923f0e6e0b841e583d724c23b82097c12f0e6e1dd40a0c4c90116254c8c980d91dca007c22f83ef04a6167c228412f87f23b6417087ff07960f5c7718ee106524dd2096c0c9118904369498ee68193003c08481051dd63b6406491fd0316031c77040c98dc600f40828ed902123bac02d80e1242a031c770826b00f248ec7e292131dba3d749019204818f0c34197832906620c9476a80131dc5031607084de80e316242ce406d9ea63b5a008c1e90021017e1fd92f480b30b4c2dc88c480471804155401187a20802001ced91c26000c00886371dbd000e011800305924b22011c02d013e3ba426692f51dcd004603380231db5000e76c8e131dbe004406f80231db61a6c0018ee307a2384c0ba80c901a216e488d91451d7d008e3f3831a80230b4c16a8edb0fce3b8a007cdab00624bb4773805f1dae04ac096800f09a213347778ee923e217a42e2400f80be3b5c02c8ed5018e0434011802900da00440078eef025e037c0388eeb1d6a4b440818ed91dbe384c0ba831680e301c40628ed880e30504008800f1dde04bc2e4806d00e23b6c9768ee700b23b5402e80c7004600a41fc8fb11bf2384c76f939302921de43bd91ef0d86056c0aa808082934bb47738df9001e3bbc036862d0062412c2278ee907de121477284a31b8505060078eef00e23b6c0118029018a3b641fc8fb11c26098c76f40c58022172403692ed1dce016476a801d033e0cca007c0110b9201b402f8ed725da3b9c02c8ed5003a008c0078edf25a23bac0628ed9033e45ac70940c58022008c0078edf00523d2a007d2ed1dce01c476d85a50022172403680591daa031c011802904b6003c0f38ed907f209dc7098de11dd5004603680711db64bb477380591daa031c06281411dde16940088ee3058e0b3476f8edd04b624ac1d98eeb0e461dec7bd872d1dd2457477240c580da01c476d92ed1dce016476a810d018a49949238eeb1dbe06a416482c302ca3bbc76e86ef0b4a49a20a0c06d00e23b6c02c8ed5018e043416a82cf1dc63b740f78319257d01b69768ee700b23b542928eed02a64bb477380591daa1494776806d03ce0cf2036c06d025e0504777406d80b23b540388edb00da3b8c9768ee700ba031c36d876502921a6c30b8eee82931694900406da5da3b9c02c8ed500e23b6c02e80c7021a0c640a48eef025e48ac93a84bf247e057c225843f00e23b6c02c8ed500ba043400e823d0d4a01b4199415f80b23b54063805d245648fc038824d1db505260388edb25da3b9c02c8ed500ba031c2d28141245648fc1264141a5da3b9c0388edb0b4a183c0188095012e0a6c76e8ee923e217bc4f6407180e2016476a8149058a3b7c92382d11dc607bc6fa407182920b2c76e8095018e0b1476f924700b23b5402e82d11dc6) (ReplayFast.packedGroup 6 0xc02c800b1dbe042c15a925e8017004c76d800302a63b5402c800b24463b72005c0231dc6002c0a98ed5025e384c0028ed902ea0164070800f001a3b5c01e91fa804701640848eeb0016054c76a812f1c26001476c81750006034406680e1058200f477780790d721f948974013875a000a005c0030ebe001476c800301a2016406a812f1c26002c77182b323123b7c7758013018e0192005c00301a204bc0128e12800b000c02c81051d9a3b7a001c059000a3c6c002812f0046016408580031dd2002c0aa400382a63b5409784cf0005008e002805901b209b4933400b82a63b5402c812f099213447758eb50007000c7774005825e384c002800b1db6008c012c025065201961358ee0804b054c76a805901c203640978e1304a2095c1348edf021204142df8eeb1db23b9c012819e8047002c76d800502a63b540978e13004605ec0ba8ee11db20ca49aa402380da0204360873b02a63b540f58ed7000a002c76d806700ca3b7c0378edd04360e4c529802311f501be02c80e1029101b6002806700b203840978e1300b600f49074067801e02540498edd1dae00361c991da801700140a98ed500b2038406c812f1c26003c033821100161ae435f9243240e1c44123830d06263b84006806f1dbe47e476e807d07960f7476c81e7143a20240db809300d901f60978e130422016407080d9000a019c00586b9240e091c186800d248601bc76f91f91dba09240a98ed501922c0c12281eb1dad00360a98ed50422019c00586b9240e091c1898ee1000a0164070812f1c26016c0ba807d1db21b441ee800c801704bc709803d00ce054c76a805901c201e40ba8ed91d6a05940d4800b1dc9003604a8093001a3b7476b829d048d020602c81531daa079c76c8eb501c204bc70987e901023b946fc800a8193054c76a805901c204bc70980950126032c76e8ed7053a1c82037c067000a054c76a805901c204bc70981051db2079c46587211dc20c341ed8065012a024c6f8406582a63b5402c81051db2079c0848eeb01c204bc709805b0da2483c35c803f00ca0202033c12f04be384a032cee508ce002e9a48ee6800b054c76a805901c204bc7098ee300163b7c0828ed902ea001476d8319109900160058edf000a3b8c009c12f1c2600f402c80c902a63b540828ed902ea042477581ef01c2016c92d90dd043a3b742de8f5d247647ca005c12f1c2609a402c80e1025e384c02d81531daa3b8c0f7800b245648fc90d86d10e161ae400280131dca019476d83192282092c0ad81670b3e01bc0d4806680cb04bc709803d000a054c76a8ee303de04bc709805b00b2038400586d10d72004c772800f241e47f40968ed8802704bc709803f00b203840978e13001e059403c8eb50471002e00281531daa3b8c0978e1304d2002c76d83191129002e2c7800582a63b5477181ef00b203840978e13061a001476d8013001601947758eb502123b6476f81751b3d019602c800b061a054c76a81ef01c204bc70984d302ba3b7c08580651b3d04b6096805882bb054c76a8059025e384c0828ed902ea031c770826b1049004e18681531daa07bc02c80e1025e384c02d86d124561ae4385921b02ce004c0ae8edf1dca09a40b2416782a63b540f7805901c204bc709805b001e3bac75a81091db23b7c95383d103fa3b5c8008a1c82bb054c76a81ef025e384c02d805901c21b4435c84d300263b7c085812d9c924174773401380b203840978e1300b6054c76a81ef2456486c186800f020a032476c868102ea031c95380131dc23b5c17f8f75127d0016186805901c204bc70980051099019e8b08ee6800b0c340a98ed51dc607bc02c80e1025e384c0ba8ed91d6a041476f826300ce3b949a48ee708ce0014000800d208e40c2033c03f02ca11b436a86b9001a481c1234059831604bc70981531daa079c76c805900cb15bc786405980ca3b9c0978e1300b2019c76d82630316054c76a81ef1dc601a470f8edd025a1ae490392b902ba282a096c12d1dd60194773812f1c2601640338edb04c605949a48ee482cb00fc2368e10825b18cc0328ee7246605947748eef00ca3b9c03481671c3e3b742ee80671db604b402c82b1025e384c131937a83170594774809700ca3b9c096806900b2019c76d82b1025e384c1319247034a21c40c58260834b019491a418b825a01640338edb056204bc7098263248e003c15f824a82cf1d3422d416580ca05569868ee6825b48b477780651dce04362db845a80fb0c3400781551c5d01960978e13204a0194775805900ce3b6c158812f1c26098c923882f24bd019602c80671db60ac40978e1304c6491c6f0846709923bbc03e8edd013a0b3c06f80651daa0434409800580b61b4491586d527261ae491f800501020564123407d80ce3b6c0978e1300b23784777807d063504360078dab03d6079c76b8ed90c5a1a540e781ae80fb019c76d8215012a13240978e1300b20ac4131924700b6003c77a922b247e0afc1234067825e384c02c924700ce0b2c76e810d1dd604b4773846700f904b60868eeb00ce0b2c76e82d31dde0164923812f1c2641742df8ee511aa062c774407d807a09a403e86c10e760522086c10d025a05948ae8ee882cb019c1658edd05a63bbc268861500b104b60978e131dca118c03382cb1dba016416b921880cf)) (q (ReplayFast.packedGroup 6 0x4d2c8494019905600dc295892313060a0c41b86a9004e25fc2ad8019083e181c30182250466262a013c037217a3d6c489831d126d006601b8669004e21b406b80190e5205543038979017617a41124027804e035c00c86808d53009c06b8019026204e409a897f1c3a19a4340cf31047e1a02352c15905ea3c92351d30f25051a060aa80bc8cd7096c723464d9cda3f6c0be90648c73097c7f3423d9c323acc0be823c8c5704e46f4830a8c331f1c72f46138f3a15fc8264027804e14ac7828f408a5714ac475852b1142175c118898a8a5720ac01b40699d3614ac751406382ee39ca013d135004e23941b4889a804f25d433c861312ea25844aa806900c6009c00c868d0a96175c2ea883512ba10dc4b4896f113601dc21084471d71185e09885228c2b09a47444613869644d22fec20511f10e563318395226109461dc8fbf04a117de2f885f7059e44c22dbc57f0b6d17e62b185228bdf438c19145ed8786054a2f5c5eb037a06ec7c745eb800606e478e44fd8ab613f22f4c0a30005177e2ad85228b9b13c468345c986ba0d645b445c58d3e2d822e1c4c90996131c89d45bd8996137a289c51322f516de3bf87d108ea097c2d645b389ca19022d8c17d20b507b60f681eb03ce07bc81141ed8b6207940f68fde8b633f4c7e645af813a22321c8c3911cdd09d65f48a1b17922ecc13a8ab0855f0254157922a84b313c40d0825888e714cc8cc877d08e5163e2bf887e8b13463432e87f08ae730fc56081a11855156600d91388a9f103c038452d8b0a420227bce3502fa3d9a26dc1791c4d12fe0148146858706847ff91a9058512ce387921b022d12960658a79027628c224bc1c30e0a1c043a091b91fa20c2a240c69f161911ee77c91ce88b311645698137026a31aa22cca8113f204ec51c426d8cbe09b2225c44b1882297c1b38b68869b0d348614455a07a148215cc2bd0572422a225c44b16760d8c507444b86da0d845194445824e49c21a2c1e5068905061818140887f132c83741e18b2a0782025c59500950c6e2ad831a827b181409e443d81c6442220bc2eb219110362fd88488813181c73d44058bf645f21e2c0fd235d0e6e1e2839a87b3181c6c143d784b611121e7c303191d0f360b98e50876717ec75443b1853a10321d7c99b13fd0c161a98304875b0fec202852086e303e41a3435781f20f621a2c0e51ba1045e0f58116867b15742bd4161852a0582037c06f06e211a423284611d7901be037833d08de11ac762433da25611c475c406f80de44b219cc831221d0cce1688256861f15fc29a830e8663181c3b4432586ae0e8c192432f8c421ba2187c30f232d0c9617e90d48637152c28e41298a9605a408e81290a510c662af89c30e390c5e33f8f3305fe0f0c4ef43158abe46da189c4eb239e154c09890be85cb4c3491442dd8afe420216bc5d708610ade63d82dd18d20b5c2708c5d18a6106c189832d0f3e200c3cb87a309d6241c48285c705ca321c639866f23aa320c342862b077e0ada16ec66905ba459416b431398a60b94643853918e50c468a5915285af0b9464382dd05ae1904482890706210b5e18982e5190e156c2af855d0ace15ac6348ad118ba31ec2758c730a6a0b5c3fd87990f66465c8f291431fba154a189c2e5190e241448386210f6231ec6398c8309e20c4c2bd820b1b9d0c4e1728c870a620b5c5ed8c52862346946e7430fa09a1e72172c5d518e60b942a58c6909d2314c2988c8323aa1e943cc85d7123a31fa178c0b511a10b9662982e50bae31fa172c5d5190631cc223845b05ca31742ae84e10af62cfc51b853b00ee0fe476342e58baa320c223857f083a21fc3e48781167e28dc29d8efc85c3108c274813710e50b763038bc10c0631fc1178b3e85af24144838c730cde1a1434f834b188646948928fb507c501be037913c859704ec28542c38276070a15fc431086e01548bc42b7928a377459f836f1885039e12d80e6853b0a7429c8558853b0a7429e85431a690a76533853514d109de2b0851a847b08f44558ef284eb05640b3426d86860d14168815e84cb087412b82d12389098e8298fe902ea39fa130d08b070a425a12cc47d11ba177a128c3b907c901c62fe8070849b0bf43f6419780ba016c0cb424b82ea05e4711424983ce07ea123c13502722b92122c57f0ce6193210ec5b9218d002e267800a8437086c10e8b82847b028445582991fe108e6188917e843b3ef410d841b16ed086e2598fbc842b2b3c10a8137027628d210aca7d026a319a108c0f9017d07f630e86e8810b09a404241cf82221b7a0d2c4231b65067e8c586b52101062e02980ba82cf04d41a881930de223fa0b2c67d0cf217620aec60710f5056e1c984a482ab18148a741538c3a1a720a0ce3713ae0ed40928fc5069104be30d852c825b187c06f40cd819a19bc338866b0d3a32d41de869f1a1d033631080cc81a3104457f40cd8cde19b46c040cb81962bf409a8c62819704dc09c8aca8193128424340c785fe2a1a040c6590cc20d0a03ec66721d901e617583e280df0dc42368ec680db19ec033c8550685019623e84970641016609d8ef90a150096305859c8047180414085f6802718345c9400f823e41b2006c0f10281002e1f88e64800b015474c4003800a0c340098edb02a63b540018059244636ba002c12f000a) (ReplayFast.packedGroup 6 0x125a0f0c01923d60cac2af8fcf0e46004c34f8a6f18aa356c6a885e9027215fc27585090f2e396c653867f0e41004e00c81550026193c32881e1228e054c20680df07264682391c0190abe19f4390d1470b8e153437742e194de35242a683b105c241f45f9856b08ad1c7609d813714511c6e9618b7a8de734a46a386b71a811bbe00c913e8c870ef403c46298f3e47922e7c643017e03ec320457da2fa163498685ce8aa320643f545078c1a4e5a19ac375077a1bcc374432d8cca0552195c32b0cca055419642f180323984270860509aa190430e82f10f610cae19a832b1a722f9c1198c4886570ec419a832b1a962fac23dc23318990cae19a832b0c52355a195c4eb06560cb430283350e361c7439085510a0e1c8c87583530afa15fc23d813b0dde2bcc30e83f70cfa45fc41d45078a0e08cc558472384662f222a8c55d09c22b0c2a88fb303e215342bd45078342181427081fd11a2028428385508e43313c25b847b06d22dda38ec32d06561b5673086d48e37334436fcbd3046630b236ac0190c0a138410491a5234e138e34d8640893f006449082eb0c0a187436f86410d2a138c24f8fad0daa17c2377caf515862fd456b4335865a0cac27086b10c421762195c32b06691b7e00c901b0c3a18143278651030a054c2068641059a4a5a357c28f1f020b3434e432b865647b4340c6290d3e18ae1848c368c5331541198bf28a0f3dfc09b897086570cb431580130762141c275832b0c52068409d8a7f239d18a63148af68657315434f8c3680271384302915b016e004c0c28fe3065518ae3578cd68aa314ac50d4389a61a20ea154c60d016e0aa2196c019065a19e41c485510dbe34c4695897b1992349c696862b0e363262315c4eb0d021c842c0862b0cea1c7430791c507421c8a36fc6df0ddb34e45b8823118911b7e00c832d0712154433c86ed0dde1cb44c486df0e370dd41de83e48dbf1bbc3968423193e17546a6871b0dbd1cb621186b716f61cb46528375077a01e41178bf08e5b13ac36f872c8ddb352c6688d5509d611f471d85850c5641ec3f98ca08c57161431545518cf2199430e85fb2036054c1df85510db50e261c48cc91a4e33b45b78d2914ca0db47ad8c468d0317546974551844611de00c85c71b89088e16682231ae644721c4c32d071234dc69c84771a7a1bb400c858108fa26045b885510f6e1f6c11785e517ce09bc30384d5054918ae17e8675074911de6658d370d6a34ec376857f0cf2054c1d0847705ee312223bc6810ce634d21c4c32d071211dc315873796ea08c4626462b88461adc67c862b0e5b17546ac462b96f629b41b691030f921f2c3cf87470c560ada377cccf0d6e335223bc4230cf218742fd86b502a60e8436d826f059a1bbc39687c108ee1d3c9248c4c8e5b108c8818b790462314223bc4eb04de1f048dc874f0aa2154c92484770342088c86f8ac28ddf333c66984eb22061f243cf8509185a04e452543898baa00646688d4b09d626346a983891aaa11f42c286ef238a15443db87db0bca350c138867317da0e9430384d505fa16cc8e38ca08ddf183c83d43899aa6352c36d826f071219cc6a143898c3a19e40a983a10bf6334427586ef0d020e242be87570be21ee488946ef85ee313a36dd32707be1032196c32d1a5634cc6648d271a5a13ac36d8ced0e421bbc310874d0d6a1ba41d08d311932160433883a50e4716043e287530e5a1c72377c72109d634b46998d2f0afe19b43778d310d5a1c743fc860f0dd21c8c64c472d8bba0e22391cd290a6a1a141a98c468e430bdc623471d8f8a1f642f0826f04e2105c5f246ef9a6634bc3368d2d0afe13ac30e85fb03fa326417e88af074a2bbc23b85f10ca226fa36dc69f1a651ad600c874d0c4219f42fd858d080a235c8c88e1f10760bb494a86408d031f141d2875308ee0e241379326865b1a0419686b50bb219f4310874d0dd20efc36d86ef1a9e34dc6a8900d193e160417e867123661c6e2748d408ddf188437486ef1a7a34fc64d847d0b020bf433886ed07491bc617e86710f891bbe00c874d077e188435b898f0b8e1ac45f8822f16f51b6e2c6840523221b6c24246ed89e234d236fc57f05fa19d48d946b59a9634e46ab84eb0dbe355423e86ef1aa6188437486b5194215443da87fd0ce21bb2377c4eb1aae1614336907b0c1e1ba435a8ca1049a1fec376c68506be29aa36fc61d03fa176433e858d080a1d342429191077e1b6e0198ea4865b0cb4283cd510d3e33ca196d1ed065a0cd427584230db633ec67c85071c791b6e35b869f1ab91b5e23e8852865b0cb419acd3f0d3e33ba196c61d23da10c4211832d0cfa1634202874d232235cc6f78334865b47b4211832d19f633dc1878cf08dab195c0a9432d88461a7c6ad91030f921e7c1d8832c8d6b355c29a8d428d0333446658ccf19ae108c27586b519aa11f434091bc8d6b332c2758681065a1e5c8dc8ccd061e334c88984048d5f1a7c660438b87420e2a354c02f20f11a066658535199918a634f8ae08bd334fc4988d568a5728a41198a6a88532b0c1198af084eb2f5c50d827503ee2ac2183c307028d107e314869c87bf1644242431d8c0a45c213bc0190132053c01a9149085209da150c3df05410a0e5d3836b16750896645816881af0fbc21240379f26097c71840279086))) (q (q (ReplayFast.packedGroup 6 0x407a3b1c69b0ec51f661f287270a291f164808b2b06bf0d7c4fe47b58276399a3aec60d0eb91e0e3338609229d1df618a8c451e6118a67ff813b0c521d121accdc7184a0d6462040c790aa031c1a4477b8cde19b463847798cde19b434f8d1285d30ba47c14737878e189449c471b81b20d1a378c6830359104633f8f2b0822155a377c58520f51b562c0871482bf39e459d40818102057a340cb211671034671b89d713b20342141c6830d020dcc1418a0e8d03470c51943c18782037a033c2ff00ce0e62331d0210a3918b629a8543145d184e3be92528aaf0bfc1e1834910aa05a41cf802f13e5154e42a8348879f0f3c6b8416d8c26198a09fc16d027d12de275908d24a5125e0f8831989c20cf2184c20910c20c62056d0091d6e05d483a4013802602b418483898cd2156c2a5838888f7375c8e24389a2da4e5c9ce862d238222a2188c5fb0eb90c26056867900260c248a3838907861d3423d82ff078619e4334854b22da04a41a48311073111ee454876888ab27641a4444d83ee059a214c6690ab6115a1d2c36d06c228a2184c3a5061210a41178231176510a63bc8b18844718742fd8222874b0c245f6877b16ed0e2605680130a9641aa184c013015a0e2439b82f10662175418484050852113417b83a504622de21d2c57f04622dcc5b7867309e21c6c1d244058cf21012226c1a10a960cc433c8c37188e312c51484f103ee06c420285530252121c15b87bb08fa1c248278fd502e6475a214cc2d04622d6a202c2f10c0e187480d81530db60b3423b438999ea004c1988af119a202b42a5916d1a96313c1a581a114d604d40fb8496849b0bbc8e540ad815a2df20eed14b035e467c22a40ad8d021bbc05681dd002611ec126432b8bf6187433e858d07121012126c6690ab6115c5f541dd8d021b542ab80ad002609342ad866908ae0774226910108520cac27884b686570bf43e2832b06be0d4c514432b85fa08cc19586f118a107768808bb315622fa45e482f709e20d4c3e28bef0afe077472d853121d11bc62bf91b48dbf13c43c14557802619a42ad855701591b561de86ec8aaf115c36f424d802619a4340855b08ae02b436a92bb0fca1b7c378824d04662faa126c23305ee440450d8be917ca2fc45e4836b09e2160423e90c1049a247c3da874b0aae0e1486a46f198962ecc6238c4d056e306c27890b50b021bc43ec47e590c207561de87630dd102b66278cd1015a2bc46a1866f14d609141b587b0815b004c6a1866f0ab6334462782f70d0219a436a83311a5a352c5f68a6b048a4aec278836b1aaa09c423e891f0b0a354c33e86211f361ba40568ca1026207523e2c1a10e9a0e848df41dd8cde0bdc2bf81dc8d03004c2ad866923da115c34047bd8a7a19bc3d8c13510091e0e46e90b48f030bcc2d7422382a6088c36d477d8342434a3bdc22d045e313a3bccb7704662cc23b2d01d2022123c80c46a58cee0d4435247618ec21d94248848f1e711d9688284951e791d8679f91150926441a30bc36706b6306a290c3bd23a21cb21dfc3bf0b8d0cae62a8a290a7a312a122cd5714d614f46a141dd848a46cc3a3840f0c2e494a0eac6770d4902b62b186690d2a02b40ea830f1e5207720eac5630a3a14842b781d503ba12e402a90fd23b5004e009832b07723efc3b091c50ec704f47c187228ec30cac37780128ebf19fc71b8141035d1bbe1dc86ed8e9a17620f0c1e10b5f157c37740bf81f602fa009c0130dd9006600c85ae84a30064128431980320c621f2c01907c904b600c812c8e73006490e4005803200120a1c01902850ba600c82e88e5b00647d6472780323ed2391c0190f611c8600c8fb08e3b006474c46538032194a379c01917a118ae00c92968c33006460046138032303a2e3c01911c514ae00c8f688a2b0064892450980324ada26ac0191e95122e00c8e1e870f006426a434d80320e1a187c0190e4d0bce00c85c685c3006498342758032418a0f0c019259104f600c91a481bf006406f4035803200d2025c2810db5004e09e8cf500261994025855d22de18aa025c13d14aa0cac67a80130cca122c0258ae1026e33c427485050f3a1f1c67684232206175467b413d802619e4332832b05e6181427081e105fe0f0c0a9907f027a100415f41e18656004c17986650aba45bc0f0830f05c219e4745853104ea0d3425bc23318950d3638e84e90a0a1e843a384b7147a0d3451444b7909611361198c1a85e70c3c195801303c2052c170843105e6311c1188b6e85e71c7433c8423089a0f0c3a681530de60bcc27486130a11113638e81e10cf2199474585310ace15bc22b8f8904ea07dc295430f85c20cac00981e106132b0c1188a9c85e7353435b8d5885c30cac00981e1096e313c0f08af114d60d8c0fb8d43219a39343d082f305ea1c2465081c3078627220f0c6790cca26fc0f0804b0a6222a41e18e8a83c3157c33292bb1ff6350c6968d551a9611f46278a6b027214dc22640138656078467a8cfb00262b841708c3705e20c22170ca5519da108c678830f19ee1d341e1884b1911004e4ac8013186e33cc2758ced19f6295439185431d2a33dc3ce857f0c31012e2af823f2576012a0f0d1eb065607840a5869f14de2bdc22c81f705c2315428a87211aa10b862188d330bd236ec170472182aa36dc1bd8f330336) (ReplayFast.packedGroup 6 0x30c18f893b152d0c7e09d831e85970bbc0f785d105960c7c09d8ad908362b5a18fc645139e1a12165c2cb0ff61a14323866d0f6a2b72165c79905962a5c1168aac85df07bc177853f18350bbe0f78c1d0ba2309c33686850ff61e6460d841b233230820f7c6a303de2b14338862d0d0a1fec3cc8ac30836466456441ef925e1a8c338862d0d0a1fec3cc81ef16662cc420d850b026e27f20f7c4a30d46204c31686710d0a1fec3cc88010fa21fe43a48789056e1744301866705de14b430781ef22ca1ac20f7c1ef176a2ecc8018bb885df316c628841b042a142a0f7c6030482161429685ad0c1e01840f7840f0b3a195c34e852105de16ca0f7d1970a06142c62b8c4b11ee192c277813723c60c8c18f90af09ae07bc90d91e08d471744409890904aa128c14e86710d0a1fec39f90c30f3224243018667129a08b448382eb0d2a102420b871f0c2a080c2ba86a30c81253654f8aa320062a724a2c13b211a430a49fc101055524ee1be88ac926f1f141ae88b786e60da4511416398da068456440258c16199c34a837104160f740128163116d128e0438071094624da395cac7045a2ad2251c6670c3a1cac25192ba926f021c497c0710c3a24ba22ac45507311c6e7aa871b051d24c67e2902c925f250c395492b88fa410a491cd871b1a364c1908d68923f18cc03748eb81321854759888a84e309c447549138c6a244a467c67f119d0a1e143828c923b0fe4920857a92331854759888b16362c7458c82f31e9124562038e8304b63a72489c63302161c8a2bec61d0cfa15f2483cab515662adc8018ab0920b35a46c6847d1b252406303869b08ed23ee6818d2508fa347247cc6e307cd1bae30386ea91d7068432448e58bf63f8a471cfb90d5d23762c0858517452356275898691a3288429e8c0491971d8c34e45e98c4e46ac81c827f07910e3e1c785e891530f240a945f59152364a1a1c67f02d20d0a2f9cf091ef2000a20fd15923ce1a72143c287233a107a1efc5f307be17d20d4cf591e6a388c7ab8f4f1bc23c9a01ec03d0351208644a8820917304b42f94835805a10dc7a842458d0620d412248b58cde19b46c248af8bfe453a455c8ab031a05e472748ab9ce205f47ef48a999d209c460942fb85f60a921c7c38f1af2106c2108d68871f10742108d6080c70e3c03148a39f0e1762450d0b70af5226e2348f0a8fcb1f947144897848227d244acf0b1c52118c7848003112a06ec7bb48959f12118c7c5489384b638b2446c031086d21ce75190fb08ce43ca125cf0104963c7a3f2c25f0fc9087686e821d206505de4398e7e80c7253c03181771276394a0c7c18f214205f47f4418f831e05ec7f7487f9d061184740487ba16642b422f90ba90e7426c233909e8c2b42e430a909490e3015c21b43d987b20ee4941486d84161c8a429c013086201ba426c58104b121264248e8708ca3a0a424c46908e242c2423c8471d1116ee74490b308ce42ea287c50f1b1635f42998d5c847316ec11c4847a15a118c859420181d608021c7c17b108e0e3a031c063071d211e2368463202520e6298826903110ce619c8839204e3ab20cac0770329210e5a58159171120ee2108de3110520e687b845f1d4d20de20d84728a733cdc4238539107120c64188d08906b151429c8a84906314d468844bb8f861f5c44084bb151520be336866f1a2520ae6558539193520963fc8585201d154629a85508dd7435c1c3892f01bd173637585cc8b2f16042cb8f630d590ebe2c091b2810f1a7c41283af010d209634f80870a8a14f467845bd93de14d44f843af8fd22952043c087192a021c1d7869f14c10ebe34f85bd075e19c434287fb0e7e021c5768445056d16f634f8087075e19c434287fb0e7e209468f8f6b056e16f46864825810e2dac40cc231056d021e04388190d3e28ea40cc69f010e20645a28bc7045a306240cc69f010e206460c8b4506e62b5409a8825191a191434287fb0f323dfc6484825968a08c4649860b0e51206634f808710321fbc6494819968a20261188c18848f022c38f80892149021e4048087075e1a7c33886850ff61e6439f82471582289c4098c3b1efe30fa409c6030e51091e301872911fe265c1238a588b93095400f9192875f1a0c1d785c890133b3c04347fd8dc6431c32047ef8cce08fa2e4c35d1e21021e34f86710d561a143fd873f0f86021c3f787fd0b9230ec4418c368ffb10a43fb47ef8fde297a2e4c23111fe091c50140878d56021c2e48d0906621fda043c6710d0a1fec3e187f70c0e1f5c2c08881081e021c394821b0462004c4418c3a8fef1fdc5b48be1045a31023fbcb1703021fc61178bb08b9319c42e486850ff61cfc52f85bd18811fbe620844515d51fb6079813e8b7b0bd4862424d8c0a0932290c3b90a41144e07a85bc82c3038c0b0411b81e6046a222c35112290c76270831c87ff0ffc2894337866e1112073c2b101cd01b61ba806c833f19d40cf458380b6483a1ebc04307ad021601e8084839f061c0e742a981e23d9210fc01f043d07fe07881fe842f180410b41438132050a08dc4c921a1021e154811b010d105620a85830b2d1fa62a287e88fd71fac29a8543149d1fae526853d19b91fa629c8a5a8b9b173468247e78412157c798811f03bd0e3617e838c89f749c493984fb0a511f9678a8f031e26)) (q (ReplayFast.packedGroup 6 0x2aec5ff831f0a6a30220eec0d11cc20772165c0d11cc20adc0eec4e10c3a239412682e701bd0606556831f1795034606880250302008c34f8d0080471a7c0c080d1004a310401181dd01a200940c08d110cde2bac33f8d1914be14f43de8685198a1fec1e187b302a60c8468f402381a200940c08aeb18823444043835905962f8401187bd14bd0a3632e828c85970094068818115d60d6414880a3010e1a0c57585fb0c3a173c6498c411a22297c1bd813502b2000c9398ef68047008c66241dd86d22da20c0c1810d0603440d6418183ba19a40c080d10ab61a7c61c823308ae2f620eec18101a21a7c5718cfd18720c7c2a18a56834b187480d8476830306040d285150ab60f0c17f802503ba0e6212cc3c3059506960c08515078619fc06882590d3e24e4307874d02a61734417835f034a342c68685cb1a0d069609d8551034a34521afcae50aa22b9a12cc1810a2a0f0c068869f18761d3461e882f0aa1060634f84b704b20604068853f0b0200942ad852704622a6c1af88810f821f2c3e387471002494c098813509ce19bc52d44e7a01e1a142738eba8a7f2bb46638a610f7a345225bc69f04b206040688527096e08c454d853f11021f2c3a38fff16c514fe2118b62896f34345768423027612dc68d452784622d6212cc69f03020adc2c0851501a223a45608c2b0a4e2ec439b83870c0e30f461f80df04b2183c2d94527985630f461f85730dbd060634f85db0a2a034429380d1030208c43f841818bb6145406881810a4f25cc30e84778e6e11da0c0c0d1004a060228ac0d10d561a7c293851501a208c461c45278d3e149a097c12f0bd1149e28a82310a4e19c406880870bf630f42a88729187514b62fd88d721ba15f2293c51501a2202228ac0d10d56145406885c48a2b1a7c0688087168a19c42fd8b650aa21ca45b142838bf60b3445c40d1802e0d2c29380250c86034437481fd0c1e0a0c28a836906d624b45058a01141a281c42689e48a570eec06f4527926e005a290c9210c0e1ac42d9872d0ae24a0a28ec51d0cc6446428d44778c0e11da174c0d505d109de029827683c321840f042a1858e0a82252c1b709490eae399875b0755142e2318e04802f005c430850b077a14ac374450b802e085e34188610412142a00bc017081214841de8737042d148600b8683004a2484290886d1bbd148649082eb0c0e16cc39686ec87cb0ee413e8217869a4a0a068c6e90ebe189c0684017802e1ba430782170d0600940fe83e50a2a08cc1188b2116362c7c36a8b268a2b0adc2c0851507ea08bc5998b37167209645964515976a2aac5dc8bbb04b22eba277c13d0c8109c619585d881a30ef417f80d10ebd085e01282170d060f9400b86e9065e183c1388515116a13bc5c18ba5154e2e545ce88dd04b113be11684ee8a2b339c66c8ce519c2338c26bc5850e2909c65de8c59159a0adc619827118ed005e34183e5002e135c3a687270a170df428a44ef957223443d88a2089af00941ec44558a6a13a48da43e587721d347df875f027a0df48cd4217804a1a0c2fd821707ca1ca4012845509ae2a9c5ca86291719135e01284d7045a2ae226bc4a30c5208b45fd44a3845a301222acadf19be338429a831e87cb17ec39481fd1f8e00946378c650a6a1a143fd8799119a479210bc61d077240e42ec4023842e007401080230cbe06bc3984023890a008a1f1c6690c0226da1ecc6830bb10d7e20e801285a3095c16883e286a708cc59240258ba23b3c01243418ef21a120f7c2ff0aa60e62012c813004a1bc40128b0503de242439b892f04a60d7c01283410d3e20bc6868cc31a1630ec2e688250d090d060128b05004a0d4c33784e90d0a1fec3cc869f06810d7e33f82ff078611521a9c69f187a0c7c57343418a06141477d813b15c2106c57142cb8cfe054a146cd730be109b6223891482831974136402583de009437487370a621a0c1d885390ab621b4179857a804b07bc01286350dd100962e88603004a199c4db40c186823f22012cecf0c0600941af81ef0cce167432b858b0282030415286951f0235dc1f385770c8103061af8e25004a1a0c33381ef0b3a195c2c58141051a0b2c00e80c12326153439b825312310b2e01281ef0b3a197c2c58737077a094c467414182820b2c34a40259d9e180c7f9835f03de0f64152835308121c6c01283b507cd0f667f9835f03de1a0c43487370dd20a24129854d12a623ac436891286bf07f40f7435385560dc41f542ef877a19fc1f242cb9e9a38da0f7cecf03de1f1416588b703dd0b2e0f7835306ba0d7a0f7c81309461744484825503de0b2c60f8b4b125e20ac17782eb081201f41ec80c30aea1852177c22d17950b2e165881305390b2e40981ef1212128c177840901860b2c2e884a309ae2a82165c4a305de105c137840901860b2c49785d1102607bc65786850ff61f5c39f890911fe11144fb8a7109ae2e3c2c285e508fa2e2a26bc2eb04aa1a0c49d42ef859624bc2e8881303de32bc177872b15410bbe34287fb0e7e0bbc2228a0885df1a1417a87f90e9220043e8822d17fa2ffc12085850646396c2d6852717f10b2e49785d1102607bc657868510021f4459a8c67056e09042c285ad18c2111c62441ef859614d429f81ef19390b2e177881303de1744484825509461a0c16582eb0812) (q (ReplayFast.packedGroup 6 0x2a3c3a987410889016602c83bd0bd901661d98ceb190a0bdc02c8d6b16220204547813524a61cf43a2874f0e0e0b3c1c581c280b3321402c8d9104622ea202cc26b076633ac0408c851b122c44038840f085a35ec1d28058859f06846c7426b84d60a2e60a828b190909ae1358416851708b45d4426b9b2a0ecc675808113ba09bc642828b07420eec8f392490c561d4c3aa86b10e821f6c30792530bc204c413589a11b210a2e302828b05ce0b3c926428b8c0a0ecc145928305d60d3415543b58e6e107c941834d0811070e0e181c703e2028c9418c14876719fc4eb83b51f8a172c1d945ed990a493c1758ba9045a30522f2c0810bca290a2f5c0eb23fd15362a686148bd32e1c62f822d17ed17962f2834f06b628ba2f2cb3706a2282a2e7c517196516ee186815908b605ac2d6c68b202915ce00f930484f3025413c4521909216ea057cb2909ee45cc0578bc289ef2e9c8b98c12833f312c4c285cf19e2067c0ea8c9c833f2dcc2f585cf19e20bac0cf861d0a41067e2e28d430b9e33c42f28d4916e6182c2f48ccd0b5a199c2b98d45130a351c2c2819f05d61c8c32084f7002d067e186835f0742067c307824d002d17a65b985e90bd708b45f445e98b8a350c2eb85cf19e20ee4186835e8b9f173c2f2c5c50bae350a2e7c69f1a91172e17f893103dd17162ca80128b5b2dcc040834f193916a61e1869c86ab288c4fe8355144d16760408fa085a70b4c2dc915285630ac412d92268b2703c414c92d703ee0b6a08fc1e303be047c86d425d84ba22b22c5c2c3010d15f66c78cb904822e822bbc23925e515d62eb80128ae717440094553898e123c4034551807e01ec8aa80eb20b115362a6826904b624542928e4689b7061c12f817d1ebd0f3672b8a9109b60f340c18e4489b72a4426d8e2a8a9b245429286391c9502b645580ac8a7f3e8c74b816f1fed14f641c891508c23a6a286c89713d513de30388990c7e0aaa23bca6309ee061c0b98e4e8547437437182a288ab007444643cf8e3e24fc0454373858e47121b5c4651d410da618191ac86c719641e741419f5e3ea422f8faa81030504040836b06c60dcc1b4882c86d72244413836b117d02062eb80810282213c48183671165112e22380a31e9d10de6b285331a650d860af8360885f17cc785845f0bd640ac2f58f0f1ef910ae65f8c03238910362f9823b08c23c2a1d2cd5b0a6635ea0b6c67f0cce16640b6421f8c06436410f825286df356c6c48d7b200635aa1b0cba719020d84690415f82be0dbc1b48c408283050422a80810bae112a0b6c42f0a1a10ac0b642679a460db45474081810211dc13388bf06c724341b3885885df028418e42a1a0e21032135cd7b02762c42133c081028311540d6408184ce035400d916901b6026401680290056026c33d86650b2a0d2c1b181690d1a14c42a5917f086e053429e82ef04d639842ea82530282020412e872505420e940ed88208a7b21041b388f286c7099c06a801b22d20264016809b0b2a22444138363113e474c430854b10b6052c452917f086e15bc44a42ef8696165417743a586da0d9c2a882b7173e30e219fc9bf0c7648ba133c34b0cf61a34298866504ce14f42ba833f074a3ac42028818874b0d2c29f826b874a09aa29fc6070da643e219fc34b0b2a0bbc117833e8a7b0d2c2ca867b0d1a152c133855305df19ec2ea86650e6e0ef40fe853f0101099e1a5867b0baa1a342a585310cca16542b988d500263ac42a6840505de08fc133853d16d515ce1a5867b0d1a152c2b98b8b166a2dc45c48b8f00da111c27886730afe2d7c17b87f30b5115d627584e918da0d9c54145538aa60d9c1b08a588ae72cd45b183631411154e61d836d145902d605a810a8aa328bc1b68c3c8a9b15341178233166e2cd428a8b3c8a9b15341188bb7177e14545dc454d963e2c9428a8b1c8a871a04590822f17750cfe19f836d06c2285a19fca19176109ae61b836714a9020633d866501020cfa133c9fd141227945028a13027620ea12ec26704ba09ac73e4497892e27ec1188a16875b3bc41d64343805e0c041a1453f844a164c0b4406d85fe0ed40368e368913249c244453d86c60ada1e7c65d0cc20f3a28ac4210a2910d696a84350a3d149e1a682a68a2b111c3398f908a170bfc37c44c3a61a4d2426144ef94f6146a273c2ff07861be225bc67f0bda088a23bc68308ee06b44308e6101a1125e11990a888ef1bc422ac34b05dd019e33f83c300cd0f96272860522990efe00d883487670ed440e438d89c20b0c04381630d0617fc4df865107661da4730854d0f010b0e49b82c286bf0df403c42e38a16382a161c16310c2005c30284e10ec613ba0f0c2c305c607821acc62f0ca50b0e1048861249e3d841df4163926e058c043852d0b2a0f620b1c16303bb034c0684181882e0f94204416382c603441dc8fbf02aa193c465416381a20bc40b181dd0b020d640c0867105ea08c41198b1d063e11542a18a1e830303441198bcd178a06045e582c30a62125a1acc23104662a4a0b1c1dd0b020d647e3835f02c62edc6178c6118c60bf40d084f10719058e2c0816305fa2ebc1178b2c82c711546188bb918da058c275838da7160e321afcbad045e2caa1accfc7157e2af45638ac905fa11520eec1dd05970bc406841dd81a2034c16581dd0466) (ReplayFast.packedGroup 6 0x39fc02880f71e42010c85081870202423c000805d0206427c07080d9031e0cdc1c88fe9205e001c9a280aa831f423c829909707d24aaa0c3c1b7037606fc8178f950a2e23ba021c0051cfe03dc790801120a6035c0028e7f0086061c0089053000206340028e7f01ee3c84080908f0532237a0c6c1e903ce425c19b8fe8808703dc0218f20830f004482980010cbe196c6ed8179044a3fa201ed349213500160089053030e3fa40f3806b00b60004081909f01c24d2484d84c9077603ec847803d24760abc8458221031a025c049909d205e04ac002418d80d60044829934921360eec07d908f00b6061c7f481e70206427c264803d24760634219403d80d6040c01e909e831b01ac00890532692426c1dd80fb211e040c84f84c900b60aa435c803c830f0004093816881f30044000865f0cb6376c11282628023000432f865b1bb603fc73f801101f2426406a80d909aa423c1a68f2101fe39fc081909f0b060b3a07cc0d501b21354847834d1e4203fc73f805d0206427c24a857701fe39fc000865f0cb6376c008c2250ade063a007c0010cbe196c33080d91bb60a4414a83952115001e4a980011cfe05bc7ca81210b9d000611c90a1000e39fc0c38f2101f2414c0c68103213e03ec847805b00ba0384100909b0992004485182b50a2613b43c7800100761b447ca81e5001e40ba008c103213e080484d84c9030e3c8411c90a1000e39fc07c905301f6423c02e80111e0e00042f6805b055209aa008c1871e4208e485080071cfe03e4829818d01f6423c07086bf0e221a6c008909684030e2c11c90a1000e39fc0c38f2101f2414c0c68103213e03ec847805d0aa21afc36187110f2a144c85183b3019e08041e885ec859f01742bb41878936035406c82cf20a6135484780071cfe01740c3857785323fb20c3c0071cfe08e4083d0a1031e061c083449b8206427c2468491092a42744a190988833376c34a42cf800e39fc01c823921420174081909f1e0e1aec36382cf2132160c24d42cf800e39fc11c90a10072017478386bb0d8e040c84f8495114e20f4167400781ee03fc7909053000e035e0db81bf03760a9c7ca400781ee3c84081909f01ae426424a800721360404847805d114e1b3c3ca843f0237043485140d7800e426c6ed83fb0aed001e07b8f2104724284081909f01ae42642c18103213e132407f905301ee3c8411c90a100ba046c3c987910eea1b1c41e8f950832001c22785c78a4a0a2a20cc0f71e4203fc24d905281af03fc82980f71e420174081909f01c21254022811b0f261e443ba876d0d8e26cc06b9041014e3fa427f8f95036e104a11cc2392136106479085c70bc24264081909f092a0404847805d0be2428c21f87910d8e02a22f8c0610206427c26484950bda03fc8298101211e024415486c50151109e2e284268bdb1a6c84b45e192a6171e20c823921360eec2c9c56f20a5130687786c287773c8473f8103213e132402e80e107761e4c260909909b2160e24684910a17250c84e449b81c220f416780a6883308e484d8103213e03dc07d803d0206427c11c909b09920174070841888f30e841e882a907d2255a062c0f71cfe426c02e80e1007e01ec36187950206427c264805d018910ce006909707a71a6c8514109a0a6042473f42399bb608e422d43bb80d607c402e923b021210f201ece7f04ba00f21d9c05d0206031484f43a5a61a42721c5d349213101761c5810d2146040c84f84cb071603849a4930d213242748bf846d012e123c01880211cfe45d408080f702d2414c8478f211fd202a415a805d03ce1c621c5c103213e05dc84d845f06df254c84c40ab80a202a42468491213a0ff405584330a2e3e5202fc46f08d2426402f909a86bf06bc817428ba44a3fa2081c1030c66428a084c26302fe041e9128f948207040c2b690a08207042408180fd1e42041c829828b213239fc01c846f1e0e1aec363908f01564b5c167cf95036e06ec153d19f205d0a2e9a4909b09a2042484782b5020603f4790810720a6038414580911cfe016c368873324ea1b1c01c908f04ba164c2c1428b820e414c0f281e7205e21547f4426b8f1e11e2133caa1166a04d450441c389d604ec72e4059851636246428059197a0bd430387291af6099c7268a8e80b3070c30e8d9500b2183c13583a1138e3cac6c7819b05e209bc3248d6a80b3070c13580591a462774675861d0c4a363c6ca82f1070e171c6b58487162206c423e81a107a640ea0e1c26b0742016469181c319d60e8c49c8cbc84d710a46bd826b038633ac64282a716220b3c11f426b8d3609aa167c1851af6099c89192530e7a1d3c924826f219109ae303826b0e5235ea135cd5b04d62c4427f8c8502760a9c67582cf029636e2167c13b04ce05546c78d6b09d6106c4a28f2d197a1e5c28589c723723fd46ca42a784ce3ffc39e874f059e4942135c55f04d6099c02c91a3070237b2133c267175109ae2ec860704d616cc32089dd01be070c333885d047e2c446ca84e11ad633ac6c78e8f036224aa133c05904cd09ae4ee8386838727741c386070e5235ec4ee86410b66134c2708d5b1ad6106c1b7879d0f16126c05082a704fa037a02cc1c319d60ee4145805906bd070e135828b0bb22c443058059197a32146c781a103860bac805863c84d70a2c3f785d88387))))) (q (q (q (ReplayFast.packedGroup 6 0x4423780c480230294817803901ee414c0299099008a42840088007007e1afc388834525f63c8201cc0532132011400880010ae215ac84f8101243e39fc02180391e42132c0c590a30032114c2778276814b014c0228011229605440a5403f807e3c1a041c053213201148508011000e118404184ff0ab6146c09180a51fd214942a487ad0dce045c1af40a58106156c02980450a36048c0b440838022020c79080a51fd204740a740a5808a4284029909908c214940cf40838106014c1774083800200440c58f210106427c02290a1000e02947f485250ae2414c15384b306890296041909f008a428402990990022104c73f857113b2414c06b810881070114850805321321184008800109920404074803909b239fc3c980830eea26cc7f44053808a428400880072692426c029909f078a3c84052909d015239fc2e380b28153014c05840a580a6427c9a4909b008a42848af8e7f08d2014c84f915f1cfe0ff424e8011078a3c849a4909b000e10f435f87af014a13fc7f540a5808a428400385490515014e9a4909b008a03848504043800e01148508471087a1b0c3ca86bf0e221aec36380e300221364263909d035e027c054902f211e0d140219052808b011402980a52132015c28b83fb263e3fac2ae860909850296052856d213d063e31f908e814b011400093151cfe00e426383a480a700040088ddb1e32062c30680530406427a029c0010022062c2ae8f19008a134c029851705c9014e008814a808b000498a8e7f000e426c2b6909f02ee132407780392132145c022848d09b21e4c91d9162808b00e484c80ef0022001c00083471fd63c841fe843d213a1b0c24890ee80730044003810122aa4a2c4034011800e06dc01c8f2100a6074c0e89053205e07940229099014a427c07981fb0e1e48ec8aa80111cfd029601c80a51e41011601c8f2103a6414c0e8902f03ca014c0db80450962077c0c781a7a2be39fa0c7d09b000e376c07581fb0e1e48ec8b1923908d2423c85084f30405011607b80391e42074c82981d1205e079400381b7213e03cc0fd870f2476458c03581a6807306dc0229099011239fc0c790530376427c0d38038837706ec817818f20a6022473f80452132015c6ed81cb2142145c10184af0b3610c20e5c09b01c606dc00380010396077c84d8469087a1aec35f86c70e2207ec0f49097091609d48458161211d077e2af8f872675072e6ed84ac8377063c050855f0336077a0d3d34902ed063e04481b703960824817828b0ae239fc071805b0122427c0c781870992131c1d2909a831f427c73f80e3000e1b1435c8e77087a42749868176830f07ac00386e70dee1b4490481a7055a0e9c18683830792425a067d15f213102c68af909e808b011407180e5016239fa022c001019e42840c38fe9262a01140db80071cfe21dc84f857920a6079c46f863f0532423a0c3c55f036e001c0008ddb010639fc43b939d213d0426817800708de21dc21e909f0d7e1c441a281078ae2414a067c28b0a62033c292909b008a103c05081b7000e376c083848d014e1b2c388824920a615c4457918f0979041e1848007021245b453a869f14ad033e02281b7020e1ddc36580cf014e426c084c48d0926464484e4107836e001c8c28711022e092481781cb20a5033e1f78461008a001c4d9844f2096427c06784d1213a15c485190530492237c38686c70c6e029c847848d052a37dc8454103887a038c2c3403981e6001c01c843d0d761b1c0538e77091a142a07bc0f71cfd0406000848d092a062c79040a583b2029207cc5990ac903de000931481c311942e3819e818b4c5473f40b388d246ec21e4007800e003c0838e7e8163487c82940ab8296051c091851a814b376c9ce408d8e3e39fa02ec3cb1cfe03bc6ed869500aa000425c8fc313b60a7c847825d21ca422a028c56f2141013e000808c800f001c2c9400581d20012021c4cb0e42428a008c00122d1001e0038e7f001f0004045400780d607c40844005a1ea029a000c00100ba040c070801120a606340029099001e39fc07c85510d7e1c440fd80431e420044829804f205e06e47ca8053000204840038146809f001c7e58000808700440039053000206ec7e5902e801f001c0089053000203dc790800f037606fc8178f951cde013c183400f800a4264081909f01ee3c8424a8101211e017445386cf0f2a10fc851869b0206427c07b8f21000a426445386cb0e220404847800700020044829818d0cbe196c0708ddb212e0fa41e88ae703f208940608fe902b22b52003c00521320044829805d0206427c0db8007001e040407b908f1e42421424a88a7098a1b3c3ca843f21461a6c84b83e907a233b2007c1b7000a4264000801120a6063402e810301c239fc07c86bd0aa1001e0db8005213200040089053031a197c32d866100ba040c84f80e101b2376c0038e7f01f2016c2a8887724763c8407d80c5016202cc84783952322422c84e84c7055d001e0db800521320044829805d0206427c070810101ee423c7908495114e003c36686cf0e761e5421f90a30d36425c1e882de800b00040089053031a0174081909f01c2001473f810101ee01448478f210122010c8509349213601842648187000e02247ca81db0082003c05286c508f21b4484b82b507a5001e0089053000a) (ReplayFast.packedGroup 6 0xfcc26680070002376c3b987770f0a461423f81171d22176c817909701360b84419815b07261a6447140159cfe002c0029053002a15c40bb401580223e5401d800d213a426c2668007002a427c07784c100f50056002810680173fa40029053001615c484f400b891a003484e800520a612442478f21213201541b88357036e075c817800b01de4c2c73f400b83d6134c0088f95001a427484d84cd00c200148298097000e4c2c73f8177007601ec02e81870d71002625a89bf01750016006909d000a133484d84cf0235001600a90a10012428c002805f1cfe00d400490a3002a4284002805f1cfe033c00490a3002a42840028461021a426a002c0092146002c84b81e9002a4284006909d012e00447ca8001000a39fc01d80eb007e006415c40058016425c021803d000a0acc847863f006900f600a8061213642840088f95269245fc84c894b0a0225f2002c0092146002c84b81e9001a427404b86d10e1602cc0f480111f2a001c0df8005008a18dc84740098016425c0f480152142003484e809700223e54160800921320124790804101ca001401e81a7007f016c01f403d8012426400a90a1009e00f473f404f80120dba024c009213200548508049011a01542388469213e426c1e284b103bd01260059097058207a400a90a1001a427404b80111f2a1c7c73f805b007603ac01fd1df1e0d00260059097058207a400a90a1001a427404b80111f2a001c280803f1cfe012400480b3092626e2024c00d213a025c00a90a10016425c0f482c1007e39fc0088f950e3e3c840728493236249d2021c0e5016500fe02d846f01d6477c01f400b802a4284006909d00223e54000848b2116013c84c80490a020fc40058e7f00b611bc075803f0d7648ec3b5842509263c8404c82e1214609e40f281e7205e3fa40da8125078249c2005c0111f2a0054850804f21321404006909d000e000400590a309060b84790809b092626e4088902e801700447ca804f2132012400080430916422c0f8800d213a0aec00582750136026481781db16023c8440884931019002e006909d2116177484c80111f2a376c84782131b7e22ec3978f210f0e002c24680bc809f010c0d380152142013c01ec4690079013e0088f9500760004021848b211600548508f070d761b1c0278f21037e05840c7404f8d72490c000848b2116003404c82e104ea20cc6df908e8087005485080111f2a001c84f80351cfe00ec2764035800a02ca00ac015006a15b400280b302ed00e63ff82a90e6500d62b6800700223e540218e7f007603ac03d86b9002a426c0028f21006a3fa40f3804e806b00e40028f2100aa02640cf80152136003484e84cd07e6001c0088f95008639fc01d80eb00f61ae43b884510ce6018429880970002376c02781e5031a07a48179097024a30d4170833b214610042d08035041e1a8408981150f5613d2027c099001a42742668061012e000405c86d08087013c01c400580223e540df800480734264006909d002a426c26680111f2a001c2b6909f01e6123c01c84d91cfe1e44363883d016500562b68042801b003479080a920a600447ca81bf01060012006c01500a600346ed809f1cfe01342b3843b090d027e0038083213e132403080a920a6027c0088f950002037c15680c3205e121424380310042102c05240c3812607940dc85ea817b030c11f804c81730ab406f40a98ade0032041c56d001b00340418f21002b12ac2548418801b020c7908001001a40fc05e400da07e02a484c80831e42000405d81b7001a414c0eb80b9090d00360088f95214200548178111000e3954370800c8173376c21d40a981063c840008ddb1f8647a421d8f6c802b020c790809f0002037c00a81b7035e06c400e8031025602ec05c91f10df212ac13e82c705490056054909f2142020c7908949213211ac0088f950a020124000809f01be001c0628fe9021e395436e86e524861dc43b789b3213646448c7848d084a005406481b1039a1fb482940c98bb60ab41c1828504f6422a062c09f000204940da927107823f22054c00101063c84250809f090a032401880210b2202968ed80bd025a1bfa041d0a100223e5400080a10082020c82980e5037e0014052902f22ba1ce484c8501015204fc7f440a9815206d424382850db50296041905300223e540df8005001a1b84052400d8e1e0032041d0a100223e540078e7f01c6031481781bd039e020c00240c58ae200140db8ddb035e15ac018848525fe47c2059c71f1e41029e2ad8430800b427c07480111f2a0104002909b261a427424884c709ba029a002d09f00223e5402084c90166426424a845f000902ce027909f01d200447ca8041000e39fc059843d02061b0c2488795213a4c3484d84c909bd02ce84f80071cfe21dc84c80e902ee4c341fd909d075239dc24884dc816315e485040a981ba2762052c0111f2a06e4088800721423954041400d80021ce40088f950df64c04006908f0a120b1c130400d83ca000439c80a52146001c0229097059a003484d8403231e37f42c692f2801b0794049806109a20032052c00705920b548478045212d020e8ae909880a74c3484d404581e24b12021d3492132427c003800f1cfe0e9401cd1552516154a008c0832136376c00880310242048c405401180a6426402290a10002)) (q (ReplayFast.packedGroup 6 0x3f0206dc84710fe11bc23490a681af04dc01040d5875a45fa067c0010bb10326064869f053a156c2c585310a72014c3f4873705e61ba4436857a8193000412240278c2a24542a685470f5a1dc48258026818700dc26d80c302e619aa062cffd02de3a8a01bc03704d2224a061c4db20e503061648372801b00347ec4069831201a205fc1d903a2057434a40bd8ab6473205cc231013902ce133813702722a52055c25d013902a602b8ef1028e03e476140a58e6e3a2a04ec0a9008602942ea8043140e00045078a11013a0022054c0ab142a029450380a90002283c04e85d5142102c6332823e8157029434f8017140502a60008008814b00041788008813f14cc28a409d9416014c2c787c1080a46e450683211425026e5978b3d06ea111c2dd8b2a8107036c1414005824e001203fc09d11d501ee33f855680c304ec275861280bf0c542af86652739014e000801280a30f741998e6b1d12060c0bc8e2d24ee391a01ecb6d0bfa04c40cd85b4806b3e844c8805306b63062011c48d004500967b5802480531df42fc40258cd2449c29885230a3602ac32e860311d9008601a800b800228cc0148a3900160094514803d0042285c0288405056d008633c86650b3e28ac2c782910f921e343e087d5083a28c402f82b7096e3a2c2a5802080bf19e441690b50d6e11f45128a2d1c72451c2a5878113d1014641680350c0e17545158a29146a10742c787c90f1a28c483b86d709a6183c1c3864080534724005c595006a002c515401583fa0b0a005ca33002a002400583891459002e33c800b004b175451a4015891a28e40218016801715fc2118e5f0f821f3400a8a2507721a7430780250016288a012c4e71e56236415b4015870600442bf8a230cea0bf435684e9145d002e16e89fc800f19dc0e14005864e49c2000c5d10bae005400380050f06017c03086030cce0e1c03f86410e461a5c34d82e900020e041a18c03018100060d6869b010e0de486380590002002c2be86950e52159c65884390a1e1bbc05c40158bae027c00280150f0617a403085d100b2009427886ef056e2eac1168c16804b2e6c63a822d181500565d08c11045a31f2005cd251a3a345c26b8d02800f027404d8061000e002c20b86e91f1a20a2005c5d70ba21e0c0128eab0015001e2eb80d500f500162eb800501b600ac2e88253005a183c8bf80d5003645a4014809d0136018404180511d1a1a6493883b906f2021c4998007002a277412088be81070014041860f014a438475540a5800a009600d809d0f06180c333823f05f5002e06d802b04a600b48bf80d5003645a401289dd137a22fc1368994800b02cc041809f014a175c30180a90ba201643c18061090e017c22d8387035a002c2bd80b10b4a001486c87fd058a05b410f40b1835a183c30185d100b21e0c02f80610cce443c833910d0b8623ec4df809701e602fc79d84911ada267c57c861103ea1bf2005c5d108b601643c1855f0ab6159c05f80b100161694887910d1e76444424880b9886e3582059c0a5033902c6162821e815318fc04140a5827a020a04fc7830049023604089368107180c307864100ff17442b485d7114501ee2e880610c1e1c8c730802500b2278c4d289cd09ae26f2021c04f008501863338155125d017e2b58f8680bb2f3c5958b1504662d42029c36d132101467fc839e8013125c004404f810224dc6148081126e2d041828b56809313ec78040458102185c5a3401981020062021c081126e28e41828a4880831c7c08f4035865a00d201dc6330e6e18143158640806b28e48e48035105a075201ac03b006a010451c838d146617440218a35144627f41be824105a20012021c035008228e41c68a330ba228d4511837b010e18741fb92f3043a27f4120800a8083288c41686050baa28d433a8a29006a175c4fe8265146609042bf800506ee010430786330c3a16ac15b87cf0f8612ec4418561145901068e2803f849a1cb201dc0350c6a00ec511803f0baa471451a89fd04ca090400283db06ed00fe01d8a23006a28e41c68a330ba227f4371837d146a0904002403da39228e201dc7370c0a20b427080df027a0e1c07d810513fa289c8bc831d063240142078531145e28c412c84f106561a7c5148a351472475433984470bae1ea42db8a32806b020401a8937147100d62ae866508ae00d42eb8a32806b42a450b4021945a28d45178a29073a145200ccfa106a900461758607077a19fc39b81fd25060ed4293400f864a405c47a400d8b6239aa004ca21146608b45074007869609440d64005800e00d484f80192132003c73f800520a611bc0584007806a427c005917f0042003c73f800520a6001c6ed8009087a3c8403f939c8013003484e8009003242641f880111f2a003c73f803b0d761dac2134009806a427c005917f0042006484c800d213a00046ed848d092600247904035801a427400c909907e2003c73f800701de11b424785c5221500669a4800b806a00640058ddb02d60d8c0088529214200148298f95000e0004106816b10aa38dc8e9902f08b216f422e81a10fd500d6002859280330014829856f2142002c0088ddb02d60d8c81b91290761002e84d800520a63fa4005852500a1002e84d800d213a3fa400580192096001482985710ade427c23290a0803300447ca800d213a) (q (ReplayFast.packedGroup 6 0x1268b6814b065a000c01291d30cca01248ca89531fe6095402f8053088e148448a850d07c222847a687e480bf45b44a9804700050176132804680ab01bc029404980a601bc48e83f90116068c34983e70d3616ca014c22d0fea3e9c134825b1c7e17247cf4003804a0274062800300aa01240148511239900a600180550eba00a42ad807d0a390126075800300aa028c014809d004a474c02e815900923dc43ae805f037a3c041b885de80bf05647eb914b063501768e9916d004a000c04e80a3165604d404d8b5100aa1d745a48f7102ae2d3c148834b0796014c20e8fbb12a60f3471f81f107ba0f840398f6f08ee3e9c15983ab05b501560518003013a00948e9805d02d60154595813500be026e2e98b5300a603e448b4055a3a645b401280290006028c02e816b013a056404d804907c23ff414c8f0104223a1402a8f1680933dc47f283cd037e1c7c024409b813a05645898135014101760518003005245b404e80250696474c1e5813124e615cc77880bd00ba19dc0ac80530112026c72c859f00e60374589888916460bd447f816704561cf40f8874901c60c8a06ec3cb23a645b4012809d0006028c93980290ae63bc405e805d02b204c4029809b01123964039859f0cee0d2c06e80e5167622c417a88ff044e038c2f740e5813a014c03991d3079608cc114888f01c63fbc86e925b1fee08dc7fe40dd87c2477406e40e3a2da014c051809d004a3f940f9917f0b5a110c8c18ec1057a3ff41ed900881bb3c0414c8ffc80bb474c0148025013a000c05192730ae63bc402e80bd8262174c2c4805325e6050c05e8b49162a112c5a940bd82b2037487f8f00814700a455280a3026200a454a91d3152e027401284f10d49028e0148a9523a62a5c17a80250cee000c55284f10ab6177c20793970b362a9c1d78aa90c020fd2050c4fb1ee1000e04e8029004a474c07180e500062cac4258a948007474c012802901c60394001855d0a0e02843c1805c81431e9c04e4003a3a645b4012802901c6039404e80b302960d2c40d8f5b0f2e1d240018a971532056417a90d51ee20e8405e4003804a474c8b6802901c6039404e881b0f421d1c38480b302960d2c47f8b4901d6028400180a308122c52050c0a10e3e07240f883cc81d7474c0b540e5813a02cc0a5884302d63dc2071c09d018a0092014c025013a00a4062c53b00a502f661a8005073100a62eb802880a319cc33b8b52805342ac8b6809d004a0d2c8e980e3166600a48229323186a49cc002839922522d747ad8b7e805342ac02880e301ca02f40148331018903965c18b3304662c6a062cb33013a05348148b7e805342ac07185d5170a2ccc062809d004a474c0148b7f0272037402940298662051401440e3a156039407184308137037404d83531745038e2b180e281cb01448e990ab02d61994808821b0ac6266495d86590cc212249ce8764817b474c855816b00a202f4843802f003a00c4379886f04364042062d1d303c20172028c025013a474c0f08050817b45b48e983dd040a039439191c480bf3dc4028c15900b9009602f855d004a01445ca8b370a0e08cc58f405180be1574028405f804a45b459b809d00be2e248e98b4d06962e0417a819f0272106c2a08e6680bf017c2b18025166e47347c38b1f04662e5202fc19f22da00942eb8b9523a62d342ea8b970cea0d2c04e8b37154604d447f87430f8e1cf417a858f170215842cb8311173101463049396804b17540124047879a0f84077402588b6474c0238a4301e209040288265033e009406d8089248203aa012c0470042017c8e98a4300a203c41208231150a09948b68953033e02f40128e2d08d23e62012c14b0a32009205ec6651f3e052c344842d0151014607891d3008e290c120805f13e200840cf8131027629dc02880f901ee03142ef83c501fe3c9c0de80bd206903fe8a286e305463acc50f40f9a5e645844a540c580be067c02389f10262008409d8a7700a203c48e98a43048203dc2b880c481ef474c0cf82650a4103160cf89f10262008409d8a7700a203dc06283c50bbd03de4f88131004204ec05e8a76818b04c444d8e14817b06bc8a5801d0062175c21a405192a61c7c045845b2482147c07f914b085d011e0cf80f100be474c03b80bd01ee090402389530116116c0b5924101b203fc12b887b030605cc7ec40478262067c8b691d30cca014407c91450db20954371845b072e00bc019820f036649c423b85a30d1241a427e939702023b1c72c80c50a7e39a4220810f012a0a4c023925d04e50406098817313ce41cc7218293070a181c5ea40f99d1205cc0b58e4681ef308409a8ada81d73e747cf846b1f2d02f60cf805f01d62b2407c80f123a603ac6108241033e01dc07b805f017a2ee4117800118dd02f605e814a81d7067c03b805f01d608c41168b09156e182c1e781010e52052a080ce3f0a821ca457d40eb833e03ac07cc9530e3e022c044919308b64904105801d085e3d3448e40eb833e01dc078805f23a603ac0a58e3f0a8232ac12080f784ca38b2075c55b239a000407540f181e231c2079c9530112148a078c5d704623612077c0c30c2903ae11884a281d30ccc47c40e59f7e0642071c665273a0c52070c6651f0e091c8e680e108623b0c01440e1a73a01ba06ec159088e14ec22d901524e6) (ReplayFast.packedGroup 6 0x27201dc63f0075024e34f809196c600046848231187500e604882590191004600880390d3e0204000873701221a141a0866f0e9a258c6888c3d120208cc5ee409180021a0c06481a504e1004601c808103fa0cbc00880c90d0a19bc336877b180e000411988b4807319fc1e1803904a21d342e540398786020412c874d01920d0200ac0150071023e00a82a8811b005416c4083802a1a9a03ed1570c99004e0468035004201f42eb834f06ce02045228013069645b41a783670a9602042ea8a471482027c2f2407d869e0d9c0408a48803300642a1407b92a602242ef401985e2006202fc68b0671006603d805f003216542ea860708b61a2c1e7842910a501ee303866522c901ce92586a9051d00668b6856d0032406c1c388e480330064243886500a6165421885d508b60ce438f87611ac6357c77f8d6680bf19e4490805f0fb101b63458ec680bf1a2c00140518d3e3462027c2971d91012615b82311b25006601a8018807b00840008a8d04622852012c38100cd005e39b8410802b009434f8025002e000400a803d009e24a4024867100a100f6012803d011e07541614015807a009400a80250002013c4948671009217ec00b8729135626d429a868480a30324342404f800200f40498097012a270437481fd065e183c4e8829b0b0a44842f34049804a24a41ae88b0802f00f400087fb0fae1ecc0128093012e012416185e3002a02044e280170892034c4d64049804a024c04b89c1089226ac069804901a101160a58669226d00f6473800112d608c444e4025804a00f4460803d004a000440b88d2807b013c2eb880f046608b44584025848600940278665136d00960498097008a1c14380874123721d3c2aa804f0cf21994028803d10fa259447e89a7104604ec4a3890f124a0e6c18b8f331e56139c03d914b05a60092022c0510126024402f804510fa23f438989a680bf014401e8093012221ac473871312bd011602880930122017c0e2804503ee20fa02fc85f10ea207c09c85c10a6e21e2027c9cb007a25dc02888850126024402787bb0e1207140fb885680a3028402880a100fa268c03680970122272c02f87b70f161f6c03989e110a2274c24c841d132501ce05085e300e501f603680a10122025405b85a713a6272c02f87b70fb6178c4f082811b5a08fa036c0a112a2028404187570f72272c02fc0a1009f024c04b8717137500f601e80030a96024c048805f11e220fc01a80a110ea04d4027893d00da3b2c48d405f800614c4332805f00fa20544df885e80fb000c298805f00fa028440f407d800614c402f80350272013c03e87a10e8e433c04d80a18486244204dc86700da218a03ec0030a6204e42e090cd1361017e02287050e821e6c02f813b0a0a192c274830b006a211202fc021110e23da022c09301221c4c022403d80e6017c01e89e10bc61f7403e8729135d017e03988bd045e181c46d403d9216090c02f88db013600f44428093012e024434a855b139625044d7409b8cce242c11989d280bf00f41f189af110a024c04b8091139611243dd870900bd020e411890a80fb00f4442809301221c1c02fc713121500f6028807d13c218c4328890b00be0e842af8209011e43e41a5809b12a200f404180de81371804140835880fb242c028805f0abe00044e985e30fbe1d644118951076e115c30382eb0caa1864271405191b60144485405f80be242a039c00113a5017e104928311b6014611688bc809f1f84411404984861da2022c0d7038d010e00d84be806b00d41a8804f0092010c2ea8b3c80870d2c01a8351009e012459b916d0a962cd427480530a6219dc0ac84470a5e1e943cc888720062a548558b32806b02040248043006a17545a94035808601f403980350086167c02f804901020d2c022916d0a622d0c5a58b4d00a2111c44384e90f3a1e5c3bf87a3201e14bc2c2857f02f62d545a8854f08e901f61a5886480e7017c2ce834b008645b43438250806b010c332804901020d2c01a833f152d018e302924c80bf01240408b2a80930d2c01a804907f2068c1f54049806a0124104834b010201cc1ad8045008619941a5803500920fac02f80630696238401a406386960204939916d0a961f9c6e4917f1966018a02fc0fb017d01261a580810092017c039c16b02e1017e021834b0ade45b2024c043069645b42a5814a806b020401a40478a42096c12f861506d62452014c00320d500962d488e28013002446687f5045e02ca001c389000600948e9802910c2157c1048315048e05ac0238f3101fa037c2ea82e701d2116c2a6404780a600a42af832d1b9245fc0704029a3a605ac2ea845b22da052c1968003004a0d2c8e98047042a012402f853b00ba3dc438f891d034605643498c27055600a202fcc511a761e9c651405d80ee14ec71f4049842a00840298a73148e29f417a841b0a66399a023d16d02960cb4001802523a601242699241008e01740298073088e103c7f9805f08e6095412089ef1f323a0c7918407037e0f8482a405da2da052c02492410006474c02e4073a482134c1968003004a474c029844700be090413280da808f45b492084d302960cb4001802523a603f41e280bb003e09540238053088e036c120805f947e20dc5204049865a000c01291d300921c7c02a871f1fe60d1c12a80fb0a99)))) (q (q (ReplayFast.packedGroup 6 0x175417883870ab2116c029801b22d201ba011c567006900563038015004e006200ac0230d260a947b9808f1ee6008c349855b054a00dc2ea800322da03644808fc50cf20ddc0f784050029023e06f848b212100de2b38023804600dc04a80530e3e152c2eb84310baa116c2b6805e806f01ac01b407d81b6185412d853c806f3dcc001803701fa037c0018679014900de9d0857a804f1a4c155400b8c2a153401380c3006e27c409d800a801b02b403e823d03fe00341eb824b08d2385a046c0ad00fa08f40ff90831fc205f473a4073867a029c2bd404380860234315833c802b0054039408d802a02a2043c01505a5021600a83688107005425b4081802a18c203dc01511c501de00a88ae80eb0054111406d802a0892035c015047d018e00a85f680bb00540aa405b802a4472028c01522a100fe00a89be806b005422b40238c1a006600a86948023004400c803518ed006600c80228023008c00c8010806b175c01140118046175c01a8c0d004602c400840358046175c1168b9c80470044031808f00723dac0288063002200e4198808f20c21a7c0314021802a3fea008c011004200f402d80110042006401e40218042004434f8a5c8023014c01f801100023634040806a8023004434f802100023462008c545019a01740358135006a00840b18011100a1fec40187c30e061cfc11986b302660be411a802301a201b40fb82f117bd01b60cb8199032601b420a808280db1b2437d87e3038207ac0d5406b807e008461f869f18f9017601f802109022ba201fc03f0bae0064585403f8bae01d4035803f0ab601b40798135003235fc02e8b9c80eb01d4035803f0ab603cc0218573244a006439b80010baa0bcc06f8d7f01aa2e74129857b020a153203ac03f004241aa035c14b00da04d401f85d700ea01dc0358541003235d203ac5d7029601b409a803f17162e742a084211f76150c178843080d738fc38f919307f2247411d801d1e9900fe036802100d600fc0fb8b670462175c68c403f80da2a94118803e80d700d42a5814b00da021c3458f850af201ac719930b22ea01d40a0406b80d63d0c9a4873480db00845658c3f03ee31b4036854b18c6221c3d086f5011a0242036cc6d004230fc56581f7167201dc0368c6301224224443406d80f640dc59c807718da14ec2ad80f301aa01b422385d518f101ee636853b004230fc56581f718460564042854b00f5021601a8c63094a3904443407b98da14ec010803516720ddc03b808500f63aba048c03518c612942a0819880430084047c09700c5023603b8b3880430cd40104085829601dc0658084810f04d409c8afc810b38cc08c895324820502031cc7d00020212010c0970002018c01080859b1a02061188ba080c7008404b8c7c8043000c29880530a96018c5658c230042318c63684a5110e056401a87a116721bd40ca40638006152c029853100c632d45838d6f15060bd401a85d70f6a10846bf406380c6175c05c8a8880c7018c3d385d7196e08c45a740638006152c029853115fa32b453c84a5006a0564222874517161acc0ca405b8bae2a2201fc5d7161500ee0ee8038802b021c00a80a30cce1994347871f055602ba00ac0bd002a36a401d8da300a600fc6d0845f0ada369a01fc0150cce19a422a803f02d2365a01fc081002a00fc05186670cca19a43478090807f167c33386690862028c6ce868f0962129c3208da71b4a188c2dc80b7098e366c04681e7069a366200ac015007e00ec9a48e048077028c347856d007500fe00a803f09c2028201fc0a30d1e00ee0868640802b014c3338669002a10c405f805b00a6199c3348431007500560298015017e00fc02dc46d08c615b4704403f80a600ee05f856d0175005600a8e0b0ada028c34786411bce19a43338691077e15bc6ea803b1c0e0ff42538871021636c46de82e1037e09a4059403b8ade375470480a30d1e19046f380ed091a016c26391770f1e023c34d8dfa802b199c33484550d1e1a441df80530146119c01d84e10ade018c6ec803f057e383401983ed099a00540ba81691b9500566ec80a31bd61f4c246805b04d248e400a86b90d8237fc3b3873b05c20b5423f8149016a176c1448de4807f37640518deb0cce19a41fe84a710e236d40858dc105c205fc0df80851bfd00ee70786330c9e00fc01d88c8817f0b8c23784691c0102f63328669076102ee7008e0308ce368205bc0a30fa603d46ce409185560242059c0a31bce37ec6ea91871b61028e33386650cd2061404840a18cce1994334809f80720e3a048c039015d021e33480388103199c33285d88073020404b8001010e004440087db013e1a7c01c8e611d1a25cc49a896d118e256c85a89668073025c04080870022027c34f809110061e7c3fc91b90e6e157c341830f01be00e42e6850301260c4c04b8cfe813f1cdc37540878d060284043409387ca096419580ce8103025c04980010596025c040869f15d62abc1198ac081031a7c04f80110ff61e6404080970072173418f80d70a09028629680ce813f00040b18081012e1a7c0488c9318822bac68c813b10624142040c0970102058c000815e813700040b24087812e021a027cec9009e0a4c79740978002025c10b83d90cfa025c310874d077220a401f80d0812f0cbc1ec403f807e1a7204ac013006a) (ReplayFast.packedGroup 5 0xec198869f0fed0016004803d190200145878135001634840fb836100223dbc0128ce8801300f46408005161e002c6908cbb1b0e0564062844c800b003467480050012002c007801706fd003e0068ce9000a00842438d87120a00f4005836100ce32ec0b584f8801300340048ce8801b01ac4ea800d001e32ec01e8c811b0e1e9c0698d78801f1cdc04980de801b002c6098c8105ee0e0c69089d5001a19fc0418737083e121c6c985f5120a0c3c491905f0f760f543ac8e9e801b32ec6c3800b1a420e8c6098383007a320400783251b261d2c03a87510cae0a82005c4f70302002c24f86b50bb1002e6c980350bb6026c20b86af00f600bc01984fc80132754178842900d6012c0088d691af2026c6c984eb073624043a6869d00b2183c37740058bf600fa001c00300a60864002800b0036000c2a5917f1b924c5c22d8009001615bc34585bf02e202aa004c00b000a08640018053012a017c004802d22fd002606080df01f6002c00280030ade0864029854b00be45fc0188dc9004e076c001854b000a002c10c805300be45fc6e4845b002a1a2c2e980091339002e899800b0182447a005c0030e3e00142b3856f0432014c2a580150d16046400580950116464c044804f01b2007c0a08041051201c4004400b80061a2c00282190a9600540058053012a022404e8b13163a04e40a0400b80061c7c002856f0432014c2a580150026464c0448141003a1fd401381da800b000c196854b05ad000e0148003269245b40018679001604a40b4806d000a00742cc80508017005401591c50c6a000c4a9800d008a00dc021855d0ab615a48f4886902961a0c0858023008e002a022c00d0056471400189530abe010c2b88635040e008c0238574804747142dc8022808700ac23d400d805647148b6800312a6103c00a80110cf2027401b83cd00ae0ffc04380c7069207b432f830306020bfc022871d050e06dc2af857b09a6311431b8053210a08f40468063163e2c9c032800c806f00ac2b58fb6805745b419483c70006254c00a80530bae00dc039802b2196011a01bc4e10ab20bca015d16d013a19e400a800326460f1c19483c30d36175c0298953061a01cc865834d11ca00ac20f853b047a2c7a015c95300a6148404e887300fe0ac42d7802b069a039c0d4402b80860f32011c42b049e2312001c053004645b400183770e6e175422d8055123e18fc27291c501be01a40158099241a01fc03e888b1c3611a423782991e89008e08c83f92482008a013cf4d03c606ba011d3610af60cf47a6855f002a01340298089081a175c1fa401b812a017a00ac01505da0054011863f0bae)) (q (ReplayFast.packedGroup 3 0x4e0088003001e006400080050d6e005c118801280331ca400180010c0e00a2005c48d0032026c0054019800200a2005c04b034a002c454400985e2181c00492830ad60062004c0010852027c004841705d6181c320860f0002001413787bf001e186c2ec40099242139429582eb0c0e1394152837d091601e2002c009000900ae004805880530024057402780123582012c0091951008e0048bf68043002462f401f8012359200ec0091a05006e0048af8802f002463540158012336a009c0091721003e000800900922eaa006c67f07861d3417f83990002452c04281ae8017180413f861f07bd002604b80010072) (q (ReplayFast.packedGroup 2 0x841b2801d0036007c214802700c2001c00a800d0049005e00b82f100060004002801700120694097802b0afe020400580110042007c025801d00360094278801505ea43040d083a31185005e03b80030016004e0008005004208cc011400b8006123404d80130bf61874005828d02a60f7c00483b900b5) (ReplayFast.packedGroup 0 0x2e80030016004c0018001000a005c007858100160044004806b00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32524 : (runProg 6 (evenMask 217) (s32524,get4 s32524 0) p32524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h18 h64 h76 h84 h90 h94 h100 h111 h112 h116 h120 h127
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s32524 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,Z7251,(R u1 Z4 1)⟩,⟨(R Z783 u48 48),(R (R Z4754 u76 76) u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1695 65),Z5275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2807 126),Z6602,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z166,Z4100,Z7469,Z166⟩,⟨Z1058,(R Z4866 u76 76),Z1058,Z1058⟩,⟨Z1897,(R Z5406 u90 90),Z1897,Z1897⟩,⟨(R u121 Z3059 121),Z6810,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4291 u90 90),Z7740,(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z5016,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z5602,Z2151,Z2151⟩,⟨Z3451,Z6913,Z3451,Z3451⟩⟩,⟨⟨Z558,(R Z4476 u100 100),Z558,Z558⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5139 u84 84) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R (R Z5791 u107 107) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z7069,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3976 u76 76),Z7297,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4778 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R (R Z5318 u90 90) u107 107),Z1726,Z1726⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6726,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z247,(R (R Z4142 u84 84) u100 100),Z7593,Z247⟩,⟨Z1118,(R Z4911 u84 84),Z1118,Z1118⟩,⟨Z1954,(R Z5448 u100 100),Z1954,Z1954⟩,⟨Z3317,Z6834,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R Z4336 u107 107),Z7776,(R u65 Z421 65)⟩,⟨Z1364,(R (R Z5065 u84 84) u109 109),Z1364,Z1364⟩,⟨Z2187,Z5641,Z2187,Z2187⟩,⟨Z3505,Z6961,Z3505,Z3505⟩⟩,⟨⟨Z609,Z4546,Z609,Z609⟩,⟨Z1553,(R (R Z5170 u84 84) u109 109),Z1553,Z1553⟩,⟨Z2625,Z5998,Z2625,Z2625⟩,⟨Z3715,Z7112,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u76 76),Z7358,(R u1 Z40 1)⟩,⟨Z926,(R Z4803 u76 76),Z926,Z926⟩,⟨Z1768,(R Z5346 u90 90),Z1768,Z1768⟩,⟨(R (R u120 Z2928 120) u128 128),Z6747,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z298,(R Z4191 u90 90),Z7637,Z298⟩,⟨(R u7 Z1149 7),(R Z4939 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1974,(R Z5509 u100 100),Z1974,Z1974⟩,⟨Z3357,Z6862,Z3357,Z3357⟩⟩,⟨⟨Z464,(R Z4386 u107 107),Z7833,Z464⟩,⟨Z1389,(R (R Z5086 u84 84) u90 90),Z1389,Z1389⟩,⟨Z2257,(R (R (R Z5672 u100 100) u107 107) u109 109),Z2257,Z2257⟩,⟨Z3566,Z7000,Z3566,Z3566⟩⟩,⟨⟨(R Z673 u30 30),(R Z4627 u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1590,(R Z5204 u90 90),Z1590,Z1590⟩,⟨Z2651,Z6150,Z2651,Z2651⟩,⟨Z3775,Z7154,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4060 u90 90),Z7437,(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,(R Z4834 u76 76),Z975,Z975⟩,⟨Z1820,(R (R Z5373 u90 90) u107 107),Z1820,Z1820⟩,⟨(R u121 Z2963 121),Z6770,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4256 u90 90),Z7698,Z334⟩,⟨(R Z1207 u56 56),(R Z4979 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z5553 u107 107),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3415,Z6891,Z3415,Z3415⟩⟩,⟨⟨Z515,(R Z4434 u107 107),Z515,Z515⟩,⟨Z1405,(R Z5116 u84 84),Z1405,Z1405⟩,⟨(R u126 Z2391 126),Z5715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,Z7041,Z3610,Z3610⟩⟩,⟨⟨(R Z703 u94 94),Z4715,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1649,Z5241,Z1649,Z1649⟩,⟨(R (R Z2741 u54 54) u61 61),Z6430,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3818,Z7195,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,Z7261,(R u1 Z9 1)⟩,⟨(R u112 Z800 112),(R (R Z4758 u76 76) u84 84),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1703 65),(R Z5281 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),Z6634,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4123 u84 84),Z7479,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1072,(R (R Z4877 u76 76) u109 109),Z1072,Z1072⟩,⟨(R Z1922 u109 109),(R Z5431 u100 100),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u116 Z3106 116),Z6814,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4306 u90 90),Z7744,(R u71 Z370 71)⟩,⟨(R u18 Z1302 18),(R Z5023 u107 107),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5611,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3458,Z6924,Z3458,Z3458⟩⟩,⟨⟨Z562,(R (R Z4484 u100 100) u109 109),Z562,Z562⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5148 u84 84) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R Z5809 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3672,Z7074,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3984 u76 76),Z7301,(R u65 Z28 65)⟩,⟨(R u18 Z871 18),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u18 Z871 18),(R u18 Z871 18)⟩,⟨Z1743,(R Z5325 u90 90),Z1743,Z1743⟩,⟨(R u127 Z2866 127),Z6732,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z270,(R Z4148 u84 84),Z7606,Z270⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4917 u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1959,Z5462,Z1959,Z1959⟩,⟨Z3322,Z6841,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),Z4347,Z7783,(R u65 Z428 65)⟩,⟨Z1372,(R Z5071 u84 84),Z1372,Z1372⟩,⟨Z2209,(R (R Z5654 u100 100) u107 107),Z2209,Z2209⟩,⟨Z3521,Z6972,Z3521,Z3521⟩⟩,⟨⟨Z621,(R Z4560 u109 109),Z621,Z621⟩,⟨Z1565,(R Z5185 u84 84),Z1565,Z1565⟩,⟨(R Z2634 u52 52),Z6014,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3721,Z7129,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4018 u76 76) u109 109),Z7378,(R u1 Z44 1)⟩,⟨Z940,(R Z4811 u76 76),Z940,Z940⟩,⟨Z1777,(R (R Z5353 u90 90) u100 100),Z1777,Z1777⟩,⟨(R u57 Z2945 57),Z6752,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4206 u100 100),Z7648,(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z4943 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z5521 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,Z6868,Z3375,Z3375⟩⟩,⟨⟨(R Z488 u76 76),Z4400,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1393,(R Z5091 u84 84),Z1393,Z1393⟩,⟨(R Z2264 u48 48),(R (R Z5678 u100 100) u107 107),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3572,Z7012,Z3572,Z3572⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4642 u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1600 u79 79),(R Z5210 u100 100),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2657,Z6210,Z2657,Z2657⟩,⟨Z3782,Z7163,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4068,Z7447,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u18 Z982 18),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1827,(R Z5378 u90 90),Z1827,Z1827⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6775,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4264 u90 90),Z7706,(R u7 Z338 7)⟩,⟨Z1222,(R Z4983 u109 109),Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z5575,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3424,Z6895,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4446,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1409,(R Z5121 u84 84),Z1409,Z1409⟩,⟨(R u112 (R u111 Z2482 111) 112),Z5741,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3627,Z7045,Z3627,Z3627⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4735 u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1657 u128 128),(R (R Z5249 u100 100) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2757,Z6510,Z2757,Z2757⟩,⟨Z3830,Z7217,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3898,Z7268,(R u1 Z15 1)⟩,⟨(R u18 (R u1 Z814 1) 18),(R (R Z4763 u76 76) u84 84),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1713,(R Z5290 u109 109),Z1713,Z1713⟩,⟨Z2838,Z6686,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4128 u84 84) u90 90),Z7581,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z4899 u76 76),Z1076,Z1076⟩,⟨Z1928,(R Z5435 u109 109),Z1928,Z1928⟩,⟨(R u126 Z3205 126),Z6821,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4318,Z7750,(R u1 Z392 1)⟩,⟨Z1347,Z5049,Z1347,Z1347⟩,⟨Z2169,(R Z5619 u107 107),Z2169,Z2169⟩,⟨Z3472,Z6928,Z3472,Z3472⟩⟩,⟨⟨Z567,(R Z4506 u100 100),Z567,Z567⟩,⟨Z1485,(R Z5155 u84 84),Z1485,Z1485⟩,⟨(R u121 Z2550 121),Z5855,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,Z7078,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3992 u76 76),Z7325,(R u65 Z32 65)⟩,⟨(R u18 Z879 18),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z1759 u100 100),(R (R Z5331 u90 90) u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 Z2908 120),Z6737,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z287,(R Z4167 u84 84),Z7613,Z287⟩,⟨(R u7 Z1135 7),(R Z4925 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5469,Z1963,Z1963⟩,⟨Z3328,Z6847,Z3328,Z3328⟩⟩,⟨⟨Z440,Z4362,Z7804,Z440⟩,⟨Z1376,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1376,Z1376⟩,⟨Z2242,(R Z5659 u100 100),Z2242,Z2242⟩,⟨Z3531,Z6983,Z3531,Z3531⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z4591 u107 107) u109 109),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1578 u63 63),(R Z5195 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 Z2642 116),Z6074,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3733,Z7139,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4030 u76 76),Z7387,(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4821 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,(R (R Z5358 u90 90) u100 100),Z1788,Z1788⟩,⟨(R u121 Z2951 121),Z6756,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4224 u109 109),Z7668,(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z4948 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z5526 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3382,Z6874,Z3382,Z3382⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4415,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1397,(R Z5096 u84 84),Z1397,Z1397⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5685 u100 100) u109 109),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3591,Z7022,Z3591,Z3591⟩⟩,⟨⟨Z683,Z4679,Z683,Z683⟩,⟨Z1614,Z5220,Z1614,Z1614⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6270,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3789,Z7178,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z158,Z4078,Z7454,Z158⟩,⟨Z1032,(R Z4849 u76 76),Z1032,Z1032⟩,⟨Z1836,(R (R Z5385 u90 90) u107 107),Z1836,Z1836⟩,⟨(R u57 Z3022 57),Z6784,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4275 u90 90),Z7713,(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z4996 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),(R (R Z5589 u100 100) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3433,Z6901,Z3433,Z3433⟩⟩,⟨⟨Z549,Z4451,Z549,Z549⟩,⟨Z1413,(R (R Z5128 u84 84) u100 100),Z1413,Z1413⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z5757 u107 107),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3642,Z7049,Z3642,Z3642⟩⟩,⟨⟨Z758,(R (R Z4742 u76 76) u107 107),Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5254 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2766 u125 125),Z6542,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3839,Z7227,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,Z7279,(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R Z4771 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1720,(R Z5314 u90 90),Z1720,Z1720⟩,⟨(R Z2851 u63 63),Z6719,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4136 u84 84),Z7589,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u18 Z1088 18),(R Z4907 u84 84),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5443 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z6829,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4328,Z7758,(R u1 Z401 1)⟩,⟨Z1358,(R (R Z5061 u84 84) u100 100),Z1358,Z1358⟩,⟨Z2180,(R Z5626 u109 109),Z2180,Z2180⟩,⟨Z3498,Z6939,Z3498,Z3498⟩⟩,⟨⟨Z572,(R Z4524 u109 109),Z572,Z572⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5161 u84 84) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u116 Z2589 116),Z5970,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3708,Z7100,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4004 u76 76) u100 100),Z7337,(R u1 Z36 1)⟩,⟨(R u18 Z887 18),(R (R Z4797 u76 76) u90 90),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1763,(R Z5341 u90 90),Z1763,Z1763⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6741,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z294,(R Z4176 u84 84),Z7622,Z294⟩,⟨(R u7 Z1143 7),Z4931,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,(R Z5486 u109 109),Z1969,Z1969⟩,⟨Z3351,Z6856,Z3351,Z3351⟩⟩,⟨⟨Z456,(R Z4376 u100 100),Z7819,Z456⟩,⟨Z1384,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1384,Z1384⟩,⟨Z2250,(R Z5666 u100 100),Z2250,Z2250⟩,⟨Z3548,Z6993,Z3548,Z3548⟩⟩,⟨⟨Z653,(R Z4614 u107 107),Z653,Z653⟩,⟨(R u127 Z1583 127),(R (R Z5199 u90 90) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u116 Z2646 116),Z6134,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3739,Z7146,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R Z4044 u76 76),Z7418,Z88⟩,⟨Z969,(R Z4828 u76 76),Z969,Z969⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5367 u90 90),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2956 121),Z6760,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4246,Z7689,(R u71 Z321 71)⟩,⟨Z1194,Z4955,Z1194,Z1194⟩,⟨(R Z2052 u48 48),Z5536,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3388,Z6886,Z3388,Z3388⟩⟩,⟨⟨Z503,(R Z4424 u100 100),Z503,Z503⟩,⟨Z1401,(R Z5102 u84 84),Z1401,Z1401⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5698 u100 100),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3596,Z7033,Z3596,Z3596⟩⟩,⟨⟨Z696,Z4702,Z696,Z696⟩,⟨(R u64 Z1626 64),Z5236,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6330,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3805,Z7189,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z162,(R Z4087 u107 107),Z7462,Z162⟩,⟨Z1048,(R (R Z4860 u76 76) u109 109),Z1048,Z1048⟩,⟨Z1873,(R (R Z5392 u90 90) u109 109),Z1873,Z1873⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6788,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4280 u90 90) u107 107),Z7722,(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),Z5010,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z5594 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z6909,Z3443,Z3443⟩⟩,⟨⟨Z553,(R Z4470 u100 100),Z553,Z553⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5133 u84 84) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 Z2498 112),Z5777,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3649,Z7061,Z3649,Z3649⟩⟩,⟨⟨Z779,(R Z4749 u76 76),Z779,Z779⟩,⟨Z1680,(R Z5268 u107 107),Z1680,Z1680⟩,⟨(R Z2771 u125 125),Z6566,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3858,Z7241,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7252,(R u1 Z5 1)⟩,⟨(R Z784 u48 48),(R (R Z4755 u76 76) u84 84),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u65 Z1698 65),(R (R Z5277 u107 107) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6610,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4108,Z7470,(R (R Z188 u76 76) u84 84)⟩,⟨Z1060,(R (R (R Z4868 u76 76) u107 107) u109 109),Z1060,Z1060⟩,⟨Z1903,(R Z5408 u90 90),Z1903,Z1903⟩,⟨Z3071,Z6811,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R Z4292 u90 90),Z7741,(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),Z5017,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5606,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3452,Z6919,Z3452,Z3452⟩⟩,⟨⟨Z559,(R (R Z4478 u100 100) u107 107),Z559,Z559⟩,⟨Z1447,(R Z5142 u84 84),Z1447,Z1447⟩,⟨(R u57 Z2515 57),(R (R Z5794 u107 107) u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,Z7071,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u76 76) u84 84),Z7298,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R Z4784 u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R (R Z5319 u90 90) u109 109),Z1729,Z1729⟩,⟨(R u120 Z2858 120),Z6727,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z267,(R (R Z4143 u84 84) u100 100),Z7596,Z267⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4912 u84 84) u107 107),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1955,(R Z5449 u100 100),Z1955,Z1955⟩,⟨Z3318,Z6835,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z4338 u109 109),Z7777,(R u65 Z422 65)⟩,⟨Z1365,(R Z5067 u84 84),Z1365,Z1365⟩,⟨Z2188,Z5645,Z2188,Z2188⟩,⟨Z3506,Z6964,Z3506,Z3506⟩⟩,⟨⟨Z611,Z4547,Z611,Z611⟩,⟨Z1554,(R Z5178 u84 84),Z1554,Z1554⟩,⟨Z2629,Z6002,Z2629,Z2629⟩,⟨Z3716,Z7114,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4014 u76 76) u107 107),Z7364,(R u18 (R u1 Z41 1) 18)⟩,⟨Z928,(R (R Z4804 u76 76) u107 107),Z928,Z928⟩,⟨Z1770,(R Z5348 u90 90),Z1770,Z1770⟩,⟨(R u57 Z2939 57),Z6748,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4196,Z7639,(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R (R Z4940 u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,Z5511,Z1975,Z1975⟩,⟨Z3359,Z6863,Z3359,Z3359⟩⟩,⟨⟨Z473,(R Z4388 u107 107),Z473,Z473⟩,⟨Z1390,(R Z5088 u84 84),Z1390,Z1390⟩,⟨Z2258,(R (R Z5674 u100 100) u107 107),Z2258,Z2258⟩,⟨Z3568,Z7003,Z3568,Z3568⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4631 u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R Z5206 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2652,Z6194,Z2652,Z2652⟩,⟨Z3776,Z7158,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,Z7438,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R Z4836 u76 76),Z976,Z976⟩,⟨Z1822,(R (R Z5374 u90 90) u109 109),Z1822,Z1822⟩,⟨(R (R u121 Z2964 121) u125 125),Z6772,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4260 u90 90),Z7699,(R u7 Z335 7)⟩,⟨Z1210,Z4980,Z1210,Z1210⟩,⟨(R u120 Z2072 120),(R Z5560 u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3417,Z6892,Z3417,Z3417⟩⟩,⟨⟨Z518,(R Z4436 u107 107),Z518,Z518⟩,⟨Z1406,(R Z5117 u84 84),Z1406,Z1406⟩,⟨(R u126 Z2393 126),(R (R Z5717 u107 107) u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3611,Z7042,Z3611,Z3611⟩⟩,⟨⟨(R Z704 u94 94),Z4716,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5243,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6470,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3823,Z7196,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7265,(R u1 Z12 1)⟩,⟨(R u112 Z804 112),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1704 65),(R Z5283 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z6638,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4124 u84 84),Z7568,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1073,(R (R Z4881 u76 76) u109 109),Z1073,Z1073⟩,⟨(R (R Z1923 u103 103) u109 109),Z5432,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u116 Z3117 116),Z6817,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z386,(R Z4307 u90 90),Z7747,Z386⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5030 u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5612,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3469,Z6925,Z3469,Z3469⟩⟩,⟨⟨Z563,(R Z4490 u100 100),Z563,Z563⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5149 u84 84) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z5812 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,Z7075,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3986 u76 76) u90 90),Z7302,(R u65 Z29 65)⟩,⟨(R u18 Z873 18),(R (R Z4788 u76 76) u90 90),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨Z1746,(R Z5327 u90 90),Z1746,Z1746⟩,⟨(R u127 Z2869 127),Z6733,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z271,(R (R Z4154 u84 84) u107 107),Z7607,Z271⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4921 u90 90),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1960,(R Z5464 u107 107),Z1960,Z1960⟩,⟨Z3323,Z6842,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),Z4348,Z7798,(R u65 Z430 65)⟩,⟨Z1373,(R (R Z5073 u84 84) u90 90),Z1373,Z1373⟩,⟨(R Z2210 u47 47),(R (R Z5655 u100 100) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3522,Z6976,Z3522,Z3522⟩⟩,⟨⟨Z625,Z4567,Z625,Z625⟩,⟨Z1574,(R Z5188 u84 84),Z1574,Z1574⟩,⟨(R Z2635 u52 52),Z6030,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3722,Z7130,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4020 u76 76) u109 109),Z7379,(R u18 (R u1 Z45 1) 18)⟩,⟨Z942,(R (R Z4814 u76 76) u100 100),Z942,Z942⟩,⟨Z1779,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1779,Z1779⟩,⟨(R u57 Z2947 57),Z6753,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4211,Z7654,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R Z4944 u90 90) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),(R Z5522 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3376,Z6869,Z3376,Z3376⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4404,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1394,(R Z5092 u84 84),Z1394,Z1394⟩,⟨(R u112 Z2280 112),(R (R Z5681 u100 100) u109 109),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3574,Z7016,Z3574,Z3574⟩⟩,⟨⟨Z679,(R Z4643 u109 109),Z679,Z679⟩,⟨Z1606,Z5212,Z1606,Z1606⟩,⟨Z2658,Z6214,Z2658,Z2658⟩,⟨Z3783,Z7166,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,Z4071,Z7448,Z141⟩,⟨(R u18 Z984 18),(R (R Z4843 u76 76) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1829,(R Z5380 u90 90),Z1829,Z1829⟩,⟨Z3018,Z6780,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4266 u90 90) u100 100),Z7707,(R u7 Z339 7)⟩,⟨(R u120 Z1223 120),Z4985,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2089 57),Z5579,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z6896,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4447,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1410,(R Z5123 u84 84),Z1410,Z1410⟩,⟨(R u112 (R u111 Z2484 111) 112),Z5745,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3633,Z7046,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z716 7),(R Z4736 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5250 u100 100) u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2758,Z6514,Z2758,Z2758⟩,⟨Z3833,Z7220,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),Z7273,(R u1 Z16 1)⟩,⟨(R u18 (R u1 Z817 1) 18),(R (R Z4764 u76 76) u84 84),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1714,Z5301,Z1714,Z1714⟩,⟨(R Z2848 u56 56),Z6713,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4130 u84 84),Z7582,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u18 Z1077 18),(R Z4904 u84 84),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1931,Z5437,Z1931,Z1931⟩,⟨(R u126 Z3207 126),Z6822,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4322 u100 100),Z7753,(R u1 Z395 1)⟩,⟨Z1349,(R (R Z5057 u84 84) u90 90),Z1349,Z1349⟩,⟨Z2171,(R Z5620 u107 107),Z2171,Z2171⟩,⟨Z3488,Z6933,Z3488,Z3488⟩⟩,⟨⟨Z569,(R Z4507 u100 100),Z569,Z569⟩,⟨Z1487,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1487,Z1487⟩,⟨Z2556,Z5858,Z2556,Z2556⟩,⟨Z3691,Z7096,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3996 u76 76),Z7326,(R u65 Z33 65)⟩,⟨(R u18 Z882 18),(R (R Z4793 u76 76) u90 90),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R Z1760 u100 100),(R Z5334 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6738,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z288,(R Z4168 u84 84),Z7614,Z288⟩,⟨(R u7 Z1137 7),Z4926,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z5471,Z1965,Z1965⟩,⟨Z3337,Z6849,Z3337,Z3337⟩⟩,⟨⟨Z446,Z4364,Z7808,Z446⟩,⟨Z1377,(R (R Z5077 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2244,(R Z5661 u100 100),Z2244,Z2244⟩,⟨Z3545,Z6986,Z3545,Z3545⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4592 u107 107) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1579 u63 63),(R (R Z5196 u90 90) u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2643 116),Z6078,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3735,Z7140,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4036 u76 76),Z7413,(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z4822 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,(R (R Z5359 u90 90) u100 100),Z1790,Z1790⟩,⟨(R u121 Z2952 121),Z6757,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4231,Z7673,(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z4950 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R Z5527 u100 100),Z2030,Z2030⟩,⟨Z3384,Z6880,Z3384,Z3384⟩⟩,⟨⟨Z493,Z4416,Z493,Z493⟩,⟨Z1398,(R Z5097 u84 84),Z1398,Z1398⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5693 u100 100),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3593,Z7023,Z3593,Z3593⟩⟩,⟨⟨Z689,Z4687,Z689,Z689⟩,⟨(R u64 Z1615 64),(R Z5223 u100 100),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2694 116),Z6310,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3792,Z7179,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z159,Z4080,Z7455,Z159⟩,⟨Z1044,(R Z4854 u76 76),Z1044,Z1044⟩,⟨(R Z1839 u52 52),(R (R Z5386 u90 90) u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3032 57),Z6785,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4276 u90 90),Z7714,(R u7 Z343 7)⟩,⟨Z1235,(R Z4997 u100 100),Z1235,Z1235⟩,⟨(R u57 Z2097 57),(R (R Z5590 u100 100) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3437,Z6905,Z3437,Z3437⟩⟩,⟨⟨Z550,Z4456,Z550,Z550⟩,⟨Z1414,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1414,Z1414⟩,⟨(R u112 Z2491 112),(R Z5759 u107 107),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3644,Z7055,Z3644,Z3644⟩⟩,⟨⟨Z759,(R Z4745 u76 76),Z759,Z759⟩,⟨(R u1 Z1672 1),(R Z5256 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2767 u125 125),Z6546,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3840,Z7228,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3967,Z7282,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z4772 u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R (R Z5315 u90 90) u100 100),Z1723,Z1723⟩,⟨(R u120 Z2852 120),Z6720,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4138 u84 84),Z7590,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4908 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5444 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z6831,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4331,Z7759,(R u1 Z402 1)⟩,⟨Z1359,(R Z5062 u84 84),Z1359,Z1359⟩,⟨Z2183,(R Z5628 u109 109),Z2183,Z2183⟩,⟨Z3500,Z6940,Z3500,Z3500⟩⟩,⟨⟨Z599,Z4531,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5163 u84 84) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u116 Z2598 116),Z5978,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3710,Z7101,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4006 u76 76),Z7347,(R u1 Z37 1)⟩,⟨(R u18 Z888 18),(R Z4800 u76 76),(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R Z1764 u100 100),(R Z5342 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6742,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z295,(R Z4182 u84 84),Z7623,Z295⟩,⟨(R u7 Z1145 7),Z4933,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1971,Z5497,Z1971,Z1971⟩,⟨Z3352,Z6857,Z3352,Z3352⟩⟩,⟨⟨Z459,Z4378,Z7822,Z459⟩,⟨Z1386,(R (R Z5082 u84 84) u90 90),Z1386,Z1386⟩,⟨Z2251,(R Z5667 u100 100),Z2251,Z2251⟩,⟨Z3550,Z6994,Z3550,Z3550⟩⟩,⟨⟨Z654,(R Z4615 u107 107),Z654,Z654⟩,⟨Z1584,(R (R Z5200 u90 90) u109 109),Z1584,Z1584⟩,⟨(R u116 Z2647 116),Z6138,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3741,Z7148,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4052 u84 84),Z7419,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u18 Z971 18),(R (R Z4829 u76 76) u107 107),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5368 u90 90),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2957 121),Z6764,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4247,Z7691,(R u71 Z325 71)⟩,⟨Z1203,(R Z4957 u107 107),Z1203,Z1203⟩,⟨(R Z2053 u56 56),Z5540,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3390,Z6888,Z3390,Z3390⟩⟩,⟨⟨Z506,Z4428,Z506,Z506⟩,⟨Z1402,(R (R Z5103 u84 84) u100 100),Z1402,Z1402⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z5700 u100 100),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3606,Z7037,Z3606,Z3606⟩⟩,⟨⟨(R Z699 u94 94),Z4703,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1637,Z5237,Z1637,Z1637⟩,⟨Z2719,Z6410,Z2719,Z2719⟩,⟨Z3806,Z7191,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z163,(R Z4088 u107 107),Z7463,Z163⟩,⟨Z1049,(R Z4862 u76 76),Z1049,Z1049⟩,⟨Z1876,(R (R Z5393 u90 90) u109 109),Z1876,Z1876⟩,⟨(R u121 Z3048 121),Z6789,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4282 u90 90) u109 109),Z7723,(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R Z5012 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R Z5596 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,Z6910,Z3445,Z3445⟩⟩,⟨⟨Z554,(R Z4472 u100 100),Z554,Z554⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5134 u84 84) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R u112 Z2506 112) u128 128),Z5781,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3651,Z7062,Z3651,Z3651⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4751 u76 76) u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1689 65),Z5271,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6574,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3859,Z7242,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7253,(R u1 Z6 1)⟩,⟨Z798,(R (R (R Z4756 u76 76) u84 84) u100 100),Z798,Z798⟩,⟨(R u65 Z1700 65),(R Z5279 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6614,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4115,Z7474,(R (R Z189 u76 76) u100 100)⟩,⟨Z1064,(R (R Z4870 u76 76) u107 107),Z1064,Z1064⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5410 u90 90),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6812,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4298 u90 90),Z7742,(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z5019,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5608 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩,⟨⟨Z560,(R (R Z4480 u100 100) u107 107),Z560,Z560⟩,⟨Z1461,(R Z5143 u84 84),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z5802 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7072,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3979 u76 76) u84 84),Z7299,(R u65 Z26 65)⟩,⟨(R Z859 u82 82),(R (R Z4785 u76 76) u90 90),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1734,(R Z5321 u90 90),Z1734,Z1734⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6730,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z268,(R (R Z4144 u84 84) u100 100),Z7599,Z268⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z4913 u84 84) u109 109),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1956,(R Z5450 u100 100),Z1956,Z1956⟩,⟨Z3319,Z6839,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z4339 u109 109),Z7778,(R u65 Z424 65)⟩,⟨Z1369,(R Z5068 u84 84),Z1369,Z1369⟩,⟨Z2198,Z5648,Z2198,Z2198⟩,⟨Z3517,Z6965,Z3517,Z3517⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨Z1556,(R Z5179 u84 84),Z1556,Z1556⟩,⟨Z2632,Z6006,Z2632,Z2632⟩,⟨Z3718,Z7122,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4015 u76 76) u107 107),Z7370,(R u1 Z42 1)⟩,⟨Z935,(R Z4807 u76 76),Z935,Z935⟩,⟨Z1771,(R Z5350 u90 90),Z1771,Z1771⟩,⟨(R u57 Z2940 57),Z6749,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4200,Z7644,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z4941 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1976,Z5515,Z1976,Z1976⟩,⟨Z3372,Z6864,Z3372,Z3372⟩⟩,⟨⟨Z484,(R Z4390 u109 109),Z484,Z484⟩,⟨Z1391,(R Z5089 u84 84),Z1391,Z1391⟩,⟨Z2262,(R (R Z5675 u100 100) u107 107),Z2262,Z2262⟩,⟨Z3569,Z7009,Z3569,Z3569⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4635 u109 109),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),Z5208,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2655,Z6202,Z2655,Z2655⟩,⟨Z3778,Z7159,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,Z7440,(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,(R (R Z4838 u76 76) u100 100),Z978,Z978⟩,⟨Z1823,(R Z5376 u90 90),Z1823,Z1823⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4262 u90 90),Z7701,(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),Z4981,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5572,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3420,Z6893,Z3420,Z3420⟩⟩,⟨⟨Z519,(R Z4439 u109 109),Z519,Z519⟩,⟨Z1407,(R (R Z5118 u84 84) u107 107),Z1407,Z1407⟩,⟨(R u126 Z2394 126),(R Z5723 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,Z7043,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4733 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5247 u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6474,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3824,Z7198,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7266,(R u1 Z13 1)⟩,⟨(R (R Z805 u76 76) u79 79),(R (R (R Z4760 u76 76) u84 84) u109 109),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1706,(R Z5286 u109 109),Z1706,Z1706⟩,⟨(R u126 Z2818 126),Z6654,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4126 u84 84) u90 90),Z7572,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1074,(R Z4892 u76 76),Z1074,Z1074⟩,⟨Z1924,Z5433,Z1924,Z1924⟩,⟨(R Z3120 u128 128),Z6818,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z387,(R Z4308 u90 90),Z7748,Z387⟩,⟨Z1341,(R Z5034 u109 109),Z1341,Z1341⟩,⟨Z2164,Z5613,Z2164,Z2164⟩,⟨Z3470,Z6926,Z3470,Z3470⟩⟩,⟨⟨Z564,(R Z4492 u100 100),Z564,Z564⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5151 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z5826 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3677,Z7076,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3988 u76 76) u90 90),Z7303,(R u65 Z30 65)⟩,⟨(R u18 Z875 18),(R (R Z4789 u76 76) u90 90),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1755,(R (R Z5328 u90 90) u100 100),Z1755,Z1755⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6735,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z272,(R (R Z4158 u84 84) u109 109),Z7608,Z272⟩,⟨Z1129,Z4922,Z1129,Z1129⟩,⟨Z1961,(R Z5465 u109 109),Z1961,Z1961⟩,⟨Z3325,Z6843,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),Z4350,Z7799,(R u65 Z431 65)⟩,⟨Z1374,(R (R Z5074 u84 84) u90 90),Z1374,Z1374⟩,⟨(R Z2212 u47 47),(R Z5657 u100 100),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3524,Z6978,Z3524,Z3524⟩⟩,⟨⟨Z631,Z4575,Z631,Z631⟩,⟨(R Z1576 u63 63),(R Z5193 u90 90),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2637 u52 52),Z6054,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3725,Z7131,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4026 u76 76),Z7383,(R u65 Z62 65)⟩,⟨Z943,(R Z4816 u76 76),Z943,Z943⟩,⟨Z1782,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1782,Z1782⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6754,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4216,Z7661,(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z4946 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z6870,Z3378,Z3378⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4408,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1395,(R (R Z5093 u84 84) u107 107),Z1395,Z1395⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5682 u100 100) u109 109),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3579,Z7017,Z3579,Z3579⟩⟩,⟨⟨Z680,(R Z4644 u109 109),Z680,Z680⟩,⟨Z1611,(R Z5214 u109 109),Z1611,Z1611⟩,⟨Z2659,Z6254,Z2659,Z2659⟩,⟨Z3784,Z7173,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z155,(R Z4074 u100 100),Z7449,Z155⟩,⟨Z987,(R (R Z4845 u76 76) u100 100),Z987,Z987⟩,⟨Z1831,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1831,Z1831⟩,⟨(R u57 Z3020 57),Z6782,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4268 u90 90) u100 100),Z7708,(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),Z4987,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2091 57),(R Z5587 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3427,Z6897,Z3427,Z3427⟩⟩,⟨⟨Z547,Z4448,Z547,Z547⟩,⟨Z1411,(R Z5125 u84 84),Z1411,Z1411⟩,⟨(R u112 (R u111 Z2485 111) 112),Z5748,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3635,Z7047,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z719 7),(R Z4738 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5252 u100 100),Z1659,Z1659⟩,⟨Z2761,Z6534,Z2761,Z2761⟩,⟨Z3835,Z7221,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3931,Z7274,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z4766 u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,Z5305,Z1715,Z1715⟩,⟨(R (R Z2849 u56 56) u63 63),Z6715,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4131 u84 84),Z7584,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z4905 u84 84) u90 90),Z1079,Z1079⟩,⟨Z1937,Z5439,Z1937,Z1937⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6823,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4324 u100 100),Z7754,(R u1 Z396 1)⟩,⟨Z1352,(R Z5058 u84 84),Z1352,Z1352⟩,⟨Z2173,(R Z5621 u107 107),Z2173,Z2173⟩,⟨Z3489,Z6936,Z3489,Z3489⟩⟩,⟨⟨Z570,(R Z4508 u100 100),Z570,Z570⟩,⟨Z1490,(R (R Z5159 u84 84) u107 107),Z1490,Z1490⟩,⟨Z2560,Z5864,Z2560,Z2560⟩,⟨Z3696,Z7097,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3998 u76 76),Z7328,(R u65 Z34 65)⟩,⟨(R u18 Z884 18),(R (R Z4794 u76 76) u90 90),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R Z1761 u100 100),(R Z5336 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6739,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z289,(R Z4172 u84 84),Z7618,Z289⟩,⟨(R u7 Z1139 7),Z4927,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1966,(R (R Z5473 u107 107) u109 109),Z1966,Z1966⟩,⟨Z3339,Z6850,Z3339,Z3339⟩⟩,⟨⟨Z452,Z4372,Z7811,Z452⟩,⟨Z1378,(R (R Z5078 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2245,(R (R Z5663 u100 100) u107 107),Z2245,Z2245⟩,⟨Z3546,Z6988,Z3546,Z3546⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4599 u107 107),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1580,(R Z5197 u90 90),Z1580,Z1580⟩,⟨(R u116 Z2644 116),Z6082,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3737,Z7141,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u76 76),Z7416,(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R (R Z4826 u76 76) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,(R (R Z5361 u90 90) u100 100),Z1791,Z1791⟩,⟨(R u121 Z2953 121),Z6758,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4235,Z7674,(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z4953,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2031,(R Z5528 u100 100),Z2031,Z2031⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨Z499,(R Z4422 u100 100),Z499,Z499⟩,⟨Z1399,(R Z5098 u84 84),Z1399,Z1399⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5694 u100 100),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3594,Z7026,Z3594,Z3594⟩⟩,⟨⟨Z691,Z4688,Z691,Z691⟩,⟨(R u64 Z1616 64),(R Z5226 u107 107),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6322,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3801,Z7182,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z160,Z4083,Z7457,Z160⟩,⟨Z1046,(R Z4857 u76 76),Z1046,Z1046⟩,⟨(R Z1842 u52 52),(R (R Z5388 u90 90) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3033 57),Z6786,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4278 u90 90) u107 107),Z7718,(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z4998 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),(R Z5592 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3439,Z6906,Z3439,Z3439⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨Z1427,(R (R (R Z5130 u84 84) u100 100) u109 109),Z1427,Z1427⟩,⟨(R u112 Z2493 112),(R Z5762 u109 109),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3645,Z7058,Z3645,Z3645⟩⟩,⟨⟨Z761,(R Z4746 u76 76),Z761,Z761⟩,⟨(R u1 Z1674 1),Z5258,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2769 u125 125),Z6550,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3841,Z7232,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u76 76),Z7283,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4774 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,(R Z5316 u90 90),Z1724,Z1724⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6724,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4139 u84 84),Z7591,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z4909 u84 84) u100 100),Z1105,Z1105⟩,⟨Z1951,(R (R Z5445 u100 100) u107 107),Z1951,Z1951⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6832,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4332,Z7765,(R u65 Z415 65)⟩,⟨Z1361,(R Z5063 u84 84),Z1361,Z1361⟩,⟨Z2185,(R Z5630 u109 109),Z2185,Z2185⟩,⟨Z3501,Z6941,Z3501,Z3501⟩⟩,⟨⟨Z602,Z4540,Z602,Z602⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5166 u84 84) u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2611 u82 82),Z5986,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3712,Z7102,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4010 u76 76),Z7354,(R u18 (R u1 Z38 1) 18)⟩,⟨Z921,(R (R Z4801 u76 76) u100 100),Z921,Z921⟩,⟨Z1766,(R (R Z5343 u90 90) u107 107),Z1766,Z1766⟩,⟨(R u120 Z2920 120),Z6743,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z296,(R Z4183 u84 84),Z7633,Z296⟩,⟨(R u7 Z1146 7),(R Z4937 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1972,Z5501,Z1972,Z1972⟩,⟨Z3353,Z6858,Z3353,Z3353⟩⟩,⟨⟨Z461,Z4383,Z7823,Z461⟩,⟨Z1387,(R (R Z5083 u84 84) u90 90),Z1387,Z1387⟩,⟨Z2252,(R Z5668 u100 100),Z2252,Z2252⟩,⟨Z3563,Z6995,Z3563,Z3563⟩⟩,⟨⟨Z657,(R Z4616 u107 107),Z657,Z657⟩,⟨(R u127 Z1586 127),(R Z5202 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u116 Z2648 116),Z6142,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3756,Z7152,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,Z7427,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u18 Z972 18),(R (R Z4830 u76 76) u109 109),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5369 u90 90),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2961 121),Z6766,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,Z7693,(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),Z4961,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5542 u107 107),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3412,Z6889,Z3412,Z3412⟩⟩,⟨⟨Z512,Z4430,Z512,Z512⟩,⟨Z1403,(R Z5104 u84 84),Z1403,Z1403⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z5703 u100 100),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3608,Z7038,Z3608,Z3608⟩⟩,⟨⟨(R Z701 u94 94),Z4704,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1638,(R Z5238 u107 107),Z1638,Z1638⟩,⟨Z2735,Z6422,Z2735,Z2735⟩,⟨Z3808,Z7192,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z164,(R Z4091 u109 109),Z7464,Z164⟩,⟨Z1051,(R Z4863 u76 76),Z1051,Z1051⟩,⟨Z1879,(R (R Z5395 u90 90) u109 109),Z1879,Z1879⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6807,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4283 u90 90) u109 109),Z7735,(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z5013 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5598,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3446,Z6911,Z3446,Z3446⟩⟩,⟨⟨Z555,(R Z4473 u100 100),Z555,Z555⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5136 u84 84) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2507,Z5784,Z2507,Z2507⟩,⟨Z3653,Z7063,Z3653,Z3653⟩⟩,⟨⟨(R Z781 u48 48),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R u65 Z1692 65),Z5272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2803 126),Z6578,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3860,Z7244,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7259,(R u1 Z7 1)⟩,⟨(R u112 Z799 112),(R (R Z4757 u76 76) u84 84),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1701 65),(R Z5280 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6630,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4116,Z7478,(R (R Z190 u84 84) u100 100)⟩,⟨Z1070,(R (R Z4874 u76 76) u107 107),Z1070,Z1070⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5413 u90 90),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R u116 Z3105 116),Z6813,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4300 u90 90),Z7743,(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R (R Z5021 u107 107) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2160 u58 58),(R Z5609 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3456,Z6922,Z3456,Z3456⟩⟩,⟨⟨Z561,(R (R Z4482 u100 100) u109 109),Z561,Z561⟩,⟨Z1464,(R Z5146 u84 84),Z1464,Z1464⟩,⟨(R u57 Z2521 57),(R Z5805 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3670,Z7073,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3980 u76 76) u84 84),Z7300,(R u65 Z27 65)⟩,⟨(R u18 Z869 18),(R (R Z4786 u76 76) u90 90),(R u18 Z869 18),(R u18 Z869 18)⟩,⟨Z1735,(R Z5322 u90 90),Z1735,Z1735⟩,⟨(R u127 Z2862 127),Z6731,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z269,(R Z4146 u84 84),Z7605,Z269⟩,⟨(R Z1126 u94 94),(R Z4915 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1957,(R Z5452 u100 100),Z1957,Z1957⟩,⟨Z3321,Z6840,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R Z4340 u109 109),Z7782,(R u65 Z427 65)⟩,⟨Z1370,(R Z5069 u84 84),Z1370,Z1370⟩,⟨Z2204,(R Z5653 u100 100),Z2204,Z2204⟩,⟨Z3519,Z6967,Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z4559 u109 109),Z620,Z620⟩,⟨Z1564,(R Z5181 u84 84),Z1564,Z1564⟩,⟨Z2633,Z6010,Z2633,Z2633⟩,⟨Z3719,Z7124,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4016 u76 76) u107 107),Z7377,(R u18 (R u1 Z43 1) 18)⟩,⟨Z938,(R Z4808 u76 76),Z938,Z938⟩,⟨Z1773,(R (R Z5352 u90 90) u100 100),Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z6751,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4204,Z7646,(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z4942 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z5517,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3373,Z6865,Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4391 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1392,(R (R Z5090 u84 84) u100 100),Z1392,Z1392⟩,⟨(R Z2263 u48 48),(R (R Z5676 u100 100) u107 107),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3570,Z7010,Z3570,Z3570⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4636 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),Z5209,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2656,Z6206,Z2656,Z2656⟩,⟨Z3780,Z7162,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4067,Z7446,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u18 Z981 18),(R (R Z4839 u76 76) u100 100),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1825,(R Z5377 u90 90),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6774,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4263 u90 90),Z7705,(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R Z4982 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2083,Z5573,Z2083,Z2083⟩,⟨Z3422,Z6894,Z3422,Z3422⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4440 u109 109),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1408,(R (R Z5119 u84 84) u109 109),Z1408,Z1408⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z5727 u109 109),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3620,Z7044,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z4734 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5248 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2745 u61 61),Z6506,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3825,Z7216,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3895 u76 76),Z7267,(R u1 Z14 1)⟩,⟨Z811,(R (R Z4762 u76 76) u84 84),Z811,Z811⟩,⟨Z1712,(R Z5288 u109 109),Z1712,Z1712⟩,⟨Z2825,Z6674,Z2825,Z2825⟩⟩,⟨⟨Z194,(R (R Z4127 u84 84) u90 90),Z7578,Z194⟩,⟨Z1075,(R Z4896 u76 76),Z1075,Z1075⟩,⟨Z1925,(R Z5434 u107 107),Z1925,Z1925⟩,⟨(R u126 Z3204 126),Z6819,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,Z7749,(R u1 Z389 1)⟩,⟨Z1346,Z5045,Z1346,Z1346⟩,⟨Z2166,(R (R Z5617 u107 107) u109 109),Z2166,Z2166⟩,⟨Z3471,Z6927,Z3471,Z3471⟩⟩,⟨⟨Z566,(R Z4500 u100 100),Z566,Z566⟩,⟨Z1484,(R Z5152 u84 84),Z1484,Z1484⟩,⟨(R u121 Z2548 121),(R Z5830 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7077,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),Z7322,(R u65 Z31 65)⟩,⟨(R u18 Z877 18),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1758,(R Z5330 u90 90),Z1758,Z1758⟩,⟨(R u120 Z2907 120),Z6736,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z284,(R (R Z4160 u84 84) u109 109),Z7612,Z284⟩,⟨(R u7 Z1132 7),Z4924,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,Z5468,Z1962,Z1962⟩,⟨Z3326,Z6844,Z3326,Z3326⟩⟩,⟨⟨Z436,Z4356,Z7803,Z436⟩,⟨Z1375,(R (R Z5075 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2213,(R Z5658 u100 100),Z2213,Z2213⟩,⟨Z3525,Z6982,Z3525,Z3525⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4583,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1577 u63 63),(R Z5194 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 Z2640 116),Z6062,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3729,Z7132,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4028 u76 76),Z7384,(R u65 Z63 65)⟩,⟨Z954,(R (R Z4817 u76 76) u107 107),Z954,Z954⟩,⟨Z1787,(R (R Z5357 u90 90) u100 100),Z1787,Z1787⟩,⟨(R u121 Z2949 121),Z6755,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4220 u107 107),Z7667,(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z4947 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R (R Z5524 u100 100) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3380,Z6873,Z3380,Z3380⟩⟩,⟨⟨(R Z491 u90 90),Z4414,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1396,(R (R Z5094 u84 84) u109 109),Z1396,Z1396⟩,⟨Z2313,(R (R Z5683 u100 100) u109 109),Z2313,Z2313⟩,⟨Z3589,Z7018,Z3589,Z3589⟩⟩,⟨⟨Z682,Z4675,Z682,Z682⟩,⟨Z1612,Z5216,Z1612,Z1612⟩,⟨Z2665,Z6266,Z2665,Z2665⟩,⟨Z3786,Z7175,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z156,(R Z4076 u100 100),Z7452,Z156⟩,⟨Z1023,(R (R Z4847 u76 76) u100 100),Z1023,Z1023⟩,⟨Z1833,(R (R Z5384 u90 90) u107 107),Z1833,Z1833⟩,⟨(R u57 Z3021 57),Z6783,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4270 u90 90),Z7712,(R u7 Z341 7)⟩,⟨(R u120 Z1228 120),(R Z4991 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2093 57),(R Z5588 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩,⟨⟨Z548,Z4450,Z548,Z548⟩,⟨Z1412,(R (R Z5127 u84 84) u100 100),Z1412,Z1412⟩,⟨(R u112 (R u111 Z2487 111) 112),(R (R Z5753 u107 107) u109 109),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3641,Z7048,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z722 7),(R Z4741 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5253 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2764,Z6538,Z2764,Z2764⟩,⟨Z3837,Z7223,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3939 u107 107),Z7278,(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R Z4768 u76 76) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1717,Z5308,Z1717,Z1717⟩,⟨(R (R Z2850 u56 56) u63 63),Z6716,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4132 u84 84),Z7588,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u18 Z1082 18),(R Z4906 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5441,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z6825,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4326,Z7755,(R u1 Z398 1)⟩,⟨Z1355,(R Z5060 u84 84),Z1355,Z1355⟩,⟨Z2177,(R Z5623 u107 107),Z2177,Z2177⟩,⟨Z3491,Z6938,Z3491,Z3491⟩⟩,⟨⟨Z571,(R Z4518 u107 107),Z571,Z571⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5160 u84 84) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5962,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z7099,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4002 u76 76) u100 100),Z7333,Z35⟩,⟨(R u18 Z885 18),(R (R Z4795 u76 76) u90 90),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R Z1762 u100 100),(R (R Z5340 u90 90) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2914 120),Z6740,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z293,(R Z4174 u84 84),Z7619,Z293⟩,⟨(R u7 Z1141 7),(R Z4928 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,(R Z5482 u109 109),Z1968,Z1968⟩,⟨Z3341,Z6852,Z3341,Z3341⟩⟩,⟨⟨Z453,(R Z4374 u100 100),Z7818,Z453⟩,⟨Z1379,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1379,Z1379⟩,⟨Z2246,(R (R Z5664 u100 100) u109 109),Z2246,Z2246⟩,⟨Z3547,Z6992,Z3547,Z3547⟩⟩,⟨⟨Z652,(R Z4603 u107 107),Z652,Z652⟩,⟨Z1581,(R Z5198 u90 90),Z1581,Z1581⟩,⟨(R u116 Z2645 116),Z6130,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3738,Z7145,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4043 u76 76),Z7417,(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R Z4827 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5364 u90 90) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2955 121),Z6759,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4238,Z7677,(R u71 Z319 71)⟩,⟨Z1182,(R Z4954 u100 100),Z1182,Z1182⟩,⟨Z2043,(R Z5530 u100 100),Z2043,Z2043⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩,⟨⟨Z500,(R Z4423 u100 100),Z500,Z500⟩,⟨Z1400,(R Z5100 u84 84),Z1400,Z1400⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5696 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3595,Z7027,Z3595,Z3595⟩⟩,⟨⟨Z693,Z4695,Z693,Z693⟩,⟨Z1623,(R Z5235 u100 100),Z1623,Z1623⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6326,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3803,Z7184,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z161,Z4084,Z7461,Z161⟩,⟨Z1047,(R (R Z4859 u76 76) u107 107),Z1047,Z1047⟩,⟨Z1871,(R (R Z5391 u90 90) u109 109),Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z6787,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4279 u90 90) u107 107),Z7719,(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5000 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R Z5593 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3441,Z6907,Z3441,Z3441⟩⟩,⟨⟨Z552,Z4463,Z552,Z552⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5132 u84 84) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2495 112),(R Z5766 u109 109),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3647,Z7060,Z3647,Z3647⟩⟩,⟨⟨Z770,(R Z4747 u76 76),Z770,Z770⟩,⟨(R u1 Z1675 1),Z5266,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2770 u125 125),Z6554,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3854,Z7234,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3975 u76 76),Z7294,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R Z4775 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1725,(R Z5317 u90 90),Z1725,Z1725⟩,⟨(R u120 Z2855 120),Z6725,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4140 u84 84),Z7592,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z4910 u84 84),Z1112,Z1112⟩,⟨Z1952,(R (R Z5446 u100 100) u109 109),Z1952,Z1952⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6833,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4334 u107 107),Z7770,(R u65 Z418 65)⟩,⟨Z1363,(R (R Z5064 u84 84) u107 107),Z1363,Z1363⟩,⟨Z2186,Z5639,Z2186,Z2186⟩,⟨Z3503,Z6942,Z3503,Z3503⟩⟩,⟨⟨Z605,Z4545,Z605,Z605⟩,⟨(R Z1499 u125 125),(R (R Z5168 u84 84) u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2613,Z5990,Z2613,Z2613⟩,⟨Z3713,Z7103,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u76 76),Z7356,(R u1 Z39 1)⟩,⟨Z922,(R Z4802 u76 76),Z922,Z922⟩,⟨Z1767,(R (R Z5344 u90 90) u109 109),Z1767,Z1767⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6744,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z297,(R Z4184 u84 84),Z7636,Z297⟩,⟨(R u7 Z1148 7),(R Z4938 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1973,Z5504,Z1973,Z1973⟩,⟨Z3355,Z6859,Z3355,Z3355⟩⟩,⟨⟨Z462,Z4384,Z7829,Z462⟩,⟨Z1388,(R (R Z5084 u84 84) u90 90),Z1388,Z1388⟩,⟨Z2256,(R Z5670 u100 100),Z2256,Z2256⟩,⟨Z3564,Z6996,Z3564,Z3564⟩⟩,⟨⟨Z663,(R Z4626 u109 109),Z663,Z663⟩,⟨(R u127 Z1588 127),(R Z5203 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u116 Z2649 116),Z6146,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3763,Z7153,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4059 u90 90),Z7428,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u18 Z973 18),(R Z4832 u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1819,(R Z5371 u90 90),Z1819,Z1819⟩,⟨(R u121 Z2962 121),Z6769,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4254 u90 90),Z7696,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R Z1206 u56 56),Z4973,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5545,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3413,Z6890,Z3413,Z3413⟩⟩,⟨⟨Z514,Z4431,Z514,Z514⟩,⟨Z1404,(R Z5105 u84 84),Z1404,Z1404⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5709 u109 109),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3609,Z7040,Z3609,Z3609⟩⟩,⟨⟨(R Z702 u94 94),Z4714,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1640,(R Z5239 u109 109),Z1640,Z1640⟩,⟨(R (R Z2740 u54 54) u61 61),Z6426,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3809,Z7193,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z165,(R Z4092 u109 109),Z7468,Z165⟩,⟨Z1053,(R Z4864 u76 76),Z1053,Z1053⟩,⟨Z1894,(R Z5404 u90 90),Z1894,Z1894⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6808,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4284 u90 90) u109 109),Z7737,(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),Z5015,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z5600 u109 109),Z2136,Z2136⟩,⟨Z3447,Z6912,Z3447,Z3447⟩⟩,⟨⟨Z557,(R Z4474 u100 100),Z557,Z557⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5138 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2509 57),(R (R Z5790 u107 107) u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7064,Z3656,Z3656⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4753 u76 76) u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1694 65),Z5273,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2806 126),Z6582,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3861,Z7249,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32524 ok32524)
