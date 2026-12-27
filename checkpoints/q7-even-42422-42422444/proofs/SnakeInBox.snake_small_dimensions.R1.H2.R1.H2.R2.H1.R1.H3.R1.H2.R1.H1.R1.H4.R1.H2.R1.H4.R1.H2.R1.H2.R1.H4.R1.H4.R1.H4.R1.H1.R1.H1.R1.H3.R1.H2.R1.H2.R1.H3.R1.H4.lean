import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s21426 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 810733702350274588) (lf 286727) (lf 286727)) (node (lf 1387137825643986964) (lf 8265096213702441074752) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101305037) (lf 3309873)) (node (node (lf 29139004465157) (lf 8486313016404165951532) (lf 29139004465157) (lf 29139004465157)) (node (lf 175926223028272) (lf 1117004865827897420) (lf 175926223028272) (lf 175926223028272)) (lf 1892455) (lf 3440993)) (node (node (lf 10625612834976808796176) (lf 8264979113515059462196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99739700883462732043010058) (lf 126451354255462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7583965233) (lf 963864887586111532)) (node (node (lf 26941055082509) (lf 100062672257078) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 96768432144426) (lf 123709085573325) (lf 123709085573325)) (lf 3162371) (lf 112159515082828))) (node (node (node (lf 4630683653) (lf 8043645193033766928412) (lf 4630683653) (lf 4630683653)) (node (lf 135252212596902) (lf 1116998268758130752) (lf 135252212596902) (lf 135252212596902)) (lf 15101321435) (lf 3408193)) (node (node (lf 87421711769747) (lf 918828887084433452) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 8486529211176512684116) (lf 13356277955) (lf 13356277955)) (lf 1908841) (lf 3506547)) (node (node (lf 1351717) (lf 963869282075738164) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 122055186694156) (lf 44535388872717) (lf 44535388872717)) (lf 1108019663920054450) (lf 954862082686615563)) (node (node (lf 3288719403) (lf 8486529194683838267446) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 111063962566726) (lf 14698569923) (lf 14698569923)) (lf 3162383) (lf 1026938372113596502))) (node (node (node (lf 81000833945388945089052676) (lf 918820093407363100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953559227) (lf 123152416637000) (lf 12953559227) (lf 12953559227)) (lf 193520556703776) (lf 3162443)) (node (node (lf 15944730714125) (lf 9150539918246993887276) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 1026938369899003990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960523) (lf 810733704162213916)) (node (node (lf 10847144907794593103878) (lf 954862084163272756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 14898937878) (lf 5436465227) (lf 5436465227)) (lf 2023639) (lf 100062672109575)) (node (node (lf 16040452263) (lf 918836585679126586) (lf 16040452263) (lf 16040452263)) (lf 12618104419007622332438) (lf 3162395) (lf 125351439925259))) (node (node (node (lf 2214731789) (lf 8412724189696705167388) (lf 2214731789) (lf 2214731789)) (node (lf 35738356211743) (lf 9150539935839179931724) (lf 35738356211743) (lf 35738356211743)) (lf 15369789603) (lf 3490133)) (node (node (lf 2214846487) (lf 1035922479409578028) (lf 2214846487) (lf 2214846487)) (node (lf 117661570228418) (lf 1035947768579670106) (lf 117661570228418) (lf 117661570228418)) (lf 630829) (lf 1026906486276390940)) (node (node (lf 58827831894059) (lf 9150593965840568942644) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 91270471270436) (lf 16040714443) (lf 16040714443)) (lf 17248936127) (lf 105560230330379)) (node (node (lf 3557187619) (lf 1008908578226700346) (lf 3557187619) (lf 3557187619)) (lf 1558297154224275482) (lf 3195173) (lf 774704902646890524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486322014807327686684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134152566751396) (lf 9150539929242110165056) (lf 134152566751396) (lf 134152566751396)) (lf 14832738461) (lf 3506485)) (node (node (lf 10182836931262867980292) (lf 8412535047308448284716) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 141300197744817) (lf 9150548947436481200212) (lf 141300197744817) (lf 141300197744817)) (lf 61029808136231) (lf 3309923)) (node (node (lf 2617548835) (lf 9150422829054728552500) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 16443031590) (lf 120410282221763) (lf 120410282221763)) (lf 974899) (lf 94565113888775)) (node (node (lf 97318390292621) (lf 8043735279319965663286) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034097868) (lf 122057199960106) (lf 15034097868) (lf 15034097868)) (lf 3293443) (lf 981901276328181844))) (node (node (node (lf 581639) (lf 864776897476165660) (lf 581639) (lf 581639)) (node (lf 34638576050203) (lf 1117004865827602504) (lf 34638576050203) (lf 34638576050203)) (lf 15101321375) (lf 3547567)) (node (node (lf 120409073885339) (lf 7822338316140471222316) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 1035944470044786772) (lf 13624729795) (lf 13624729795)) (lf 66528037642343) (lf 3424633)) (node (node (lf 11611185315) (lf 1035926877187407924) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 11140382740) (lf 114912724082829) (lf 114912724082829)) (lf 2007221) (lf 1026919677798285319)) (node (node (lf 3154468903) (lf 1035927977370370102) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 114362765934666) (lf 46734814781461) (lf 46734814781461)) (lf 3293455) (lf 1117010363385823243))) (node (node (node (lf 112160656171146) (lf 8486457122796149047324) (lf 112160656171146) (lf 112160656171146)) (node (lf 12953559221) (lf 125351439925320) (lf 12953559221) (lf 12953559221)) (lf 15101305041) (lf 3457357)) (node (node (lf 1279038238836817932) (lf 963864885774172204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 1035945569556414550) (lf 125908377247941) (lf 125908377247941)) (lf 7181262891) (lf 85771235688476)) (node (node (lf 1035927981531652258) (lf 8412679166894570913844) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302214727) (lf 93468823470106) (lf 5302214727) (lf 5302214727)) (lf 16577650871) (lf 864793387331960843)) (node (node (lf 62126769446957) (lf 8412670162993851039802) (lf 62126769446957) (lf 62126769446957)) (lf 1108007568553951430) (lf 3326235) (lf 125353654616164))) (node (node (node (lf 5436088337) (lf 1026906484061798428) (lf 5436088337) (lf 5436088337)) (node (lf 12953575611) (lf 981896876067078220) (lf 12953575611) (lf 12953575611)) (lf 1876069) (lf 3424599)) (node (node (lf 4228112411) (lf 1116987273641852972) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 8486529217773582450784) (lf 44535120453701) (lf 44535120453701)) (lf 62129856897071) (lf 85769423388683)) (node (node (lf 102815948431523) (lf 9150611980239078457396) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 127554355527716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040845503) (lf 116553870278667)) (node (node (lf 12550840499) (lf 1026922977138868282) (lf 12550840499) (lf 12550840499)) (lf 122610245066907) (lf 3162407) (lf 8043555121041219354652)))) (node (node (node (node (lf 1335443) (lf 7822257242551085383708) (lf 1335443) (lf 1335443)) (node (lf 34638307581975) (lf 981890279399964736) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034719) (lf 3359035)) (node (node (lf 10256632915856606773254) (lf 7822257251347178405932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231151792) (lf 981901274113589332) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 108203214755541699262988326) (lf 3506535)) (node (node (lf 6644129827) (lf 8043645206227906461748) (lf 6644129827) (lf 6644129827)) (node (lf 981896882577490058) (lf 9395503116) (lf 981896882577490058) (lf 981896882577490058)) (lf 2023669) (lf 94567329038380)) (node (node (lf 103915728511117) (lf 9150539923744552026166) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 114361021104176) (lf 6107619411) (lf 6107619411)) (lf 3514795) (lf 1026937269984591883))) (node (node (node (lf 352267) (lf 954848888547246108) (lf 352267) (lf 352267)) (node (lf 1414162721943142426) (lf 1035944469373550664) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14967038159) (lf 3162439)) (node (node (lf 6862900449933387776138) (lf 918828889500385324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 8265123247394833252438) (lf 15235375299) (lf 15235375299)) (lf 62129454227529) (lf 3539321)) (node (node (lf 125906229436579) (lf 8265060178308352278580) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301325) (lf 13959299092) (lf 121510062301325) (lf 121510062301325)) (lf 8121147447) (lf 98963563118599)) (node (node (lf 7449468967) (lf 7822284280641524072506) (lf 7449468967) (lf 7449468967)) (node (lf 186922681532436) (lf 130857453863016) (lf 186922681532436) (lf 186922681532436)) (lf 3227925) (lf 119853881704459))) (node (node (node (lf 81605370723245044590002182) (lf 8486466129995403804700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12685058205) (lf 126451354222664) (lf 12685058205) (lf 12685058205)) (lf 6913040483) (lf 3244369)) (node (node (lf 103364630364300) (lf 981879284283686956) (lf 103364630364300) (lf 103364630364300)) (node (lf 125358554316997) (lf 8412724223781565628506) (lf 125358554316997) (lf 125358554316997)) (lf 876645) (lf 954848892238331932)) (node (node (lf 1908903) (lf 8265123228703135580212) (lf 1908903) (lf 1908903)) (node (lf 7449731143) (lf 11006148640) (lf 7449731143) (lf 7449731143)) (lf 25233924214) (lf 981886979388424203)) (node (node (lf 11879702701) (lf 9150539925943575281722) (lf 11879702701) (lf 11879702701)) (lf 2040023) (lf 3490077) (lf 126453166243942))) (node (node (node (lf 1812127763) (lf 85769424027676) (lf 1812127763) (lf 1812127763)) (node (lf 12953575583) (lf 1008918474234003532) (lf 12953575583) (lf 12953575583)) (lf 13134550210374361710628) (lf 3391835)) (node (node (lf 6375858207) (lf 8264961099116549947444) (lf 6375858207) (lf 6375858207)) (node (lf 12101532530700077023300) (lf 123152819372128) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16040911023) (lf 819749699509993516)) (node (node (lf 837764100167843978) (lf 1116991671688314932) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750395977) (lf 104464745218086) (lf 53331750395977) (lf 53331750395977)) (lf 140753462083774) (lf 954875276826345483)) (node (node (lf 12282388643) (lf 1116994970223198266) (lf 12282388643) (lf 12282388643)) (lf 999920078253801626) (lf 3309863) (lf 6715425576528734748700)))) (node (node (node (node (lf 1409392645) (lf 837755300114546716) (lf 1409392645) (lf 1409392645)) (node (lf 105015642841255) (lf 1026926275673751616) (lf 105015642841255) (lf 105015642841255)) (lf 12913153249393488019486) (lf 3522875)) (node (node (lf 50031738724379) (lf 8043645201829859950636) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8486511196778003169364) (lf 4765294659) (lf 4765294659)) (lf 135805726941383) (lf 3482023)) (node (node (lf 15235080355) (lf 864790091615698996) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 104463000387596) (lf 44535388921869) (lf 44535388921869)) (lf 2023603) (lf 864790088797028363)) (node (node (lf 846773498580123788) (lf 981884781439172662) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916691) (lf 108864805060676) (lf 14295916691) (lf 14295916691)) (lf 3195149) (lf 116555749425163))) (node (node (node (lf 1400971) (lf 85769021095964) (lf 1400971) (lf 1400971)) (node (lf 855787295844221082) (lf 117655261069384) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332689952801) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 8412670155297269645356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530236715075) (lf 9150566962934502342742) (lf 55530236715075) (lf 55530236715075)) (lf 15638257893) (lf 3383707)) (node (node (lf 125906229502117) (lf 7896161325630509187124) (lf 125906229502117) (lf 125906229502117)) (node (lf 990906280989769868) (lf 11140382742) (lf 990906280989769868) (lf 990906280989769868)) (lf 2040055) (lf 918834384642424843)) (node (node (lf 16040468655) (lf 954865381221662778) (lf 16040468655) (lf 16040468655)) (lf 47834326425623) (lf 3227927) (lf 123152416636939))) (node (node (node (lf 1433759) (lf 8412697168098940895260) (lf 1433759) (lf 1433759)) (node (lf 35738356244535) (lf 136347495825480) (lf 35738356244535) (lf 35738356244535)) (lf 7181459491) (lf 3375445)) (node (node (lf 990895282651873420) (lf 8486529189186280128556) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98530627489893313900199942) (lf 8486529214475047567450) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 925773) (lf 1008892084880637963)) (node (node (lf 1908913) (lf 9150566944242804670516) (lf 1908913) (lf 1908913)) (node (lf 14966989007) (lf 12751192096) (lf 14966989007) (lf 14966989007)) (lf 2105533) (lf 102262098051083)) (node (node (lf 105564995961004) (lf 9150548933142830039098) (lf 105564995961004) (lf 105564995961004)) (lf 136354475983060) (lf 3244321) (lf 136348770959466))) (node (node (node (lf 115460667555987) (lf 810742495758942252) (lf 115460667555987) (lf 115460667555987)) (node (lf 12819292319) (lf 1035940071595622476) (lf 12819292319) (lf 12819292319)) (lf 1099005867797004484) (lf 3211615)) (node (node (lf 53330676293663) (lf 819754095744565300) (lf 53330676293663) (lf 53330676293663)) (node (lf 1663051) (lf 9150621013826612281444) (lf 1663051) (lf 1663051)) (lf 62129856913489) (lf 94562832187403)) (node (node (lf 26941055131661) (lf 7822284278442500816950) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 114360350015526) (lf 53331750363153) (lf 53331750363153)) (lf 2105537) (lf 1026932871938015243)) (node (node (lf 6863008549520194945170) (lf 8265060184905422045248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832853205) (lf 3178801) (lf 7822230220953321111580))))) (node (node (node (node (node (lf 155659) (lf 9150395794262824747036) (lf 155659) (lf 155659)) (node (lf 169328347742228) (lf 8412670166292385923136) (lf 169328347742228) (lf 169328347742228)) (lf 15101304989) (lf 3375413)) (node (node (lf 46731190509573) (lf 810742498040643628) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223028256) (lf 8412679184486756958292) (lf 175926223028256) (lf 175926223028256)) (lf 61029942616135) (lf 3490145)) (node (node (lf 10625756950164884652048) (lf 8412553066105004310580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291179273090748661770) (lf 1117019159479009382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129454063665) (lf 981879286095626284)) (node (node (lf 3288703013) (lf 100063074910262) (lf 3288703013) (lf 3288703013)) (node (lf 123159329751244) (lf 108863060230186) (lf 123159329751244) (lf 123159329751244)) (lf 3195139) (lf 1117004865827602443))) (node (node (node (lf 4630814725) (lf 8265006121918684200988) (lf 4630814725) (lf 4630814725)) (node (lf 135252682399910) (lf 1008918473160097864) (lf 135252682399910) (lf 135252682399910)) (lf 123710025195679) (lf 3440961)) (node (node (lf 120407194837147) (lf 1035922479140896812) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 1026937270387376212) (lf 13624713411) (lf 13624713411)) (lf 62129454243941) (lf 3252619)) (node (node (lf 10773132750418740527108) (lf 981883680853655604) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436448781) (lf 127552744914956) (lf 5436448781) (lf 5436448781)) (lf 2040053) (lf 963869282075574283)) (node (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 114362497499206) (lf 14698569875) (lf 14698569875)) (lf 3211535) (lf 117654858416139))) (node (node (node (lf 81000834017446539126980612) (lf 8043735265026314502172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107381) (lf 123152819290184) (lf 12685107381) (lf 12685107381)) (lf 15101321437) (lf 3195211)) (node (node (lf 18143888187405) (lf 8043744281021662281772) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1026938370301657174) (lf 117111747289283) (lf 117111747289283)) (lf 7449960491) (lf 837755296490422283)) (node (node (lf 12282290339) (lf 954862084565925940) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 10335027226) (lf 5436465223) (lf 5436465223)) (lf 2023607) (lf 100062672109579)) (node (node (lf 16040583343) (lf 918836586081779770) (lf 16040583343) (lf 16040583343)) (lf 14430134471) (lf 3195163) (lf 125353654567012))) (node (node (node (lf 3288473613) (lf 8486511165991677591580) (lf 3288473613) (lf 3288473613)) (node (lf 34638576148527) (lf 963882477557563468) (lf 34638576148527) (lf 34638576148527)) (lf 15504007363) (lf 3539285)) (node (node (lf 4228128799) (lf 1035922479812231212) (lf 4228128799) (lf 4228128799)) (node (lf 126457663250626) (lf 119854284488794) (lf 126457663250626) (lf 126457663250626)) (lf 1957999) (lf 1035913685531148316)) (node (node (lf 90067113590792198824411146) (lf 8486529193584326639668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 108862657576996) (lf 14966972615) (lf 14966972615)) (lf 17248805055) (lf 105560632983563)) (node (node (lf 3959873587) (lf 1008908578629353530) (lf 3959873587) (lf 3959873587)) (lf 1558297154224209946) (lf 3227941) (lf 7527046286976412385308)))) (node (node (node (node (lf 1204363) (lf 819740901202378780) (lf 1204363) (lf 1204363)) (node (lf 134153036538020) (lf 8265123235300205346880) (lf 134153036538020) (lf 134153036538020)) (lf 1826911) (lf 3522869)) (node (node (lf 10182981046450943836164) (lf 819749697295401004) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115624304816) (lf 8265123246295321624660) (lf 106115624304816) (lf 106115624304816)) (lf 108203214782563847118798918) (lf 3391845)) (node (node (lf 2885984291) (lf 864790089333997620) (lf 2885984291) (lf 2885984291)) (node (lf 120410416439491) (lf 16443572328) (lf 120410416439491) (lf 120410416439491)) (lf 811059) (lf 94565113888779)) (node (node (lf 103915460059301) (lf 8265096208204882935862) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 130853293113386) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 1008922871206674439))) (node (node (node (lf 1138699) (lf 864776897878818844) (lf 1138699) (lf 1138699)) (node (lf 1414164371814629418) (lf 981901273039798344) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 14967070935) (lf 3178821)) (node (node (lf 102815008776339) (lf 8043699245025388494892) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161600707) (lf 116555749605460) (lf 14161600707) (lf 14161600707)) (lf 62129454243913) (lf 3449251)) (node (node (lf 12148056227) (lf 98963160629300) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 11811553300) (lf 112713566560397) (lf 112713566560397)) (lf 2023543) (lf 1026919677798285323)) (node (node (lf 4228243499) (lf 100063075188790) (lf 4228243499) (lf 4228243499)) (node (lf 186922681647172) (lf 122059750096976) (lf 186922681647172) (lf 186922681647172)) (lf 3326223) (lf 1008926169741606923))) (node (node (node (lf 112161729912970) (lf 954848890023739420) (lf 112161729912970) (lf 112161729912970)) (node (lf 12953559213) (lf 125351842578504) (lf 12953559213) (lf 12953559213)) (lf 17248821457) (lf 3359055)) (node (node (lf 1279039888305586188) (lf 8265123224305089069100) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 116561924366530) (lf 117655261233238) (lf 116561924366530) (lf 116561924366530)) (lf 61030076604459) (lf 918820090991050763)) (node (node (lf 1368229) (lf 963869283418030132) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 96767358402586) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 102259413696523)) (node (node (lf 11215908654132681342992) (lf 8486457139288823463994) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16711868629) (lf 3375389) (lf 1117018059967332363))) (node (node (node (lf 5436219409) (lf 1026906484464451612) (lf 5436219409) (lf 5436219409)) (node (lf 106115691372719) (lf 981896876469731404) (lf 106115691372719) (lf 106115691372719)) (lf 6778806309) (lf 3490135)) (node (node (lf 6375596059) (lf 7084369478396991160372) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 1026943867457142880) (lf 57729259987013) (lf 57729259987013)) (lf 13503521126143666995278) (lf 85771236016156)) (node (node (lf 6862972516324592599178) (lf 1035926877456089140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 8781541981979301953572) (lf 1712209) (lf 1712209)) (lf 140753999085790) (lf 119852807815179)) (node (node (lf 12148170915) (lf 9150611983537613340730) (lf 12148170915) (lf 12148170915)) (lf 122610245001371) (lf 3211559) (lf 8486276978811053899804)))) (node (node (node (node (lf 1597587) (lf 8043618171436002656284) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 9150566950839874437184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690001999) (lf 3391803)) (node (node (lf 10256777031044682629126) (lf 8264979109117012951084) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140750441922736) (lf 981901274516242516) (lf 140750441922736) (lf 140750441922736)) (lf 131407277777095) (lf 3391851)) (node (node (lf 11476967587) (lf 8265006135112823734324) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 91268860657676) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007251) (lf 1116987273641295883)) (node (node (lf 103915460010125) (lf 8486466144289054965814) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586627) (lf 122057602613296) (lf 6107586627) (lf 6107586627)) (lf 3547567) (lf 116555346771979))) (node (node (node (lf 614411) (lf 1008892084880998428) (lf 614411) (lf 614411)) (node (lf 105015911276699) (lf 116555346772040) (lf 105015911276699) (lf 105015911276699)) (lf 14967038111) (lf 3211591)) (node (node (lf 8043492070650799079562) (lf 7896161321232462676012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8412697199984778100822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500738633) (lf 3187075)) (node (node (lf 12148121765) (lf 8412634130898297126964) (lf 12148121765) (lf 12148121765)) (node (lf 121509793800333) (lf 15570108436) (lf 121509793800333) (lf 121509793800333)) (lf 7986798679) (lf 98963563118603)) (node (node (lf 7449600047) (lf 8043645209526441345082) (lf 7449600047) (lf 7449600047)) (node (lf 14295916741) (lf 8781541999571487998020) (lf 14295916741) (lf 14295916741)) (lf 3277077) (lf 119854284357639))) (node (node (node (lf 1302667) (lf 963856089278496796) (lf 1302667) (lf 1302667)) (node (lf 12684992669) (lf 1117019159478976584) (lf 12684992669) (lf 12684992669)) (lf 7181492323) (lf 3260753)) (node (node (lf 120956816408716) (lf 9150566939844758159404) (lf 120956816408716) (lf 120956816408716)) (node (lf 1630279) (lf 1008926170412744794) (lf 1630279) (lf 1630279)) (lf 876621) (lf 963856087935844363)) (node (node (lf 1450149) (lf 8412697181293080428596) (lf 1450149) (lf 1450149)) (node (lf 100949364644900102929465414) (lf 11140382752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 25233924200) (lf 1026922976333217803)) (node (node (lf 106114751783085) (lf 8412679170193105797178) (lf 106114751783085) (lf 106114751783085)) (lf 1843413) (lf 3522845) (lf 7517061131))) (node (node (node (lf 5570256915) (lf 1116978477548781596) (lf 5570256915) (lf 5570256915)) (node (lf 12819325111) (lf 9150593979034708475980) (lf 12819325111) (lf 12819325111)) (lf 128108474425541) (lf 3440987)) (node (node (lf 12819095707) (lf 8412535051706494795828) (lf 12819095707) (lf 12819095707)) (node (lf 1477237857281687620) (lf 1117015860944126048) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 131407076245678) (lf 837764092583575559)) (node (node (lf 837765199679471754) (lf 1116991671688364084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843418185) (lf 107763280150566) (lf 62127843418185) (lf 62127843418185)) (lf 135255903944894) (lf 981896874993221643)) (node (node (lf 12282388627) (lf 1116994970223247418) (lf 12282388627) (lf 12282388627)) (lf 990912328639266970) (lf 3162411) (lf 6862999529118679597084)))) (node (node (node (node (lf 2483134469) (lf 9150422815860589019164) (lf 2483134469) (lf 2483134469)) (node (lf 104465887019174) (lf 1035933474928508992) (lf 104465887019174) (lf 104465887019174)) (lf 12913148743045081579550) (lf 3309887)) (node (node (lf 85231410240267290920763402) (lf 864785693569187884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1008922871877861460) (lf 5033730115) (lf 5033730115)) (lf 131407143297191) (lf 3506545)) (node (node (lf 12013887651) (lf 864790092018352180) (lf 12013887651) (lf 12013887651)) (node (lf 5167996997) (lf 107761535320076) (lf 5167996997) (lf 5167996997)) (lf 1859795) (lf 864790093830291508)) (node (node (lf 846771849111306380) (lf 981884781841825846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698602707) (lf 111063828348996) (lf 14698602707) (lf 14698602707)) (lf 3244301) (lf 1117009263874179083))) (node (node (node (lf 1663115) (lf 85769423749148) (lf 1663115) (lf 1663115)) (node (lf 855787295844155546) (lf 119853881704520) (lf 855787295844155546) (lf 855787295844155546)) (lf 193520556818512) (lf 3342663)) (node (node (lf 1286173) (lf 8486457131592242069548) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 8412724221582542372950) (lf 46734412161093) (lf 46734412161093)) (lf 16712016103) (lf 774704900767711243)) (node (node (lf 1026919682631049378) (lf 8043735278220454035508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 990904631520952460) (lf 11408850966) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712130791) (lf 954863182198259723)) (node (node (lf 11745452199) (lf 102262098165818) (lf 11745452199) (lf 11745452199)) (lf 52232641372183) (lf 3277079) (lf 123152819290123))) (node (node (node (lf 1695903) (lf 981870487788011548) (lf 1695903) (lf 1695903)) (node (lf 35738356244527) (lf 8412670172889455689804) (lf 35738356244527) (lf 35738356244527)) (lf 106993846205060452603936802) (lf 3391829)) (node (node (lf 120958896808076) (lf 1026915280154820652) (lf 120958896808076) (lf 120958896808076)) (node (lf 98531217785703672605851654) (lf 1026940568922259546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 925741) (lf 1008892087766876188)) (node (node (lf 127555161342116) (lf 8412724202890844700724) (lf 127555161342116) (lf 127555161342116)) (node (lf 16040730831) (lf 13288128544) (lf 16040730831) (lf 16040730831)) (lf 2007229) (lf 102263910432826)) (node (node (lf 1466419) (lf 8412697184591615311930) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3277089) (lf 136347495825419))) (node (node (node (lf 29139004465171) (lf 7527082324569524437036) (lf 29139004465171) (lf 29139004465171)) (node (lf 7084410014100092207262) (lf 1035940071998275660) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1099005867797004452) (lf 3318163)) (node (node (lf 53328528777233) (lf 7084387492795500675124) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979623499) (lf 125351842627684) (lf 58829979623499) (lf 58829979623499)) (lf 62129856716849) (lf 918828891312324652)) (node (node (lf 3288703019) (lf 864791191127326774) (lf 3288703019) (lf 3288703019)) (node (lf 101553310987325458780586000) (lf 122056931524646) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249018081) (lf 112157300195339)) (node (node (lf 1482805) (lf 918839884214009920) (lf 1482805) (lf 1482805)) (lf 14832853197) (lf 3211569) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 548875) (lf 7822239228152575868956) (lf 548875) (lf 548875)) (node (lf 1098981675319574692) (lf 954868681233039424) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 14832804045) (lf 3391797)) (node (node (lf 46732801187861) (lf 810742498443296812) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926222913568) (lf 963886875604074580) (lf 175926222913568) (lf 175926222913568)) (lf 61029942616103) (lf 3514795)) (node (node (lf 10625756967207516225552) (lf 837768493851426868) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 113813212455107) (lf 1117019159479058534) (lf 113813212455107) (lf 113813212455107)) (lf 13577312605488242360368) (lf 1008900880973791243)) (node (node (lf 3288702989) (lf 918834386655871030) (lf 3288702989) (lf 3288702989)) (node (lf 14027440332) (lf 111062083518506) (lf 14027440332) (lf 14027440332)) (lf 3227907) (lf 963886874261880843))) (node (node (node (lf 188423) (lf 8412580074508629049372) (lf 188423) (lf 188423)) (node (lf 1107989974220161190) (lf 112157300195400) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101321431) (lf 3506497)) (node (node (lf 102814874558611) (lf 94565114118188) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 1026937270790029396) (lf 14161584323) (lf 14161584323)) (lf 66527500755045) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 1008905279020531764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12248998395249496195084) (lf 10334978068) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2007269) (lf 981883680853491723)) (node (node (lf 4228259887) (lf 1026920778115612726) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 127556637229126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244303) (lf 117657073172566))) (node (node (node (lf 112711552966797) (lf 8265096193911231774748) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107373) (lf 1117015860944044104) (lf 12685107373) (lf 12685107373)) (lf 15101321425) (lf 3260747)) (node (node (lf 1279039888305635348) (lf 8265105209906579554348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 9150611998930776129622) (lf 125907840311491) (lf 125907840311491)) (lf 7181459531) (lf 864776894657298443)) (node (node (lf 12282355879) (lf 9150539922645040398388) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 90170288537626) (lf 6376005711) (lf 6376005711)) (lf 16577781975) (lf 100064887128118)) (node (node (lf 1450033) (lf 7896161328929044070458) (lf 1450033) (lf 1450033)) (lf 14967038151) (lf 3244315) (lf 125351842578439))) (node (node (node (lf 5435957261) (lf 1008892085552283676) (lf 5435957261) (lf 5435957261)) (node (lf 11732412989545260630046) (lf 963882477960216652) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15504007331) (lf 3359063)) (node (node (lf 6375612447) (lf 94565517049900) (lf 6375612447) (lf 6375612447)) (node (lf 126458200121538) (lf 1117012562409242714) (lf 126458200121538) (lf 126458200121538)) (lf 62129856929895) (lf 85769020735499)) (node (node (lf 90068884478223274941366282) (lf 1026919678201331764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 114360215797796) (lf 16040714439) (lf 16040714439)) (lf 16577847519) (lf 1116998268757737479)) (node (node (lf 3691405347) (lf 9150593969139103825978) (lf 3691405347) (lf 3691405347)) (lf 1558295504352788506) (lf 3260709) (lf 7822194192156302082076)))) (node (node (node (node (lf 1335435) (lf 819740901605031964) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 8412697187890150195264) (lf 1499191) (lf 1499191)) (lf 53332690034775) (lf 3359031)) (node (node (lf 10182981059645553156114) (lf 819749697698054188) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1153027620231151792) (lf 8412697198885266473044) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 108203214782563847118798886) (lf 3359079)) (node (node (lf 6644080675) (lf 7822284277342989189172) (lf 6644080675) (lf 6644080675)) (node (lf 927853687049044106) (lf 9395404812) (lf 927853687049044106) (lf 927853687049044106)) (lf 679987) (lf 94567328989228)) (node (node (lf 103915460059277) (lf 954863183674900534) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839167571) (lf 8781541985277836836906) (lf 5839167571) (lf 5839167571)) (lf 3350935) (lf 1008922871206674443))) (node (node (node (lf 106507) (lf 9150449837458353291292) (lf 106507) (lf 106507)) (node (lf 1414164371814629402) (lf 1008922871206674504) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14967070927) (lf 3195205)) (node (node (lf 120409073901723) (lf 8265060173910305767468) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 1117009263874359380) (lf 15235342531) (lf 15235342531)) (lf 66527500755017) (lf 3473785)) (node (node (lf 15369281699) (lf 98963563282484) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849485) (lf 12751192084) (lf 121509793849485) (lf 121509793849485)) (lf 8121147495) (lf 1026919680415924276)) (node (node (lf 7449468971) (lf 1116992771199942710) (lf 7449468971) (lf 7449468971)) (node (lf 186922681647124) (lf 127557308317776) (lf 186922681647124) (lf 186922681647124)) (lf 3178773) (lf 1008926172627337306))) (node (node (node (lf 385041) (lf 954848890426392604) (lf 385041) (lf 385041)) (node (lf 12953559197) (lf 1117018059967332424) (lf 12953559197) (lf 12953559197)) (lf 1153045214564942032) (lf 3178833)) (node (node (lf 103914386186381) (lf 8412697176895033917484) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358017388738) (lf 1117010363385987158) (lf 125358017388738) (lf 125358017388738)) (lf 13355938164155175485482) (lf 954848888546885639)) (node (node (lf 1450151) (lf 963869283820683316) (lf 1450151) (lf 1450151)) (node (lf 7449731147) (lf 122056126218266) (lf 7449731147) (lf 7449731147)) (lf 206716307161192) (lf 954865381221548043)) (node (node (lf 11216124826914795126800) (lf 954865382698156090) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1761493) (lf 3391773) (lf 126450951569419))) (node (node (node (lf 1543675923) (lf 1035913683316555804) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 9150566957436944203852) (lf 12953575607) (lf 12953575607)) (lf 7047258149) (lf 3539287)) (node (node (lf 4228112407) (lf 7822239241346715402292) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 1026943867859796064) (lf 57729796874311) (lf 57729796874311)) (lf 13503521126143398363182) (lf 1116978477548142603)) (node (node (lf 783720904639398026) (lf 1035926877858742324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412361) (lf 93469628776486) (lf 53331750412361) (lf 53331750412361)) (lf 140753999085758) (lf 126453166161992)) (node (node (lf 12148170899) (lf 1035930176393625658) (lf 12148170899) (lf 12148170899)) (lf 999920078253867210) (lf 3227943) (lf 774704904928591900)))) (node (node (node (node (lf 1597603) (lf 8412553052910864777244) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 9150593972437638709312) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690001951) (lf 3440955)) (node (node (lf 10256777044238822162438) (lf 837764095804915756) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140750441906352) (lf 9150566961834990714964) (lf 140750441906352) (lf 140750441906352)) (lf 131407143526599) (lf 3285391)) (node (node (lf 12013838499) (lf 8412580087702768582708) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 93467883945996) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 1116987274916986924)) (node (node (lf 846773498580123812) (lf 963870382929657910) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698586323) (lf 127555160834096) (lf 14698586323) (lf 14698586323)) (lf 3383707) (lf 116557561544788))) (node (node (node (lf 1155211) (lf 1026906483658915868) (lf 1155211) (lf 1155211)) (node (lf 102816351084699) (lf 116555749425224) (lf 102816351084699) (lf 102816351084699)) (lf 8265145767599913156766) (lf 3227975)) (node (node (lf 8043618172539944263818) (lf 8043735273822407524396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 981902373625217110) (lf 1613893) (lf 1613893)) (lf 66528037642313) (lf 3219847)) (node (node (lf 15369347237) (lf 918833287144243252) (lf 15369347237) (lf 15369347237)) (node (lf 990906280989769924) (lf 10334978070) (lf 990906280989769924) (lf 990906280989769924)) (lf 7986798647) (lf 98965375549492)) (node (node (lf 11879702699) (lf 8265006138411358617658) (lf 11879702699) (lf 11879702699)) (lf 1098999269653364932) (lf 3162391) (lf 119854284357643))) (node (node (node (lf 1433739) (lf 963856089681149980) (lf 1433739) (lf 1433739)) (node (lf 7084401006900703232156) (lf 7517061192) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6913024035) (lf 3293521)) (node (node (lf 120958896808090) (lf 1008900881645305900) (lf 120958896808090) (lf 120958896808090)) (node (lf 43435608825923) (lf 1008926170815397978) (lf 43435608825923) (lf 43435608825923)) (lf 876589) (lf 963856091493089308)) (node (node (lf 15637815461) (lf 981883681927544884) (lf 15637815461) (lf 15637815461)) (node (lf 14027448523) (lf 11408850976) (lf 14027448523) (lf 14027448523)) (lf 1153058410315284712) (lf 102261695397899)) (node (node (lf 12953460911) (lf 963872581952913466) (lf 12953460911) (lf 12953460911)) (lf 2040021) (lf 3178785) (lf 9329049706))) (node (node (node (lf 12013756563) (lf 1116978477548830748) (lf 12013756563) (lf 12013756563)) (node (lf 12819325103) (lf 1026932872340865100) (lf 12819325103) (lf 12819325103)) (lf 125909316706469) (lf 3490139)) (node (node (lf 14966579355) (lf 8486322028001467220020) (lf 14966579355) (lf 14966579355)) (node (lf 1477237857751474246) (lf 1117015860944175200) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 7584211025) (lf 837764098019508268)) (node (node (lf 1417261) (lf 8412553067204515938358) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 108862791794726) (lf 62128917192781) (lf 62128917192781)) (lf 2105593) (lf 1008918476045942860)) (node (node (lf 12550824099) (lf 981890277923422272) (lf 12550824099) (lf 12550824099)) (lf 999919527894007962) (lf 3195179) (lf 7084360458003596869660)))) (node (node (node (node (lf 4630618117) (lf 864776895194464284) (lf 4630618117) (lf 4630618117)) (node (lf 1107989974220161190) (lf 105560633327680) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025195735) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 864785693971841068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644342851) (lf 1008922872280514644) (lf 6644342851) (lf 6644342851)) (lf 9076870068535266394278) (lf 3359091)) (node (node (lf 15235113123) (lf 9150449850652492824628) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 111060070252556) (lf 42336231399437) (lf 42336231399437)) (lf 1859763) (lf 98960878764043)) (node (node (lf 846773498580074636) (lf 1008906379203444790) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134467) (lf 114362363281476) (lf 14430134467) (lf 14430134467)) (lf 3260685) (lf 981902372551442443))) (node (node (node (lf 1155085) (lf 8486421093999130017820) (lf 1155085) (lf 1155085)) (node (lf 846779546229620890) (lf 119854284357704) (lf 846779546229620890) (lf 846779546229620890)) (lf 193520556818464) (lf 3408201)) (node (node (lf 18143888236565) (lf 954857686116761644) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 1008923971792142422) (lf 55531042054213) (lf 55531042054213)) (lf 16712016101) (lf 774704907143184412)) (node (node (lf 1368103) (lf 8265096207105371308084) (lf 1368103) (lf 1368103)) (node (lf 990906280989720716) (lf 13288128534) (lf 990906280989720716) (lf 990906280989720716)) (lf 16712130743) (lf 981884780365135883)) (node (node (lf 12819226795) (lf 1116994970222919738) (lf 12819226795) (lf 12819226795)) (lf 65426780905495) (lf 3293463) (lf 1117015860944044043))) (node (node (node (lf 1695919) (lf 981870488190664732) (lf 1695919) (lf 1695919)) (node (lf 35738356244511) (lf 954875278302806092) (lf 35738356244511) (lf 35738356244511)) (lf 15504023779) (lf 3424597)) (node (node (lf 1302559) (lf 1026915280557473836) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 1026940569324912730) (lf 127007486173379) (lf 127007486173379)) (lf 827469) (lf 1026906483658555399)) (node (node (lf 1400875) (lf 1008905279691817012) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 13959299104) (lf 13893198023) (lf 13893198023)) (lf 1810621) (lf 1116994970222805003)) (node (node (lf 3691421747) (lf 981886980865081402) (lf 3691421747) (lf 3691421747)) (lf 52232909840411) (lf 3326241) (lf 136348770959472))) (node (node (node (lf 46731190509587) (lf 7896017206044386557996) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581121) (lf 112157703094348) (lf 1581121) (lf 1581121)) (lf 1099004218327990436) (lf 3342687)) (node (node (lf 53330676293661) (lf 7822257255745224917044) (lf 53330676293661) (lf 53330676293661)) (node (lf 50033081278531) (lf 1117018059967381604) (lf 50033081278531) (lf 50033081278531)) (lf 7584161873) (lf 954857684640038923)) (node (node (lf 24741897609229) (lf 954863182198407222) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 127554489745446) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17249018049) (lf 112159515033676)) (node (node (lf 169328347856932) (lf 918839884616663104) (lf 169328347856932) (lf 169328347856932)) (lf 14832853149) (lf 3244337) (lf 8412526031313100505116))))) (node (node (node (node (node (lf 548883) (lf 8264961085922410414108) (lf 548883) (lf 548883)) (node (lf 134153036538034) (lf 954868681635692608) (lf 134153036538034) (lf 134153036538034)) (lf 14832803997) (lf 3424565)) (node (node (lf 46732801122309) (lf 7527091331768779194412) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691421873) (lf 963886876006727764) (lf 106115691421873) (lf 106115691421873)) (lf 57731273252903) (lf 3539297)) (node (node (lf 1335331) (lf 837768494254080052) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 136347495825514) (lf 120410416455883) (lf 120410416455883)) (lf 974931) (lf 1008900883859898412)) (node (node (lf 3020201997) (lf 918834387058524214) (lf 3020201997) (lf 3020201997)) (node (lf 15034097870) (lf 114360618450986) (lf 15034097870) (lf 15034097870)) (lf 3260675) (lf 981901273039798283))) (node (node (node (lf 319495) (lf 8486367050803601473564) (lf 319495) (lf 319495)) (node (lf 1531963) (lf 112157702848584) (lf 1531963) (lf 1531963)) (lf 15101321423) (lf 3522881)) (node (node (lf 120407060603027) (lf 94565516771372) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 9150611997831264501844) (lf 15235326147) (lf 15235326147)) (lf 57731273498697) (lf 3408249)) (node (node (lf 10773348927599370608644) (lf 1026919677798449204) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 114912724082885) (lf 262164) (lf 114912724082885) (lf 114912724082885)) (lf 2007253) (lf 1008905281906409524)) (node (node (lf 7449485359) (lf 9150611981338590085174) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 130855172161606) (lf 1744981) (lf 1744981)) (lf 3260687) (lf 117657073221718))) (node (node (node (lf 94568470126730) (lf 8412670146501176623132) (lf 94568470126730) (lf 94568470126730)) (node (lf 12685107357) (lf 1035953265466703944) (lf 12685107357) (lf 12685107357)) (lf 17248821471) (lf 3342667)) (node (node (lf 1279039888305635340) (lf 963864885371519020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182403) (lf 1035945569153761366) (lf 125908377182403) (lf 125908377182403)) (lf 7181459499) (lf 85766739034123)) (node (node (lf 15503646887) (lf 8265105214304626065460) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 91269800181786) (lf 7449747535) (lf 7449747535)) (lf 16577781943) (lf 100063074762763)) (node (node (lf 62126769446959) (lf 8265096210403906191418) (lf 62126769446959) (lf 62126769446959)) (lf 16577650887) (lf 3277083) (lf 125351842578443))) (node (node (node (lf 3288604689) (lf 8486529180390187106332) (lf 3288604689) (lf 3288604689)) (node (lf 106115691405495) (lf 8412697194487219961932) (lf 106115691405495) (lf 106115691405495)) (lf 1035953273856082082) (lf 3408215)) (node (node (lf 2080595991) (lf 1116987273641803820) (lf 2080595991) (lf 2080595991)) (node (lf 126458200178887) (lf 1117012562409291866) (lf 126458200178887) (lf 126458200178887)) (lf 62129856929839) (lf 85771235967004)) (node (node (lf 102816082665643) (lf 1026919678603984948) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 122056797306916) (lf 16040845519) (lf 16040845519)) (lf 16577716415) (lf 116553870278663)) (node (node (lf 12282405043) (lf 8486529196882861523002) (lf 12282405043) (lf 12282405043)) (lf 122610379350171) (lf 3309861) (lf 7895981168451274506268)))) (node (node (node (node (lf 1597579) (lf 7084387479601361141788) (lf 1597579) (lf 1597579)) (node (lf 30239992635415) (lf 981890278997311552) (lf 30239992635415) (lf 30239992635415)) (lf 53332690034767) (lf 3522871)) (node (node (lf 47832447049751) (lf 7527109346167288709164) (lf 47832447049751) (lf 47832447049751)) (node (lf 140750441922748) (lf 8486484175180238897236) (lf 140750441922748) (lf 140750441922748)) (lf 108202919607636519910162470) (lf 3457383)) (node (node (lf 2886000675) (lf 7896071253637961613364) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 84671790792716) (lf 981897982156300426) (lf 981897982156300426)) (lf 1666396739890462770) (lf 94565516541963)) (node (node (lf 97318390243469) (lf 954863184077553718) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 108863462883376) (lf 6107603027) (lf 6107603027)) (lf 3449251) (lf 1008922874092453972))) (node (node (node (lf 221195) (lf 918820090991411228) (lf 221195) (lf 221195)) (node (lf 1414164371814563866) (lf 1026937269984591944) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14967070879) (lf 3227973)) (node (node (lf 120409073868947) (lf 918828889097732140) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 1117009263874408532) (lf 14161633475) (lf 14161633475)) (lf 66528037642341) (lf 3506553)) (node (node (lf 125905692565667) (lf 1116991671688036404) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 13288128532) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479) (lf 98965375500340)) (node (node (lf 4228243495) (lf 1116992771199991862) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 130855843250256) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195157) (lf 1026940568519524363))) (node (node (node (lf 385031) (lf 8412679153700431380508) (lf 385031) (lf 385031)) (node (lf 12685058221) (lf 126450951569480) (lf 12685058221) (lf 12685058221)) (lf 1859683) (lf 3211601)) (node (node (lf 121506572230797) (lf 981879283881033772) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554259650) (lf 1117010363386036310) (lf 125358554259650) (lf 125358554259650)) (lf 925803) (lf 954848888546885643)) (node (node (lf 15637815463) (lf 9150548929844295155764) (lf 15637815463) (lf 15637815463)) (node (lf 6375989319) (lf 127553684439066) (lf 6375989319) (lf 6375989319)) (lf 206716307161192) (lf 963872580610506763)) (node (node (lf 11216124835161333678096) (lf 954865383100809274) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1843415) (lf 3440925) (lf 126451354222603))) (node (node (node (lf 1812111379) (lf 1035913683719208988) (lf 1812111379) (lf 1812111379)) (node (lf 12953575599) (lf 1008918473831350348) (lf 12953575599) (lf 12953575599)) (lf 6778560549) (lf 3359067)) (node (node (lf 6375596055) (lf 8043600170231632674868) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 1035951067114553440) (lf 57729796874309) (lf 57729796874309)) (lf 16040911055) (lf 810742494416699403)) (node (node (lf 837765199746654346) (lf 98963563561012) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62127843434569) (lf 96768163708966) (lf 62127843434569) (lf 62127843434569)) (lf 140753998954686) (lf 9329049672)) (node (node (lf 12550856883) (lf 102262098444346) (lf 12550856883) (lf 12550856883)) (lf 999920078253867162) (lf 3260711) (lf 774704905331245084)))) (node (node (node (node (lf 106663500726410) (lf 837755299711893532) (lf 106663500726410) (lf 106663500726410)) (node (lf 11437512780695877238806) (lf 1026926275271098432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 105784551419033653416149022) (lf 3506491)) (node (node (lf 1269787) (lf 837764096207568940) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8412724220483030745172) (lf 1597507) (lf 1597507)) (lf 131407143526567) (lf 3309935)) (node (node (lf 11476983971) (lf 8486367063997741006900) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 96766418878476) (lf 44535388921925) (lf 44535388921925)) (lf 2023635) (lf 837768490630152203)) (node (node (lf 792728653582860428) (lf 963870383332311094) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 114361960628286) (lf 14295916739) (lf 14295916739)) (lf 3178765) (lf 116555749425159))) (node (node (node (lf 1269899) (lf 1035913683047874588) (lf 1269899) (lf 1269899)) (node (lf 855787295844221098) (lf 117654858416200) (lf 855787295844221098) (lf 855787295844221098)) (lf 1843297) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 8265096202707324796972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734143692867) (lf 981902374027870294) (lf 46734143692867) (lf 46734143692867)) (lf 136904835916005) (lf 3416479)) (node (node (lf 15369412773) (lf 918833287546896436) (lf 15369412773) (lf 15369412773)) (node (lf 936861435992506508) (lf 262166) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986667575) (lf 1116991671687872523)) (node (node (lf 12819243183) (lf 9150449853951027707962) (lf 12819243183) (lf 12819243183)) (lf 1761367) (lf 3211543) (lf 119856096477274))) (node (node (node (lf 1695883) (lf 8265123215508996046876) (lf 1695883) (lf 1695883)) (node (lf 1564735) (lf 136347495776328) (lf 1564735) (lf 1564735)) (lf 7181459523) (lf 3342673)) (node (node (lf 990895282651873420) (lf 1008900882047959084) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56630687899719) (lf 9150593986731289870426) (lf 56630687899719) (lf 56630687899719)) (lf 925797) (lf 981870486713761803)) (node (node (lf 1908901) (lf 981883682330198068) (lf 1908901) (lf 1908901)) (node (lf 14027448519) (lf 11811553312) (lf 14027448519) (lf 14027448519)) (lf 2105565) (lf 102262098051079)) (node (node (lf 12953460909) (lf 963872582355566650) (lf 12953460909) (lf 12953460909)) (lf 2040033) (lf 3211553) (lf 136347495776267))) (node (node (node (lf 14161240211) (lf 7084360466799689891884) (lf 14161240211) (lf 14161240211)) (node (lf 12819292335) (lf 1026932872743518284) (lf 12819292335) (lf 12819292335)) (lf 128108474179749) (lf 3539291)) (node (node (lf 14966841503) (lf 819754095341912116) (lf 14966841503) (lf 14966841503)) (node (lf 1477237857751474244) (lf 1035953266137808996) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 7584210993) (lf 864785690750451723)) (node (node (lf 26941055131685) (lf 837769593363054646) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 111061815083046) (lf 62128917192777) (lf 62128917192777)) (lf 2105569) (lf 1026932871938015239)) (node (node (lf 12550824083) (lf 1008911876090298432) (lf 12550824083) (lf 12550824083)) (lf 15101305051) (lf 3244331) (lf 810733699665920028)))) (node (node (node (node (lf 2483200005) (lf 7822284264148849655836) (lf 2483200005) (lf 2483200005)) (node (lf 135252682399922) (lf 1116998268758081600) (lf 135252682399922) (lf 135252682399922)) (lf 123710025195727) (lf 3375425)) (node (node (lf 85232590957989897410068490) (lf 9150449846254446313516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 9150593983432754987092) (lf 5033746499) (lf 5033746499)) (lf 9076843046387410583718) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 954862082686779444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996941) (lf 114358605185036) (lf 5167996941) (lf 5167996941)) (lf 1728691) (lf 918833285130780683)) (node (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 127556503011396) (lf 14430134419) (lf 14430134419)) (lf 3326221) (lf 1008923970718318603))) (node (node (node (lf 80999653353768227677749252) (lf 918820093004709916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855786745484361882) (lf 1026943867054456904) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457250336) (lf 3457353)) (node (node (lf 18143888236557) (lf 954857686519414828) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 8486529212276024311894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136355080093924) (lf 810733698323546123)) (node (node (lf 10846928735012479320070) (lf 8486457135990288580660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 13959299094) (lf 1695823) (lf 1695823)) (lf 2023655) (lf 1008906378532012043)) (node (node (lf 16040452267) (lf 8412634134196832010298) (lf 16040452267) (lf 16040452267)) (lf 12618104422856248672326) (lf 3326231) (lf 1035953267949748324))) (node (node (node (lf 113261375897738) (lf 9150566931048665137180) (lf 113261375897738) (lf 113261375897738)) (node (lf 35738356211759) (lf 954875278705459276) (lf 35738356211759) (lf 35738356211759)) (lf 15369789635) (lf 3473749)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 9150612001129799385178) (lf 127008023044291) (lf 127008023044291)) (lf 827437) (lf 1026906483658555403)) (node (node (lf 58827831877675) (lf 1008905280094470196) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 15570108448) (lf 14966972619) (lf 14966972619)) (lf 140753864720572) (lf 954868679756480523)) (node (node (lf 3959857203) (lf 9150566947541339553850) (lf 3959857203) (lf 3959857203)) (lf 1558297154224275530) (lf 3178789) (lf 6862963500321660567580))) (node (node (node (lf 46732801122323) (lf 8412526040109193527340) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356162593) (lf 1117004865827848268) (lf 35738356162593) (lf 35738356162593)) (lf 1099005867796758692) (lf 3408225)) (node (node (lf 53330676293649) (lf 8043618184630142189620) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979639883) (lf 1117018059967430756) (lf 58829979639883) (lf 58829979639883)) (lf 7584161841) (lf 954857688331354156)) (node (node (lf 3020251173) (lf 1035927976699035702) (lf 3020251173) (lf 3020251173)) (node (lf 101553901350691461298487312) (lf 130853024677926) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17248821441) (lf 112157702848523)) (node (node (lf 169328347856916) (lf 8043735284817523802176) (lf 169328347856916) (lf 169328347856916)) (lf 15101305045) (lf 3260721) (lf 810733701947621404))))))
set_option maxRecDepth 524288 in
private def p21426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8c1704c4783be08aa602c32100811ae61ab82e08b0f024c5f285868d6f0d5c1c146b585420b2a2f7c5a10bdd1ace2d08c848d57024c640809c8d431a8413d46a38b12180a350c1c30ad51a762a0856a8d332fec2dd8be28d2f007c26b81248d2b0a9c15285208d1f15dc2a084250ad51a362f185f68447018c00d81810d19086e10d8519044517c62f882da8d1b00b462c4689805a3182342c027189519a60308c62839f06940e7409b805e026a09fc027027d010e016804282cb00c40b2409d805e027204fc02f013d0b6e01482da807f00b401f430380660c0a16cc02905b1024e0128092812b009404a4091804a0242180c0330601010601680408c831aac33445cd8d6e17322c2c6a30b09178e35185e28b631a8c2d845a18d6616822c0c6b30b0118a635986408c4f18a431346198c521862305c6290c15174e31485d28d071a1434146758d0a19d2335c6850cd5198634286608ba31a142e8467d8d321a3a324c6990c9118fe34c863e8b131ae42c443538d720d4a33dc6b90d19187630e867c8caf187432b445b8cf6116a325c67b0d2d179e33d85e68bb71a542ed45838d6a160a316c6b50c59178635a85e08a1f1a8428745898d3a143a22dc68908b50d4e32583528013162400445878b0e00222c2c5850011160e2c180088b0316040044bfb804e311a5f1c071004a314a5efc03918092f1e2918bfa809700d4025447b8a4a11ea104c52904110c3601d830c862300ec1884173807205ca0b5c03902d505b601c816c82df00e40b74171807205c2024c035009111fe292847e88fb149423e43b58a4e0ed2103c529040d082e294820a840b14a410245558a4615525dfc037177d02ce01b80b2816300dc05840b7806e02da30dc52917c5034e1548bde81a3034c2ae80d0852719ec30d428b8526156414546478c3a191a2e0c6b30b81169e01c8bc68283009c0a040518b4e0142644c35900bd3186630804283ab075402f45b38d2a16ca080c27f0201311e0d48c468c871ad4321430f80760c3a62bc05118ae024a189c03b0625321e13f881c990b19341be45ab8b560142641c259020116862d080509897312c0a0469f8d6e1a7c28741cf84fe073a640c5b90b89313e0048051189e160a63fc05d070d18be351862e8c77187431d4c6198c201422d1c5a300a13146114805118a2026a63ecc7b0509184e1c8840d07c1058e01881628b3f1adc309418f8cae18742cf4047806a063c0234c7b8d52188a2c6c58d0cad16462c886608ce32ff421e46118d6e19c22cac5950c211aa635586a88b5316a4028465b8d6e196a63cc1df03fd31de61981fc98eb077c0fe4c738c1618a43588bbc98e3182c31486b10aa131be1ad805e98d7077c63545f582ca014462785f48be71acc2f94c558062014462a8c468bdb1a8c2f64c6d817a0402635c1fd183e08b2634c6b90c21319e619854e986b30d42a745998d6a1662622cc450399319635a85f498ab31542f64c5b804e316a631c0df017e01440208c618b421acc2cb4c5f80c606040e64c5d806a011a2c6c0510b1a16aa2d2c5a500a118e602882db0b4a18d635186348be317c433d863898b7043c0a0460180e2180262cc03f039617ee2cc86b50bf5180630080508b731a8c2dc4c578b72315635185a48c03169c5f280908b17162c30045b58d6616d22e3c6950b8d314e07380908bd31acc2f445c38d6a170a318c6b30c6131462e18c4f8d6a168a2f7c5d5020502d601b80b48b7716ec34a85ee989b175c2d7c6b50b5d312601c8c4897bb00ec5ee46938d6e1a4a625c5f100a2162c2d44c49837a05ba623c10f027d311602885f90d661682621c4cf11d102e601b80b88c1f0ddc25a8bfe8b27164c3074c1f983e1842620c377087530fe1d68c3d8cc215442c8c5910d5d30ee29684ad0a9930e604c80c4986f19840ef85910c1207fa608cc110c2130d60ff8c338d4e181635b860498631a9c2a84c2f871a0eb21dfc53305ae0efa616c50d03fd30ae07e843c985319741d64c278d06164431282828c3f0e3c1f045958b2a187c1414c258506085430f860d8d721832611c65b0d6e19fa610c0fd0505306e1c883e08c0f090c60d458f8c0e0a0c2c78622983f1ae43014c1d83ba07fa60dc52703d2081a60cc5cf0cbb1aac32e466f8cde1ae42e54c178a7215b260ac65918271ae43374c118d721a92607c3bf0cb2199635c8664981b08e411d81f502d9301e60385209817173c604c6ab0c0d301e008801308cd301608e81bf02d9300e126855e98031014164833497ff153421d8bfd8d521aac34044798a4a11e25fdc5750aa92fe61c683aa97ef004c1654bf5822a044c11e4bf3847208f401c8113037a05b25f8c26904712fbe0e685e90d6617e25f6c24504792fae2bc8be98496157a5f3c63717cb1a542dd4be3848607a41024be180ae005a5efc35d05c12f761af831297b723a412289f297b30d9c02f4bd788020ce25eac4010679227e44f8245136d2f4e1ac838697a318c4359864c979f0d5c1c34bcd8262005a5e5c40904a6157a5e4c4090abd2f1e0df816e8d171adc3454bc58a262f0e200855e978314bc2a84bbf80ee02ca5dec5310aa12eee1cb8399002d2ee65dc84d5026e25ba5dcc135026e22125dbc1e304b208aa0a4c11703760522539c40d07220f7a1b9c37306ee29ca5dac2d705e1) (ReplayFast.packedGroup 6 0x2e326b8c4491ae135e60618061008108962a482249aef16c42e24c6181863182629c01900c2314a6bac4791ae7146c1da4d718896157a6b7c181008535b622e8478882f105c30e85be8b1b16341bf4d6b82be2eda6b4c5910aa5359e12380b29acb16441d54d6381fa110262dc1a918b535860c08c449abf02a40f7823898e331c463c4d5d8d4e181460e46378a9a162435240038c6e18d45f285a50006024a6adc45d08f5351e2948d468cd300bc3344d598c0a080a629c0c318a5327e1998c9e9aaf011419e4d55853e0c026a9c60503f9314e0208c530115308e61183b0978f14e45e34d4b848e352a6a8c38d077d353e29e86f09a9b094c6804d4b87fa02a406a4d498c0a07fa6a3c2511791350e22e849e8d0b068c3424c2581ce03a46124d3983de34c61228238828306c40a04d0386ca0b8a67fc5430ad917de2c285f702c9339e1238bc885630ac42904c7381ce01c405e86aa97d3330c2a94b9389a6261a5b3ca7d09c2239253dc4d314f52c962698a5e9643134c42047a7879e1e9a586ca7b09ba2bda3d3c52d0a5e2b242988997161a09dc13c8b21084e1e9c02f4b218f4e15dc295856b09de017a586c52f0a5614b456487a70aee15bc2b68429084e13c402f47d58482340a3dbc66f018d1eb629f856a8f4b14b42a6478f8a9214823c4c57f17d11d162a487028e2b141c2848d388e23100c22647078a8609b4698470387360fb415483c88e0307b410244cb96da2ddc2658b7e8df714ec378c57d0aa91b6e01a80390272066a368c1330415061e205843e82ab061c0aa83d70de21b420aac6f102aa1b463ea87148d7b0fec3be415582aa1af41e887a482f305e419b46bd89aa0f44380415582aa00d401b80d082ab14e41ea815482fb0a7c6274155876e015c0298711086a00dc0aa86d10f1e2c343c441558e8a1c4435e857d0aaa0edc02b8053086a078c01d8035071a05540be86db0f5a026437d856f04ae05e411683370c2a0ad4673417d881a1eda0bcc057070d055601a8b2100722e240bc817d172605545b346bd876e015c0298435006e1c1c35e8703161b02642068b4c8e231c443be8d470df61df602b803b006a33fa388c3fb1a8e0fec37d450f8a1e19841d546ff88120ce237dc4e10ef91bc638886f11a921bfc0f185310df502fe5938b25017e2c32386c3f71a851bee01d80390aa21a9c63986fb1a961a7c38684c5098e2e126a5c03b006e0e2c1c78cab0e0535263788d49006a00dc6a586bd049a03626a5cd3d0e0602645de86a70c220f4c1e687070c261c026a4c4051a8f31cc37d4d4598e207fa639c4d30e1913b663981fe869b0d34276864b0b51350e01d803708420fc26a0c4a108f51df626a877c9a7f0e3c1d64d3d807600dc1fc8d329a7718243308c2e9a730eb469bc1ff1a6b182c3314d33872a0fca3eec0350072066a3ecc7d9099e1f72698c5790add34be20583e08333092c01a803903311f5626d87dc8f6f136c3db47118e22136c3ea47458e8a1bc2696c4cf09b21df2695c39b08560fd23e4c7110faa136c3864711899e1354388419983ae06623e1c7c309ae13443ea47c38f86133c3e445938a6208542a885930d611d1626a874499ff0e1c19c40d7806a00dc20180d68eb716441d646f5849633fa0c3c6f509b61d6a08ec605030e080a08dc11b023a1482694c40d0c2219fc21e4d278096094c0244d25804e04242c04d2385420b8a690c1890095347e1b282e69a3b0d5c1c24a51896612bc5284d1b895212b42528a4a99af0e6c66b4d1999862ef268bc3650ad534561e282ad0ad612541714d1387ba0c020dbc1b704f5344601c81bd00bd343e310828298af009462b4d0d8aee15aa685c5470a41342602185fb0399341e1e2835d86c60b9a154c35d0551081e0f38251040d341660486229a07099c0f782369a03102402280da99ff075c14a4cfd8266081267dc57d0abd0ffe1ff855e99f30e6c1f74cf7871a032460c83ac99eb173433f4cf3856a0eaa154c2a905c533c619582a3059533be28e847c99db0e541da4ceb82720812674c5490791092612481370415339e32e83aa99cb04b400b4ce383ce0822670c2c908f9337e30a8c0918f133762a4821e99b70ff466b4cd98cfe10ea66bc0a907dd33562308016985300bc0198caf071e30a43394cd38cfe1a0432d86a9075a141c2a84cd1999a07fa667c46108be005a666c5090aa1332e1ca83ec9993145c1f64cc78a4a157a662c2450abd330e63d82828f9f021406447cd8f9e133c3e64cc184ae0a0a65fcc690b9532f60ef82309977075c14645678ace08e265cc02f005a32de07e80c6996b184c3398cb38d521542658c36109e532be1c783e4995b157419a4cab87f60fca654c2a105c12f56187831305462f5201fc0c3007d329e20180da994b06e4651c35b09e532861cd83ec977f0fa45df4077816202d403b83ec8933125424c8520993f06442af4c9d880e157a64dc2ad05561482628c031035631422f3c4010669048e09185e70b792fee108806d17f616ec0484c9986ae0b8a64bc40d0205325628a85549927079c1024c918a8215dc212856e991f06e40ec4c8d835a1692645c5790ad93226202855e990b03dc6444c8181ee2f62346c10b02ca1a340924c6385320b62630c103008216642eb4c598d2a0b3a5ecc1c317b1314e2d8859a9897)) (q (ReplayFast.packedGroup 6 0x3ade2a0851b1d6d3af6204877d1d4e14947548e9708be0e7423e8e2703b611e42508c431d4704846fa8ea29d77133c5194d659aca154a72ec51d08c2397275ccad7071e2a7a75bc0371d0a3a5a75acad51d67133c5694eb19d2a08da757ca9d099e2a6a756c037001a3972755c12d1d2d3aa6230812d08f93a9e1ec8e6396ce398a66cc613081a3362752c35f06c2393274dc0971d353a8e5dc84cf1d43136c4414929896a24a274fc96f096a24aa74ec925096a257a11cc239047600e474a4e9b881638ea74cc037007208ea74bc2471d2a005c0528e5c9d2b07d40fb80169d2700dc01a80d8981b08ec11c80390a32303271dce3b1d150a3e134828e9cc7101c1da88b10a3e146c1238ce11cc62fca710ce210675398e01b8e62981b15e41348c0d04763a460df856c9d1f017421a4e8d846e2f7c2904c4d811631340814e8b8af209a42b74e8984e6087a743c407076a398e28d8e6319c13a1629281f508c214825b3c2c911632d9c26984d5099e22c2300c0250c013a0e1ba837114a9233e4678e8195c6135446848cf899e233a621ce6509aa310a73fc4cf14d539f626a84cf111939ee26d888a9cf339cc73048ad89aa134c456449d893e127473bc36505c139d62928ce69ce7135426788d69ce312ec2aa46fb89761bea737c1ef04e608e2736c1ef04e608da735c621050939a650e84db1135399e26d887086230a8c1884b6796ce136426d88ae9ccb2c1c26d88e69c9b15d47264a499cca12bc25a8a489ccb2bec2598a54919f136c46748db9cca135c26d88da9ccb2bec26f88e4986730cc1014e63825a2eea730c8d509b62bc272fca6f09c2235272ec23d047206f40b64c7b81fa31ea72dc461025a11ea459c39111652ae61c68ab89cb30af41d54c3183ba1a7c6184e49828e392272bc01102d934de69b83b09cab14f410e467b8cf61a92729c1dd0a6a162266accd508f539462a382209bf30e346fc8c1c9c9f13447274c7798ee2ef2727c4df0fd9393629c856a856307740fe42af855e0ac243dc4d509a621ea725c24103de099c11c4e498a8e36a2723c51707dd391644184e11269390e0428dfc9c7b077471e4e4189a6134452d4e3f838a06526fec7151bf938f609081fc9c7714645f84e3986aa0c3271bc03d033938d61398e338a8615ba616cc2d075d38c609a819498ef077463b4e2f8f32133c3c94e2d899e1ba265fc7cf197e36c2715c4cf0f8d30a60428c289c531f4c26887c699ef021467b4e278a821482712c355070d25d663c81ff03ba25d26f1c24b1bc535666ac855089ef13dc1404c339866154a711c4af096620ea710c31306aa0cf2258c4af0962295a70fc24b19f5387670e84d1099e292a70eca5509ae292270dc0fd1ba30ddc2204d6f9ba235ba70cc0fd1c2f096468c4e158aea371a66cc61119b1384e04b8cbc9c23134456e4e0f9c022aba706c4cf15cd382e26b8ae298fb31f42a84e0989a22b7a701c2731c051eb62bb87ac9c0f15e42b5463788a614b431b4e05899e2a4a701c5430ae538062678aac8d4707743518c1c9bff12d42a64dfd8aa237ee35386050cb636ea6fccd35075937de0908df598ee154a6f9c0fd0195374e25e8dd29ab335643534def810a37ba6f8c39f0a4137be07e8c1d1a0b34141424ded80d61aca63dc28518f6153a61fc38d187d33ee2918cfa97fb11045fe85529bd732f460f8c749bd3133c5034de785ae122a6f2c2bd17f1378e0eb819c9bc3135c4f74c3f810a30fa6efc4b908f537462688dd0942f285c50e4c3f8a5e30fa6eec4d7159535766ae8bbc9bb721d40428aae9bb3302460e49e3899e278a6ebc4cf159d3756267891a9ba704d423f4dd1899e2bfa6e7c13508f5373626b8aaa9b9703f40624cf581fa110467a80c49b93370443841bb9b92287208bc117037605ca50bc4d7142d37262688a189b8f14e42b74dc581fa28826e1c4d1099e28626e0c4cf09a221aa6dfc4cf09a22bb26dec4cf09a22a926ddcc2d075936e643484d710e136de0358c449adf2c1c26b8afc92d325a426889709a2b34544b284cf12cd345626b84d112dd31861e38d1498a303a46284bfb80c23182076c0ed17f529362978a4c97b300d45ec4a51803635ba252c4a514a130160328c04807f006401f41cf80ce073a6ccc3411b31362e07a8d8a9af300646bc4d578812355a66bc3fd19ad2fc61208bf09b4b15e46d246db849e1b6a5dfc0f5177d305e2ba8c169b6b0c3c186839505460ed26d9c7531b6300bc0188cbc9b5f0d9c0df805e9b5b0d8c1e28ca88b2316445e04dab897a2f1a6d4c1ef0439369e25d8bc69b4b09b467f4c8b8a82322a6d1c51f044136860f482430471367e1b081bf09e5346e2158cf895f315dc2b74a7594ee2be426c84d714e92be653b8afb09ba29f253bc4cf09a6134453b4a53917a136c5554a4d871a0f02517c4b1095612d457c4927924e28bc04288348947128c25884af14a5291e5268d1b148d36761ca83ee8d2b148434a846588ca005a6cdc2a10d71366614d83170601365e2498d029b2b15e41474d93831231720a0c4890281178e2cd85e30249364620283b49b1f0e3c1d54c61803231826c6c3db0869362e1f580b29b1303840338c569b0f35c41c34d858a4a1e226c1c6830881360607783bb012535fe0778090839307241424d7d874e0b2a6bdc1b10352) (q (ReplayFast.packedGroup 6 0x303e1fb84030165178e5fc838d181d03067b280c10bc53d9e20383b49ecb030c2f14f6389e60d9c2b74f61837e05ca173c35705cd3d7e2bc8b0f9e1e15ba2f1cb11017a2c3a060c0c11685060600d81810bc629422ffc5db0bfd3d7603880929eb7046c0b54f5987b602ca7abc35507093d5614f834905b53d4e0f1822c9ea303d405845c38b86175a193c3270709377e22e8dde842f009401382169e9f0fdc21083ee8b2316445fc4f4d88c607c47684c9586820df224fc137093e08142ac8c9508f5127e28e847a88c7118c16f849e9e9704dc1044ef188563bc27a4c349053e0b627a3c06f01be02727a2c4451dd93cf679e86209b3b0fe46ce4f439cc610f231ec65b0c793d0669d8c789817095c73146718ce22f022b3cc1d1816031228cc5190a2e02a466d82470acd3cfe12c8f3682830d4408481409e7b167c79b4f3b810a307279cc3fd18053cde0ef822c99f70ff467d4f358ce230ea799c08507613cc61cd842b07913cbe5ba8f2d87762dea795c51d0a2a0882794c1df0b113c9e1fc855e8eb71d6c2a64e6b83c609641094dc79ae611f2147c579051d082e128820a984b15fc3884bd981ee2f62528c06314a100fe030803e8be315d46e3441d87ee10721a6c0330699062e06f8c24800700940014171831605c20a0c4890be20502682c0e11d7906166828c78823b061408e8e6a83a7074c02f4f0d8aee0fdc7864dc78a7215ac0e18dc69e4304d46ad4cfd849e33f278fc53f09e215b278bc12102ba065a652cca50ae10eae1eb89ad075615dc22483d3079e26344c089950a5e3c84353860513563c5c26d888b1e3e35c4662825312ee202c791c08518f13c7e29284d713453c5e4d588f70a52136c445868f849e157a1d5c5771e3e1a3c4ca8f17089a10841e983d7133226344d68981072214bc1d54f1f9e3e3c8c64889950a5e0f4c4c68981071a0eae1d586a71e410eae2bb865b0c220eac226840b084226646c783df056a0aec17c833513090eae20083ab05762612792c42908993c8e2bb85691e2e1132790c54d096a26aa78fc3d713593c766058c789e3715b40df8e91047601d40594cc39986153a78cc5770abd3c5e2008f15930a3c4e26c89aa9e230c1c1f643ff8aee0ffa787c27104de017a786c42108990a3e120828e9e173c2c58384d914fd3c2e26784d315013c2601a803b06750fce01b803b07e532661548c99066907b60f881ec9e0f0b2423c439f9d2a005c052839f00f13c1622e8f038a8e051c24e4f0188be0b1c23c4eff88fe11ec22f82ca823f11840968143023d329e1268ca69dfb151c24f4df19d2a37c277dc395073202e2749c4071d2537c65dd8df1002d3be6230812f08f53afe00b80a5047133e62a48ebe883b107467c4ef786d62ed277ac17705013bce163839707693b8627084d513f508f601b80390479036e2ac80da9db700ec76d4c0583e21e3e1cd878e836b06d40b5401d803a30120b8c11302e13b6e15180169d7b01b4049458f8b1e07f2171c36305c5028605080d497c30ff41d180a717c23af41f94be187fa3b841f7830d014e2f8255ccedb15722a52777c0a307dd37c6052807883db15246f841eb83d607b400b41f183e23bba778c39b1dc13bbe0f980169ddb0d641c14eeb86e21102774c701040a07ac00b4ee78a920e7c0f985208dff011437f4ee599d20f62771c1f90a413b861fe83ec97ab0e84186430597ae2f541828bdc9dbf13ec2c642e585420b9246ec36111b9129e2538b049dbb0e3c1c68ab69bcf13946f348b3871e22ca76dc38f07222a22748c2751d2208da76cc38100bd3b5e2628c3088cb118c2324ed585860ed2769c4d715253b462a4822091bf237c26a8afc9d9f0d046274ecd89be135c26888e49d9718a42cb4ec989be13444734c318a6230c275bceb70c053b1e2ba8dc71d2e10d246ec03b00bd07ee0fd88db91b6133c26a84d111b93ab615e8d8e9d2f15d460b83671b8d39ce1af84349cc30d8415783129cbb00541d24d33880e02a46994d6589422f1a3bec40d08790e7644184db12dd07ee1ce80a91cba35943be81fb1cbb0e74054824703d23b1a1cec8cf1ce639841ce88b11cea15d4621439d9ce6091c4588e750aea35940f48ead0a4a39747648bf30262025c74b8cb5073a3b1656584db118d39ce4678ec51ce53b260f482049d8b091c4588e750aea35940f48ead1886133c26a8e5d1d8a3b1e5f982049d8b091c0f48525012e029465a88c9073a2f341024cb58a5e32d20fdc1fb10f53b0e02e81bf0af2322c21a8570873b0e747134ec186be0c3a75fc39d0a413ade60983e083f707ec75b469b8d061a6a75bcdab1ac91bc625e86f08efb12f4204877d1d6d30361348c0c9d7b0d7c1864ea785762fe2751c5810c560b0274dc3e11cc7102c2b74e458a823a2a32fc3df1d360f92324c6490cbd30f62988c3d1b1d21ee43d8e449cbf00541654d0b8a4a11746854d659aca22c2456c8ad1cbd3976230845f1d2d335e2158cd69acb310c2048d650efa39742508eb69cbb398c2048ea71aca091c72e877d0a4a3af46b282471cba11f45f981db1d453af615a82c51d813ade1238e5d08f211ec1628bf51d2d3aae162847c9acb10243be8ea70a4a3af415a82c51d6e398c75f8c431aca1284755847a9d83359475fc38b1d2a389a731ce6314a7294c26784d5117d) (ReplayFast.packedGroup 6 0xc246554be180222f82495c059125530de1a48d54981b0c5c7cc497186863e7224dc49b1f2d25be2028ed492d70fdc7be44638a8a118a4aec0bd1e8d25562bb8fb292970fe4665449f897a127a4a0c2751e3524d61238ebe925709bc76149198482303220bc4171d7924161f58e5491bb0f34678488381ce3d720dac24704a606d23ffc2a306560b323d2c0631ac10a260798d10850f0a1c144855e8e5f145c6d1439d92de25ac46e897112960e744ae87a50d5a18fc495837705ee252c46e8971073a25743978919120a25043d2892b06ee136c44186af0d06110407e87ff0576353449a494b91ba3a7c4b8490591ba25c474f8905079a252a482cfc311ba25c4297854d0d5e1a0c48287ff09b635344414905873a2574397891901fa3eec22048dd8aea345425e85390aa91cbe61b88dd12e2148c6ff840907f61ffc4aa872f051e2412397c72f12960e744ae896f01323eec66c48dd91ba36125f8c51f0a2e3a2c1f48bf09bff37fc4b74d858e5e252c297839d12ba25bc4aa840d0c1e24aa46ec96f1f8a24d41fd8d1509b6149446e48f787f62faa46ecbeb11051cbe2a08579186e23dc3ff824d12de1cbc6ca826f04e2017c218856b11ba0d6c37f8ea091ef25bc7e1896f1eda1a9c7e7840b0e0e23dc6c283d112e13f3e7b6867f073a25744b7843b1f770ddc4954f6d9f9e25042a0857912de1cbc2cf86111a2a149426d888304962fac1fd8955071e3eec205843308620f840e980991eda24127ddc5790e0e3a2c2b788f7120a095c7dd4fcf92de149c61b84051bff2fac7504d858a6237fc495439d873a3612744c145028e13ca4b2c4011e311d6e2a181ef1d110e761ce875b08422554212894b072214bc2bb896f081625942a786a70c220f8426c8d15126a14942008cc51796241404c87fe986f3f1449a496592de30dc25789648eb715dc3ad4fcd828e086a7e5cfa110f52f0e2928bc29f9310046624fc589b225ba3adcfc50eb636161eb89708eb71d6c47b85430ade15ac0e1827912de1cbc2268ed91f8525ae4b584db1a2a3e84441475b8a6225bc1e783d312563a7c4a589411bfe0e34353859f0cb63a9c49a84db1a2a36143ad88830a4a24646628bcb120a1ffc7e3c2591ea602f468c4d8592de136c68a8d8511053f164b784011f87136449a49659f4225927e0c27719fd38c612581d71c613efe04280c48bfb0ddc5da45ed86b60e1a2f5c5eb0bda16642fe8a5109b2317a2fac0310be93ef67c18c9a8403077c1004fbb81323d4a7dcc1e30d3d3ede21583fb0e893ed60708102980b14946024fb38a7e109c277c4ef0ad53ec605880b701ea0fb27d3cc9b05c1344e25d8f6a99df14fc2b746a18d4215ba517c34b1a2505f6019817c928f333c09c847c924304e42ae8fa719de0812253c921128d128e2518a2f094e12cc2568af6894f28bc57f8469145e129a607cc0f1e313ba61278ee89f5b094c06a4ceb849e33aa649c24f0266324a7d5cfab1f5a3aca7d7c33d06720a8c1894fad8a5e133c1e78ab49acf359c11b4a3b899e28ea7d5c7a715a93ea62198ce89ce729ac26e8adc9cab03d4739428d8afa353c72a814f051930de4b584a912dd0ec60428c3707613e9e1638ee88d1f14a4347425184a208124f1c9e313c13e9600b8bbb05863d9a7d1c55718ba0cea7d0c1351bbd291e1a280f10b41088e0618222894b093414840db8aae036a251ca47094a128c52c4d978656012a691c43908310c9e1aa8326855b124c6918d97097e0ab423e4f9f8542365a637c359088a10d2108c211027d0b660dc8c6e8007000c16c4f9d85d2318a7cdc3cf070d046e08d81729f330d0414d83029f2f07041b284f29ddf070c6cb8365001e017a6f6c4fb1bd9038e07181a50b41325e0bb81cc878f337c79b40bf818202fa1e1c3c7078614825f6c24517d92826504882d010a247264ac1f119b92c9e1fe8eee8f2b030459345e58dce1e54042872e8b6716cc2f2409d862e3252049c0e717ca171c2ed8093192e02720c7c18f06f93c8662b8003000f001c16c4bed97da03cc11b4c8380ea02c25f1c0710b36165c2ce85b90b82176c5f18c830135359600a82ce9a5f03f461c47d1872234ba3b6c7c30f92359425087d10ede12a4790876c8fa3359425084ad096a3c843e84f9584a23a4a7c9c1371bbd30465de8c11176d3e4620282c91e113e3e0908dde9f1b100c78c4d2d9a5a1e027c5c03b006a0ce27c4c035007215640cd4d659aca1f620bec34902f93e1e01c803703de2fb2029c05500a6055413d4f85807200dc122823a97a711145e94f83802a004c0fc4f818266082a6b9c405059235cc6704cab80260e846558f5107d93dfe1228f7f02d23ac27bfc017015e08e27bec307083e0fb27bdc04903353de6230812f19c108d611a85208d3b10ac34e4d53827a1232490c94d06ee2482345c06d01de024a238c68b1aa6142c2384c678a62319c1584f7789ae2a1a542c4cf150928b6516808510653dd61978048998714c46614f7389a22ab27b8c235177e3a3271fc259176e0a040ae8e3e993b149c1298c9c9edf0f140694cbb8af2092c1368cba9edb09a41464e4984e639220f6c1ed002d3dae29e85549ed31504219856e988315bc2058c409bcf12ac6f34f6583c207fa111c27f034a088a793c5271e4d2ffe297840d17fd313603680e11899)))) (q (q (ReplayFast.packedGroup 6 0x4362a981210d4e094c0ba852d0d3e113c086847d0dba16042ef812485fb125412982450aba20243718867107a11f428d845f08c232647d480b51efa005a16ac253049e249c23e883908ba18dc41b40f9879a01ec07c422b889e1a7a07cc253049e388c41d892709523e8441b407b84a612d4256886f1f42358201fc3cd04a601ec418803f096a213201fc03f0aa61ac431386af0d061a9c2cf810f03be37d400f86a5092a094c1e6808d00f620142a486cf10621b34421817505fe03e407f839304ae3cdc115828100de042c0d0808b0b5a17cc2c085a109860bf4207836d05aa0d4a1c9c54904a61564620884c85ff154c35786830ab22fa4605843c80f700fc24a83cd011a156407e807b131228ac2a482ff0aa62fa435782570d063d0a17fc4b5152501ee087803f01fa01ec04083cd011a15640ba80990b7a095c12d825d05fe0e4c4be87690ece15242b7840b0c1e17dc14287f3196d0e4e07e80990b7a096c25984b5072631d430486050ba21a0c3108cb71dd60a140318d08872703f404c85bd04b6095c0ef855907261544283852b083219fc7a144198b3e1844118868d07c90e4e07e81df0d4e1abc35885cd0b3e1a0c3138cb704623bac142810b03010bfe07e81df0aa637d435386b1024217342cf8627196e08c4142803d1da900fe1e6810f079e1254129803f05fe2a2c04c884485ff0f3c1e68253145a125408781df010a215c1c782ff0aa61a9c32d8d8f1bea0ad4090846f10c211f4432845d0c6e218a17fc4b3095a21847d08862807f0f3c1e68253145a1254087808d076e156401f82570726021440388570a920e3c2b7840b07c219cc60486a918ea154c61d812109420bfc2c94393821e0edc24a83cf079a094c516803f04b6095c04682450ab221144c5808100f615247b48cff016a0e4c13f821b029a2d2a01fc17518d63cdc2de86150c2e167c35485d10cea18842a9855118760a0423685071f56019c1f083e501ca0d2c20c86790c3a16642ee803f02061f3c54c8fa1152d0e4e0ba8495079e094c545878b0f1a211404c85590ade102c2fb81df018e00f440782850c4218142cf86110725203e0e285590ade102c12983cf108a12545458099048a156c4078cbd1bd6185c0908675032e0f840df838b0235203e0e2815d032e048463a86030c16304c35883e10a0e153c27f8a9c8bef077c2e785cb1812304c634839398ea0f841f182310726132408585f68d1b132434647f3838a102c1298831092a28ac04c81df007a1fcc21f867f0c0a167c63a8f1704611fce2808a348c1f03f431086250b9a18443418cb707c610fc0328cd08b7b3cf414145939c4620d425a8d6087bf15242b742ff9ab6218a087c3cd021d05961bb84b517f90446660856e821f093c12282531d2a093c1228253099e3762046c165049609141278253011a043c1e7855905fe0214088890085ff0e9c24a824504a6152c12788130fe630f41c78c77056a11bc618812113d6098e227847c82cb0914129808d02ca0f344084165849609141278253011a043c1e78559079a271c088c0fd041a2ef468c86af04ae1a0c7b485411856102c350410f901e23ec04283cd13610236125824f079e02340b2810f092a078c2988551099e1a9c35286af0b3e196c3068683042e0bfc03e80850106244c4888719121602641c78d8f0c1e0ddc7a982311f720a7420784110882098c08880fb189d0bfe129824b10510596087824b011a0f347b6410f892a092c129808d0a62093c087816510421fd41c78c7718621544090846b089e1a9c412865b19e611f20b2c0851235043e125808d079a281a046c1e30a620edc0ba82591f762ef468c85930d4e1a94358806d1a0a167c308860d0c4e16dc2de8bb71ea6084c1408c650b5e162c01880bd18e606a408780671b12059417f83df099e0e3c64b8c7701193eee1db825903c62ef468c85930d4e1ac4072806d1a0a167c31385b9176e3d4c14085d90062068405e8c7300ce362420781029f6700d40cb4f9d899e21ca76ac15d1da93e6626784d3126d3e5e267839c9efb147428d80789edb133c5024f5d81323a860428ea09d6f026475b8c789e8f135c267868c9e3b04a400b45ff80ce072c2ff810499a30c8c1a086888c470a0c31086230c0a1aa46684ccd9a7e026432c866118d21abc666822c9e3737f44d84ed5838a065a4fcc2591ea527de4fc82bb13ed3b0e26b89369d7f29742678a5e8987130c0b24d85857a0ec24adc95b0ffa03f448a45eb89ae133c6c244958bd6094c12284949d7b13446f044958a920e6c2ae855b0ab210ac34e856f1bfe09dc1f68361092a33a22f5c245049615742ac842b0bd6346a750cf1d1f7d3a7e25e8dce9d2b39544e74dd99bb20e7272ac819010a241a6ecc817010a27325abcdd90b9d125624a84f29623269426889aa8bd715042b780f30d4106be0d781ab16d908465ab8b3716b22d4c5a88b11034604242f582109b8b2bd46e288749c2306843464e09856a0ec26ffc39b0856346c2a0856f1c4e03cc6414703885615043814da3904a02145014aff90d6259c5528e4315fd3616434839d15fa390c55149eb9206272440a8e4313d53586711886a9a2f10c468b40b780ea02da6aace0915c928e62678a3899e338445714ccb80b6017402b8e9503e209ea569c4d115a508460d782109957) (q (ReplayFast.packedGroup 6 0x41e8849502233834572403f822203ec07e800107a209140ba8099007e196c33f89bd08820ddc5ed403f807e049c0428d3e8223049c01f808501f603f4000849507a209147df85cf1812197469f8f2313bd00fe07d80fd000212541e88245079a2a544e88099048a094c24a800107a203ec4e8803f016e2d0a01fc03f132103ee0938001079e125412982450496157407d89b51416208c50a8099079628047918085071e180c3048c130ba2198465787cf075e0be401e82b5067627da07dc4950496094c0938001048a03ec509882113660f2c4ff8111141a36144fa411181f61254125824504a6000450983cb13fe26cc41081271c12374a07dc001049603ec510824b0002031407dc0fb04960f2c7b6824b01f60f2c50340fb824e0004129824f049605d407d83d1113e026441640fb87a20e3c1d3889f105a1d9450481111a7e3cdc65e86590cc606ac60985d30c160f846578fbf0402103c20884c901f6042c2fa41819a6a34fa093c3d1079e12541278253000209141258127030225ca0c2c55d1f5d0606401891d12c203f40c0867f087e0ddc49741819212200c4ac80990c22187c1e68944824f093c12583cf08161564000849512b225842a0856f04ae094c401891d01fa343c12782451212094c40180990b3e1844116822f0a1a0f94264839c824703d405a41118c2a03e632e8d3e818b133c50f4095983a307c4fc40879e6e372c12b8ad71d723a6a03dc3cd153d00fe12c859513f1000604a807b0002077c01f84950ab231e43018c1318d2031407c8087186a141c2958fab013208b460583e0810f021c25a8559092a00fc03d8001018a03e463c860318d2304c1e78c710a0e3eac04c8cbd07ca132457840f998f2181431086090d0630846388c2b04ae14ac73140c580f600fc0008c790c161ac4043854b04a60f346fe8553187612cc4248fa106a5021e1e6807b007e000404a8c790c121744043849504a603e469780c481f300fc03d82531bfa0e4a062c5591bfa31e430286210c121a0c42180fd1842061412b85410ade102c21f85011525025624a824b04a601ec000803f0ab20f346fe8c790c0631a460981df13fe207c04a80990a9203e204acc790c1219840ef8d3f09da25e2043c07b0002077c01f8495010e031404c8094818b0f3c1298832810f021c03d803f0002077c24a80959f563512043c07b007e000463c860318d2077c1168257197a304c1e785590a8215bc20583e30992290200dc1a514a217ec62f4001848a0f3c4f1801b079a00fc03d8253048a37f4000881080370f34122807b007e092c78d400181fa00041428c7d0c4214246a4400181fa188c12b8559003600046ac82030a56043c304400189fe03f431181a508da021c2a8850903fe18242e88683018a032c65c8c2b088203a41a283230f4a00040c040878d4e1abc2e686050d06032c7b284410646060200dc0fd0c46069412281750aa630cc35386af0b9a1a0c06280cb18561104074801b00c60d1428083230eae1a2203dc03f079e125412782450496156403d8087120223ec47f8095079a23f2087c56f0d06023204ac0fd1a7e334c61586630816189c2a08110810f0f3c24a824f007e021c4a883cd127a025432c8d3e812b15741278495079e00fc03d8087079a043c4a8893d0132304c65782f9012a1a9c2e680c9007a0c7c19d8930821f254449e838f056a0ebc33086af012b3a742a94087879a01ec24a824f0496025448880fd007e24ec66984410a82021c17f409580f6093c125803f0ab2026404a80fd021e0f344868d3f182a187a087c0fd081615042b78257199a043a04acc390b9e174c2e8865d0d0e189469f8095021f0f3448640958506095c12c808d079a0f7c476408d881630aa043c4fd12ad01ee12782531002093c7cb403f898615241e7824f04a600fc125807b0eda1c9c38d86c101fa0bfa03dc24504a6125426180b7007e093c1e6808d076e043c04a87f90fee1fec1c7808700f61ff42a981350d4e196c6c782b505fa11f204ac175018202f40c68193166a2d245a2806d012a007c0858122821f130c1228253092a02dc12783cd007e092c087808d076e05d459b8b4300da02542db85af0bc208a412b859301320304488893b1246064c5f480830966049c5a84593807e093c12582530fea1fdc03d8be884532cdc0368b4316b2086c114814b16aa2d440c6801f0f2a022205bc0b7016a03cc66e44c3849e00fc04684c311e6135c47c44c3807e023412782530fe2092c1e788eb11e203f42a082ff1f4223d425488f8807f0f3401f40f99e6e08c412b84c31cc60f8a01fc24b007e03e42c0cde91409130e2648a0481f3092c24a8253007e0214410838f0986043c0ef80f90242160425085530d4e196c6c782b508fa11744148637104d160623f8d5b08f60ad4413844f0a5a143a07cc085021e31d430586b101f2154a261c03f092a094c12584c3074e02146d18821071e021c40e44c3879a092c01f8a0309ae281a20ccb2515550e4e42684cf1095043626b8dc8810f12cc6b48e58807f00fc0428087092a094c42d849504a6043217ecf7d199d0b5642d810d899e2172043c03f010a021c03f83cd021e077c046854b071e03e42a98df50d4e04842cf865b1b62363c15a846f05aa0adc15d810d05fa0d4c22e847c86a7094c12785eb15fd) (ReplayFast.packedGroup 6 0x84c50c81750f8a1f1c0b0876910d505865de86b10c4e1abc3418531184203f412f826118fa11041bc836d188903fe5de86b10c4e1a94306853104b2304470b8e6b0502058462d80ff17dd084e25a84b303ae01e44d2853106a6259c2a881dd0d4e1a94302860d1c7a12840ad813d0426095c145413382663e84258882c908b14944b248339e1e3242416c845099e136c45244b1896212d4090813300f22ee463b89ab09aa2232258c82d0265081e6c78956826701e42a58e1d096612d42588aa5134a127450c8bbd0d4e1ac42cf862711b6081c4b3824f026638fc30d89e8893b15e437a88da88eb021469d415f82be3042103ce4310d6079e6a68a76816f27b425689ba80f3081c05b876d0942079c780812d1776150c2928ce503e201e20f3c207016e20cc164882d08c501e6290821f00f211d413c82730bea3d9c05a40b7840e079c05b439384a6331a0a5c44d0e2215741c9819a816f081c05b88d902961274231414b826a150c3b688eb058a33940a587f891d7100429289650aee204c2a1876d094211e428e845f199e1fe410f814504da09cc76c8255066a1c440538bdc91b3081c05b8577102612742a1876d1a8223640a2805f084e15ac1ad84630aee100422648d98eda218e3fc8cce816f152c05b83d8908709e410f449d840e12842a18147016e127447544199d7e136420c449d88ba350c150849c907b005c6678cf890633e641ce4827913e20c240fc2c908c707b425684a911b107b64318a7b160102de1e6883d040e14943b680b7026a04b423a81ed108607c205bc83d040e118c2a1876d094223cc1628fb7103e11ec64a87f904e6045c4138601016e3df2479c20709423bfa41ec207094211fc23c851d02963b42231c2070a4a117477384a1028e118c41e48f188563282476c8ed095224a2476c92d095a25b2475c207094235b246cc8d914a9238626a888491bf133c56348a38806228a46cc4d3144d228e2bf8c02913f133c26d88e090c7133c26c8a7885f724dc1ce82fb12ad2186721886e904f218425484b5104d218641884ad108b295426a88a690870b14458483d8eda128472d8016906b0e042264833894211fa418cb0109aa238a416c45d1a81108e211844c904f293c26a88a2904b03f477548238fd6138441e41e783ce3d2a410c2c508f1207e3b684a1103b11fc1628cd49027150c13c84290add203e1c68f28901330ac6058c20872b149c1ca8520900f09dc02f4805854239da401c0f700bd081e10384b31c391fd62688aaa8c1f1c1c1b38da488cb13445654207840e0f3c2a584a30fea1fdc103854b12aa11941e98afe88cb151c0a387f90eda128430784651df91fe60f982208fef236c3b4cd4d14e917ce2678aa28617107c1f6896b184a0c2c71c42ff84e617ca103c769040e1fda053c0a705fd1fde2a584a30fea259c3b486dd0fea28643fc87f715851fe60a384a117821a9c35886050c4e39244f48c750242056c0e2828104ae086a3fbc1470a8e1db42508f4c8ed31da4724854b09451da63b487f39b8221a23b4c54b09461fd457687f30faa29d420284a1028e151c1e6876919563c0c28e82208feb12d470e47f39926236a3f8ca3f096a2bb23eac86b154a390c4b347b789b623623b4c9e915861da456e47a5829a0652252c57f09491e560428c348f1b15fc14a478b88021a3a3bec2690482150c3838da51ee21f523b4c09919691d9e3db83e48ecb1504215856e8eaf3d8c2b6427b84f61d5c60b427b81ee3a3c13d47578a7215d42b48f6300b23b1a393c43100bd1c6e38d872706320c5c58d472797360c8458e471b963e2ea418e8b9c80a709b40298f0e8dc710a4279857089df150421884ee8dbb09340d54595880e02a469985951b691b3629c85751c9a17c436686a0881f09dc207460184a61802368cf831f4d1b3602d84f283ef2efc05981f71d1902b621080ac8d8309cc64846a983d233f2346c1ef04e63372340c77d0d1a1a0234fc4d109ae2952346c52f196519e62108f4f17aa0fc233ac0851e81198666480ae8c7b15d46a34639849a33ea311c07707e1187e29f89551ebd183e29481e71f4d180e12b8f36837b05cc7b081bd0ad91806022819a8bf7004472e432383ee0c8a057c4211a1902b67458511048238ec05780ad181d17de61384408a3f114c6f3425184a2147c7b343ff8a4e0ffa2fac3f919d917ce1238d5e8bd7096477a8bb68bcf096414145bd89ae0b022d6c09919b116562168d9c8b273c3c6ca4509859210146ba45078bce0122258ca4915fa12c458344ff9646030c5af44fd80020672276ce0704f500162678a5680073c840028002898700bc3004237848a08da24acbbb076907b667c81ec88db00a41a88638881f15dc78f43df87460f7a1f1c4031f590f7e1d0801687972c8443843af897a3daa1c9c33300910d4e12786d0847f359c11f433986c20c32191c0af05ff0e8c03c42fd807236ba178c05b070d08b62938c8884530d1c6f642018af209a425241ab84da36520c9cc5d0671049e76488de81f72fe431e82f0812b094c43a82531f39021e2a1842115f101ee13b8f1e807f07cc03c400187a2094c000803f10ea00041e882531f3a00fe1e78001092a0f4407d8127048a00fc4f2807b15ae02642ac83a7010a3c8c04a86030c12267c6098c690ba21524043403f807e))) (q (ReplayFast.packedGroup 6 0x1aa4303c4d1099e37046df8e1913d1147e0908e3e841f14c410744c780e212c40388f8111b509463808bf8841f30442638fb883cf134c4df416187a601c404f8161026335cc7c88405059204c424a416190ee01c404f81611216079c26a84d3115a1f8c70c888e83cf181c038416192162d9c128409f80e2023e1a988da80e301c42e381e700e2023c7d08531016e153c356867d013e133c40f409f9272250c49f851f123d01c63f881e702c2027c0478877016e319c090807114a6377c721820e80e301c47218fa1041f133c298854f0d4a1994356867d10aa20ec107886e80e33e8423480710fef091442240718a62153c3538605183a1ab433e859f00e23f1c74a89cb1372147c4e247f182c2027c0f387f71022133c2d987f0903f14c42a786a50cca1ab433e894d125a083c4b6481183ce027c0b0825310891fde04f81e702c2023c43b8d4d0fee16ce123884482c33e640b0808f0b6501c6038881082c3027c0f3815f9162100c29282531e31027e0478877016e057c4208161013e171e26788e0813f0c540ba84cf0a62153c35786830d4e196c2e687311002257c4a689430e6603f46158c2f17f2385c5f48c7d08821a041a28415004201f412f806b00a21a242e3809f196d0586420808f03ce21dc05b81610f8f133c40f41618a62153c35386a50b9a133c4a281750a6218340ee82171f421f1c2298e5302c2390c4304161909a2a740b08a349083057c4208d4d03f6133c3f8484182be023c43b8d4d03f61fde29880b70a9e1a9c2cf84cf09aa294c48b8897071a30442638c3082bf023c0af87d59f3216ce26784d30832390c420415f9162094c0f3853110ee02dc2a786b10c4e1a9c2cf81351c7e057c7cc408f87a6023c0f3853110ee02dc2a786af0d063e6416485b3099e20044af894d185610342fa89568b673e641648f911d0d023e1e98877016e079c63381211ae616cc05b8c670a62153c3538605183a007c352860d03ba085c35886270d5e1a0c2e684cf09aa134c0b3884114e2023c6158c7b184203f42058413081a097c2208a6b00d6367434488888b6721dc05b81e718ce04846b983a708d202ec038815f8a6202dc2a786a70c22133c269816714e2270c6a58a6b07223b5c539407198ce14c42a786a70c0a307400f81dd0d4a18342cf815f04b227e4608821500e2042c09285b30115079e3fb81e709a2133c3ea41e787a6236c68a853110ee02dc2a786a70d4a18340ee821702ea17340f38e1d099e36fc4a88dc0811f0984047821492a332e40b04701856a1c023d6c4210f5921de43b889c922704e430d487786a621da487c2c90be9242e48986db19d63bcc0f5487792a202dc6e1882b0a621534356867d12c2242c48d890f09b63e8443b49618a6215343538605056204846b988a090573754298854f0d4e1814267882b1e76281a4a8c8a11a9a22724a3c1211ae525163dd8cb90dd125066398214915f235477588ae913b133c26a889c8e4f10cc393493b9b9a2a8a107c38d0a62083a49bc4cf1725083e229863705ae12441078a4c9143133c45049319116136c4d5492f880e371a48bc8c91ad6275a488c4d91449243e48789170a3e246a380c24f0e022442055c92f18c1002e00580aa88470fdc211405384d2014a48ec345123909467ca8250925f150468b492987f632aa493c01317c1204e2bb88129043117c4104923872e25ba0bec02902f90ab61b282ac812701c40494229834e08a2074c0e917c5248602c894081c7019c071491d81ca348a489c6db1241244636d8946921b3e147bf49099d323ac228fc5330a3d23ce58884d711e524065cf8ba505d22eb247ec35311f9066e0ce819b03a205ca347c68f10d523f67c988da91f736744cc4431991610c478748f5880e3eb2479c4cf134523b60eb88b091d715640ca48a189a627f2128c25111423d9a406c80d10e21fbc4158d6b103123667d088b09113025c0634861871a215240fc81f09aa1fba40fca5309aa02146ae888c896b12d44c74291994a0a423c6c24b03ae1e32276c35906b613b225ace431019059e53284d3159502ae12280131d6208e40b380ab00bd12a65518e4310d10e7e296839e88c7146c7b3413382662224268888a8267135426f89a2816f152c2508133016e128c4798dcf0a3a33aa1cfc52f0a62264a05bc133094202dc1cf8e1d08c604d440f847e88c720b41cfc133095a12d42598af7016e1284475813508fe0b240f640b7826623cc05b88ed10c204cc70e8135094211fc15a839f09523534231439f826623640ee80fe816f23cc0998079094212cc25a84ad15ee25b44d48aa91602149477c81351b9e077423f844f08be0ad405b80ff10de094c7c640ff810a34da05bc079135207742988aa90eda1f1c577850f071a0e3c5648ae107fa03fc1cf80b681ff05d407f8beb143523ce41688eb895a04cc41344a9906e12a441d48d980f225fc254898290c328c42548a348f8f218455441338f8e3e840998e1c914304c45dd42138426228426988a4842713542708a24826704cc1e982128d1f26945de86a70b3e18142bb868f198a259c4f489751c2e02f479f47f1873a221448d815f120d1f1e3e388b083ef03d40fb47c7894204cc46d87c588ba3c1a109c2131f421284109813308ba3c1c45844b1826e082a109c4b5096601e44d287f111b6) (q (ReplayFast.packedGroup 6 0x77404f84690272026c61a816103161fdc6ec418b8a62153c35886270d4e167c63381dd186a007c12c8bb71c220a020b0c53100e202dc04d854f0d62189c35385cd073a319c09081dd186a020c04f813902c2021454d8c2118f6095c12c81c5139a09140ce803d041e32da0b0c53100e202dc04d854f0d4a1834353865b0b3e0e74633812103ba01f461a8083013e04e44258161102e09644fc8e1703ca0c8c4a0416180e201f4041839d013e04e442581dd016e14c461a854f0d4e196c2f28c670242079419188530472216a04dc07101060e7403e809f0272077429880b7013620a209cc94718ed027e038839d03ba01f429880b7142e30d404f8db9010a24ea04fcdb907a614c405b854f0d5e1a0c1ce809f15d603f463d84410a022bea04fc0b703ba14c42a786a50c1a085c35385cd02ea135c70e895115e1026e3ca8a04810701c429880b70136153c35386b10b3e189c041824f14ea04e471f809f0c36270204fc0710a62026c05b854f0d4e020c53a859f049e1ac431381391c7e13644f786a9010714c405b854f0d4e1814038839d013e0584038807d013e14c405b854f0d4e1814041839c813f0f4c04f41619e761062041c08309b221c204fc09b00e201f429880b70a9e1abc341809f107e29bc07e8c7b0882140453e409f89b221c45788531016e153c357868301fa3bac52a4083907e3cec52e407d9a9a01f4129808314e901f6038807d0a6202dc2a786a70d62189c2cf825302c20f3453a818b14ba027c1ce8c67024238fc19189c119ae29a20c5cf8109b229d40b0807100fa14c405b854f0d4e1ac4313859f04a60e7463381211c7e062c19189ef19ae2b8a0c5c3cd0831058653a816100fa01c429880b70a9e1a9c35886270cb6167c129818b073a319c0908e3f064607944ea8d4b156907961c6824317f1062e29880b70a9e1ac431386a70cb6167c09c891304a238fc4ea416180fa01c453a84190a6202dc2a786b10c4e1a9c2cf825312160e7463381211c7e05845378a6314fa28944e083770b2a2ffc5344161816e13640b38af113de3a0c6a58bff15c5026e03889fb09b22872041c5251f1901f60388a1d04a6136468089fa80e73de424a407180e20f3c039808300fa14c40f380b70a9e1ac431386a70b3e026c3f884d5099e203444b81e311ad026e039807d00e20f3426784d50f8e2212039c071079e01c41e6807d03ce0edc52984cf03f602ec29880b70a9e1a9430686a709aa01cc44b408391b601f604d80710002082c10280b700e2079c105809b02c2062c1e6800100fa133c04181e512be200470c890683cb14c42a786b10c4e1a9c2cf860518ce30740908e3f1ca9020e298854f0d62189c17c884d03c6273a03ec4cf042a14c42a786b10c4e1abc34186a70cb617343528315076e251422b895f0e62200461580fd05060a14220826104be01ac1a285ab0d66187420d838f1a7e30f4041807d056e313c22c81e50b11115e298854f0d4e18146338f3b02421bac191823910b90c8e1c78c3d048730c415a8262847315041cd83fb064623c47428309002d08561e68001099e14c42a786b10c4e1a9c2e68a9d109a250c07e8c67184231ec0908257038a067401e80c7041f025c69882430471082e04d80710002079c0b0820f041614a44b286068417083c0b081e7016e01c41e7820a841f083c35482148087020c021421582c214c405b854f0d4e18146e08f3b1a29083e03883cd1b79078e07e85e680e7167c12c89f91c2e037c2cf853103c627e4107821500e60e3c35542f98a62153c35886270d4e167c49e89c70a3e319a105c0010a62153c35886270d4e167c2a583cd09a227ac12c8e3f19860484633895a83cf2274038809b03ce00046e182058272081410582438a3a3aaa105c1390db63ba20f3c89d00e202dc1e681611055062e000884482c3353404dc8b111422ef435886270d4e167c0388001013629dc09c8e3f099e134c30d89c28137026c3ea83cd00e1026e7c08f99016e01c4450809b079a00045de86b10c4e1a9c32d859f0d4a319c0908e3f0832134c0b0854508ba11f415a8bf71cbe363c73f85250736335c7714161899e07b44e184531ca6335c1c78a6a813701c41e6800111422ef435886270d4e167c30280b71c82134c268893303ba319c60e8121003e01fc71f84d10eee1de405d8bbd0d4e1844352853103ce352c533838f0b12115c22c84c50b0a32bc2e2818b0135027e09c820a80e3027c34784c70de6058403885290a6221dc05b854f0d4e196c2cf88b1080213542678a530f9223243f78bf9185e0ad47e38897048607a430d855f17e63e8c04b82f90e020c8c1848bcc8fbf3f1c617468f8de6058403888770d1e14c405b854f0d4e167c12786b10c4e04e471f865b0fbe211420c47df8272094430d84cf13ad1a3e03884c70de614a443b8a7508021344267868e8e0314c405b854f0d4e18445298caf119d079e26881e68de705840388877016e131c38087e3102214c42a786af0d061a9c2e684cf09aa1f943ef881f01fa30ac65c8e1717d231f422083450de6098412f8db6903f1354462881f11251f7e26a87df0fce207e1c6820e8fcb22443f28e19116d204643b8071098e1c043f8c1370c351f8e298854f0d62189c353865b0b3e093c09c8e3f0d52133c4e789d704a304e4128470191b6) (ReplayFast.packedGroup 6 0x57e0af8166801b003401a819a82cf17c405b85530d5e1a0c09c85430a8a05cc0b381ed098e17fa0f6c4d909a60f2c5788a1d01fa179c22041678be207b445880b70aa61ab431f86070272150c2a281730a4a0ad4163875b02ce34b40f885ff0ab23dec08b83b3043a09dc08d45ff8d62189c35786830bfe133c1e589fd101229c20b3c4d909a6059c2f38bb514a9181e1e685448bff1ac431386af0d0629bc4fd8809107d17c61e98545811e02dc2a245eb87223ca22f2c3a91e51151620c88310a5316cc2a283ca89df10ac3a244c78aae371a188c2e506220da2135c04b194d05ce476852502e6131c2038beb116105ce09c84c7049a22c40ca828b04d6099c0b944c79162092c024819c840310ac38341eb8a5207aa09cc4c70a4a22c409c8201080e2faa100c2010bca131c09c88b109de38c4495817382e6397c7544201898e22c410081388bcf3a0c578420183ae08022f2c8b1098e04e429283fd17d513be26385e502710f7e047887a8413082427783de840f081c4a145e58a4a228a2d9c0850e2a37ec2a64595885639122a2c4cf09b220fa294c4db09b2221a28fc8bf1e761fba282c2b51ded131e02188b10092378a25ac053051512c60d2827f0bfd127e5548a8705ae28d2243ce7d1261105e07784168417082c44784d9112d01662a1805904f21d5a242c279100d120e2228ed904ee2be2231c35b06b215c220dcbed01650f7e3938f5e84f709ec52f84e1117d09ee26d84d91151082e27084db138508262bc826f1e3d07ae44684e1130d020e487808283d309c4058412b8af2016402d82710dc5023e47e808e81971c3403e408f81960f44065808f03d233f4105408f8836023c31e80ca811f032c0478c930415023e065841b011e14e4231827b12521af410480cb093e14a409583df08ce07ac29042098196118c20d808f04f61af449481eb041109ee13d86cc88c7032c24f841b0aea1e2c46d443b86ee10ec34d850488af3b645eb43538736389a09bc5431085032e1a98137024e04dc065443d838a38da20ec5f109e5106e1a988b0881f169c624856c826f023c09b8c9300850dce0198ece84c310bc593413791b604dc67182608647150c13b814504390c6e297852d157d02060438813084202041fb82771962188a17cc2570aae15ba148c31b17f500160028a588503213c16b886684cb389419d423986e608e2130c08f0085094626e84d7130d09260778b4c811f09240474179806a00ec0bc424f9ae20e22121c013059d08e652c8a2906ea291210bc40708120b4210acf0f0521084e202833a841f083c2428487174d083e5ba848316fd05ae0df816a8417127c46d42058a960f620f3c35d1a3e39320f2c3f70cf1078e1b88a808197310c0658f0a82f70aec07d413387fa331a04fc2c908c5026e33d854e81073e4416484051de6388424a8f7918b902062a180ae80fb204c4aa840f00bd01c60f7892903e1010e0418071013e2614021809b019624c2021c071010604e44058043073a0f4c721898c808701c4041897b0272202c4ce80fd02f6010c03e80b70aa61ac431380cb111607244d5407d808605ec038808312f604e4405899d01fa0e74721898d079a0b244ca86810bea2662021c071026601c4041899d12f604e440580fd02f6268c03e8081131a0c540ba80fd0e821d0c05b855317d21a9c35786b104ae173432d86830c4e110421e8285068a03c40d2806b148e16ac2cb864d0c3a010c04b8da112ee135c04c837d1bca106a040c99d016e0f344ca852f13021534357868308820ddc4d5407d82f60c540388083133a04e4405897b073a137c721898d01fa1d043a180b70aa62fa435386af0d6217343418627088230ac142834500d6102c07881a50b46166403e8081079a1a244ca8cb70d02025c47d417b810601c478a413980e2020c04f89851356353473d409f80e23c4c041c0710106027c04d8e7d0197093c102404381fa372c02180c6813f032c03884cf11f201c4041809f099e353425a413181320992065c0711cf9027e038809b1cfa020c039cf9105921014039409b80e223ca041c071126d01f62a986a70b9a30cc52880ca80e301c403e8083013604e40f2809f02f6078c3f88131079e14c405b854f0d4e196c2cf84db14a621c44f787df1595078e0988531016e153c35886270d4e196c2cf87ed117a1fc444a825913f20a0c04b8099017a233c617841d118d05ee0bd8139810601f40388531016e0e740ee8139013e319c2a78c3502421a9c6b986050316136c5298f3b10e1062e3f68085117904e6038839d00fa026c0418469016e027c73481390b66058204fc07d1161026e03e80710316027c0418531016e07942a786a70d62167c31387f103c6278404d88d483c714c405b854f0d62189c0f184db10e203f470b89ee83c722540f187ec83cb01f40388e688317027c0bdc4b10105027e04f807100fa0e7405b808308d239a409c8161912a136c4f741398a62153c353860505621ac4313859f0bd6062a04fc07100fa020c1ce8531016e153c3538605056204840fd809f0d5e1a0c09c84e10306136c0b08d7310e23cec63d8a9a82c302dc4568c7b107d04e646a87ed1c8603f445e8d73115e084a04fc89b1052390c5028d731dc1026e12c8bb702f60a02041c8db00fb0d4c041807d02ea01c429880b7073a))))) (q (q (q (ReplayFast.packedGroup 6 0x4942b78757081607440ca80050002053a092c4731f42070c279805b06c20d6c6568124829f07cc0cb81850a6608442454023831a047c2308515037a04d46b98fa1097a05240f98d4d011e15b42b58257081603dc092855d00020014011814f155a1394557414f830a35441c686670cda196c31383ad141213dc3c541258a2a04d43ee8ccf032a053c3fc81b68047047c22f8fa10a2a15ac171840b031a11840de81351ae6052425e81f308e6113c25081750a4a11a42af8001000a065c5d98b6b171a008c08581250bbe17a4108848b091e14d46bd813e84231a4433581851aa2383a0cbc1f305ae06120c6c1351ae612f408f824517860f64122851d047a145428d8e9101561c9c1e441859bae2b320a4c1490002047c28a851d1f420614748875704d209cc0214185826a052400087dd023e118428a8ccf037a38c40ca8043029e15220a4c1351ae6047c23984bd07b210043c68f090d7a010a08fc1350a4a11f416281590c1a06741258149031a061402181f1023e005c0ce824b008605442a187f8830b149409a847d02b2067425e8fa1029206346708d4d011e02540f9800105ca091415a800502960b5c5c78b8316c62cbc0d0801f07961e2a0a5ca8913b20ec44a74149860a3e8409a8159032e0da40a5852508fa067425e877d032e052430681750422017c0df8571084211140c24211886e0c5406e8211060e2fec59584b116591df61258289008602fc04a4369826a05640cb814b02a2086c13c8d10860f2c5c2588b18860b04d423e852502b206740008ce10ef9052e292813508fa05640ce8245000215743068ce1097a35340a5805b00ba0f6476c8307060a11320a5c13508fa0cbc195852502b206740c68ce11f42000417284bd07b20da41b3814a8f17376c4b94369884e0da20cec55f0666067222bc4011e32064422b477d897a0f623bcc38f010a1a8a21ec0fd0c4e174c142843d1be51dde2e785d1181218940b9820283e72c0c2678b04814f3e940f980a68edf133c488461b884210042bb85130a220fbc057856f01e6070c30d4745811e0e723a0c96309ae25b21d9c3b3059d083e0188c8c82830b4c0ac814d02a6083c5b48b7d02822ec21bec4f906f91b7625f84a3166513762a08e0685ff09342928579179102960528743016e2962052c74314b2023c49680a51376077c6fb87431c3a137441d8a59028a3534416417383060a12052c1731c3a137441d874314b21dbc17f81450086091c42282731cde39b4052874102d207ea17fc4dd1076091c70e85251f1a137441d8743011e24b452c812118ce260c17f8a3d048e39b40898e6f014a025c0f78e1d0ede290c65a86850a4a20f20b9ce1d0a4a1d0c047892d09ba20ec52c8579049a2f240b981210eee137436e883a8e83333c755893489bb1d043a18a590e8a158451384dd09c2292c09a88a68e8b1d0c52c8779146a16cc3a18a590ef201e43a289828ef302ec34f808314951dde63389828e8b28d404287431aba296225bc53b096d1d0e6d58e1c8e83023c496446f8cb618142374685947228da097c12f002d12260368d7e86a312241a886848e2b00a401983490b491c0650c886b01fa2bb2173c0d305ce0b9419a46d18da20b82119c4931a3d07e611981f88de701ac62286b302ea0c5402540078b6a18c41dd834f000e3602375c5751a250d761ae8d1f0ad51b8e0f98c068db70b2423f4011802204ea25bc4b70aa9107620e8e4c8d9b0fec70f426584ca355a2a4c5490ff11af62a18fa1026a149423e851d0802204c2bb8f191a9a0c8c02f8ed9198a32b404084271cc215aa355c5230d5516b62d68a8c8d5715d45e546a989723c1234dcd7302891a3e25c845d10423c0a344c2451cdd1a0643980851559184e6948612851b255402f426584ca0e22133c1ef04ce0904146441f8c1e10d43834307883e0c1c311467b83de091474882730ead08e61c685330a1d078e11c8af503c6296233cc1471ca10756136860f1026075414544839026150c241463d801e0b3c78441bb88d2135c0dd461b88020fcc4b5805e8c1b00e47d9460780860a5605b82948617145c1854249885a3c42075c40901aa3bec6c840e781ce092459a40e781ce03ac5a0429584a217fc14a8579081209342af815916150a562bc8251049a0a522ffc46914e90eae26883aa84a3010c04784d104a23b342ff84050a4e2faa2ffc39d08d2135c2f8cdc91c862aaa2f3c7ed0b6622f22bfc8bf0b661fba2a2c4d709be2212128c469011e0942257c013016509462a284dd0ac2048412884af18ee261a128c5450ac20484633825088df0214101846f185915860a28a748a8b0abc4b384d9126513be2bb8f24884715fc21144c78afe1132261c77d1c95101e07384c2879705fc7a343119c8e381a157c4dd1d8507b60d38ede82cf3e0c157415f806e00ec1f8414591b2003209cc51510c5045e1fe84ee81430514674400d8272059c0af8389116200341298e93193a24bc16383cb03e2150c0f68525076614846678253080e028418881170f490c462a183cd043a09dc2b185610622017a1e5c2531cda05a46f8400d82be04e42a5800d08fa11fc28e83d902a23b42006c1671162094c0af81390a960f2c00682cb05420a941ec8ee5028b1c9c13b814504350f2e0f7827319ba0f620f6c2c71a7a07c44938ccf0729) (ReplayFast.packedGroup 6 0xe0018b1316a62ca4061801906aa058c7ab400380ca0ca45bc8b53000e2dec00183b7041e16fc30e891c8007000c044400780063dbc5ba400396a601941948b79062a2ca40068b7300062d1c01780df0016075c0c780070076067c02f80f716e206bc0d28d9316dd075e5948b5300062d1c06f802f031e001c032832916f20cb418a800d16e600ec6ab80d5048e002c0cf805f01ee2dc40d981af0b4e2dfa005c2e906860a64014806900421684359862b0b79000e0c7800700ca0ca45bc800d16e60ba41a18b5300d20cb401d8b0901ea017c0cf800b019a157c2238905076e2ce407080028017001c01d818f01ea017c1f58d8b0246317413a800a831f01941948b79001a2dcc174834316a601a418a8b7b08720dec3288635031d001e032832916f200345b982e906862d4c034831506be2dec21c837b0c9a001c59c406596a63d5c5bc806903ae0d7c03241d79eae2de45a9800d16e62ca40eb81e3076e0f145ba8b3906860ba4631821197ce34120f1c1d70092012c0f184431f5a0fac76041e3809601240eb89051f5a0ff418741d796a63d5c5bc806900cb2dec072843900ca040c05d804880cb17540328089001a2dcc2ec863516f6063e0ce89708113034c5ba4065876e00345b986310b6a25c45ba83c5041e2dea00ecd81077616fc31d8c62801b2ca40068b13064e00640618b52801b0cac02582a305961ffc1e983d51f4204d47ab800d03c62de200ccb29003201b459c4019803a0ad45bc806516522d4c59c818d16ea0d0c0448b77054600640eb818e8033038400c8bfb189a0c546be418f80762de4032843708722dec1af8905168e0104074c37106ea0292020c02516520064020866901d2067c4018b7081130d0c0128065003200b418c829f0082314c2cd85970b6216e42c28629011234140f0830307720ef422c850e831b00745a98b3901c22de45948dad04222dec069843916ee0c645fd401d96f22dcc00e85970c52063417482ef16ea2df4108823301a62dfc5bb84c1181906365bc8b73003a165c31483211652006401e818f16ea084406e80d30d0a2ddc19b8d99144620bc20680d1031a2dea0c7c01d0b3618bc190818f053216f20c7c343031d08460328b2900320f145bd8b39041e01b42db85990b5e0074020808b16e60c541d386b4831f0c84174818e841f2ca41db868b1671075e15183b7165223741e682cb16262d4c18a8d791672166c2dc8d0483a32ca41b58b3901c206e40e883151af22fec2cb84370c52336461b8bcf16e9074659c81b901c22ca40e88b73063a2fec21b81ca83a30edc59c8d9b16ea3d1479641cb8d6e3bb479741b9965234142db8599063e35e20b1cb290652058c589859d00c2030c2ed8177070d06de6828b3882ef10dc222810301ca2dea0b1cb29062a0ca46bc8b12820306e40e18b6f16e2019c0804039807232045bd8b2906b62d4c144806701ca2d1c05e83dd0206170c4ae415d967201b46c0414f9652088c13f84b1162604140ba8d9702ba175202ecb7900ba05645b7806b02ae03745ba8343086e1a140ce8b7b029e058c24084b905a20b3c18a829706f62f4416d4163886e15a45b8816308520bf20b1cb6f00d62d841a1802916da042c0bb816306f60c54168800d097a00120b1c031034a193c32a864d18ca162c2d0816304ba072a0a7cb6f029e2de202ec0dd00ba2dd20cec3bb167101765bc8b7d05da01741518b77054e0f5c21b80a50a062dbc0a98b5300d211ec176834305a2128c18a848106f62f447aa405d80ba0294165840116fa1db45bc84f90a062dfc5b781b909de017a02ec2cb08022df43b68b791612017402d80a509f2140c5bf8b6f06c20d9c263845703b1037606e82a105ca255417040dd833a03745b9843716f22ca40698b77062e2d4c5fd8b130a0e100c277419d96a6034c59c8b7316f22ddc18b8341006601a421b8b29004a03845fd8b13006a141c05d8fb50bde175c2ee819f0c86195c02f8c0d06fe0d942738b7e831b0d8c48280f516ee063421a41498eda0d0c3288715033e017c1b38b7f0292083c0d3831506322db45b78d211625066e77683150295065e18a86b6831f01940c78040831b0f6c6cc418596de2d4c5b8828b190d05765bb803301c5053e5bf84fb0149052e34f82c082930d1c1be41398b4604960708b38823f148c2ba8ce681f714945e440d981b2057470940c5826a0512040c82119ca2072011c125026a008c23f8fa1018a000417282450a4a047c15a8dcf0a2a113c36d8d4d011e155407d80b70aa62e94353865b0102029424f813910aa0b5c437413997f23ccc4a640818086154c356867d0d4e196c352844f027214bc5fc8149139624fc794839101022a3a0a4c2d71d7504e622781490daa214c428813909ca14b46a941498cb62a147998f9681f70004122855d056a05d40f98095000a05240a582b51c020b5c29984ab0bc603ec205836b089905265ed8aaf12e62b3c0ef8238824b04d401180c50002373c28a86db0aaa0f62062c135004611fc292855f06663be40cd819d038a1f745e1811f1b9e145436d8d4d011e04942aa875b02920314267839d15e626b45568def10e505265578a2112e626bc43a8def15e90496021814d0271047e12581d70339008e37a818d023e118428a81bd026a35cc0a4844f097a12847d0802309c6)) (q (ReplayFast.packedGroup 6 0x2ce401c84f516fd007659c800b00322c4c0038b79087201a40728b29003a2dbc020804d16fe00e42db85b90bc2176408180bb18ba364c023817516da2d84085869680732ca4036800d16e600e4003404d833e002c00c8b13001a2dcc58481b3035a2dc45b68d2103120ccc14381d880832ca4036800d16e6002c00c8b13000e2de421c806900062ddc1a580e506fe194432a86530b72192c2ed8d051b02040c1db8b75017632a41728d9306ca12045bf84cb09d50076594806d001a2dcc003800b16f210e4034800316ee0d2c072803303da2dfc00e837f0ca216e401ccd051b020edc4028b74803b2ca4036800d16e6001c0058b79087201a40728503038e2df40828f9f0bb22dd42dc8d80801b002c00c8b13000e2de421c806900062ddc1a580e500662ca414d8317001a0bbc1748b7d16ea05640ab8b3916de00940f68b7f04660f44156400d811e008415a806906f61944329862f0bb60afc08180850176141c492400b80822dcc00380e500062ddc594800d00162c4c18e8d790522166c20685b9036d002e005800701ca000c5bb8b2900722dd400e805d0e2900e6026800316120d5c7cd8060801b0134006800b00062ddc0208b7305362ca4003834b01ca0194589806f16ea007438a804f0c6a190c18082bb00723d22037c00316ee0d2c5948b0900c20edc1078b390b6e105c3218437032e0c02032c29b063a35e4765830080c31ae4155801306ae34741988d870ab20334032404f8016000c5bb8007069603940198029003a168a026c00316ee01045b9829b000e2ca45a383dd12ba17142e485b90c8e28bc18a831d162601240258b3907c6072c441400d965201045b98021000e000c5bb800d168e01bc05e83dd009a022a006c04116e6001c072800316ee2ca45848061086e0a44589800d00ce2dbc6b88191009d003659c80610892112c21b800b165201045b9802100062ddc003834b01ca00cc584806d189a003462b80bb16260edc1dd8b750d72004c15580659f62331462e40618016000c5bb8b29000e0d2c0728033070e0d5c5ba8029003a169402ec5b9033a06da00ec04116e6000c5bb800706962ca40338b6f02b22ce45be806d05d60072027c0cd18b901366bb895c8017002c1db803916ea1ae40cf8357001e017c00a800316ee2c240268b4703a203cc5898b71034a06bc0d98b6f1b2606d45bf8d710bd90136003800b167201340018b7700822dcc14d8b29017a0f74049895d0c8a170451785d5062a05dc0e54039833a001a005cb39009e067c0018b7700822dcc14d8b290042001c072803300da161c0dc8b13001600e45b7400b820e054c5b0810b00162db201cc00316ee06940d081a716e22db45bf803906b610dc1c3404196722ca4003805d1a0a16e42ec804100c201347da843700062ddc0dc8b13065e0e22030c00716720174594806d00062ddc1a580e500662c2462b806116260cbc693824e80bb0edc1dd8d9b16e9010659480bb01863dd4589400d863a314a003cb7b00062ddc0198b29000e2dd40148349001a01045bc801900d20ba41768b13024a2dcc5be815902ae2dbc5b08b3900da01745b88bd916fe069c27d8d8905ae0d3202ec06900062ddc019814f06ee073c07185f880832f4c5bd400d96f60194006804100322c4c02e80890176012462e8e1d0592008c2ba83d880bb0f4c02e4089808200645898b7900d20194092800d00062ddc0038b75053e0d24014803301122d1c07a809106ce2dfc04e8b6f02b205045be8f550c6a052204ec1a709f61bca048c03500d2000c5bb829f069200a4019843500be0f6c0cf85a30b5601442f786430c76176c18082db02020dd40a086f316dd022601a8097011201240258fad11ea085c5fb83d9199e3a7a044cb7916522ce4036800316ee0d240148315066602440c9809d01122f645b8818518a2364c5b6409d906e3e8470e4091862a025c5bc800316ee0a7c1a4802900661bfc06a824701222dfc044846d033e06b40b78b6c81232ca459c806d16122f645b88c5116da159470e81bf05fa05ac0b88f5b1ae610bc2fd408980062ddc14f802900662dfc0a0822916dd006659480c3003101060328b3900062ddc0038b7506922ca41ac844507060c541978b1300c2030c0e88041012e0344364406580062ddc0038b75053e0d245b9808905b6037404e806500ce2dbc2f6814080cb02741ac800316ee001c5ba8349053e2dcc06e80650bae16dc5948029006604942d1819f167201b404880f7006a017c64280f516e22d1c12f8c6c81ef02741ac8b2900062ddc0038b750692037459c8383062a2c4c19d80c303a210243648040813b000c5bb800716ea0d2414f8b7301ba0194327808905b600a40198b7900d2027409c8481033e13a45bf836709e503765b9800316ee001c5ba8349165210dc2228b7900d20c5c1bd864f0ca616642ed8d791626141c05d8fb5167102260018b77000e2dd414f83490c6618d43288065086e11145bc8069062e0dea032c62d165200840018b7700ca066c5bc40658c5a0c5c0a5400d800e2dd40018b7716520edc7a482111671002e0c4816c800f001c1e280dd1a0e369c00583c506c60b8415580071b5a0f642fa8f67086a012407a8b13017e0632005cd07078a0d8c17080071b5a000c49180dd07b214ec19a85571ce1001e1b18445070d) (q (ReplayFast.packedGroup 6 0x12dc3e6410b805e00cc6578a730f09041e06487bd0f560f443cf8391005e00cc04783e500ca19dc30c8db1051e278a082c6490649040e1ea8eae82030f543cc40d98fb6133c3eb40c9805e00b404780c90e6e03643ae8db10c2e174408086ed0f9e1e6c2fa81030a4e0fe45f587128207137c3e584e105921e0a080c1010f9613443eb4101849a15e409940d98af2023c120826917e216543d481010dda02a428c8cdb04c2036411d41018e6e00bc0168f2719ee1e6a064c08f0192040437786cd0e3e13643994101811e136c39940c9819218e40818539005e00b414783d5020a36c43a680850f9e30640804105805e00b430b85d109be1f3c3788790820714e426f86f10dbd032629185791e72032435d86cd0d96136437440c987aa00bc01681050192040c2e74105810a1bf4366877109b21e62081c65d181230740ff850d075a1cec65d86fc82030f44147874d185e1d3a07bc4d7014d0116022826481d704d427e40018a8200042bc8e4504d210ac74c89210e4d037648484af0475005e06e801681cb3e5c05340e39e16353462140dd822a044c20d8bf481b7150c1228e6f04e639b471a80f501b30bf42b640d18926312c72640cb98ea278a063c4cf15c9030e125822c803703f404280c3185e198c31385d30c160a141418df30036080a062c1811839030e41282bb184502fe15283b2815f01d40fc40ad87f60922053c01d12e5028e0fb8122813b02141c780991d6e302c1e3409b887a198a049ca331c8620e2048c0790aa5022e090869a811304d40118144810f16cc757406f8aea14e433d40659f2e257a030c52517d5014e5df823480273e5c00e400b8016004c02980cb0085014e029800b0f5a13c4210857719de1c340308f4f01e63b64786406187ae004c029800b084215dc677853f07ee144c0308cc5178a02540658f0d0d4203cc1f88329017d01861eb8c4280a7002c3d684f1084215dc67789550e1a0794079805e80170f5c78683f70026108400580530a2e150c032405380a63c32005cf0d00c21454005406587da019425f8157064e11f2032c327008611e46b7406188420fdc1aa835b0cc1014e057835b0017002c27980ae8027018400984210aee0194029857080cb019403080130969019678684210e1a0b6430f812a80c3004c21080ad07ee016c7868355070209ac3114013884202b42bb83f700ca018403783ed00260d54786401380c21c34043801280c301942108707015a1c3461280a300c209bc02f83f7061613b2043c3f70c362faa009c3f7084215dc056806500de0fb4125830d002602c4211861f042901be28b83a303d215ba032c24b084215dc1fb8f4f07e20c441d08bc5067101862bb84a508c6074a02ecce10289013e29b8778809b117c23e40498ab61482023c8eb02d2005a00ec0b7073a013448380491286011c4ab838f1f32012c00e88010132013c2a786a70b3e184465783e109921314205822f1f72095c71988f8809f171c29785310f4e253447c804f000206aa028cd4d018901361ce804d1a2a01442e385790045014602480b70aa61a9c308804d1286011c4ab838f05f6197a026c04d009f02dc021891b12be3e6402588010a860074020404d8b8e091468a852512ca3e62023cd15008e01340a24047808e010c1ce83fb1a2a14945f585c6808f02dc1ce83fb1a2a149402588010b8e011c4af801d0a862fac020891a808f0e7405b85530096171c358862707f6345429287891236021c0238cc0809b04d443d4049809221ec026896700920312026c2af009334540258082808f011c4a1880104fa007439a80fd12be10041e787a7129a0e342a886a70cb6184461780bd0092113424180428093102c21083e112ad011e02383d312bd011e400801d01fa011c4a68541125a010425984ad0942259c3e2896c808f09f400e8bc10ce21ac420586270506095c7198042803b007402380831a29011e00e80490a86011a00ec01d00970e746a685c6803b15dc4a185791236257c18a87310e66200407e804b129a14bc5e0838d0b2219c463e86a70d4a1abc3588413082a196c33286830c4e0eb46b1828300d6069402886b300862f94174820d0039012e2ab85790aee257c025873511e20c240218d15180a11747db404b9236200407e87310e66255c021820d00f2154c5f486a70d5e1ac42e6865b0d06189c1038d6318560a1415a836b068a01ac20881a5067a16a401e82930262031a024c5790085011e2bb895f008e0f344a640478af2010c2ac8557008e158c13c827301b603540758097065632d44a58956808f15642ab8735124603540f88097196a255c1ca80a702320872020c0fd17d2154c12b810f0d5d00e613981ef047d008626b85f309ae133c560808f099e00e41ce400980420a742c180091d46116c2db82d7003900e626b88db099e30fc6a68868803b12241e040198812094c02280d90c010056296809b0919003600a813a8017108405781c315f1001e21884dc80072d4c594800701ca002c5bc801900d210e45898003062a012405d81030bb216e4006815d16e9003600380e500162de421c806900322c4c0068b7300060c5402480bb020617642dc804b16520a841668b391a0a0edc7d082e48007000c0128b388007001c0058b79087201a40018b7706960394019801d0b4a16342dc800b16f2) (ReplayFast.packedGroup 6 0x14942a384b9028e1aa464d8d42821f14a420c402f8d1e00ba02ec4d513dd00be01780910d4e181402e8145024231d44e184cf1381017601780910d4e18140a2812118ea017432d84d9139e275c75380a480bb00bc22e805d1f420454202810e822b024435386050242044e63a820a821f117477984b91e0500be047868f1f9500ae2bc85410482391448c82690b2a07ec49084330166395c017400980560022085c02b06a1041e0158c4e820b00ac69241038056315a07ac02b188903ce07980f51c29040623a8f3a81ef006c6d58adc8037135c00d83d715a9006e26b808f12ae03741ea8a9301b611a426f88d11ce61aac42e801b07a22ada06ec4d701ba137c46840dd89ae284404789571976266c0ee80db07aa2a4c15e86fb15c2114429a83d11dba143a06dca3b014903667218a92819b234426f8adc8193135c2678ada816b136c46940a989ae136c466409f826a1a6a046c145013e0172019cc7703d500c669d8202805f037405a402d8a9603da015c02b09a21f4c26b802b811a032413e8043005e00c4047810f0d4e167c015825704e60334267822f0eb100ae01587cd021e1a9c349859f0b9a023c04680c904fa010c01680cd099e00cc27184d509a633fc387877f0aee0362016c0a90a4a043c35386110b3e1734064802d09b6133c3858245020e3c643dc8cb909b20404372402d811e03243e984d5005a1c3c12284d307fe1dfc06ccd4d128900ce0198031021502a671587c08057043c353859f011e0234064827d008600ac081811304e6041406680a91a16036434d8399072e04bc06d811881b30234064827d008609cc04780d90016081404640a9821e1a9c047808d019209f4021811304e6040c2a5811501b2002c1ec402d811a032413e8043005e00cc01687990fa61ccc26a8caf0f9e36c438787b50dd21d640548d38823313543874115811a043c353859f011e02dc064827d008600bc01881db03de041434d81211bea08c438b4113811a032413e8fcd0085040e08786a7011a032413e80430a86044c0f78273044a0f34081842b1e62126c70141038c2200bc0198103195e38ba089c10f0d4e167c0478105079a149404680c904fa010c22e802b0a86023c06c8f310f1e0b7c0f840c98192043e0468553016e0232067c08f01c9032606780c9021e38a2082cdb30e550366308859f005e00cc06c81131b620412089c6110b3e1d346d880d8821f023c35386050b9a043c399874702460234017802d056204840a28d4d1ae61ba43e78798821f1f4c26a8cbb0e1d042e22984cc820b32bc3a840d9805e00cc06c40c9819e032408241078c22041c3d883fb0229041e0178033195e0f941c88793079a1e8a082c4cf011a0a543e080db099e1d1435385cd005e00b426c81010dca1f3c3c980730ef504066a6877a81b7133c26d870a81b31c8465787248193032406740cd819a0e72064c08f099e0e74353859f1b620322066cdb10ea903263aa82410355023606480cd011a0462066c0cd011a04c408387051972174c34380fd0e1e374437c40cd89b6023c39981070f7604c406c8cb90b9e30240668203010a0402066c1311972174431280fd02e5023606c83d5020e023c04680cd019200bc019802d01b61c9438c86bf00ca04cc1c780fd0ecd036e082810701b20234064810f07a2036c08580851852044c3a8410f820a041c04680c90256043c085c7871d5e1d7c085866f1971043e017802d0f9e30a42e7873d18123cea082c107011a0334064802f00661b1436b86cf195e19dc2e986e5099e251206dc57501b5040e3d884cf0f69023608180d9019a0324047800b0d7e1c6404680648207049406c80c9005e00b408281390aea040c3a482451e4e1d7c3e7808516ad040e082810301b2023665c80fd0ba6174434386250506095c046410381b2002c09c8105005e00b408186090ba2043a081c00b1e76040a09cc12501b2148c00585750276278c39f82450272331209dc0d907aa03640828125019204ec3a4874d197202142e7865d185e0f443a7413b81b215d42918245198a0fec09c873909b21d1a082c12501b203343618575048a3c9c08241399cde0f9c71a4105819a002c36c80d90aea04943618523006600b43678cc507f61b2c09586d30d8e3a9c15d8371020904960928131819a38b4372412581b20f54092802f005a023c0058065197e3aba092c12501b200bc0188cb90b9631a41178257026104ce0478720826332e42e98687011b023470a412581b20334064802f005a1b1404781250e3104ae1e880d8824b36c430b85d10f9e0f543af410f8f9e040a066c0d907ae033408781fa82331bdc26d8762819f1d8c2678760819b033408780cf0231048e38784d50fa5046601780311691033e2ba8539081d03362ba8539021e103c066802d00622c52066c5750a460334067855e821f1aac087411589b21dea087c10f09b2134c3e9410f8efe133c3bd40c98192041e1eb80d88193032408380d9011e043a089ccdf1b61043e017802d07a20f5408787250f3a1dac3c3838d051e1d446d886150c2e19742e88e591d4e1f3c3d7877305fe1b5a087c3d507a215f408586770c32043c6d8828f0225043e08586730c821974391871d0e420e442068e591aa2043c3954113821619cc320865d0e9a1d3c3a5838f081a39646a88753021f)))) (q (q (ReplayFast.packedGroup 6 0x133c04940138012001c098801301221ac431386af0d0602dc0068015010e390c2c080fd18563084142844101e206941bc836d06ee1e5c55584d501e9005605b801510e2212c6fe84db1f42062a00ac4cf09aa3e842bf4013801a387409880b701221abc341802f00261fcc0038009011e00342a580871c8600542c04013811e004a019c4d70fe900be006808f002100b6047802c802b03f4220837715fd00462a584d709a217c4072400d82620044028800c80231da4006c8db001207ec2a580910d4e033c356863f0c0a01e473c8a531bfa003463a81df024200446ef8827002a14b4416837705ee0ad41d4822b08f9005647281df01221a9403c882708a618dc092838f1192045c468401181221a9c302854b000e00240fd80cf001a31d404780150812167c027817f0306311c65e8257012e03542ac840f0ada323c5c0400d801a136c02e400d912e133c44a4009801a00240988079080615dc1c9854b1c3a094c06b84030aee0e4c027801116162f2c168857716162f2c1e78813001601f41ae8901070a31bc1ad856a8023204c2018577072612fc03d828c801304c4006857700160244353865b0c2200243608e35048e39bc20580970022136c01783e118360e3c543402f80121b0400682471cde15dc71a840b00160244353865b0c22025c00884db01b603345498ab71d4e39d453540118022036c45a88c31d4e379445580fb1199004645983e08013023c0068009009621ea004c8db08d2023c04886a50cca1a9c32d8605041a002c00a8315002200cc26784db112a294c3848c7900fe0e3c1e7802f118e229444f80610a5e04941df8455001100ce00588ce8023023c46d8011002b02443538605028a04840894011902600342bb80111922109413b87c91db21c42008c01100ba225a008c8db00161e9c04886a70c0a31d409086a70cb61a9452980611dba0ad41318f28801b00440988577000e017c047800d1786095471a840b079e00bc04886a50cca01e400a84db006600e443c88811aa221f201cc5b30fd61f9c6a887e08067005426d84cf00be22f200ac05f011e0f3c00e801509aa2aac04781310aee001c02f800d00222f0c12a8e3508160f3c01780910d4a1994010886f10aa35440524021811e390c00e4015917e232461f87ee80230f3c09880910d4e0034047805f004204540088e4f09be11bc45f40118a96028a006c00d00be0f7a006c5610242017c2bb800b009e0224019809110261b0413986a70ada1814101800d002a021413d400d83de013c0478011001a00e405983a517be0124737401580be1584090803301221a9c30281fd0a16013c2bb808904e615b427181ef0d8201e40178823002a04f410e403380be00cc2b0408980be15840448079006502262b08121011e02243538091012902262b081210c0a044a02fc577011229d40568131014e10044098577016a017c213844c816b04c42bb8fc104ee070410d40ad8262120c053c4010c79028e0108afe80670484019409598ce07aa02ac0b515cd013e29c8543026214fc0f980a7014604ac0058541157201542958511015a04cc0938965012a021402786a30755013e4d38ac5009e2b7a093c5390a8604c40538126826704c40478968815b150c09880ac814f14e429f81f302662c1c22985390a822b3c04780a700aa14fc0f98543135e077428a8239056a11e40ab847c826704ac26d80ad099e15dc29c802311cd015629c8133155e015426d88c080ab04ac09c8577011214e4095857702722abc0118054827314e40998f73154d04ce2a18131800e010a095c5390a820f62056c5391e15028e228845315f901664d68acd0d0237e202ac4d914c1001e24e85790112001c307826d1b4a3a2410d400780aa028c458815500b2001a030c8cf1b1e294a02cc579080220cc2128834800f016424e88b100aa028c0aa806105fe023c09585250af2001c0568c0102660ad410480b7026214b441341339162127417f805900c2149409580a302aa015400380ad18ba0cda056c3610159016602a80a302aa17b400340558146127445882ff00aa04ec6b9813280ab04ac24e857904da00bc02a8058826702dc04781331f1e04e202cc0610af2016420f40a3893a22c417f80a2825f16cc6c7885c814704ac2bc82690ada3a2c292824100c2028c48c412b816e14ac2a686a70cb602dc2a18515093a023c09588b102420bfc6b9847d056a04ba0a0c5f3154901560ea80550ead02b604781670625018603080ad0332236a056c0ad085a05041258592815b0504056806114e902b62bc83fb17d6057c2898511015a2c3a0a0c06111b504ee09081388227044c43d406180c2002c2a583d90a4a15e410085950d3a1d94138814102760fec17f870308ba37fa0a0c5411de234ac7988c8301560d4a09dc5410a4a023c0b383388273023c09541338a960e7c2a686a70d4a181409882b50256294c072882702720484131813282731354267851f1cf904ce0b081251d8904c62a686a70cb604be2a58a5301ca04bc79984d51ccd04be2a58a5301ca3ccc2f384cf0fdd04ae2a580e518ee121a030c69b00c211dc2fa406187f2018428488b0824b14cc407410384b603d2077c0ef0205032e0658064824735cc1ec40418a8601e4020411991be2b22026c2c7009904562a2887f09b60072017c02f03de) (q (ReplayFast.packedGroup 6 0xbcc14086dd16be13fc05e85430eb604dc3ff8b4f043e158c03b40419f1200e60048131080a0ed424a81430e5d00ce01c88db1a9a00ca01cc0090066023409682c9012500ce53a8051116100760f7801c805b027c004401981221a9433286ad0cfa01e410682d7077e122c24883c1036204fc2dd8488802f17fc00480191d9a181c7c3824500f20244353802d002e0ad4238812100660b0c1168047073211a4724854300bd00ce0e28ecd0032181c7c3807901221a9c0168017056a11c4090803309a20f3423484d71b922b2c65d852f03760f4c63d8af0806710140194017880a3b3400c860700723b346a68ecd003209143038f870082248c2fa8d910732005a020cecd003209140ca8169012500e61228039031239b201cc213067a0d5401c83868067091430081690066355c01c804480670b0c6f84019805a181c04886a70b3e181476684d1006600646f04033806611a4086403389a200b430380910d4e00cc1e6846f1b9900ce2688ddd0066181c04886a7005a167c3028ecd08d213446f08019021900ce26b803309a227ba019c4d10c0e02443538605005a31d4090807903be135c05d852f00660fec3528ecd08d616241c583f3000e06ec2a1800b00e22bc463d80410646071402a88ea806700b430380910d4e1814352800d1d7a31d4019846b011100ce01984d7079a1192019c60701221a9c006865b000a3ab40194093880a3c2424a408b87da0032044c52f0bd5021e04e800c80ff04743bb8df280fb02141e3407b80122aba039c1210135018629c808f03ce344c030401998ea048400c406f8016003200ac01511ed01ae00a8fbc80cb005464f4061802a1b4202fc0150dc5017600a84c280ab005408d4053802a1262025c0150785012600a8bca8087005462c4039802a35c2017c0150d29008600a8bea803b0054290401187f6003600e800d07aa0042006c01101ee036c008800d1b560f5c5e383d115a22a3425084bb15660ddc56c82d702f6299c6a680a88023044400688cf00a20324678400d801a00841eb801100a90086008800d004215ec0884021802200846aa801115ce13640118a6c80430f5c006401b857a0012008c2d500360084008401b87a60032008ce0515210036008808f001a3ad400d8a1112ae21743d989dd01fa03dc5738e43152600bc09085611ae6033456e817504a202441e686af0d622adc341862701b619c42208c21050a10542098379020500be0ef8c750b1e182c12c86b10122266a00dc01100c23ad4047802f0ff603f400688ff01b605941bb8959003615d44a9803904b20ebc4774039811e1fec07e85f6805f003475a803901fa135c06d837702ca00bc220867f0c0a36ac4ed8f2307aa0502017cadf13be136c46984d914da00bc1bb80fd18f2360c304400d808600340248dab15a10126569800d811e014c1ce82d50092010c00880f700ba03f402586051e760f546d5800c80a7014c021405d81ba36ac506404b8c4219fc025828280a7133c07b404b84ae036c07b8e1506ee061a024c0491336133c4cc40438022012402181108093012402580f715cd012e024804b15ae15d400d83af15a1012e024804b00ba03f4063801501b60ddc2a1827303de15d400d8c171c2a102c21f86870c4e072402f8689046e36a4037849700a5017e1d788cc80bb217c2ba801b075e2162025c011142615d400d83af1419012600880910d5e1a0c00480db0092012c02f805d00c3133c507405f81221abc341800901b60124759804a80bb036c04886af0d060ddc267844101fa216a025c01114222b5442e8ae3104a1344535807315b9012674080db01221abc341801109b622644658e1b0fd100e6267885a802700547e440118022001c08840118026023c6a784a107ae001400880650072255a008c01304ce0f5c02483d100222adc4ee8f41010a2172024c3d707a2004c13380110092215c4f186751561012600280131a9e128401cc7071b4a09b420584e30516071421d402f810a01cc54a4013802600bc00380c6802700bc0098ae704a22b72009c02f15ce00e44cd885d016e004c06c4039811e255a017c3d704fa023c01780dd1b56254a017c3d1002200bc55b899b02022172017c02f099e36ac56d401187aa0044549402f87aa3b4c00282bd09ae217407f81dd133500762688e0a802b14942918527001235ba002c7430009004e0458c66800b20b470e8005011e0294267876f1a9a20e400a8073146500462be85231b56136c26c84d70022296c45c8bcb108d00461e8828f1d5e36ac70e84d706ee136c26c89c9150622e452d86cd0b59003626b85f28013023c006800908d20042004c00d011e002400984cf154a0024047800d0026133c010886a802712a41ce40098262024435886270d5e1a0c009800d0012001c00e8eaf0b0200bc267884b01fa3744519402f9d5e02dc5558aa9109a1e5c26a852d01fa308463d81a5014a3cd422080f1068a01ac07a401d8a96002409880b7002600340478021005e0074438886f1bfa114c08783d910de14b4047801d01221a9c32d86a50d1a3edc40c85e5025d00be0108009001a133c4328131001a004c04886ad0042133c373886d0c7e02dc26d87ed026a20e41bb82f505ee0b4c16b82b510a611f428d80a08043023c01080159c863e5a009c54b011e03940068013014a) (ReplayFast.packedGroup 6 0x2026c41d0001011e3758000808b079c00040218042332a020ce97000100fe7528000807b393400040399c2a000201bc575000100ce29e8000806314e4000402f800200bc0ab8bc6805f00040188ba916ca00bc08483d10a7215d45e384bb06ba2e8c0ac8b3f16622d745c880e1003e01b403381a302f900c60008b65005e04245e3800109760f440698ba30076056459f8b3116ba2e4403680e100ce068c0858baf1b3e2e1c0768b9719022eac1a783bb01dd00be000800302a22f1a016c00103ce01dc5ad402b804200042c080151d5e03f401583b70032050426b8bc70976079c24f8b5a805700040158dab00020f44541402b80223dda011c4d713410086000857d0dea000429c86f111b500666d58000802f12f4000401587ae0002009cbc7000100461e88000801b0f54000400b9576135c55e40098976000600c802f00020f34004802d026a048a004c3d30001001e008806a800300b4067805d0002002401c807b009a001c1c7800b005602647ae8eb700fa011c20582570111002e02e807b000e00bc0008009009a00f401c80130066002c04b8689018a005a005cdcb01f2173a003c007005e01740008009009a00e4008800b0056004c023800d012e159c34680168017089c00a4001805e023c072805d001200e403d8007009e00842bc8001013a00aa003c0230016135402e807b008200dc0048033007200fc0228051007a023c0728007185e01cc018405180ba002403d800b09aa00dc65d8017011e03940038df8807f0174004804100ba01ec04780e5000e3d02011c00b09aa017401b80090072004c015806f00ba01ec047804f0aee027407240138aee004a00ac3cf00a2013c016801100aa017c006808b0016025c1e482a9002a014c30b85d1099e00cc01c804d1b9600f200ac023005600544f1803f00f233d2029c055005a004402f800d012e3cdc12b85730926014c03a80810031008600880208123121410d4023802a0214011408d86b23632044caf907a6013a006c05f00aa0032002c36d0009021e1b7800481070ae4002407f856e001203cc377000901de16b800480e30f6c05c400d87de0032035c3f1001901961fa800c80c70fa4006405f8736003202ec4cf001501660358d0280ab10ac0064007800e1e2a028c0070fb101360038dda808f001c6e24045800e2f6a020c007159d00fe00389b6807b001c5104039800e21d201bc00711d100ce0038af48057001c4f94023800e274200bc007135d0056003881a8017001c047839d0012008c50f800b002a27c401f8aad002e00ac02e8058802f001c0118a1f002a27c401f8aad0482023c1ce8009000206ac02c4015802e0f3400380170a82008c50f8579011e0e740048873155a021c003802f0046287c00a8f0a805f001c6214017800e2c1c00380170046287c2bc84db09b2239c0618a7e802f001c00b808f073a002402c8aac802f001c0118a1f0356092c621400b800e0024439800b001a023c1ce802f13e202641e78acd07a62ab4340804f185e19646098c690c06005a017c007005d008e0038d6f000e023c1ce8023007a09cc0f780371a62025c004887300662bcc07e8039155a1a047df85cf181219746dd4039800e008c01e827303de00dc6988097001221cc0198af301fa0f3456680390c26003201cc007006e2c1c0198038807b001c011803d15e600be2bb8b0709b200bc53f403d800e0024439808f073a00fc34080fd007a01fc473403d800e023c1ce800910e600fc6b78681135a2ab479d86090ba237cc01e8def038a03ac02c403f800e0024583801909b2020c53f4039800e008c004887315e603f400283770bee095c09a804d121900de0038e648067001c2bb80231e16001c017c0131885008e0038019005e2bcc2bb8c4300463c2a017c00713e2023c1ce800910e603f40178aad0d02013c7918f5d1d423d04302800d012e2b343108d1b08560be4141402f80120064041802d800e3c2a00cc0071add005e0038c9115f21f44566400981c6001e003801700120b247548092800f001c458401791b6001e0038561026a29d2003c0070eb604c2003c02f00120f4c0198131079a00b409a8129024202443538605000a05d404780171246024c01b81f1056a025c33c80070ffa31d440a4007802e0c6c04780910d4e181406586b10c4e1abc34186ad0c7e173403c8039000e31d40fe89d313ce142c28681e10031001e00380170066023c394891512b6240c4a48963050a2fa42208cb70bfa018c0d2825d06da03d201cc007011e005c1018dcb122900de0168129001200bc5dd8131124600fc78e402f826200b409a812101221a9c3028033011e005c01b80350dc21cb40608202805b0024202802d02620244356863f00f20f340028017008200bc78487a11f1614143df402f805e05340048131005e050c003802d002e0f4c019804101221ab431f8079000a152c04982b5097e2e5417b8b5f0a021c02017c041005a152c01784bf02b500be0048131080a00cc1e6804105ce00bc0168079000a005c2a584bf00722e94032828109fe1b72020c009005a04c43e18041124607c2020c679026100be016800902623e2402082c303e201142a38147017e1fe40174045801204c47c48041058607c4016854b001212fc15a813101221ab431f807900660f340028405002e))) (q (ReplayFast.packedGroup 4 0x236a007c013000a0544048400b8002003c00c800d059d000600a8001006a00ec02b8179070e00bc38d877500f21e02000c011002600dc002800b04e6007c022805105ba000200fc00b002600140198151090a3cac3978221007e0acc010400b8026002c002401b804a00a459e400b82a2086a002c019001a006c00a800500120044005802f05e231fc04680228037005400d801f005d006e004802b002a0014005c01b001500ae01b8031011e017c02a8039007a0f2415480ab0096016403281f5015d006e0028015002203a403c808f094e265c5438ac314ca077426f801b119203fc6a68854800b005400f80048047328c01e401f97a617b401e4005804601dc00483b7008a2cf4009802d01c200540068025005e01a40a8815902ae000c5c78b63165e04240d1801f00da00ac5cc8005010601fc0a040058346042408281070bf200140438aed09be0732015cd6504860b3c76d829706e62e82011c009002a017400881190056008c4d4405d811e1d02015c00d006e00ac5748aa115ee37e4042807910ce00bc1c48d4d0f6d00ae02e801b1552136c015405d89be0174015ceaf155222ec03c802f07120124015405d89be077407f84d710de238c6a68b0c80130024009402b80562122000c0610001014e079800080a30344000404f823e) (q (ReplayFast.packedGroup 3 0xdc01981bd00320864001801100d2005200cc001001a00140198042802b009c002820d0032005406f80e116690066002820d16762d245c581b1080d001e002804104e600fc0048001001a3594168803d1ec2001c01e835b005e004c020805b1dde00fc19f8005041a054400d80e7000600440348015170a2e241ee8b48802b06a462a4011800a083459b8b550d322d0a004c001001a090c1688037000a014c004804104e60044058400980120014023804c8013000400682d1048600540318008802b014c038804f1eb1002600a8009001a00041538d6508cd0056006800105a2090c01b8005006600747a880118092) (ReplayFast.packedGroup 1 0x13002e0004005800e80030014006800706b200bc1b38001008209cc19f80091aca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21426 : (runProg 6 (evenMask 217) (s21426,get4 s21426 0) p21426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h84 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u68 Z581 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z587 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z590 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z592 68) 76) 108)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21426 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4949 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5610,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 Z2388 126),Z3550⟩,⟨⟨Z457,Z5203,Z457,Z457⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5750 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2613,Z3760⟩,⟨⟨(R Z779 u12 12),Z5333,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1893,(R (R Z5863 u117 117) u120 120),Z1893,Z1893⟩,(R u54 Z2894 54),Z4220⟩,⟨⟨Z1088,(R (R Z5450 u100 100) u117 117),Z1088,Z1088⟩,⟨Z2058,(R (R Z7633 u28 28) u92 92),Z2058,Z2058⟩,Z3317,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4983,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5650 u120 120),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R u127 Z2430 127),Z3615⟩,⟨⟨Z626,(R Z5247 u100 100),Z626,Z626⟩,⟨(R u65 Z1689 65),Z5774,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2666,Z3840⟩,⟨⟨Z864,(R Z5354 u100 100),Z864,Z864⟩,⟨Z1937,(R (R Z6998 u28 28) u92 92),Z1937,Z1937⟩,(R (R u121 Z2964 121) u125 125),Z4275⟩,⟨⟨(R u7 Z1132 7),Z5494,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R (R Z7748 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382,Z4600⟩⟩,⟨⟨⟨Z269,(R Z5009 u120 120),Z269,Z269⟩,⟨(R u126 Z1530 126),(R (R Z5689 u100 100) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3661⟩,⟨⟨Z657,Z5275,Z657,Z657⟩,⟨Z1735,(R Z5803 u117 117),Z1735,Z1735⟩,(R u54 Z2722 54),Z4060⟩,⟨⟨(R Z940 u20 20),(R Z5378 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),(R (R (R Z7254 u28 28) u75 75) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4353 u117 117)⟩,⟨⟨(R u71 Z1174 71),(R Z5538 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2213 u44 44),Z3441,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5036,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1559,Z5715,Z1559,Z1559⟩,(R u121 Z2542 121),Z3713⟩,⟨⟨(R u7 Z710 7),(R Z5303 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5829 u120 120),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u62 (R u54 Z2792 54) 62),Z4100⟩,⟨⟨Z1038,Z5401,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R (R Z7491 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3246 127),(R Z4455 u117 117)⟩,⟨⟨(R u57 Z1244 57),(R Z5568 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2318 u46 46) u61 61),Z3489,(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4961,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1338 u74 74) u92 92),Z5615,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,(R u126 Z2394 126),Z3569⟩,⟨⟨(R Z461 u12 12),Z5216,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1641,Z5759,Z1641,Z1641⟩,Z2632,Z3773⟩,⟨⟨(R u1 Z814 1),Z5338,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R (R Z6410 u28 28) u92 92),Z1902,Z1902⟩,(R u57 Z2941 57),(R Z4237 u117 117)⟩,⟨⟨Z1105,Z5465,Z1105,Z1105⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R Z7649 u28 28) u92 92),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,Z3325,Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4987 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1461,(R Z5661 u100 100),Z1461,Z1461⟩,(R u127 Z2437 127),Z3620⟩,⟨⟨Z635,Z5258,Z635,Z635⟩,⟨(R u65 Z1698 65),(R Z5780 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2671,Z3860⟩,⟨⟨(R u84 Z891 84),(R Z5358 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1954,(R (R (R Z7097 u28 28) u74 74) u92 92),Z1954,Z1954⟩,(R u126 (R u121 Z2998 121) 126),Z4289⟩,⟨⟨(R u7 Z1141 7),(R Z5500 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R (R Z7754 u28 28) u92 92),Z2145,Z2145⟩,Z3388,Z4615⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z5016,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R u126 Z1539 126),(R (R Z5694 u100 100) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u108 Z2491 108),Z3675⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5282 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1755,(R Z5808 u120 120),Z1755,Z1755⟩,(R u54 Z2729 54),(R Z4076 u100 100)⟩,⟨⟨(R Z969 u67 67),Z5384,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1990 7),(R (R Z7333 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3060 121),Z4371⟩,⟨⟨Z1197,Z5545,Z1197,Z1197⟩,(R Z2241 u75 75),Z3449,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5043 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u127 Z1583 127),(R Z5728 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2560,Z3719⟩,⟨⟨(R u7 Z719 7),(R Z5310 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z5838,Z1819,Z1819⟩,Z2832,(R Z4111 u120 120)⟩,⟨⟨Z1054,Z5406,Z1054,Z1054⟩,⟨Z2024,(R (R Z7529 u28 28) u92 92),Z2024,Z2024⟩,(R u127 Z3257 127),(R Z4475 u100 100)⟩,⟨⟨(R u121 Z1268 121),(R Z5574 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2334,Z3498,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4969,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,(R Z5629 u120 120),Z1358,Z1358⟩,Z2405,Z3589⟩,⟨⟨(R Z514 u12 12),Z5225,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1656 u80 80),(R Z5764 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2637,Z3791⟩,⟨⟨(R u1 Z830 1),Z5344,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1922 u117 117),(R (R (R Z6936 u28 28) u80 80) u92 92),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2949 121),(R Z4244 u120 120)⟩,⟨⟨Z1116,Z5471,Z1116,Z1116⟩,⟨(R u57 Z2095 57),(R (R Z7692 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4992 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5667 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2444 127),Z3642⟩,⟨⟨Z646,(R Z5265 u120 120),Z646,Z646⟩,⟨(R u65 Z1704 65),Z5789,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2678,Z3864⟩,⟨⟨Z899,Z5366,Z899,Z899⟩,⟨Z1965,(R (R (R Z7132 u28 28) u74 74) u92 92),Z1965,Z1965⟩,(R u57 Z3022 57),(R Z4301 u120 120)⟩,⟨⟨(R u7 Z1148 7),Z5511,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7768 u28 28) u92 92),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3415,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5024,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 Z1545 126),(R (R Z5699 u100 100) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z2509 57),Z3691⟩,⟨⟨(R (R Z699 u74 74) u80 80),(R Z5289 u120 120),(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5817,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R u62 (R u54 Z2777 54) 62),Z4084⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),Z5390,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z7401 u28 28) u80 80) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4391⟩,⟨⟨(R u84 Z1209 84),Z5549,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u108 (R u76 Z2278 76) 108),Z3456,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5051 u117 117) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1589 127),(R Z5735 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2584 u58 58),Z3735⟩,⟨⟨(R u7 Z725 7),Z5320,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1839 u44 44),(R (R Z5847 u117 117) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u127 Z2869 127),Z4196⟩,⟨⟨(R Z1074 u117 117),(R Z5413 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2041,(R (R Z7588 u28 28) u92 92),Z2041,Z2041⟩,(R u127 (R Z3261 u125 125) 127),Z4515⟩,⟨⟨(R u121 Z1276 121),(R Z5582 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2345 u125 125),Z3505,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4976 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1378,(R Z5640 u120 120),Z1378,Z1378⟩,(R Z2426 u63 63),Z3596⟩,⟨⟨Z609,Z5239,Z609,Z609⟩,⟨(R u1 Z1663 1),Z5769,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2656,Z3830⟩,⟨⟨(R u65 Z853 65),(R Z5348 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R (R Z6992 u28 28) u92 92),Z1928,Z1928⟩,(R u121 Z2957 121),Z4263⟩,⟨⟨(R Z1126 u118 118),(R Z5484 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4998 u100 100) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1496 u125 125),(R (R Z5677 u100 100) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2463,Z3649⟩,⟨⟨Z651,Z5271,Z651,Z651⟩,⟨Z1715,Z5794,Z1715,Z1715⟩,(R u84 Z2696 84),Z3881⟩,⟨⟨Z908,Z5373,Z908,Z908⟩,⟨(R Z1974 u118 118),(R (R (R Z7217 u28 28) u75 75) u92 92),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u127 (R u121 Z3045 121) 127),Z4327⟩,⟨⟨(R u71 Z1165 71),(R Z5522 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2204,Z3425,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5030,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1554,(R (R Z5705 u100 100) u120 120),Z1554,Z1554⟩,(R u57 Z2525 57),Z3707⟩,⟨⟨(R Z703 u74 74),Z5298,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1787,Z5823,Z1787,Z1787⟩,(R u62 (R u54 Z2786 54) 62),Z4095⟩,⟨⟨(R u84 (R u68 Z1015 68) 84),Z5395,(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R u71 Z2012 71),(R (R (R Z7444 u28 28) u80 80) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126),(R Z4411 u120 120)⟩,⟨⟨(R (R Z1232 u72 72) u120 120),Z5557,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,(R u108 (R Z2289 u100 100) 108),Z3471,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R (R Z436 u74 74) u75 75),(R Z5196 u100 100),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨(R u127 Z1598 127),(R Z5743 u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2607 u118 118),Z3752⟩,⟨⟨Z768,(R Z5324 u120 120),Z768,Z768⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,Z2884,(R Z4207 u100 100)⟩,⟨⟨Z1079,Z5433,Z1079,Z1079⟩,⟨Z2048,(R (R Z7592 u28 28) u92 92),Z2048,Z2048⟩,(R u127 (R u126 Z3294 126) 127),Z4531⟩,⟨⟨Z1282,Z5601,Z1282,Z1282⟩,(R u126 Z2380 126),Z3545,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4950,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5611,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2390 126),Z3563⟩,⟨⟨Z458,(R Z5204 u117 117),Z458,Z458⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5755,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2619,Z3762⟩,⟨⟨(R Z780 u12 12),Z5334,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1894,(R Z5864 u117 117),Z1894,Z1894⟩,Z2897,Z4224⟩,⟨⟨(R u54 Z1089 54),(R (R Z5451 u100 100) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2078 u72 72) u100 100),(R (R Z7645 u28 28) u92 92),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,Z3319,Z4547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5656 u100 100),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2431,Z3616⟩,⟨⟨Z629,(R Z5253 u100 100),Z629,Z629⟩,⟨(R u65 Z1692 65),(R Z5775 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2667,Z3854⟩,⟨⟨(R Z885 u20 20),(R Z5355 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u54 Z1940 54),(R (R Z6999 u28 28) u92 92),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u126 (R u121 Z2992 121) 126),Z4279⟩,⟨⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R (R Z7749 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384,(R Z4607 u117 117)⟩⟩,⟨⟨⟨Z270,Z5013,Z270,Z270⟩,⟨(R u126 Z1533 126),(R (R Z5690 u100 100) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u108 Z2481 108),Z3663⟩,⟨⟨Z663,Z5277,Z663,Z663⟩,⟨Z1743,(R Z5804 u120 120),Z1743,Z1743⟩,(R u54 Z2723 54),Z4067⟩,⟨⟨(R u84 Z945 84),(R Z5379 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),(R (R (R Z7297 u28 28) u80 80) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4355 u117 117)⟩,⟨⟨(R u71 Z1175 71),(R Z5539 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2217 108),Z3443,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5037,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1564,(R Z5721 u117 117),Z1564,Z1564⟩,(R u121 Z2547 121),Z3715⟩,⟨⟨(R u7 Z713 7),(R Z5304 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5832 u117 117) u120 120),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2825,Z4104⟩,⟨⟨Z1044,Z5403,Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R (R Z7524 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3247 127),(R Z4459 u120 120)⟩,⟨⟨(R u57 Z1248 57),(R Z5569 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2319 u46 46) u61 61),Z3491,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4962 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1340 u74 74) u92 92),Z5625,(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,Z2401,Z3570⟩,⟨⟨(R Z462 u12 12),(R Z5218 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5761,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,Z2634,Z3776⟩,⟨⟨(R u1 Z817 1),(R Z5340 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1908,(R (R Z6562 u28 28) u92 92),Z1908,Z1908⟩,(R u57 Z2946 57),(R Z4239 u117 117)⟩,⟨⟨Z1107,Z5466,Z1107,Z1107⟩,⟨Z2083,(R (R Z7651 u28 28) u92 92),Z2083,Z2083⟩,Z3326,Z4561⟩⟩,⟨⟨⟨Z194,(R Z4988 u120 120),Z194,Z194⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5664 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u127 Z2439 127),Z3632⟩,⟨⟨Z637,Z5260,Z637,Z637⟩,⟨(R u65 Z1700 65),(R (R Z5783 u117 117) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2672,Z3861⟩,⟨⟨(R u84 Z892 84),(R (R Z5359 u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,(R (R (R Z7118 u28 28) u74 74) u92 92),Z1957,Z1957⟩,Z3018,Z4291⟩,⟨⟨(R u7 Z1143 7),(R (R Z5503 u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7760 u28 28) u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3390,Z4623⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z5017 u117 117),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u126 Z1541 126),(R (R Z5695 u100 100) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u108 Z2497 108),Z3680⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5285,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5811 u117 117) u120 120),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2735,Z4079⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R Z5386 u117 117),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R u7 Z1992 7),(R (R Z7343 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,(R Z4375 u100 100)⟩,⟨⟨(R Z1203 u20 20),Z5546,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 Z2271 108),Z3451,Z4687⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5044 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1584,(R Z5729 u120 120),Z1584,Z1584⟩,(R u54 Z2567 54),Z3722⟩,⟨⟨(R u7 Z720 7),Z5314,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,(R Z5839 u117 117),Z1821,Z1821⟩,(R Z2846 u63 63),(R Z4112 u120 120)⟩,⟨⟨Z1070,(R Z5408 u117 117),Z1070,Z1070⟩,⟨Z2030,Z7551,Z2030,Z2030⟩,(R u127 (R Z3258 u125 125) 127),(R Z4483 u100 100)⟩,⟨⟨(R u121 Z1270 121),Z5575,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2336,Z3500,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4971,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),Z5630,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2406,Z3591⟩,⟨⟨(R Z515 u12 12),Z5228,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5765 u120 120),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,Z2645,Z3803⟩,⟨⟨(R u65 Z843 65),Z5345,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R (R Z6961 u28 28) u92 92),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2952 121),Z4247⟩,⟨⟨Z1119,Z5476,Z1119,Z1119⟩,⟨(R u57 Z2100 57),(R (R Z7694 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3339,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4995 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1485,(R (R Z5668 u100 100) u117 117),Z1485,Z1485⟩,(R u127 Z2446 127),Z3644⟩,⟨⟨Z647,Z5268,Z647,Z647⟩,⟨Z1706,Z5790,Z1706,Z1706⟩,Z2680,Z3866⟩,⟨⟨(R u84 Z901 84),Z5367,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1968,(R (R (R Z7135 u28 28) u74 74) u92 92),Z1968,Z1968⟩,(R u57 Z3032 57),(R Z4303 u120 120)⟩,⟨⟨(R u7 Z1149 7),Z5513,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2164 108),Z7802,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3417,(R Z4637 u120 120)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5025 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1546 126),(R Z5700 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2518 57),Z3692⟩,⟨⟨(R (R Z700 u74 74) u80 80),Z5290,(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,⟨Z1765,(R Z5819 u117 117),Z1765,Z1765⟩,(R u62 (R u54 Z2780 54) 62),Z4087⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),Z5391,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1998,(R (R (R Z7413 u28 28) u80 80) u92 92),Z1998,Z1998⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4399⟩,⟨⟨Z1210,Z5553,Z1210,Z1210⟩,(R u108 (R u76 Z2281 76) 108),Z3458,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z405 1),(R Z5052 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u127 Z1592 127),Z5736,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2589,Z3737⟩,⟨⟨(R u71 Z745 71),Z5321,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5848 u117 117),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R (R Z2874 u117 117) u120 120),Z4197⟩,⟨⟨(R Z1075 u117 117),(R Z5415 u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2042,(R (R Z7589 u28 28) u92 92),Z2042,Z2042⟩,(R u127 (R Z3263 u125 125) 127),Z4523⟩,⟨⟨(R u121 Z1277 121),(R Z5584 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2346 u125 125),Z3517,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4977,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5644 u120 120),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R Z2427 u63 63),Z3611⟩,⟨⟨Z620,(R Z5243 u117 117),Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z5770 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2658,Z3831⟩,⟨⟨(R u65 Z854 65),(R Z5349 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u54 Z1930 54),(R (R Z6993 u28 28) u92 92),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u121 Z2961 121),Z4264⟩,⟨⟨(R Z1127 u118 118),(R Z5485 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2121 121),(R (R Z7742 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375,Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4999 u100 100) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1497 u125 125),(R (R Z5683 u100 100) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3651⟩,⟨⟨Z652,Z5272,Z652,Z652⟩,⟨Z1723,Z5796,Z1723,Z1723⟩,(R u84 Z2701 84),Z4055⟩,⟨⟨(R Z915 u66 66),Z5374,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1975 u118 118),(R (R (R Z7228 u28 28) u75 75) u92 92),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3046 121),Z4331⟩,⟨⟨(R u71 Z1167 71),(R (R Z5529 u100 100) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2207,Z3427,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5032 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1555,Z5711,Z1555,Z1555⟩,Z2530,Z3708⟩,⟨⟨(R (R Z704 u74 74) u80 80),(R Z5299 u117 117),(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,⟨Z1788,(R Z5824 u117 117),Z1788,Z1788⟩,(R u62 (R u54 Z2787 54) 62),Z4096⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z5397,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2013 71),(R (R (R Z7446 u28 28) u80 80) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3206 126),(R Z4412 u120 120)⟩,⟨⟨Z1235,Z5560,Z1235,Z1235⟩,Z2295,Z3472,(R Z4723 u120 120)⟩⟩,⟨⟨⟨Z446,Z5197,Z446,Z446⟩,⟨Z1600,(R Z5744 u120 120),Z1600,Z1600⟩,(R Z2608 u118 118),Z3756⟩,⟨⟨Z773,Z5327,Z773,Z773⟩,⟨Z1879,(R (R Z5857 u117 117) u120 120),Z1879,Z1879⟩,Z2888,Z4212⟩,⟨⟨(R u54 Z1080 54),(R Z5439 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2052,(R (R Z7594 u28 28) u92 92),Z2052,Z2052⟩,(R u126 Z3302 126),(R Z4539 u117 117)⟩,⟨⟨Z1288,(R Z5604 u117 117),Z1288,Z1288⟩,(R u126 Z2382 126),Z3546,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4956,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1336 u92 92),(R Z5613 u117 117),(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R u126 Z2391 126),Z3564⟩,⟨⟨Z459,(R Z5205 u120 120),Z459,Z459⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5757 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2620,Z3763⟩,⟨⟨(R Z783 u12 12),(R Z5336 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1898,(R Z5866 u120 120),Z1898,Z1898⟩,(R Z2903 u64 64),Z4227⟩,⟨⟨(R u54 Z1092 54),(R Z5460 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R Z7646 u28 28) u92 92),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,Z3321,Z4555⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1393 u75 75),(R (R Z5659 u100 100) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u127 Z2433 127),Z3618⟩,⟨⟨Z631,(R (R Z5254 u100 100) u117 117),Z631,Z631⟩,⟨(R u65 Z1694 65),(R Z5776 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2668,Z3858⟩,⟨⟨(R Z887 u20 20),(R Z5356 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1946 u46 46),(R (R (R Z7058 u28 28) u74 74) u92 92),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u126 (R u121 Z2996 121) 126),Z4283⟩,⟨⟨(R u7 Z1137 7),(R Z5496 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,(R (R Z7752 u28 28) u92 92),Z2131,Z2131⟩,Z3385,(R Z4608 u117 117)⟩⟩,⟨⟨⟨Z293,Z5014,Z293,Z293⟩,⟨(R u126 Z1535 126),(R Z5691 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u108 Z2485 108),Z3666⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5278,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,Z5805,Z1744,Z1744⟩,(R u54 Z2725 54),Z4071⟩,⟨⟨(R u84 Z948 84),Z5380,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),(R (R Z7310 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3058 121),(R Z4356 u117 117)⟩,⟨⟨Z1182,Z5542,Z1182,Z1182⟩,(R u108 Z2220 108),Z3445,(R Z4681 u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5038 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1579 u63 63),(R Z5722 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2548 121),Z3716⟩,⟨⟨(R u7 Z714 7),(R (R Z5307 u117 117) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5833 u117 117),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2826,(R Z4107 u117 117)⟩,⟨⟨Z1046,(R Z5404 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R (R Z7526 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3254 127),Z4461⟩,⟨⟨(R u57 Z1250 57),Z5570,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2320 u46 46) u61 61),Z3493,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4963 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z5626,Z1341,Z1341⟩,Z2402,Z3572⟩,⟨⟨(R Z463 u12 12),(R Z5219 u120 120),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R Z1654 u92 92),Z5762,(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2635,Z3784⟩,⟨⟨(R u1 Z821 1),Z5342,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1920 u117 117),(R (R (R Z6891 u28 28) u74 74) u92 92),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z2947 57),(R Z4240 u117 117)⟩,⟨⟨Z1110,(R Z5469 u117 117),Z1110,Z1110⟩,⟨(R u57 Z2086 57),Z7672,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328,Z4563⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4989,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5665 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u127 Z2441 127),Z3633⟩,⟨⟨Z641,Z5261,Z641,Z641⟩,⟨(R u65 Z1701 65),(R Z5784 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2674,Z3862⟩,⟨⟨(R u84 Z894 84),(R (R Z5360 u100 100) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1959,(R (R (R Z7128 u28 28) u74 74) u92 92),Z1959,Z1959⟩,(R u57 Z3020 57),Z4292⟩,⟨⟨(R u7 Z1145 7),(R Z5504 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7761 u28 28) u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3412,Z4624⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5018 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 Z1542 126),(R Z5696 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2504 u80 80),Z3689⟩,⟨⟨Z686,Z5286,Z686,Z686⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5812 u117 117),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R Z2745 u61 61),Z4081⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R Z5387 u120 120),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u7 Z1993 7),(R (R Z7359 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4383⟩,⟨⟨(R Z1205 u20 20),(R Z5547 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u108 (R u76 Z2272 76) 108),Z3452,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5047 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 Z1586 127),Z5730,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u54 Z2573 54),Z3724⟩,⟨⟨(R u7 Z722 7),Z5317,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,(R Z5840 u120 120),Z1824,Z1824⟩,(R Z2850 u63 63),Z4115⟩,⟨⟨(R Z1072 u117 117),(R Z5409 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2035,(R (R Z7568 u28 28) u92 92),Z2035,Z2035⟩,(R u127 (R Z3259 u125 125) 127),(R Z4496 u100 100)⟩,⟨⟨(R u121 Z1271 121),(R Z5578 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2342 u125 125),Z3501,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4973,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),Z5636,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2408,Z3593⟩,⟨⟨(R Z517 u12 12),(R Z5231 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5766,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,Z2651,Z3823⟩,⟨⟨(R u65 Z845 65),Z5346,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z6972 u28 28) u92 92),Z1924,Z1924⟩,(R u121 Z2955 121),Z4248⟩,⟨⟨(R Z1124 u118 118),(R Z5477 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2115 121),(R (R Z7695 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3341,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4996 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1490,(R (R Z5669 u100 100) u120 120),Z1490,Z1490⟩,Z2449,Z3645⟩,⟨⟨Z649,Z5269,Z649,Z649⟩,⟨Z1712,(R Z5792 u117 117),Z1712,Z1712⟩,Z2683,Z3868⟩,⟨⟨(R u84 Z903 84),(R Z5369 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1971 u118 118),(R (R (R Z7178 u28 28) u75 75) u92 92),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3033 57),(R Z4304 u120 120)⟩,⟨⟨(R u71 Z1158 71),Z5514,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2187 u74 74),Z3422,(R Z4639 u120 120)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5026 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1547,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1547,Z1547⟩,(R u57 Z2522 57),Z3694⟩,⟨⟨(R (R Z701 u74 74) u80 80),(R Z5294 u117 117),(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,⟨Z1766,(R Z5820 u120 120),Z1766,Z1766⟩,(R u62 (R u54 Z2781 54) 62),Z4088⟩,⟨⟨(R u84 Z1009 84),(R Z5393 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2007 71),(R (R (R Z7424 u28 28) u80 80) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3119 u92 92),(R Z4407 u117 117)⟩,⟨⟨(R u84 Z1213 84),(R Z5555 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u108 (R u76 Z2284 76) 108),Z3469,(R (R Z4712 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5054 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1594 127),(R Z5739 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2596,Z3739⟩,⟨⟨(R u71 Z746 71),Z5322,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5850 u120 120),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u54 Z2881 54),Z4200⟩,⟨⟨Z1076,Z5425,Z1076,Z1076⟩,⟨Z2044,(R (R Z7590 u28 28) u92 92),Z2044,Z2044⟩,(R u127 (R u126 Z3291 126) 127),Z4528⟩,⟨⟨(R u121 Z1279 121),(R Z5590 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2347 u125 125),Z3519,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4979 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1389 u92 92),(R (R Z5647 u117 117) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2428,Z3613⟩,⟨⟨Z621,(R Z5244 u120 120),Z621,Z621⟩,⟨(R u1 Z1669 1),(R Z5771 u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2661,Z3833⟩,⟨⟨(R u65 Z856 65),Z5350,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R (R Z6995 u28 28) u92 92),Z1931,Z1931⟩,(R u121 Z2962 121),(R Z4267 u100 100)⟩,⟨⟨(R Z1128 u118 118),(R Z5490 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2123 121),(R (R Z7743 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376,Z4591⟩⟩,⟨⟨⟨Z247,Z5007,Z247,Z247⟩,⟨(R Z1498 u125 125),(R (R Z5684 u100 100) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3653⟩,⟨⟨Z653,(R Z5273 u117 117),Z653,Z653⟩,⟨Z1726,(R Z5799 u120 120),Z1726,Z1726⟩,(R u84 Z2707 84),Z4056⟩,⟨⟨Z917,Z5375,Z917,Z917⟩,⟨(R Z1976 u118 118),(R (R (R Z7250 u28 28) u75 75) u92 92),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3048 121),Z4339⟩,⟨⟨(R u71 Z1169 71),(R Z5530 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2209,Z3428,Z4667⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5033 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1556,(R Z5713 u117 117),Z1556,Z1556⟩,(R u121 Z2535 121),Z3710⟩,⟨⟨Z705,(R Z5300 u120 120),Z705,Z705⟩,⟨Z1803,(R Z5825 u120 120),Z1803,Z1803⟩,(R u62 (R u54 Z2789 54) 62),Z4097⟩,⟨⟨Z1023,(R Z5399 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R (R Z7448 u28 28) u80 80) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3209 126),Z4415⟩,⟨⟨(R u57 Z1239 57),(R Z5563 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2310,Z3475,(R Z4724 u120 120)⟩⟩,⟨⟨⟨Z447,Z5199,Z447,Z447⟩,⟨Z1606,(R (R Z5747 u117 117) u120 120),Z1606,Z1606⟩,(R Z2611 u118 118),Z3757⟩,⟨⟨Z774,Z5330,Z774,Z774⟩,⟨Z1882,(R Z5858 u117 117),Z1882,Z1882⟩,(R u54 Z2890 54),Z4215⟩,⟨⟨Z1082,(R Z5444 u100 100),Z1082,Z1082⟩,⟨Z2053,(R (R Z7595 u28 28) u92 92),Z2053,Z2053⟩,(R u126 Z3303 126),(R Z4540 u117 117)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5605 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2384 126),Z3547,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4959,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5614 u120 120),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,(R u126 Z2393 126),Z3566⟩,⟨⟨Z460,Z5211,Z460,Z460⟩,⟨Z1634,(R Z5758 u120 120),Z1634,Z1634⟩,Z2623,Z3764⟩,⟨⟨Z811,(R Z5337 u120 120),Z811,Z811⟩,⟨Z1899,(R (R Z5869 u117 117) u120 120),Z1899,Z1899⟩,(R u57 Z2940 57),Z4228⟩,⟨⟨(R u54 Z1095 54),(R Z5461 u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R Z7647 u28 28) u92 92),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,Z3323,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1447,(R (R Z5660 u100 100) u120 120),Z1447,Z1447⟩,(R u127 Z2435 127),Z3619⟩,⟨⟨Z632,(R (R Z5255 u100 100) u120 120),Z632,Z632⟩,⟨(R u65 Z1695 65),Z5777,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2669,Z3859⟩,⟨⟨(R Z890 u20 20),(R Z5357 u100 100),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1951,(R (R (R (R Z7072 u28 28) u74 74) u80 80) u92 92),Z1951,Z1951⟩,(R u126 (R u121 Z2997 121) 126),Z4288⟩,⟨⟨(R u7 Z1139 7),Z5497,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R (R Z7753 u28 28) u92 92),Z2136,Z2136⟩,Z3386,(R Z4612 u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z5015,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u126 Z1536 126),(R Z5693 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u108 Z2486 108),Z3670⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5281 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1746,(R Z5807 u117 117),Z1746,Z1746⟩,(R u54 Z2726 54),(R Z4075 u100 100)⟩,⟨⟨(R u84 Z952 84),Z5383,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),(R (R Z7322 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121),(R Z4359 u120 120)⟩,⟨⟨Z1191,Z5544,Z1191,Z1191⟩,(R u108 Z2223 108),Z3446,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5042,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1580,Z5726,Z1580,Z1580⟩,(R Z2556 u117 117),Z3718⟩,⟨⟨(R u7 Z716 7),(R Z5308 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5835 u120 120),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2829,(R Z4108 u117 117)⟩,⟨⟨Z1051,(R Z5405 u120 120),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R (R Z7528 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3256 127),(R Z4473 u100 100)⟩,⟨⟨(R u121 Z1265 121),Z5572,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2325,Z3495,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4966,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1355,(R Z5628 u117 117),Z1355,Z1355⟩,Z2403,Z3579⟩,⟨⟨Z512,Z5224,Z512,Z512⟩,⟨(R (R Z1655 u80 80) u92 92),Z5763,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,Z2636,Z3789⟩,⟨⟨(R u1 Z823 1),Z5343,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),(R (R Z6922 u28 28) u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4243 u120 120)⟩,⟨⟨Z1114,(R Z5470 u120 120),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R (R Z7690 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3333,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4991 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5666 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u127 Z2443 127),Z3635⟩,⟨⟨Z644,(R Z5264 u117 117),Z644,Z644⟩,⟨(R u65 Z1703 65),(R Z5786 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2677,Z3863⟩,⟨⟨Z897,(R Z5361 u100 100),Z897,Z897⟩,⟨Z1963,(R (R (R Z7130 u28 28) u74 74) u92 92),Z1963,Z1963⟩,(R u57 Z3021 57),(R Z4300 u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z5506 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7762 u28 28) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3413,Z4627⟩⟩,⟨⟨⟨(R u7 Z312 7),Z5023,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u126 Z1544 126),(R (R Z5698 u100 100) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2507,Z3690⟩,⟨⟨Z687,(R Z5288 u117 117),Z687,Z687⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5814 u120 120),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R u62 (R u54 Z2774 54) 62),Z4083⟩,⟨⟨(R u84 Z1003 84),Z5388,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1995 7),(R (R Z7360 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4387⟩,⟨⟨(R Z1207 u20 20),(R Z5548 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u108 (R u76 Z2275 76) 108),Z3454,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5048 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u127 Z1588 127),(R Z5734 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u54 Z2579 54),Z3733⟩,⟨⟨(R u7 Z723 7),Z5319,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,(R Z5844 u120 120),Z1830,Z1830⟩,(R u127 Z2868 127),Z4191⟩,⟨⟨(R Z1073 u117 117),(R (R Z5412 u117 117) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2036,(R (R Z7578 u28 28) u92 92),Z2036,Z2036⟩,(R u127 (R Z3260 u125 125) 127),(R (R Z4504 u100 100) u120 120)⟩,⟨⟨(R u121 Z1274 121),(R (R Z5581 u117 117) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2344 u125 125),Z3503,(R Z4934 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4975 u117 117),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1365 u28 28),(R Z5639 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2423,Z3595⟩,⟨⟨Z599,(R Z5232 u120 120),Z599,Z599⟩,⟨Z1659,Z5768,Z1659,Z1659⟩,Z2652,Z3824⟩,⟨⟨(R u65 Z849 65),Z5347,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R (R Z6982 u28 28) u92 92),Z1925,Z1925⟩,(R u121 Z2956 121),Z4259⟩,⟨⟨(R Z1125 u118 118),(R Z5478 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),(R (R Z7736 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372,(R Z4577 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4997 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1495 u125 125),(R (R Z5676 u100 100) u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2454,Z3647⟩,⟨⟨Z650,Z5270,Z650,Z650⟩,⟨Z1714,(R Z5793 u120 120),Z1714,Z1714⟩,Z2694,Z3875⟩,⟨⟨(R u84 Z905 84),(R Z5370 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1973 u118 118),(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3034 57),Z4307⟩,⟨⟨(R u71 Z1163 71),Z5519,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2189,Z3424,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5029,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1553,(R (R Z5703 u100 100) u117 117),Z1553,Z1553⟩,(R u57 Z2524 57),Z3696⟩,⟨⟨(R Z702 u80 80),(R Z5295 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1773,Z5821,Z1773,Z1773⟩,(R u62 (R u54 Z2783 54) 62),Z4091⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),(R Z5394 u120 120),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z7434 u28 28) u80 80) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3202 126),(R Z4409 u120 120)⟩,⟨⟨(R u84 Z1219 84),(R Z5556 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u108 (R u76 Z2287 76) 108),Z3470,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5195,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1597 127),(R Z5740 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2602,Z3741⟩,⟨⟨(R u71 Z751 71),(R Z5323 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5854 u120 120),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u54 Z2882 54),Z4203⟩,⟨⟨Z1077,(R Z5427 u117 117),Z1077,Z1077⟩,⟨Z2047,(R (R Z7591 u28 28) u92 92),Z2047,Z2047⟩,(R u127 (R u126 Z3293 126) 127),Z4529⟩,⟨⟨(R u121 Z1280 121),(R Z5591 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2377 126),Z3521,(R Z4940 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4981,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5648 u117 117),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2429,Z3614⟩,⟨⟨Z625,Z5245,Z625,Z625⟩,⟨(R u1 Z1672 1),Z5772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2663,Z3835⟩,⟨⟨Z859,(R Z5353 u100 100),Z859,Z859⟩,⟨(R u54 Z1934 54),(R (R Z6996 u28 28) u92 92),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u121 Z2963 121),Z4271⟩,⟨⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R Z7746 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3380,Z4595⟩⟩,⟨⟨⟨Z268,(R Z5008 u117 117),Z268,Z268⟩,⟨(R Z1499 u125 125),(R Z5687 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z3656⟩,⟨⟨Z654,(R Z5274 u120 120),Z654,Z654⟩,⟨Z1734,Z5802,Z1734,Z1734⟩,(R (R Z2713 u100 100) u120 120),Z4059⟩,⟨⟨(R Z938 u20 20),Z5377,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R (R (R Z7252 u28 28) u75 75) u92 92),Z1977,Z1977⟩,(R u127 (R u121 Z3055 121) 127),Z4343⟩,⟨⟨(R u71 Z1171 71),Z5536,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2210 u44 44),Z3430,Z4676⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z5034,(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨Z1558,(R Z5714 u120 120),Z1558,Z1558⟩,(R u121 Z2541 121),Z3712⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,Z5826,Z1805,Z1805⟩,(R u62 (R u54 Z2790 54) 62),Z4099⟩,⟨⟨Z1032,(R Z5400 u120 120),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R (R (R Z7451 u28 28) u80 80) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4431⟩,⟨⟨(R u57 Z1242 57),Z5564,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2316 u46 46) u61 61),Z3488,Z4923⟩⟩,⟨⟨⟨Z450,Z5202,Z450,Z450⟩,⟨Z1614,(R Z5748 u117 117),Z1614,Z1614⟩,(R Z2612 u118 118),Z3759⟩,⟨⟨Z778,Z5332,Z778,Z778⟩,⟨Z1885,(R Z5860 u120 120),Z1885,Z1885⟩,(R u54 Z2891 54),Z4216⟩,⟨⟨(R u54 Z1083 54),(R Z5449 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2054,(R (R Z7596 u28 28) u92 92),Z2054,Z2054⟩,(R u126 Z3306 126),(R Z4543 u120 120)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5609,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 Z2386 126),Z3548,(R Z4948 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21426 ok21426)
