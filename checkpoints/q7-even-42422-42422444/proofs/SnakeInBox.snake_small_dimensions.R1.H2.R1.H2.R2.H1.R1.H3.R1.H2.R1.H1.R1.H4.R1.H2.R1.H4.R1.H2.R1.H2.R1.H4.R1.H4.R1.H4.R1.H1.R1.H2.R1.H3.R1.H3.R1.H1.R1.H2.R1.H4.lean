import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s23269 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527082315773431414812) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 9371981919621785370682) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1062963875027697860) (lf 974947)) (node (node (lf 112711552835717) (lf 8633895973994342301736) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510409228) (lf 9372063005305799114848) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122060220711062) (lf 3457325)) (node (node (lf 7822230220957885309060) (lf 9150620983040286703660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421721) (lf 8191327227616722354196) (lf 3691421721) (lf 3691421721)) (lf 1843297) (lf 3408255)) (node (node (lf 6375596059) (lf 7896044233139708969014) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 7231979454286396899370) (lf 13758931077) (lf 13758931077)) (lf 131407411765419) (lf 7896017195049270280216))) (node (node (node (lf 1409359877) (lf 8855256896282189807644) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 8486511192379956658252) (lf 127005875364007) (lf 127005875364007)) (lf 16040714443) (lf 17181909208)) (node (node (lf 1695903) (lf 9150539916047970631720) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 7010438362724686807048) (lf 16040468655) (lf 16040468655)) (lf 15101272279) (lf 3260743)) (node (node (lf 1677910037) (lf 8633913994989921583156) (lf 1677910037) (lf 1677910037)) (node (lf 34638576050203) (lf 8191210135125922136086) (lf 34638576050203) (lf 34638576050203)) (lf 1153045214162190496) (lf 819754097288069172)) (node (node (lf 87046200935750735069642768) (lf 9371864823832450269238) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 8781541996272953114686) (lf 15503777987) (lf 15503777987)) (lf 8855504637150434525356) (lf 8855256894083166552088))) (node (node (node (lf 188423) (lf 9150539909450900865052) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 8412724220483030745172) (lf 97318121824421) (lf 97318121824421)) (lf 123709085556881) (lf 140754603065534)) (node (node (lf 14027071633) (lf 9150666016837537234984) (lf 14027071633) (lf 14027071633)) (node (lf 97318390276241) (lf 8191246156226359771144) (lf 97318390276241) (lf 97318390276241)) (lf 9150593986187843240088) (lf 3408231)) (node (node (lf 119307817394325) (lf 8855392017465150701620) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551866527) (lf 8781505950983259668512) (lf 140200551866527) (lf 140200551866527)) (lf 129757741613220) (lf 1008922873824018516)) (node (node (lf 11476967587) (lf 8412724203990356328502) (lf 11476967587) (lf 11476967587)) (node (lf 118761216065732) (lf 1071978764487688286) (lf 118761216065732) (lf 118761216065732)) (lf 131407411994831) (lf 8634031073187070640152))) (node (node (node (lf 11342585993) (lf 7822230227550390878248) (lf 11342585993) (lf 11342585993)) (node (lf 129205167038635) (lf 9150666041026793046100) (lf 129205167038635) (lf 129205167038635)) (lf 14497259668) (lf 3260681)) (node (node (lf 117110136283283) (lf 9371765739143089799212) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532067) (lf 972854492306014220) (lf 1532067) (lf 1532067)) (lf 15101321423) (lf 3359091)) (node (node (lf 837756402579759250) (lf 8486529193584326639668) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13356277955) (lf 972867686445547556) (lf 13356277955) (lf 13356277955)) (lf 57731273498665) (lf 9150287705672744402968)) (node (node (lf 125905424130211) (lf 9371999931821271629878) (lf 125905424130211) (lf 125905424130211)) (lf 15772278987) (lf 1657386792662138928) (lf 9150620972045170425880)))) (node (node (node (node (lf 548899) (lf 8486313007608072929308) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 9372062984415078187066) (lf 1368103) (lf 1368103)) (lf 1062963875027648652) (lf 8121147479)) (node (node (lf 918828891648401540) (lf 7822257249148155150376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 9150666049822886068324) (lf 97318390243469) (lf 97318390243469)) (lf 48934106603545) (lf 3424565)) (node (node (lf 84023517438318590189256710) (lf 7822239241346715402292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991287) (lf 7969714098252183502870) (lf 991287) (lf 991287)) (lf 123710025179345) (lf 3539327)) (node (node (lf 14966595743) (lf 8633913996089433210934) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 972870984980430890) (lf 125908377247941) (lf 125908377247941)) (lf 129758144315562) (lf 8633886957998994522136))) (node (node (node (lf 9463472261) (lf 9371783744745506291740) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447494) (lf 9371954907919625748556) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8781650092566125297862) (lf 2097388)) (node (node (lf 5435957261) (lf 8486511172588747358248) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 6125039683181291503624) (lf 12819226791) (lf 12819226791)) (lf 14564384921) (lf 3375445)) (node (node (lf 5972893719) (lf 8265060178308352278580) (lf 5972893719) (lf 5972893719)) (node (lf 172627285327898) (lf 972859989864153110) (lf 172627285327898) (lf 172627285327898)) (lf 1876069) (lf 1008905281637974068)) (node (node (lf 88521223381137) (lf 8486457137089800208438) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023044291) (lf 7969930293024530235454) (lf 127008023044291) (lf 127008023044291)) (lf 69826572574823) (lf 8264979098121896673304))) (node (node (node (lf 1237127) (lf 8486529180390187106332) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 9150593983432754987092) (lf 792726454291169416) (lf 792726454291169416)) (lf 16174948497) (lf 17249067249)) (node (node (lf 10134659219) (lf 7822230229749414133804) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 7010456379322219577356) (lf 797232803100295312) (lf 797232803100295312)) (lf 14899822746) (lf 3342697)) (node (node (lf 972861642219094152) (lf 8412679166894570913844) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019321196298414) (lf 7969759141945038684196) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 57731273252903) (lf 1008923973335646294)) (node (node (lf 1400995) (lf 9150593966940080570422) (lf 1400995) (lf 1400995)) (lf 118761216065672) (lf 140203773452495) (lf 8265105198911463276568))) (node (node (node (lf 221195) (lf 8486313014205142695976) (lf 221195) (lf 221195)) (node (lf 837765199746654370) (lf 8486529212276024311894) (lf 837765199746654370) (lf 837765199746654370)) (lf 52232775721043) (lf 3293463)) (node (node (lf 99516071190661) (lf 9371783753541599313964) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148056213) (lf 8191029990041315360788) (lf 12148056213) (lf 12148056213)) (lf 140202833862871) (lf 3252619)) (node (node (lf 15944730714125) (lf 9371972909123995729972) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 8191210143922015158310) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 8264898033328603856920)) (node (node (lf 99517413531813) (lf 7896125300132025040954) (lf 99517413531813) (lf 99517413531813)) (lf 44535388921869) (lf 132507192107185) (lf 9372062965723380514840)))) (node (node (node (node (lf 1597573) (lf 6863008536317934354460) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 8634031101774372962380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7449731147) (lf 8523800631)) (node (node (lf 1187975) (lf 7822338313941447966760) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 9150666053121420951658) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66526963769429) (lf 3473723)) (node (node (lf 118209782161559) (lf 8486322028001467220020) (lf 118209782161559) (lf 118209782161559)) (node (lf 434201) (lf 6125057705276382412822) (lf 434201) (lf 434201)) (lf 141302345490593) (lf 963853892201398296)) (node (node (lf 12819095703) (lf 7822338321638029361206) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 7305793463174249873470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726093) (lf 6863008534118911098904))) (node (node (node (lf 10000375941) (lf 8486421093999130017820) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 8855473095452583051340) (lf 3288670247) (lf 3288670247)) (lf 123709085573325) (lf 1720444884563640382)) (node (node (lf 9731940489) (lf 9371954888128416448552) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 8191075019440519381000) (lf 1450033) (lf 1450033)) (lf 123709622493337) (lf 3318163)) (node (node (lf 5972893717) (lf 8855355988668131672116) (lf 5972893717) (lf 5972893717)) (node (lf 104466155389082) (lf 6493992592248802672672) (lf 104466155389082) (lf 104466155389082)) (lf 1603338648727339044) (lf 954863185621057590)) (node (node (lf 725166411895472272) (lf 9371900852629469298742) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13356277897) (lf 972881980096708670) (lf 13356277897) (lf 13356277897)) (lf 132507192090831) (lf 8265060162915189489688))) (node (node (node (lf 9739988966106397196292) (lf 8855491083462813499420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768366002312) (lf 9150611997831264501844) (lf 96768366002312) (lf 96768366002312)) (lf 1744981) (lf 17248952545)) (node (node (lf 1237139) (lf 8633886968994110799916) (lf 1237139) (lf 1237139)) (node (lf 1080961228892078224) (lf 7969759128750899150860) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 794653) (lf 3457387)) (node (node (lf 10404098780955983101962) (lf 9150548929844295155764) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 516145) (lf 7969786163542802956324) (lf 516145) (lf 516145)) (lf 131407143297191) (lf 1117015861950873696)) (node (node (lf 55528894341157) (lf 9150611981338590085174) (lf 55528894341157) (lf 55528894341157)) (lf 12175328513094792527882) (lf 8855513644349823500462) (lf 8486511163792654336024))) (node (node (node (lf 81000833945388945089052676) (lf 9371756729744811786280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944579064422562) (lf 8486529217773582450784) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 52232641372183) (lf 3178789)) (node (node (lf 117108525670533) (lf 8265096202707324796972) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309015) (lf 7231979442191768993812) (lf 4228309015) (lf 4228309015)) (lf 14967038159) (lf 3449251)) (node (node (lf 86322065875085) (lf 9371981916323250487348) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 8191246172719034187814) (lf 13758931139) (lf 13758931139)) (lf 13282196222757368004648) (lf 7527046284777389129752)) (node (node (lf 125906229469349) (lf 9371900854828492554298) (lf 125906229469349) (lf 125906229469349)) (lf 5167947789) (lf 132507057660081) (lf 7822176177757792567324)))) (node (node (node (node (lf 1597587) (lf 8264961085922410414108) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 8486466156383682871372) (lf 100617059377319) (lf 100617059377319)) (lf 14966989007) (lf 2039929)) (node (node (lf 1302663) (lf 8412670153098246389800) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 5903624711100845686792) (lf 7449468967) (lf 7449468967)) (lf 123709622509781) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 9371765743541136310324) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 335897) (lf 7231979443291280621590) (lf 335897) (lf 335897)) (lf 1153045214564909264) (lf 810733703893778460)) (node (node (lf 1318945) (lf 8486421108292781178934) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 882809987549134910) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177901) (lf 8264961083723387158552))) (node (node (node (lf 13221666949) (lf 8265096193911231774748) (lf 13221666949) (lf 13221666949)) (node (lf 7046766629) (lf 9150666036628746534988) (lf 7046766629) (lf 7046766629)) (lf 15101206733) (lf 141304358887615)) (node (node (lf 10805715081) (lf 9371972902526925963304) (lf 10805715081) (lf 10805715081)) (node (lf 7583703081) (lf 792708308187611144) (lf 7583703081) (lf 7583703081)) (lf 16711950553) (lf 3391845)) (node (node (lf 88520954929301) (lf 8265096207105371308084) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523341879) (lf 7969786161343779700768) (lf 8523341879) (lf 8523341879)) (lf 15839568068) (lf 1116992772206690358)) (node (node (lf 1008894837687255184) (lf 8634040096878999814198) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14564335813) (lf 1071961172301643838) (lf 14564335813) (lf 14564335813)) (lf 132507192058031) (lf 7896161310237346398232))) (node (node (node (lf 92919001325701) (lf 8264916056523206393896) (lf 92919001325701) (lf 92919001325701)) (node (lf 102816082665643) (lf 9371981933915436531796) (lf 102816082665643) (lf 102816082665643)) (lf 5704818709) (lf 3482023)) (node (node (lf 99516071190675) (lf 7822239236948668891180) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482899) (lf 7231979437793722482700) (lf 1482899) (lf 1482899)) (lf 1826911) (lf 3408241)) (node (node (lf 12550643867) (lf 8634085131775761973300) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 7305766427282834440228) (lf 1597507) (lf 1597507)) (lf 130857387475110) (lf 6715317487938654404632)) (node (node (lf 88255274414891845003001860) (lf 9150620988537844842550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 129206375243971) (lf 1974385) (lf 9371954879332323426328))) (node (node (node (lf 112710479126669) (lf 7896026211044618059816) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 9371972933313251541088) (lf 24741897609229) (lf 24741897609229)) (lf 122060287959238) (lf 3211559)) (node (node (lf 7822122132367603810436) (lf 9150593961442522431532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819292311) (lf 7969849205141493235732) (lf 12819292311) (lf 12819292311)) (lf 17114587295) (lf 3219847)) (node (node (lf 87971467575436) (lf 9150666023434607001652) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907840311491) (lf 8781650069469870669862) (lf 125907840311491) (lf 125907840311491)) (lf 1630363545429098538) (lf 6715425574329711493144)) (node (node (lf 125905692565637) (lf 9150593969139103825978) (lf 125905692565637) (lf 125905692565637)) (lf 112713566560397) (lf 1085498367919390896) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 286725) (lf 7822230220953321111580) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 8855491099955487916090) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 936861435992506508) (lf 203417570787410)) (node (node (lf 112711552966797) (lf 8855256902879259574312) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 8855473108646722584676) (lf 97318390292621) (lf 97318390292621)) (lf 1777753) (lf 3522861)) (node (node (lf 1237015) (lf 9150666019036560490540) (lf 1237015) (lf 1237015)) (node (lf 8120623157) (lf 6125039690877872898070) (lf 8120623157) (lf 8120623157)) (lf 6510288977) (lf 3441023)) (node (node (lf 10805829787) (lf 8264979114614571089974) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 7969849217236121141290) (lf 15369674949) (lf 15369674949)) (lf 130857723322570) (lf 8264952076524132401176))) (node (node (node (lf 2483101701) (lf 9150404801462079504412) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 8634085144969901506636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14966972615) (lf 2040024)) (node (node (lf 1695919) (lf 9371900844932887904296) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 7969669054559328321544) (lf 11745452199) (lf 11745452199)) (lf 136904298930391) (lf 3293511)) (node (node (lf 18143619768329) (lf 9150422829054728552500) (lf 18143619768329) (lf 18143619768329)) (node (lf 172627486793770) (lf 855766399552307222) (lf 172627486793770) (lf 172627486793770)) (lf 6913040483) (lf 918833289090400308)) (node (node (lf 88521357631641) (lf 7896161326730020814902) (lf 88521357631641) (lf 88521357631641)) (node (lf 14430101703) (lf 7969903271426765963326) (lf 14430101703) (lf 14430101703)) (lf 1957999) (lf 9150404799263056248856))) (node (node (node (lf 319495) (lf 9371900838335818137628) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 8486511196778003169364) (lf 92919941079177) (lf 92919941079177)) (lf 132505178579089) (lf 140754602934462)) (node (node (lf 14027202705) (lf 9372062974519473537064) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 8191327221019652587528) (lf 132503030833321) (lf 132503030833321)) (lf 14966939803) (lf 3424615)) (node (node (lf 720660063086346376) (lf 9150539922645040398388) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200551833775) (lf 8191327234213792120864) (lf 140200551833775) (lf 140200551833775)) (lf 1892455) (lf 1035944471588290644)) (node (node (lf 1351843) (lf 8486511180285328752694) (lf 1351843) (lf 1351843)) (lf 972891882010476680) (lf 131407411994799) (lf 8855392002071987912728))) (node (node (node (lf 11342651529) (lf 7896017203845363302440) (lf 11342651529) (lf 11342651529)) (node (lf 102816082649251) (lf 9372026969911710318676) (lf 102816082649251) (lf 102816082649251)) (lf 14295793812) (lf 3195149)) (node (node (lf 86321931657349) (lf 7822257251347178405932) (lf 86321931657349) (lf 86321931657349)) (node (lf 1532051) (lf 5903633724897170210836) (lf 1532051) (lf 1532051)) (lf 17114603743) (lf 3391859)) (node (node (lf 1286173) (lf 8634103146174271488052) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 792724800862027814) (lf 13624713411) (lf 13624713411)) (lf 66528037642343) (lf 6641584554839210524696)) (node (node (lf 99517413499043) (lf 9150666024534118629430) (lf 99517413499043) (lf 99517413499043)) (lf 15772246211) (lf 1657386792661942320) (lf 9150638986443679940632)))) (node (node (node (node (lf 1106053) (lf 8633886960198017777692) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 8265096220299510841420) (lf 56628540153895) (lf 56628540153895)) (lf 5436465227) (lf 8121147447)) (node (node (lf 253969) (lf 8264979106917989695528) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 9150639029324633423974) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526963769431) (lf 3359035)) (node (node (lf 100615582834835) (lf 7896026217641687826484) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623145) (lf 8191075027137100775446) (lf 8120623145) (lf 8120623145)) (lf 123710025179297) (lf 810731504870522904)) (node (node (lf 10671579287) (lf 8855274924974350483510) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 7969849220534656024624) (lf 117111747289221) (lf 117111747289221)) (lf 130857655943338) (lf 8855247886883911794712))) (node (node (node (lf 10000343173) (lf 7822338307344378200092) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 8486529206778466173004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1712209) (lf 2089087)) (node (node (lf 2214731785) (lf 8634085125178692206632) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 7010483398720960593928) (lf 16040452263) (lf 16040452263)) (lf 136903762043033) (lf 3359063)) (node (node (lf 18143619751945) (lf 8412634130898297126964) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325099) (lf 1071939182069088278) (lf 12819325099) (lf 12819325099)) (lf 55531981545509) (lf 1053941277911760948)) (node (node (lf 123705863938201) (lf 8634031089679745056822) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486466157489704943750) (lf 936853183077679166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826438324327) (lf 9150422813661565763608))) (node (node (node (lf 1368199) (lf 8855464061865049227292) (lf 1368199) (lf 1368199)) (node (lf 96768366002340) (lf 9371954912317672259668) (lf 96768366002340) (lf 96768366002340)) (lf 132506252353681) (lf 17249067233)) (node (node (lf 10403094675) (lf 7896017206044386557996) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328744) (lf 7010483400919983849484) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1654938) (lf 3359083)) (node (node (lf 972865490711134344) (lf 8486466143189543338036) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1144019321196298398) (lf 765702103586127908) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 61029808136231) (lf 1035945571099918422)) (node (node (lf 1351717) (lf 9371954895824997842998) (lf 1351717) (lf 1351717)) (lf 118761216049288) (lf 140203773452463) (lf 8486466127796380549144))) (node (node (node (lf 614411) (lf 8633886966795087544360) (lf 614411) (lf 614411)) (node (lf 1053937981860438178) (lf 9150621006130030886998) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 52232775721031) (lf 3195163)) (node (node (lf 117108257235077) (lf 7822338316140471222316) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148048020) (lf 7010456383720266088468) (lf 12148048020) (lf 12148048020)) (lf 123710025162911) (lf 3375481)) (node (node (lf 18143888187405) (lf 8634112153373526245428) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 855775195645329446) (lf 55531042086981) (lf 55531042086981)) (lf 62129454227497) (lf 8412471985918548705304)) (node (node (lf 95119098552453) (lf 9150503897146556252218) (lf 95119098552453) (lf 95119098552453)) (lf 42336231399437) (lf 141303419363537) (lf 6641584557038233780252)))) (node (node (node (node (lf 1204359) (lf 7527091322972686172188) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 8855392030659290234956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 7449731143) (lf 7986798679)) (node (node (lf 1302673) (lf 8265060171711282511912) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 9372063010803357253738) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332287332377) (lf 3522875)) (node (node (lf 118209782145171) (lf 8633895980591412068404) (lf 118209782145171) (lf 118209782145171)) (node (lf 991285) (lf 7010501420816051503126) (lf 991285) (lf 991285)) (lf 141302345441489) (lf 1008889888475185176)) (node (node (lf 14966579351) (lf 7896125297933001785398) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 7674728344649111994430) (lf 1630279) (lf 1630279)) (lf 15906726061) (lf 7527091320773662916632))) (node (node (node (lf 11074117765) (lf 8855355975473992138780) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 9150621000632472748108) (lf 2751782921) (lf 2751782921)) (lf 132505178595533) (lf 1720444884563509310)) (node (node (lf 10805715085) (lf 8486529186987256873000) (lf 10805715085) (lf 10805715085)) (node (lf 3288703017) (lf 720650714149552136) (lf 3288703017) (lf 3288703017)) (lf 16711885013) (lf 3375457)) (node (node (lf 2214797321) (lf 9150503893848021368884) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 7010501426313609642016) (lf 1564735) (lf 1564735)) (lf 1603336999258325028) (lf 963870384875814966)) (node (node (lf 1008894837821505688) (lf 8265105215404137693238) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14564335815) (lf 8781623061066245931070) (lf 14564335815) (lf 14564335815)) (lf 132507192090799) (lf 8412634115505134338072))) (node (node (node (lf 9740061023700435124228) (lf 9150666010240467468316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768365985928) (lf 8634112170965712289876) (lf 96768365985928) (lf 96768365985928)) (lf 5704933445) (lf 1157564758855909600)) (node (node (lf 1269907) (lf 9150395803058917769260) (lf 1269907) (lf 1269907)) (node (lf 1499317) (lf 765688909446594572) (lf 1499317) (lf 1499317)) (lf 696397) (lf 3539307)) (node (node (lf 10671595675) (lf 9371909858729212428340) (lf 10671595675) (lf 10671595675)) (node (lf 516129) (lf 792723701350400036) (lf 516129) (lf 516129)) (lf 15973802182) (lf 1144037459715145824)) (node (node (lf 55528357404677) (lf 9371972910223507357750) (lf 55528357404677) (lf 55528357404677)) (lf 13893214411) (lf 9372026984762365821102) (lf 8634085116382599184408))) (node (node (node (lf 81000834017446539126980612) (lf 6863008542915004121128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8634103170363527299168) (lf 1417261) (lf 1417261)) (lf 103367511432038939215151174) (lf 3195173)) (node (node (lf 117110136348821) (lf 9150539918246993887276) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 7305766418486741418004) (lf 3691307031) (lf 3691307031)) (lf 17114587351) (lf 3473785)) (node (node (lf 88521223348365) (lf 8855491096656953032756) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295802051) (lf 8191327237512327004198) (lf 14295802051) (lf 14295802051)) (lf 13282196226605860028456) (lf 7822194189957278826520)) (node (node (lf 125905424130181) (lf 9150548933142830039098) (lf 125905424130181) (lf 125905424130181)) (lf 114912724082885) (lf 141303419117745) (lf 8264898035527627112476)))) (node (node (node (node (lf 1597603) (lf 8412535038512355262492) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 9150548943038434689100) (lf 127005338443943) (lf 127005338443943)) (lf 16040730831) (lf 1693419988264484952)) (node (node (lf 1433735) (lf 8486457129393218813992) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 7010429355525432049672) (lf 11879702699) (lf 11879702699)) (lf 14564384981) (lf 3227973)) (node (node (lf 7896026205551489900678) (lf 7822257255745224917044) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 991273) (lf 7305766419586253045782) (lf 991273) (lf 991273)) (lf 1013431976446263456) (lf 819740903148535836)) (node (node (lf 2214830105) (lf 8633995060882726027318) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 8781532989073698357310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906676941) (lf 8412535036313332006936))) (node (node (node (lf 13221798021) (lf 8412670146501176623132) (lf 13221798021) (lf 13221798021)) (node (lf 3288670217) (lf 9372062994310682837068) (lf 3288670217) (lf 3288670217)) (lf 16174948557) (lf 141304358756543)) (node (node (lf 11879456905) (lf 8855473075661373751336) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526761) (lf 7969849198544423469064) (lf 97318524526761) (lf 97318524526761)) (lf 15101272217) (lf 3424613)) (node (node (lf 84122774184073) (lf 8412670159695316156468) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 7674701306558673305632) (lf 69823216705591) (lf 69823216705591)) (lf 15839568036) (lf 1144014369970962486)) (node (node (lf 2617548835) (lf 8855401025763917086774) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 8191327255104513048646) (lf 14027366537) (lf 14027366537)) (lf 140203907735759) (lf 8265096191712208519192))) (node (node (node (lf 10268778629) (lf 9150359772062875484200) (lf 10268778629) (lf 10268778629)) (node (lf 129204361732267) (lf 8855491114249139077204) (lf 129204361732267) (lf 129204361732267)) (lf 12544182333624451366932) (lf 3178761)) (node (node (lf 117108257235091) (lf 8264961094718503436332) (lf 117108257235091) (lf 117108257235091)) (node (lf 1532087) (lf 7969849200743446724620) (lf 1532087) (lf 1532087)) (lf 69825498701911) (lf 3441009)) (node (node (lf 10671579283) (lf 8855446060660679245876) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 7969849213937586257956) (lf 4765294659) (lf 4765294659)) (lf 130857387475110) (lf 7822122132363240767512)) (node (node (lf 88255274414894044227608580) (lf 9371981917422762115126) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 15772262603) (lf 62129856913489) (lf 8486529178191163850776))) (node (node (node (lf 112711552868493) (lf 8264961092519480180776) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 9150621011627589025888) (lf 26941055082509) (lf 26941055082509)) (lf 122060287959190) (lf 3309863)) (node (node (lf 7822230220957885309074) (lf 9371954890327439704108) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282290327) (lf 855765300040679444) (lf 12282290327) (lf 12282290327)) (lf 140202699579599) (lf 3416479)) (node (node (lf 86321998758028) (lf 9372062981116543303732) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182403) (lf 7010555475006696325162) (lf 125908377182403) (lf 125908377182403)) (lf 1630363545428901930) (lf 6862999526919656341528)) (node (node (lf 125906229436549) (lf 9150611983537613340730) (lf 125906229436549) (lf 125906229436549)) (lf 114912724033677) (lf 9445818464107209818288) (lf 8486276978811053899804))))) (node (node (node (node (node (lf 548869) (lf 8264952078723155656732) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 9150639005135377612858) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1062963875027697804) (lf 8523817079)) (node (node (lf 774704907479523460) (lf 9150404808059149271080) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 9150621013826612281444) (lf 95119232770189) (lf 95119232770189)) (lf 53332287348821) (lf 3375413)) (node (node (lf 47832447000599) (lf 6863008549512073887796) (lf 47832447000599) (lf 47832447000599)) (node (lf 450601) (lf 7010483406417541988374) (lf 450601) (lf 450601)) (lf 6510288929) (lf 3473791)) (node (node (lf 10805829783) (lf 8412553067204515938358) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 855777394668585002) (lf 14295801989) (lf 14295801989)) (lf 130857723322538) (lf 8412526029114077249560))) (node (node (node (lf 4630618117) (lf 9371765730346996776988) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 8855446073854818779212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16040714439) (lf 17181909208)) (node (node (lf 927837191354318982) (lf 9150548923247225389096) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 8191029983444245594120) (lf 12819226795) (lf 12819226795)) (lf 123709622509721) (lf 3195211)) (node (node (lf 2214797335) (lf 7822338320538517733428) (lf 2214797335) (lf 2214797335)) (node (lf 172627486793754) (lf 8781505945485701529622) (lf 172627486793754) (lf 172627486793754)) (lf 7181475939) (lf 954862086109429812)) (node (node (lf 123705863954589) (lf 8265096208204882935862) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503843527) (lf 909831585313407038) (lf 15503843527) (lf 15503843527)) (lf 62129856929895) (lf 9371765728147973521432))) (node (node (node (lf 581639) (lf 8412724189696705167388) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 8634085149367948017748) (lf 97318121824393) (lf 97318121824393)) (lf 16175079633) (lf 1153061708313116862)) (node (node (lf 1543675923) (lf 6715425585324827770924) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 972852293282758664) (lf 132503030833297) (lf 132503030833297)) (lf 1818826) (lf 3457383)) (node (node (lf 7969714099905612644488) (lf 9371900851529957670964) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551833759) (lf 972865487422292000) (lf 140200551833759) (lf 140200551833759)) (lf 61029942616135) (lf 1117009264881107028)) (node (node (lf 11476983971) (lf 8634085132875273601078) (lf 11476983971) (lf 11476983971)) (lf 114362498449544) (lf 140203773485263) (lf 9150539907251877609496))) (node (node (node (lf 6198790635083801870468) (lf 8264952085320225423400) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361715875) (lf 9372062998708729348180) (lf 129204361715875) (lf 129204361715875)) (lf 118761551593620) (lf 3244301)) (node (node (lf 99516339658901) (lf 8264979109117012951084) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 7010438369321756573716) (lf 1482805) (lf 1482805)) (lf 15101321375) (lf 3424627)) (node (node (lf 18143888236565) (lf 8855464075059188760628) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7231979452087373643814) (lf 13624729795) (lf 13624729795)) (lf 62129454243881) (lf 6715371531134182948888)) (node (node (lf 125905692565667) (lf 9372026953419035902006) (lf 125905692565667) (lf 125905692565667)) (lf 1053955576194228418) (lf 1657386792259289136) (lf 9371999915328597213208)))) (node (node (node (node (lf 1204357) (lf 9150395794262824747036) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 8412670172889455689804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5436465223) (lf 8523800679)) (node (node (lf 385041) (lf 9150422822457658785832) (lf 385041) (lf 385041)) (node (lf 1062946280693907620) (lf 9150666050922397696102) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287348761) (lf 3391803)) (node (node (lf 100615985504407) (lf 8264961099116549947444) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120623129) (lf 720658410730946582) (lf 8120623129) (lf 8120623129)) (lf 141302345490641) (lf 819738704125280280)) (node (node (lf 12819095707) (lf 9150422830154240180278) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 8781505959779352690736) (lf 125907840311429) (lf 125907840311429)) (lf 16175177963) (lf 9150395792063801491480))) (node (node (node (lf 11074084997) (lf 8265060165114212745244) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 8855464088253328293964) (lf 1384489) (lf 1384489)) (lf 62128917192781) (lf 69826438225983)) (node (node (lf 5435957257) (lf 8855446054063609479208) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 7305631303900850290696) (lf 16040583343) (lf 16040583343)) (lf 15101272277) (lf 3490135)) (node (node (lf 2214797333) (lf 8486421107193269551156) (lf 2214797333) (lf 2214797333)) (node (lf 12819325083) (lf 7010483408616565243930) (lf 12819325083) (lf 12819325083)) (lf 57731139018789) (lf 1116991672695062580)) (node (node (lf 123705863938193) (lf 8855392018564662329398) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027382981) (lf 8781587032269226901566) (lf 14027382981) (lf 14027382981)) (lf 132507192090855) (lf 9371783742546483036184))) (node (node (node (lf 1630343) (lf 9150611967044938924060) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 8486529211176512684116) (lf 792726454291169416) (lf 792726454291169416)) (lf 8855446076609906966672) (lf 17249018097)) (node (node (lf 1220755) (lf 8264952087519248678956) (lf 1220755) (lf 1220755)) (node (lf 1080961229026328720) (lf 7969732107153134878732) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 794709) (lf 3391851)) (node (node (lf 972865490711117960) (lf 8634040095779488186420) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1144019321196232862) (lf 7010555471708161441828) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 108203214782563847118798918) (lf 1117010364392734806)) (node (node (lf 55528357437477) (lf 8634103147273783115830) (lf 55528357437477) (lf 55528357437477)) (lf 1663051) (lf 9372026984762366017742) (lf 9150548914451132366872))) (node (node (node (lf 1155085) (lf 8855247895680004816936) (lf 1155085) (lf 1155085)) (node (lf 1053944579064430763) (lf 9150666042126304673878) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 52232775720983) (lf 3211553)) (node (node (lf 117110136316053) (lf 8265060173910305767468) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 7010483405318030360596) (lf 1499191) (lf 1499191)) (lf 140202833862863) (lf 3408249)) (node (node (lf 88521223397525) (lf 8855473082258443518004) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021381) (lf 8781505954281794551846) (lf 55531042021381) (lf 55531042021381)) (lf 66527500738601) (lf 9150341748868272947224)) (node (node (lf 125905692598437) (lf 9371864826031473524794) (lf 125905692598437) (lf 125905692598437)) (lf 5436448837) (lf 141303419363505) (lf 6715371533333206204444)))) (node (node (node (node (lf 1597575) (lf 7822239228152575868956) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 9150539935839179931724) (lf 100616656707747) (lf 100616656707747)) (lf 14027448523) (lf 7986798647)) (node (node (lf 1433745) (lf 9150503887250951602216) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 9372063014101892137072) (lf 3288719399) (lf 3288719399)) (lf 66526426865689) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 8855256909476329340980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120606761) (lf 7305658333195195957270) (lf 8120606761) (lf 8120606761)) (lf 141302345441441) (lf 1116976279532273688)) (node (node (lf 14966841503) (lf 8265060179407863906358) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 7969876249829001691198) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175177957) (lf 7822239225953552613400))) (node (node (node (lf 13221601413) (lf 9150503880653881835548) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 9371981929517390020684) (lf 7046766631) (lf 7046766631)) (lf 15101206735) (lf 1720444884026638398)) (node (node (lf 11879456909) (lf 8855464068462118993960) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 6494001586253917896712) (lf 62125695672361) (lf 62125695672361)) (lf 14564368537) (lf 3514795)) (node (node (lf 5972959257) (lf 9371864822732938641460) (lf 5972959257) (lf 5972959257)) (node (lf 4228341815) (lf 7674611234566125731872) (lf 4228341815) (lf 4228341815)) (lf 1603338648727093284) (lf 1008906381149601846)) (node (node (lf 1008894837821505680) (lf 8412679167994082541622) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027382921) (lf 999903577860980798) (lf 14027382921) (lf 14027382921)) (lf 140203907735783) (lf 8486421091800106762264))) (node (node (node (lf 9740061028098481635332) (lf 6641602578033813061672) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1400875) (lf 8855473099850629562452) (lf 1400875) (lf 1400875)) (lf 46734814781461) (lf 3187075)) (node (node (lf 1220629) (lf 6863008545114027376684) (lf 1220629) (lf 1220629)) (node (lf 1532085) (lf 7969786150348663422988) (lf 1532085) (lf 1532085)) (lf 696349) (lf 3285391)) (node (node (lf 102814874558611) (lf 8412724202890844700724) (lf 102814874558611) (lf 102814874558611)) (node (lf 401441) (lf 8781442902787499622436) (lf 401441) (lf 401441)) (lf 15973802150) (lf 1144050653854679160)) (node (node (lf 88253503491431971867082756) (lf 8634112154473037873206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 129206509478091) (lf 9372026984762097385646) (lf 8855446045267516456984))) (node (node (node (lf 112709673787525) (lf 7527091329569755938856) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 8855464099248444571744) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038939215151126) (lf 3326245)) (node (node (lf 117110136283269) (lf 9371900847131911159852) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 7453340371076686266388) (lf 34638307581975) (lf 34638307581975)) (lf 14967038111) (lf 3539321)) (node (node (lf 720662262378037388) (lf 9150639001836842729524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543875) (lf 972868785957175334) (lf 15369543875) (lf 15369543875)) (lf 1925227) (lf 9150359763266782461976)) (node (node (lf 99517413499013) (lf 9371909862027747311674) (lf 99517413499013) (lf 99517413499013)) (lf 130306155323595) (lf 1153054011731837136) (lf 8412471988117571960860)))) (node (node (node (node (lf 873787397950718084) (lf 8486322014807327686684) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 9371909871923351961676) (lf 127005875314855) (lf 127005875314855)) (lf 13893198023) (lf 17181909208)) (node (node (lf 1695879) (lf 8634031081983163662376) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 7969660047360073564168) (lf 11879702695) (lf 11879702695)) (lf 136903762043093) (lf 3162439)) (node (node (lf 7896026205551422750854) (lf 8264979113515059462196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 991257) (lf 7453340372176197894166) (lf 991257) (lf 991257)) (lf 1153045214564909216) (lf 963856091224653852)) (node (node (lf 6509830173) (lf 8855355989767643299894) (lf 6509830173) (lf 6509830173)) (node (lf 13893165251) (lf 7674737351848366751806) (lf 13893165251) (lf 13893165251)) (lf 15906676909) (lf 8486322012608304431128))) (node (node (node (lf 7231862348606289805445) (lf 8486457122796149047324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046832169) (lf 8265105231896812109908) (lf 7046832169) (lf 7046832169)) (lf 14027432081) (lf 140203773386943)) (node (node (lf 14026940553) (lf 9150620980841263448104) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 855758702970912776) (lf 132503030849709) (lf 132503030849709)) (lf 136904298930329) (lf 3457381)) (node (node (lf 119307280507029) (lf 8486457135990288580660) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200551866551) (lf 7969849211738563002400) (lf 140200551866551) (lf 140200551866551)) (lf 15369535652) (lf 1117004866834595916)) (node (node (lf 2885984291) (lf 9150548930943806783542) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 999907975907491910) (lf 14564237449) (lf 14564237449)) (lf 140203907735727) (lf 8412670144302153367576))) (node (node (node (lf 11342520453) (lf 6715425583125804515368) (lf 11342520453) (lf 11342520453)) (node (lf 102815948431523) (lf 9150639019429028773972) (lf 102815948431523) (lf 102815948431523)) (lf 119311307415701) (lf 3211529)) (node (node (lf 99516339626131) (lf 8633895976193365557292) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499299) (lf 855760901994168332) (lf 1499299) (lf 1499299)) (lf 12913153249393488019486) (lf 3457393)) (node (node (lf 12550660251) (lf 9150593965840568942644) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 855774096133701668) (lf 5033730115) (lf 5033730115)) (lf 62129454243941) (lf 8412417942723020161048)) (node (node (lf 95119098552483) (lf 8855491097756464660534) (lf 95119098552483) (lf 95119098552483)) (lf 13893198019) (lf 62129856716849) (lf 8855464059666025971736))) (node (node (node (lf 95118293049477) (lf 8412535045109425029160) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 9150639026026098540640) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 118761685827734) (lf 3375405)) (node (node (lf 7822230218758660702340) (lf 9150611975841031946284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 104465886920854) (lf 8781505944386189901844) (lf 104465886920854) (lf 104465886920854)) (lf 140202699579551) (lf 3359103)) (node (node (lf 87971467526284) (lf 7527109351664846848054) (lf 87971467526284) (lf 87971467526284)) (node (lf 14295867589) (lf 7969786166841337839658) (lf 14295867589) (lf 14295867589)) (lf 1630361895557480490) (lf 7527082313574408159256)) (node (node (lf 6641602578041397330052) (lf 9371972912422530613306) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 130306155323533) (lf 1153054011731607728) (lf 8855211860285916020764))))) (node (node (node (node (node (lf 548883) (lf 8412526031313100505116) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 9150666026733141884986) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1062962225558880396) (lf 8121147495)) (node (node (lf 918820095555379332) (lf 9371765736944066543656) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130303739125901) (lf 9150639028225121796196) (lf 130303739125901) (lf 130303739125901)) (lf 66526426882133) (lf 3391797)) (node (node (lf 84022336846697872777953286) (lf 7527091336166825705524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 450585) (lf 7305631311597431685142) (lf 450585) (lf 450585)) (lf 12986944728738332016672) (lf 3506559)) (node (node (lf 12819112095) (lf 8486340043499488362550) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 8781505956480817807402) (lf 15369543813) (lf 15369543813)) (lf 1071986469458493610) (lf 8486313005409049673752))) (node (node (node (lf 4630814725) (lf 8855274910680699322396) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 9150593979034708475980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16040845519) (lf 2105581)) (node (node (lf 1140957193) (lf 8412724196293774934056) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 675614717875765256) (lf 16040452267) (lf 16040452267)) (lf 16711885015) (lf 3244363)) (node (node (lf 1677910025) (lf 7896125296833490157620) (lf 1677910025) (lf 1677910025)) (node (lf 1414164371814563866) (lf 8191327228716233981974) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 7181492323) (lf 963869285364187188)) (node (node (lf 123705863954585) (lf 8412670160794827784246) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503909063) (lf 8781560010671462629438) (lf 15503909063) (lf 15503909063)) (lf 69826572574827) (lf 7822257240352062128152))) (node (node (node (lf 1122439) (lf 9150593952646429409308) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 8855446078252865290324) (lf 97318121808009) (lf 97318121808009)) (lf 15101206673) (lf 17249067257)) (node (node (lf 1812127763) (lf 7527082324569524437036) (lf 1812127763) (lf 1812127763)) (node (lf 132503030800529) (lf 7010429357724455305228) (lf 132503030800529) (lf 132503030800529)) (lf 1818778) (lf 3309929)) (node (node (lf 972865490711134356) (lf 8265105214304626065460) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 860289795624386718) (lf 7010510435711887654948) (lf 860289795624386718) (lf 860289795624386718)) (lf 61029942616103) (lf 1144030862645379156)) (node (node (lf 1368227) (lf 8855446061760190873654) (lf 1368227) (lf 1368227)) (lf 118760544960648) (lf 140203773485231) (lf 9371900836136794882072))) (node (node (node (lf 106507) (lf 8412526037910170271784) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 9150593984532266614870) (lf 129205167055019) (lf 129205167055019)) (lf 1761367) (lf 3277079)) (node (node (lf 117108525703317) (lf 9150422824656682041388) (lf 117108525703317) (lf 117108525703317)) (node (lf 169328347742228) (lf 7969669061156398088212) (lf 169328347742228) (lf 169328347742228)) (lf 123710025162959) (lf 3473779)) (node (node (lf 18143888236557) (lf 9150611980239078457396) (lf 18143888236557) (lf 18143888236557)) (node (lf 111063963566275) (lf 7969849215037097885734) (lf 111063963566275) (lf 111063963566275)) (lf 66527500754985) (lf 7822176175558769311768)) (node (node (lf 125906229436579) (lf 9372062982216054931510) (lf 125906229436579) (lf 125906229436579)) (lf 1679437) (lf 132507192107217) (lf 9150666008041444212760)))) (node (node (node (node (lf 1335429) (lf 9371756723147742019612) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8486457149184428113996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5302214727) (lf 8523800663)) (node (node (lf 385055) (lf 9371783751342576058408) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 9372063008604333998182) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426882073) (lf 3440955)) (node (node (lf 118208171548823) (lf 8412535051706494795828) (lf 118208171548823) (lf 118208171548823)) (node (lf 434217) (lf 8781370837496880168982) (lf 434217) (lf 434217)) (lf 123710025113761) (lf 954846692946640920)) (node (node (lf 14966579355) (lf 9371783759039157452854) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 972874283515314224) (lf 125908377182341) (lf 125908377182341)) (lf 15906726117) (lf 9371756720948718764056))) (node (node (node (lf 13221568645) (lf 8412634117704157593628) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9150611993433217990732) (lf 22542605918217) (lf 22542605918217)) (lf 14027448525) (lf 1720444884563640414)) (node (node (lf 5436088337) (lf 9150593959243499175976) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 7969714090555602108424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 136904298930389) (lf 3211615)) (node (node (lf 1677893641) (lf 8633995059783214399540) (lf 1677893641) (lf 1677893641)) (node (lf 12550758555) (lf 8781505947684724785178) (lf 12550758555) (lf 12550758555)) (lf 1603338648727339076) (lf 1144013270459334708)) (node (node (lf 123705863905425) (lf 9150539923744552026166) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564253893) (lf 8191327250706466537534) (lf 14564253893) (lf 14564253893)) (lf 140203907735787) (lf 7822338305145354944536))) (node (node (node (lf 79790579942186610048679940) (lf 9150620974244193681436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919873962120) (lf 8855464092651374805076) (lf 92919873962120) (lf 92919873962120)) (lf 5839167571) (lf 17249018081)) (node (node (lf 10403111059) (lf 8412526040109193527340) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026295952) (lf 738667311682322444) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 794701) (lf 3441003)) (node (node (lf 1269787) (lf 8855401024664405458996) (lf 1269787) (lf 1269787)) (node (lf 1144019320927797406) (lf 7674638258362913259556) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 108203214782563847118798886) (lf 1035951068658057312)) (node (node (lf 55528894308389) (lf 8855464076158700388406) (lf 55528894308389) (lf 55528894308389)) (lf 12175202411205714526218) (lf 9372026984762366017710) (lf 8412724187497681911832))) (node (node (node (lf 80999653353768227677749252) (lf 9150395800859894513704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 9372062999808240975958) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 48934106488855) (lf 3244321)) (node (node (lf 99516339626117) (lf 9150503889449974857772) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309031) (lf 7010510426915794632724) (lf 4228309031) (lf 4228309031)) (lf 140202833862815) (lf 3424633)) (node (node (lf 88521223397517) (lf 9150620987438333214772) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868503918561476612) (lf 7969885243834116915238) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 66528037642281) (lf 6641602569237720039448)) (node (node (lf 99517145063557) (lf 9150539925943575281722) (lf 99517145063557) (lf 99517145063557)) (lf 44535388872717) (lf 132507191877809) (lf 7527028272577902870556)))) (node (node (node (node (lf 1335443) (lf 7896026204447548293148) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 9371900864724097204300) (lf 127004935774371) (lf 127004935774371)) (lf 14027448519) (lf 7986667575)) (node (node (lf 1695889) (lf 8265096200508301541416) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 5534689829625983565832) (lf 4228243495) (lf 4228243495)) (lf 66526963769369) (lf 3522881)) (node (node (lf 7895918115861830975622) (lf 9150404814656219037748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120606745) (lf 7969741119849947774998) (lf 8120606745) (lf 8120606745)) (lf 141302345375905) (lf 1143997877296545816)) (node (node (lf 8191210140627843104918) (lf 8412634131997808754742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106338197510) (lf 8191237178713918963774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175177933) (lf 7896026202248525037592))) (node (node (node (lf 11074183301) (lf 9371864809538799108124) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 9150639015030982262860) (lf 57727112241161) (lf 57727112241161)) (lf 16174948559) (lf 141304358887647)) (node (node (lf 14026940557) (lf 9150611973642008690728) (lf 14026940557) (lf 14026940557)) (node (lf 7583703085) (lf 747672311913824264) (lf 7583703085) (lf 7583703085)) (lf 136903762026649) (lf 3375461)) (node (node (lf 5972893705) (lf 7896161325630509187124) (lf 5972893705) (lf 5972893705)) (node (lf 8523341883) (lf 7010555469509138186272) (lf 8523341883) (lf 8523341883)) (lf 130307497435301) (lf 1035927978913873974)) (node (node (lf 1008894837821472912) (lf 8486466144289054965814) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564253833) (lf 8781650082664010203198) (lf 14564253833) (lf 14564253833)) (lf 132507192058063) (lf 9150503878454858579992))) (node (node (node (lf 9740061028098951421958) (lf 7822194198753371848744) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 58827831877675) (lf 9150621005030519259220) (lf 58827831877675) (lf 58827831877675)) (lf 5973385285) (lf 3318163)) (node (node (lf 86321931657363) (lf 7527091331768779194412) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482915) (lf 792710507210866700) (lf 1482915) (lf 1482915)) (lf 630813) (lf 3375473)) (node (node (lf 10537361555) (lf 8486511179185817124916) (lf 10537361555) (lf 10537361555)) (node (lf 175926021586976) (lf 7231979450987862016036) (lf 175926021586976) (lf 175926021586976)) (lf 15503769766) (lf 6641530511643681980440)) (node (node (lf 88255274414894044227608610) (lf 8855473083357955145782) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 13758980291) (lf 9372022478413690945710) (lf 9150593950447406153752))) (node (node (node (lf 95118293082253) (lf 7822239234749645635624) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 9150612004428334268512) (lf 26941055131661) (lf 26941055131661)) (lf 122610110881943) (lf 3162407)) (node (node (lf 6641530511650192507012) (lf 8412724198492798189612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819292327) (lf 7674701299961603538964) (lf 12819292327) (lf 12819292327)) (lf 17114587343) (lf 3187075)) (node (node (lf 87971467575444) (lf 9371999930721760002100) (lf 87971467575444) (lf 87971467575444)) (node (lf 117111747289283) (lf 999890383721447462) (lf 117111747289283) (lf 117111747289283)) (lf 1630363545429098570) (lf 9371720692151699734552)) (node (node (lf 125906229502117) (lf 8412724206189379584058) (lf 125906229502117) (lf 125906229502117)) (lf 114912724082829) (lf 1153054011731837104) (lf 9150341751067296202780)))) (node (node (node (node (lf 872488965) (lf 8633895967397272535068) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 8412724216084984234060) (lf 127005875298467) (lf 127005875298467)) (lf 14966972619) (lf 2097401)) (node (node (lf 1433759) (lf 8855392010868080934952) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 5903633718300100444168) (lf 12819243183) (lf 12819243183)) (lf 119311441764505) (lf 3211591)) (node (node (lf 1253401) (lf 8412553066105004310580) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 7969849206241004863510) (lf 1531963) (lf 1531963)) (lf 1153045214564843680) (lf 1116978478555529244)) (node (node (lf 6509830169) (lf 9150503894947532996662) (lf 6509830169) (lf 6509830169)) (node (lf 14430036163) (lf 891817186803892286) (lf 14430036163) (lf 14430036163)) (lf 15906480301) (lf 8633895965198249279512))) (node (node (node (lf 73735) (lf 8855392004271011168284) (lf 73735) (lf 73735)) (node (lf 7046766601) (lf 9150548947436481200212) (lf 7046766601) (lf 7046766601)) (lf 132506252353741) (lf 140754603065566)) (node (node (lf 11879587985) (lf 9150638995239772962856) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 8781505937789120135176) (lf 132503030849705) (lf 132503030849705)) (lf 16711884953) (lf 3539301)) (node (node (lf 88520954912905) (lf 8634031088580233429044) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551866543) (lf 855771897110446112) (lf 140200551866543) (lf 140200551866543)) (lf 129757741613220) (lf 963886877550231636)) (node (node (lf 11208532131) (lf 9371909859828724056118) (lf 11208532131) (lf 11208532131)) (node (lf 14564335753) (lf 8781650087062056714310) (lf 14564335753) (lf 14564335753)) (lf 140203773485287) (lf 8486457120597125791768))) (node (node (node (lf 92919001391241) (lf 7527082322370501181480) (lf 92919001391241) (lf 92919001391241)) (node (lf 129204227498147) (lf 9371999948313946046548) (lf 129204227498147) (lf 129204227498147)) (lf 14497259716) (lf 3227913)) (node (node (lf 117108525670547) (lf 9150404810258172526636) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499283) (lf 8781505939988143390732) (lf 1499283) (lf 1499283)) (lf 15101321431) (lf 3482023)) (node (node (lf 12550627475) (lf 9371954894725486215220) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 8781505953182282924068) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 8486204919017992585240)) (node (node (lf 99517145063587) (lf 9150639002936354357302) (lf 99517145063587) (lf 99517145063587)) (lf 129206509461699) (lf 1657386792662138960) (lf 9150611964845915668504))) (node (node (node (lf 112710479093893) (lf 8486322021404397453352) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 9150666047623862812768) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 999917878962077846) (lf 3391789)) (node (node (lf 7822230220957683957892) (lf 8855473077860397006892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 450613) (lf 8191246162823429537812) (lf 450613) (lf 450613)) (lf 9371954918370892693662) (lf 3383707)) (node (node (lf 2214846487) (lf 7822257256844736544822) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 792726999885283370) (lf 15369609413) (lf 15369609413)) (lf 131407546245323) (lf 7822230218754297856024)) (node (node (lf 8412526040113757855906) (lf 9150620990736868098106) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 130305886822541) (lf 1153054011597390000) (lf 6715425576528734748700))))))
set_option maxRecDepth 524288 in
private def p23269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e4436856d12c92f762138bdc99d312f436a4ce785e22c5a672c5230a612fd619c8bf499c7193430f41018196058207dc101001a03ea670c5a70c61337e1be846499bb16343144cdb8a5e336634c86ce99af19343144cd58b2a17fa05bc0b70111334e241846099a312d42304ccf87b631fa666c37d08c5332e256846099930da45f34cc787061192662c6510c5130e63288c389987018c0a64cc18ca2319a65fc159197b0f6c2654cbb8356146a65cc59b0a7132de256845e996b0e2429f4327866e0c9a659c063079532c608884a908f532be0ac84c6995b03c42314cab887e17d2616c2bd185932a6651851e994f18fc2de85bb014a328c225851e994b16f40524ca3835a06940524ca187b6131264fc2ad0ba13276256851899370eb422f4c998b5e17d264bc0f305d5325635a86ce9927106422580a4992314942be4c8f81e61182634c4210ba130ce0608c688cc7198c34f403f872e30cc01f4c3b8312030461d4c2198663082646c029010d322e27884c49913062c0678160990f167c2034c858976146a641c0d305aa0582640c6d5036931fe26f84c488ef045408e8477029901ce065818302da0582012c0a9004a0fbc0394c7d8b1e162263dc5bb0c7d31e621183aa98ef01240c880a498eb192c274864298e7064c08a4c718b221622637c2a10591312e0248c4a98db17cc2f8862898d7148c2994c698a1e06d2633c5970c5131960ca834698c70d3416d834e987b0a7c0ca8c3c81f3033407c4c6189362ffa62fc35b072931762d880a498b3032408e4c1f8322012462c466f8cde068237fc1c304011bee1b083aa8df3070c10246f186921b9e1a382ad0c7d1b9606481148dc310ec2ff46df855a18e41a646d18b2218a232ac63d055a0d3a1fdc0b707f518862c9828e879f04bc027439b8c8e1882106c64b09d218fa09fc0b9027e00ac03241518a1e06da084c10700df307c1cb4045808a1952033c06700dd014e0bf8108807f00fc029404f807e013a02ac03f00a9010e021820c80e7019c039406980d205421ccc04507310e5e0228396872b01141ca4213808a0e6a108c0430421083e021820e820f010c10940418082041a035c06b079d01c6033807087a301ac1e846c38de21b9235dc6f10d851a6637886ba8cff1bec33f46978d321a5a349c6990d251a0e34c86828d971b7c36846c58dbe1b1235ec6df0d791b2637f86e08d8f1bfc36546958d2a1b22358c6b10d8d19ce37c86728c071b9c30146e18dc2180a111c04b044508ae025822a844f012c113422580960892114c04b0451045602481148237012408d411d8092047208cc0490231045e0248116978f012c5e34c5b8c9618a262cc2ad1821315e2cd86288d031b7c3404c558b3e0a32629c4a70c3931462cf8400875701341d54c4f88761002626c0190721312e0c280a49893006c1c84c47821e11f2622c3a708f9310e15385d698830fa45154c3f8976148261ec0c31877106405248118672204261cc4450a4130de05d80a4986b11142ff4c338d3a196a618c0b7010930be34f86a58df21a92616c2c5014930ae05a804b053a0292614c43f0bfd309e21e80a4983b102c01f8c1c984b0a9c13840518766052a002c03f000a0142611c0350109042601f81230211015e01f80568dc71bec371860290e70cdc4394c21807e0142374c2a10bad1a6e374869a8ccb0704147465f854217d2053c037037e07f2037c03f014e01bc028865f0cc91bbe02586ee98131c04346c6fb0d191c1e0e282a304e11bbe14e8c088d6b1bc437746ad8d5a1ad43834c19935613344e24c178c1e136c3194c018166305a1fdc3fb01111bf637f86fd1801304620d80a48cef02c433b4c0b8126302a337c66f0cbf1ba432f468b8dfe1a2a331c6f90cc520265e686b68ff7180c60886b68cf700d404446778052021232bc7fb1012074442446558cee19ec32a86570cb61a8c60c8052983f19ec35886a2983b0d7c1cb42a5854a09c260dc187069930660028396982f05cc6054c13831a0d32603cc130ced019602380648cd71be433546f78126301a34ec6f70d39305614f834c98271bdc32d4c118dfe1b82607c6570cf5303638086cd8df61b32103c2a504d907fe0ff800f040d302e0188084981306fc11146dd8e0a178432cc6590db9301e04a834c980b18143188bcf979e186a1a5c011003607f21a4c34b013e0d22601c6490b6a1902600c6050c651a1e37d868697ff0df422f4bfd894e188a5fdc64d0c39233e18988ce97f3070c00e4bf7806608025fac6110c652fce073817697e3127c5f7c0e708c11b96372860297db02fc16446ab8dfe1aaa5f5c33105c209aa344c6f10d112fa630b848d020a11d25f3c59107b61002518c62f0bbe1bf437f86d6945b191c30f4a2b945628b42ae8569146528b651c855f146128ae5178a2d0ac628aa5f2c891142a15b450646d58c9e1892333c6d50ccd2c0604e801c95ff17d42ff82a1084e0292574cb0115d211bc57f41b9812202640da41b38372024c0d94be3897218925f0c09f03692f7e05f82cc97bb0a842ea45178a2e18a2286c50d0c512f6e0fd81e700392f66153826c97af07141344bd58dda1ae637d86b897a7167c3144bd1886a111c0524bcf8dd62f3637f86fc97970adc2f24bc9866a0c8a5e3c1c5054608aa5e2c3090636220a5e1c2b704f9) (q (ReplayFast.packedGroup 6 0xc244894c33922a0c244bc4c0f89161ee221ec43d180f0e042044be9981218c23bcc78d06121de248cc72d06121c82435c309123119be18d886a8a9b02ac3374477832611da056c60d0a99001605680048d430a743504be3863a34fa117c023045d2d8e14f8b6297af06246864ac78c962b1a5e7c65118691b862cb86e080cf007c03345fd830a17f25e0c55d19c919560ca8654977f06246194bbd8c9e2f8a5bcc58f0b05128e32784a296ef19246994b718c8e19021ccc2a317ad09ae1cc826b01111bbe01982048cd30f941b1846284d7003c008826b01460f92330c6270c7d12be0ac84c8879f189c64e4399812a025c135801b07c908ce0e8827e844f12bc30e41078936117a062c4a908fd023e2b081cd19c9023600b800d0405022e0df8226809f163c29d404185e6049c11980c500420234020808f0116041c603804e811b008411986690cce303c3308107011a0f3a120c2410ddd0d6e1ad83989643046c62c814c961f13cc23c4b0b89e6131a583c64b0c852c0e01b80fe95cf0c74189877a95c70dac6814ac18c2618243078a8e956302d414482cc955b295c1b58a32955302c46464aa58382080254ec18f02012a663028bcf0c5d1d0e31f834c8e8316441ec858285930b242cc82ce8e7f194428345cf837e08aa2e6c5cd0146173a39bca9d024e2b9a355c489091a123c52446a98d521d04245873e8d53124424387488d4f152c35345138a2618a2337c1230cde013a34fc257179115362d4854c8a0f1664314445b8d921baa17ac5230a5d0a5e302862e846f0f6c2c142118b3e020c204406b86be01aa107c1d10a6904ae04c8091023e06dc39b40458b2e16341f2400995c6129c59082f5024e002201fca2d0d65002617a809901222c8408f81b715c6120c108842b009a011c2838009025612cc1e2869f06d21aac30b844f0d52116a004c0ad013a0264026804b00922c2c5868b07160613fc11b840d0a9201140048297041d00260048003007d141e10882f5015a02640488b21023e06dc571809d009a012c024850716162c345838b0309fe08dc2068549008a041c14bc299052e2c3c31e8b048a0f0264048811f036e141a17ac099013a012402382f516e22a9217ac09901222c8408f81b715c60134025804715620bb408287490d5612cc54c8ab315522ab42a482f50e862b045554ab181320244590811f036e02740238b7716e22ac25bbc09901222c8408f81b715c6141e009800b0a0e12cc16980fd0e6d2dc651684fe964328b4359809901360d3c571809d0096012425384bf09fe1c5c386833916411d3e2ca85388e6f0124023873680e3198c03847438e8613343a74ae3842210ac026804707912b0e04e8099009a012423e84fe958319542ac4a9f809a01240238ac3154a11bc5604a9981320244023811f033e06dc55842118422188a54bc129153d1cde2a38737025a1d2e0928a968e6f01242a380470e1f2a7c0908a988a8f04cc097812715c50846671870f013228b404e84a709fe12cc2418049008e151c35985710e6e1d3c3a1874b1a2a113c0cc82108a8f027404d804d0096150c2ea854716ee2dc42a28b788a8f2f045de8547177d2f062a4854b17811c3e25f8a2d0d661c343898a2d0e2e027404d8099009601241a78339164213fc24e84cd0e1d1ace04d80990096012417e82db06991ac60ac81768a0f067c39a42118a0e08445f446ab833e1d22351c04d009616d42ac469f8e1e067c3a04571809a012c2ab42118d561aca0ecc1bb0d3e1a8c3398c0f0d62076410883030ae11a861228065001e088a002c6610d4200141ca46a78532083a34dc45f01f90dbe035836f0d361a9a63dc64918f535363b083130ead352e2e085529a93071c1114d47816605bc0424d4581220d8c01c801c8bfb04e408b45f98bf2189c2fe4d4382e204026a0c3d3191534fe18c831110dd34f6250851919fa2f423d0c31d0f41326e274864b0932146464d84789a77180426384c5029e0f3419281670aed34e603c84049a6f0f342bb4d358f3a157c3cd4d338b6a18fa698c6070c3534be2598bfe9a5b14942974d2b8aee30343174d298c0a186a693c17902ee00c40444d2587b6101a66dc5a70a4a336c2bb4d238b4a149c2bb4d218b3e020c1474d1f86ea0e1c00e4c4d801a313268ec1cd05660a0268dc4b108c1346634c86da9a2f018c1294b6985e22d1a354c6a90d5611d2590cb2105e62da268ac105161604cc55244a389461872689cbcd0c61344619d8cee9a1f16543144b2d80c6052a575c49908c12b2e56e827916b92b26292853082d3095c194857902cf1b2c348416582ce059457681691595059e0b38b2c958f13a428e45fb8d861c0a0b5c5af0bf5059e575816b159105960b28167158d084e207835f042630bc1e84d0d8a1613fa685c0c3089908be11781bb03a9342607482ea9a0f18343184b63817e2ae60c380a4956f02fc0c480a484770704134423184622ae41198b62846308f4118823b156d1bf637e86ea99fb012467e4d058932323a681c5250a6534062f08cff8cb21bca610cc21072933f6026847e99f7109431f4cf98b22161267bc64b0c7d33d6274834899e7104c2a2839699e3062c067811c85a302d404442cb85a202541654cef84ae169c5c34ced810605f2675cceb19da21bc2b5896699db15bc2b4886699d7) (ReplayFast.packedGroup 6 0xf5c71d84a705c6394c7398e0d006210f40db4ea598a63a8e0ac84cb195e0f4c71d84fe9d4334642f2420b8a4e18542d2820b0a9d3a7e1be8e489d1313ec1d1847e984f10bc6134e8582b2132a706c17702f200c407e4d4985563522255c4bf0735005600a8e0d1d1212ac16a89388957383400a82d51d0a12ac3238c571d1d3a2616a8e89095736242554e89899a0b547428e0d0c8e315c7444e9d812e13fa255ce8502b200546578e3b05c6132c20f83e509fe004405980fd0956188a74dc309138d3a6618d88749d2f07c429e4e95879a0da42004e0d85ca3832749c4db14b538367428caf09b200247064e83856e1782525c3870a7928a652584d3145138367068e82944b134c5124e9186fe1002746c4d312853a1674680151b123a14747c4cd099e2492746c0151b123a14745c9391d13134c4944e8586263a146c48015099a3a1e2678a149d0b0c4c6c48015149239062698a269b17107c1f24cff9c8233fc6c54e838a720b841718d1e9d030e9c2a94e7f8b2a14ea73ec3a70aad02ce0bb817b016602222a0c1f30a8139ee2798cae9cf30de429f485d86120c6c42e445b8c0e149c22d8d8a9cef182c30389a89a1b166c03f8d0c9ceb0ad413e4e73958635c2738c30f0ed91de672a87789cdf10641e984009cdb107c27f4e6782ee33c40a34e5b99e2052a31ec049008e052231dc6050c16181c4ed401587060b547338caf02b213dc27c846309960b6c06f80e701e218ec1f28dc30036005472d833f0c7a029429e855303fa173c0308251187a0f12735c5270b4a15e2734c78d060e245a733ccaf02b2117c2658e3b083e126c27f4e658aae154c10d85d29cc70c743c14e619cc21e0c24789469cc3125c24587809cbf15bc2b3896c9cbb33c40a14d7185c235c272dcbeb066202541358e59836e05e272bc0e71cab0c4c17f83110f45394e0bb817b016606da728c3131c9f0bfc18788849ab707cc29e463b82b2315c1eb863b05c2356c5f54e4d8c4e1902725c36307c939260738e47896a1192722c21d0aa9390e25986229c8316a42b185de9c7f0c4c6ea4e3d87061d3a71dc09f032a2faa6c4c59b1b1138e62cd83890a7138de26d848b153138d618087d68fa30c443e84e33945a277a718c4bf0c4538be08a84809c5b0d3c5f54e2b863a1e1a431c31b10c538a60b884629c4f2f5430d4e238b46156412285f88d131a2434c82e71c4614ca1e7c445079d38960f0853a946b18143038a3483cb079429d4e2386d20354231484792ba134440648359c4620d426788469c47135c2688a26905f388c26784d1105d388e50f84d710892006400892909ae2012400c4cf09a22002710c92b09ae201a70fc03b1c3b00dc2314e1b8b5637746068d069c330b0c1494e159bba303470a4e178b2e335a1abc19906ad35b66c1895c8cdf35b4337478f863a1e3a70ac5ab0c1a18ba709c063079121c618d88709c2302cc0424dbf8cbe36fa707c5a30bf13836313861e8d4302ec3504e0b89aa202a704c4d31069381e26d862e9c0b134c4964e03899a2062700c313104537fe18887bc9bfb134449c465f8cbe17fa374c6e90bfd37ee04f81b09bf313344234df7899a20126fac4cd14ed37ce16380a49be3044423d4def887e14626f6c2c7057e02926f5c3a708f137a621d85f480eb01d421e4de789ae28326f2c4d71249378e269882e9bc3134c4004bfb89722fea6efc14f098d377629385ab0aed345622285f499b333645714a0b8842029241cc1ab01f920b668a8938905720b4505882b099e20e2505c4d109ae282a416c4d3099a13544164ddb8066021a6ecc84109ae28526ebcd951b76250a6cac3131b2936de1898db69bab0bfc4e44db9882a14626b7cd6f062636e26e9cdb3101935a61898d68986b0c4c61a4dd185fe267a6e7c309120d37361298aa995520a4a6e5c30f1129217e18d885e9b93347c29c4dc7882a0f926e2c4450a31370e1b2841d07c937062d58d06805f0f0401783c89b7f10842eb4dbd85fe0c4c4d74dbb85fe26ba6dcc30f115d36de17f88229b6b21bc18289169b670c3c3fb419d81020a3a0cdc19d03361f3a691c19d168532566918c951b1536c618887de9b5f10842fc4dad871632b26d5c0730a3936a61be8bff08c612d407b4da7861e23026d2c31b10c1368e18788c29b4300441014d9f8612273a6cec3110fd1366e1bf82109b330c443f14d978c220ce43184d95861224226c9c1a30149364610e85589b1f0c743c44d8d894a11e26c5c5631a6136261bf85389b0f07b429d4d858b52158c6024d838612243248ac309122936062b485e09aff10842e94d7d887214626bdc1ed0a8135e63668d778db2177a52dc60d0b5218ba529ca5314b535d606182ce94a716a45294a558b4e16ac52a4d738b4e16ac4b64d7185c600726b7c865063625726b6c30f062622fa6b5c31b10cd35a618d87ea9acf194428f4d658c92190a587c3a7161d19be337897496432c840a5491992320c4c6b1c2ff0e7129662d28a589ac3169c2b48a989abf1b0c367857c9abb34a430d860912a5356e04d801c9ab3169c6024d57807610226aac31305fe27426a9c309134d3546184881a9a9f1b2c382863083f30e340fc853e8eab0c4c3aa4d3f863621b2699c5a91a0d060e0c180a49a2b0c4c5244d0d871a1022646c5491531316618487fe986b))) (q (ReplayFast.packedGroup 6 0x16242d982689dfb037400e4efb86f63bba778c2dd1de10fee025809b1c5900d601a83fa9df3064c0a54ef78216051277ac095012e175a778c2df0039218e18988629ddf0b6416b801c9ddb13342678a169b47054c0d1817690e321c41898da29db7007406f84609db3020c2024ed782220bf276ac0e505d536766ce878f86261e3a4c0c337067226026cbc49112fd08fe6cb823f0c6118ee31d861a96730d441a98b389ce30cdc19147ad866a1eb25f1cedb17c639c23b1cbe306361d8a3b6ced5060a0c1c3b64ed58f460c644424eb19d6226ba3b2c31d06120c6c3b24eab863a1e92604c8a1061e250a55ac339047f0cdc4c6423d82a6132a11ac3370646302431a4231846208fc11e82351569353e3028d4e9b27025c05081b6958b062427f41a98352364a438c87112f5019e562806715c1393e0c982fc9c770cdc6994e2d809202641a682fc9b6b21747278db4922b25e415c886e90bb0c4c42e483989b214621fac2db07e91de621183c887eb1b541fa877905aa00542418ef11da51de616a83f50daa00543bc81ab1072120c21c8e2d08811de600a8ecd0ef120e62418bff05aa120c00a883909d231d467e8341122920e632589690ef31de441c8313126d1de630c84950ef120e624783130efd0fd636a82d51db23b542418bff090600541fa86271c5a143465743f590723a141fa86289c5b00540ac8e3b195e1444716809b1d5538ee00a8e3b034a146a41cc483002a3bb429046d590721b5416d8ed708c2039c7774c7388fa31cc23c4ef197e2039c0d58ef119e205da779c55f0ad225b248ac33f12293bbe16a8ed38c320c743bc46d585b620e416a8ed70daa3b4c5f88e689da73bbc7698cf11cd23bc607381469da73b4c0bb4eef802a3bb60d58e688dab3b5c36a80149dbb18345354edb97c61e3276bc839095a0052480c90103a225ba6cecd9d12f5073e0e881cf10b53b4e0738e689ac306ac29049158c9610c428c852109da328a435c5250aed20e676982d505b630d441c8ed31dba005416d8ed7195e136416a86191db621ac6b089149dd70c4c4634ee98626244a6f9c30911ad324e5bb8c031be60cfc6494df396ee16d460184ed0bf20cfc6f94ee786262502680c5a7056e3402772c5a71a0334046944ee3861226b2769c8391da53b8625d8c38907300543288c671db220e276fc4e916ed3b4e76a8ed31dbb168431480150c960b6c0ac8caf09961394270851107ca05e47168011012a0222769c0151d9a3b4a755c2d505c605642658eab1c193b4e16d82d51db23b4c76dc2db002a056465784cb09ca38b404d8eab1ca93b4e4a1897512f2254448b897b0a4a169c227860f1da53b6676b801490730b6c16a82e3002a056465784cb09ca138471683e5012a0044693883901653b5e2718cae9dab2ef400a4ed38bf6365a768c4a118713b3626f8cae9aef1ae46bb4ea38622250a6b1cd630e591c0e38186329caf018c6e7c4bb079535b675282809a9f183c30889bc897b12f430e4ca78ff62f025fbc33f0b7a1902561c64b194d25a60d58441887230fa1cdc4b9073510c62208431014919a60e08bf682770c4c4b44015802a0b6c09d8e3f05b60b5409d80151ad9185e0738cd0802b185c16a8d4f0029185e16d82d50276056400a8ac3195e132c27b866901ce395416d82d5002a2b0c30b84cf1b9e056465784f7099619a407382d51d460c7438546178c2e395c5f882db027639547664d4f97e20b6c17182e1195e05642658e7b09ea353c71680f10136025400e81b707ae3b3e04481789caf3b3430b813b05b632bc0ac8ac3099613dc72b866988c605ec1fc86689d9b185c16a813b0e5a3a8c26789329d970c443eb4c4f8b2e0df46274ec9842e155a763c37708c511d635684749d8b018c1274e699caa39a2754c49b08c138d60ef81ef003937d610e83a10aad37a618488769b2b0c4c4354a278626251230bc13b0c2e0b546ca895d05b627243a881590996134c5138eab1c6905062cb8de8827325ec17f89e6802b056400a82db05c62b0c65784cb09e213d4716809b012a3aa475583e51b860044059808902f2050409c4dbb8b2e10226cac4cd0c2f04ec16a8dba802b185c00a8d951bea0b54761c31312a93b06184890f8626243a75fc313127537d630b813b002a294400a813b1be937566ea895c9d7b018c1e34ebb8c9216d45bb85f7187a17d26e8cdd11265185e73d86169d73165c203482d8abe15b4454461785aa365409d882d0c2e0c4c16d813b05aa36544168d830c2f04ec53e88f914ce25740e8861705b6272230bc6170d0936562668d949d6f0b1c22485f89b2b04ec16a8dbb05b636526ddc94305b636ea75ac61b17aa2b22759c495090e1f22758c309060e1f12757c64918cd3ab618e87949d4705642658dad1d45344e68986d68d930e9c2ac46858a4a113c36486b70d0a340c22c82e69d5705641eb8e731ae13aa60db8e0c9bff37fc49d4ea78b4e10f225bc4b708c1353e0bb8e53013e061c5f5469b9a9e10f62928578827304e423e413b82b228b421e8ac3195e129c27884cb1b860f9423e801900220d8c05982d50d3604ec09c83c3016e05e2561c159195e132c71d8e6c887b0564516843d097e39cc6578ac31d46132a752c6830d7d3a8e1eb8d709ce7038c03f817a887b0564752862705aa34bc2658caf1d46) (q (ReplayFast.packedGroup 6 0x4b609681990a8e1d2a588c2ef16210a8e1dd83bd0a4107f6016820303fa167429c41c5838a0a8c111418b9ca606140bb40cf819e062a05cc0b9036d0e5e20e83650755001e2a48007072d2c9e1b18d8a962f138c2634b1581920462574c4e11b721312483c3090626241a54fc111029523ae07682ea8eab00ec62482048e9b1c9c778473b8e9a23bc39d8eea8ea700ec102474d8ea6187a39dc73b11de1d343a9c64f11da188c2598751899a23aa3a6c73b0c3e23ba3a4c1f10c3e1d1e313853a8e770b4c6f947378a820d1a399c3b504a11cbe3288c9c8e53018c79647278752155a392c4451b9d1abe0768e468cd73c5c24044dd8c0e16ac317406989ba01a433586ae8e3b34646c047178d8a1c12388c3e309891ace699880917811aa65e3824a8aef12ec65d448d8a4a1af43658c870a610fee6bc8576872b00ec78a435f89e6131218bc9d905fe25ba133c26704b20052186c243037e088a180c40f06be0e52136c58304d904ae2c98d86813b16bc2fb409b8256027404d41b98b5e1612095c0410256031418987328083026c25580408257026c0918725013b12d404e4123899a031204ec049008e052c5f781b88137010404d870b013a1c8418e803f0e590276020809b0e160c34516872c8137026c18b809d060228b438a409d945a1ce204dc311062600fc38a404180820c4c04d804b06121c8416d8e2c8083010404e874d0246004c00584b3097e03f2091c09d0e9a010409584bf0e21027604e80410246031400484db099a12cc3a341238e5a1acc1808738813b02740918d6305b60fea091c4bf0081027638b80c48083027404c84ff018a0124023812302920104354848d0e2f1c543898008891b123439b46a98092011c0a4812b0e21010602480470292010438884970e6d0106024804702920134025848b0e6e1c5c3898a9f17762dcc5938ae90e520102091c71d02461cbc35480090ea91aa606287490132024402480470d511c7609180c5099a1d1a091c0130016048c07e80ff013a026427f8049008e052c0b684c68d53039c39d4123818a027404c84ff098e1c740048727153e1aa4396848b02461c640dc8d22824701245938bef02da048c38546a9953e0024263804906261d4438f86a917de05b459387150247048c5a147518026002c3a8473b836a052a393c0090e761d3238ec0c50026002c26d87270e3a1d460b180f70092011c0dc814a8e3b136c38e8bef0e930c44389473b86261c9a354c483018a1aa42468bef0e291cd60628733899a1d12002c4130376001218bc303062e1c32394c54b19191c4e38b84db0e2111b639984db0e750d3e07f8148820b12d45fb40c5818a1d4418480c50ea21cd416983130e510316082804b0092031400484d9069e1d240268b1508d62c5c25f8d250e25041601f8735001213641a78749018a0134025847108da04146108b6e818b031401f8734818b0bcc062434f894e33f2062c00909b2026c04c804d00923494389803f145a1cd43a98d7b097e03143a4834f08d60ce458f4d7b807e1cd4516809b0132013402482ef069e2c6a692c03f060e1cd265ac6490c81321e21e81cb04aa0a32610c4bf0e252fde1c1845e8d53119c3548745090a1d425a8c2d304051a9e2c68b508ccf19245fb45fd8106321a0fcc59f03f108e62ce8d7a83cb166c65a41d98b223492037c59d03c9014e06485fc800f08e40ec40058a9601bc3534001824600143338053000e00046104f2d874e12a41e44e33858607a41294c3f8c963cb206cc0d907363cca563c5cb0c811e7e2528ac6897b14e47128d1e81b31e7c25e89df06260c6c79b8913110212ec61f879f1c66018c223814b029a307c06c8c75160e13bc08e44bd8c9612f279bc20d0f3e38cc325831b110212ec0318b21029613bc0c88644987f1e7c719864b187d3ba60608c109c6738cc2718b07030e192c31f82ad068e0b547744f35839614d2652c31d0f3d16ee2dd8ca49e670c744ef4f3187a61312797c2a1156d3cb6271851e8dd31ba42fa4d5b80c6044425481488ae30b7c16e85711bea347c6ad8ef08dfb1bf46944e3f812a025c2e94919813e02842e94541857e16e42fc438d8b2a0e342a040b1816202221fdc3fb12312ce659c8b8b06aa2cf26c1ce3f1b0539a67698e689cbb39740ba4edd8c0a3b723c8c3370f213cae0ca834c991713142658c8b031e029277dc10f02950e3e1c78efa9e5316b42dc82709ddb00e407e4be385220a4c15e82708ec72f8c18987629d0f07ec7774dcb9b9624ca193c257064d390612b827c9b5f137c2634b7d81ce346a5a8c5ad0b092d265a48e8714912d262668e4094533bb45144ad5886636ba568c4cd11452b365668b7d15aa09e45a84acd959a09d413d8ad0959b2b3413b8b489e4f0ce419b88d49e4b106427f4f2381ba055c0bd4f2182ae131a78fc29b04d93c7614d82a10b093c6e14d82688317062c08b4c6f9dea31ba78cc1c104dd1cde39b812f02422a8a78bc18b019e045278ac36300393b765608edc9e2703940a44e6d9cda132a788c2ad0bad2826504833513cd3c3e1eb8400910f0c6c18488869e17055c7858f0d9b16132a785c4c5098e0f940ab8b009e13054c2634f078d8e15e2782c3611ddd223e4438335111d21ce19c887288ef11dc0a14da586263692781c33713dd3c0618988549dff) (ReplayFast.packedGroup 6 0x35f60f68f508c3b18744ba8d7d1b1d1e26256893e8c3b12e46be8789063a18744ba4d7d952624bc25d8d7c92430cdc490474b88be1d2c2624c338356147a546c41b0f210f3e252847e808b2ef44ba83cf088a0114328872b179e17d432f8a8d0a3e02fc052842109892fee031866e879f165c49784d3099e24fc4ac8045079d2a5626a8bff127d2a4e26b84cf09a6202c4ac8b7d127d248616d89209523018c1d38f2d1cca2a3e20d8552951b01143288a8d088a147a546c1a71b1d01162228bfb008a194439584e50bfe2bfc163866e808b01142cb892f187212b4269893e808b142c2708597125e134c26b893f1016117c230816d09960d8c02246dd856e158c2d486dd14b52a2e61982ff0626278a2a5c54b151a16ac548454b8b4e16a454541399b2a04e2209ca8f152a169454941098826152c0844fbf8a4e16ac2a74fbd87b6189c2c44fbb99160f840528fb989ea3c227dbc37f0e9d3ed61ed8a9c8e2f148c52d8717015935de2d38d771a59392e2c48583054e1752689cd130bbd159672585fe841715941054fb3855208aa7d8c0e502993ebe2c7853e869704441a58a3d1de13eb626c8a5a9f5713cc6584fa98d7602b2782c1d10d0e0b9a60bc257065117b619b8c16840707fc10185990cc9000620680008bd317b42f48628983b0b7c16e8d1f0e9d02a627685c90c7d01c60268f04803f02a400f8071183931961548c649bf702546fd454d82fe1532112c24504491b9e37386429f4f05e401881769f4b00dc019817a9f47095c7354fa181da118275ec57902ce0c8a70cc39f070a3bc26eac65119b9016610e8ed702220b6c23d847d0dee108c0ca83a9014a3bc414f8059147a0922622c4a91889360e6c18dd49adb2ad44f34d3d89ca3c2211bc591046d317600d826904de0a9c3a04201802e00341004c0f9ada14c256bc19518052b4e2548ebc959f16640f58e188b6716cc62e438b8716118a51ec037005a0522505c1af19091aae63a834509d2192c69e427b8d56303c24a84971479012e02582ab141509d613d8ad7159e09d45694c0f8d56303c5334eb388721022607c6ab092628fa242cc0f0fae1f1424287cc981f303c75987ba981f12446074d198aba148c2ef8d190a5d2a8e4b5856312e52a5e5518a968643053c19084cb079a386a7cfc49f08c13e761b483cd0bf93e6e12b8c209e6b0da479a4f998396340a7cbc17719e2018c0a14f9582a613fa783c59304c2162276cc3db18e1210642084d509a22922618cec700392dfe2008c31080d2d2e2cf8ed8957316942938f068f230ab455c45cf8f220ce42e7427b84f62dfc13c8b5284f709ec13b8b4a9b8f0a842f782cc87ef0fdc05b80111b8d3e4e2e685d5084216220e2c1c504820a427c8c4bb05a6026a7c7c3a50aa53e362d1855285f7071c17d822a9823030c60845818b0230927c5c013003200346b84c11854230427c4c1c904e13e1e2a883ab884a0eaa7c2c0d1022930de0238c369f07064c08b4f7b8c92141a3a5c3f30e953c9e03b817c9b2f0b1c2ff80bd04a51f6e18e87da96133dec188831d12652abe2cc82c31e8928062548b2c93fb280419a89da930f274c19a89fc930b0ce419b898491d30ce419b89868f5b3c9c470833511d11e966cb870f0b9e124c24a8a808b9f1eb43c842298b9e08a23c8c7910f492a5e54b8aaf024e2c2254bc137152d282655a8a089f030c244e94d97956a0cdc7b383391b2d173e2e782529eff043c0a44f7d8c9232727bdc7b706261df27bccaad15093dde2768c7a810f003c0434f758626219a7b9c03b07213dc601c80fe9edf0c4c4344f6d8b5a15527b5c1a70a353da60d3851c9ecf0cdc19c898293eb133426887f081a7034c0b0470f93620cd44f8454793ea0cd44df412d8a8e04b43874f6589aa135c5074f6383563b827b0c3830a793d7e2568c389ebb0e0c0834f5b8c321d8a0a0c649028134563288d149eb316342eb4f079c82095c783867c9eaf08741284f55895a2ffa7a9c21d0aad3d462cd853a9e9f07a476a4f4d8b32335a7a5c0190333132c0cc84c49c4f389c6964df98b4e15a4302861b1dca123437948419bf221027a4c4d1099a20ea66dc409080a0da41e68cda9e8f0a4405a80869e8b07a41464f438952330a7a0c2ad0b093cfe3e284cd0fad3cf626687829e770c7418987849e730b0c37047fb8ff614ba79bc22b04913cce18488209e5f16ec1064eeb89f631ea750c2ab04a1214e2ae88529ca70afc10c82509c97348c2fa4e47889217fa716c5b91dd137ce18789669b9f06bc2904db999c220245644d8785820a4a246c2b109193606066801c9af7118454ec4cb153a13126bcc59d03ee14ea6b1c1ed1a4b167429d43898712117a691c4271e5d33f67508534993b13f43214c8d8b7e155223ac11108f902c630784750c6500a601480b0990f00cc05b4aeb95d61264624c03908bd308619d832297ef032c2634a318aba16a43068a3097df16b42c14bbb8ec20c243ac4b738d661fa25b7c3d706cd2a0e7648727003922ee2e685d1084e190a45ac21d049522ce28c80c10a39089e32782268ac322cc2b088b71182157445e48b3950622ec45a8563116522ee2af856911752a0e2b3856d0ade2a0a2b0c5611512159454245618ac215ac5464aa3824a04cc09a8aa296870724134474b882a392a0ccc18f02c1)))) (q (q (ReplayFast.packedGroup 6 0x18f62c9862888db16fc3308584804b11c401242bd801203bc77e41238012020c00582bd058a33b40bd818308660f4c5a54117817e0a6c16740c581a2045a04dcaa702662c3204ccb6916222c4a026c127024a2aca024c6511a1d011e2d28e82807f02240ba400b8106167c14940098092011c01f800906120c4c0058721009a1cc404c871b01ca050c0d581228133002c0048309007e0c4c390804d09aa1cc2026c4b501da18f2005c03f009a3e4401f8049009a0024189804702960b4c04d800b03562ffc38c84d70e45002601f80090132013404d84bb00162ffc5be873d09ae1c7a026c04d009212a423e4099801200fc04c8009007e18f407680e50e8a135438f4099896a12ec39a4091897619446e2403f801200fc048831d06220b4c3964091801200fc38a831305a61c2a005c049008e002c0a5404181e6118a005c1ab001500fe01f8309063a1c3201fc739060e1c52004c03f145a2ef45fe80c5001211b402083070e2501065fe8041013202440248047097e3c4c4894041977a2ff40204f9f8b4a177a7bec5230aba14ba6a4c5571a92154a7b5c5830b120a9c5a14eff819a0a6265ac5bd196939061a28f7c937f12947b549038e0e0a32452c6831c8121e62668a50890b0e842a943b185660ae4481430d8c1226fa13dc599179d090e13d848483fb07f41848305114907f643c831b137906fe12181bf1dfe022a0dfc30d037e090c1d881fd005a011c2a983a11ddd0c360df8243076207f415582d306193d2e383828e9e5b192c5634f0b835605da45bc8b713a20c6c43e48b786120c1445b47ed8fda0c1418d88228fdb1fb418487f69dff0ec40df82d303f92d462cf8eb2907f20fc26b8a128a6f230415b885a87630ec41558b5106190ec6121802d037e011c29b82430762022a5a8c243005a06fc023853796a214dc6b543b18762154a76ec521031214626c7ccf51c952a6e22283c0951b192c583851d151a1462414c31310cd19a63f3831112f1198e0938121153504be572812f15411886030825284c30984310432d83d20baa012c6690cc60092069c18d065a034a408c8111b1e20a25b4c2f316d13606023802b1b0113d60ad84f5098d38260e886b29bb3376426a8e0892a7254c243894489133b7424487a3090e1e5a244c489092a26f276ec7951346123c4d744c989c21322765c0d301321b547774d6186e23c3a617c87b110a124443b44138c4e3582180c54b082501ae0358c2f060117fe328843f0bfe101405a8c22813b192404e4c23880a308c2004ebb89c62c1a748c215049d391e25a8bfe828f120c0a34e19885a17926e8c4a90222051c0668dd09c170dfc4bb44759f3e127c23a80eb06c2117a500c1111401381e2df8582993b061c64e4e0186fe3eba1a7c1870dcd03fe12d85868027006400880fe8017002c0098047069d37460888147153e00ac07f4ae795ce374267ac5c30b05306e70087fe920b306c4828313131920466c788108de333d43784df383ba07ac00e4def863a1dfa6e8c92306221eaa6e4cecb12b9371e19a83249b1f0cdc19a88249ad70b7c6e44d4d862635aa249ca7f09262982644cd4d19120c744064c8986223532640cdf3116d217e189885e92570c4c4954c5f89be24fa60dc2ff0612248a5fdcc8908f52fe60c686e6930f241c6e84867863a1e2a3c2c78510ce0c443b5478586320c3c3c24985930a261a5f1cf3b17c52fbe19b832497c71f7c1888966965b13ec67d4b2b83921c1c6128554937f182c30289be81d7036c075801c951b03045464b0f8c1a3efa490c6d11241258e3078e068dab0f5c7a541518312054200bc01712c50fd629483f48d4714a436a440f8d46300a035c40f00d511be25a846e9417111c5054669881a317a112c29d04490a161428668956f030c6e34475893e11d2551c29f183506e62c681b8952b18ac76e40a98c9602a24bbc58f0a7125d62c68bee92e7163477f496b8b322f8a4b1c00d1e151a8e3518eba92b31d943b64299806e2fe207dc29d156d03de07b8c4901f5042614c8108929b166c21c8e90927f19446f7491399022c82405cb7718ca300a081c0ed1f3d02c607384b5198d01160228959016201144ac8103127e244c405493f808a13444ac4913922625d474f8d8e925f0ac421585e4922701144ac84cf099a244c497492197a60052489cd2f127d0cbe2548b0e833b167c197819d1ae123462ca8e468f130704612472b89ee31ea38bc3cb0df60f2230ec5570aa60aac3274103899e24ba058c4cd127d01160228bbd12e901166c784bb0c3a011426f894c808b1c5c022893f090e113c30c866f0162040c5964717808a24fc0d58e0a81630c24489878912ee187426c892101610116258804508df03ac1c28464808b11bc4a68a9509621c5c23080db00891c5e029846088df0c2448984b10e5611d470c845e808b2cac18489130c3219bc3c489770c3a136402289730e562fec4b58aa30b521b7454c88d108de1c5c4b1859d09792cae18489130c3219bc022872b17f62a8c5954bfb9bea3bc2595c78912ee01144b9896b0b9a16a45954a9589622fec073880b09ae2a544974bfb896218645fd814c9b2b039c0a64a93897605323c4c4e30c39193e21385d28c3b187432789750f1224bc5498d8e8f1310e430e864f12ea1e2440585771b1d1e2626a87891529) (q (ReplayFast.packedGroup 6 0xd0c0524d9185a631da070c0f501c132ae230845f06ee03aa63bc0f71eb53126328859719551e3e0d3814a8eaf312423046ad8ca222ca1c9c6510b2e10fc49f85651f2103de7e3876b1b221ab410e844505a6150463b8d9506260e4c2418e5301ee123e3ab877f091e24da3abc487092a1e021c9c3130ed6364435682d318ee0e4c07b8def063a13543ab43938ed6364416983130d5a08746ca8c77088a15043288ca916d213647af878f063a1e041c9844f0efd3a26161827a9ca72da461c4d958b6e0e942ac4c77888a150425d8d9500c6384c7ab83a5058e2d8c63b814a900b3adc05246ad8626201435682d31cc51ab640283130d5a0c7472982d309a21d5a729cdf505a611cc3bf48059bea0c4c356876b043a0b7c6ca80631ca63d5c1278c3b1d123bcc402893909ae391c4944ef39002134472388028d5b1dac3568d918b6a300c1a18eb71b211ab616986ac9b2b08747a982fd0aaa109408685b9014a37b402f8f568d5b1dac6ca821d06260c743c787810d5a1e0a6cacdf5043a018c16f8e531eae093c1638c3b1b22365474483131bef13546fb4e8985b62a8c1a6810d1fb2050a6cac21d1ea60bf41d28fc49b2336445bb8c03032a02924b2c4a1022225940318c7509d208347448a9f14161e42656c39f08f91e2e0d58d948ed71dac77986191fa20c7465683130ed615a4169878a9f9b3c847064cad995a3f6c7ef8cad8ed632b4779c2d306263bca656c76b0ad232b418982d310cd32b63b5856d0ad2186465688ad099a227c1898ceb19a303b46684cad843a37d403182df1eae093c7f08c3b1be62f7c65684b505320532656cfcd0ed51ab622784db09160e4a239cc3d070a32b21c9c6050aae15541c985a308e61ab414b4fdd843a3f3c1274fcd8ad23b9c18984cd12b52596250811100c62a7c0d781a712ca086417e82db182a09424b2c4a1161a02944b0c3a31c251aae63a83430d55212e250806303562a7a424c4e915191f7626f84788fb70444622476b8ed61f743b58fdd10963f3418989651d4e135452740e181c200723b5c5630ed63f7442485630fb63f342b1831312c23a9c26a8a4c9e5f12ec3894dcf8976192c7978b0d1b9d1fd6290851d09ca2c323b5c56f1fba3f943b58fcd0ade1fd47f484d511313fa625d8d1b08be0b747f3c37301d53f967ee8fcd1fbe3f8e1698f3a81ef12b423080cd01ed3f7e6fa821d0976018c7ab824f1fbe0b7c61d8df3160605345ef8fe1854215527efcd1b01b60a62546c64b15193f767ee8fdf05a63f227efc56305a63f027eecfdd0c323f461698fd09fbb0b4c79d8fcd1fb706ac6fa84bb00c605347ecc0e318793f367e68fd585a63b0a3eec31d0fb91dae18e876a9f9b0b4c7e646f99c3e1be2506c4cf099a28327e6cfd51f993f5e0d4817c9fab3cec18984cd0c2e24ea7e9c313100d3f461898cea9f9f37d402e8c3c9f9b3f3418982d3100d3f361698fcc9b230e942e48d909f9b13447614fcb8aaa155c1d285d29f930c4c4b24fc7843a39f27e2c10d01493f0e7a484d510891fd6425856f0fe93f0618989609f7f086c157447785b211da614c5971851126624c845e9f77137c23d4f918ca210fc2904f69879a31fa643c3e30b0511de0d5817d0e7e3304643802908ee359a7a5c08302f11c0e26c87029d4f03b468d4d4b84ae3a9a5fdc6530c511cf66d784df17f51a062d3848c8b87065c05245338b82170c052441d8b82352c20e858287d70cd439e42338a4a1a3c34886990d021b2c299823307d615f26afc2571abd3cbe2778f689e5b095c21e48bb917619026e7cdcf01492a36546863e9b57192c2308b1709c636aa78ec2bb058202925f0c8eb03ea3b1c6514743812a2f82322c645030e1d0a78ac25304a2376c7a54f13812e02840d8492f925e084277fc3431e591c7e38f8d029dfb10ac202473187b61cc2778c14d0292068c08e4191832212020c5c0cf03153bbe01d86fe9dd33c5c0c54edb842a0072743c24b186e093a452c44f1149324e5bb84ef192500260048efe830700240c14a8d80122a3223ac00908e90a66004829881f7002407d4df3801237ca075c00901d535ae0048d6a869700241a54e3580123eea2b2c0090ac90676004819c9bdb00246f64c1d80123072654c0091951016600480588e9b00243a645b3801216ca1cac009072930460048c108f2300243c84c31801230c2541c009150538b60048e2c9c0f00247974dc580123ba22ddc0090b75348e0048d22897b002425e41a9801206a2645c009191535c60048f149a3f00247434cf780123b6a649c00919252b0e0048ac299470024777438f80120e3a218c009086130f60048ef0984f00246134c3b801238d2616c0091ae12f6e0048d1e96c700245b14bd1801230b25b4c00919452c4e0048c3a95ff002457f4b1180122f6a052c00901492c360048bd0803b002400e46a38e7e37543514ab381020a42553c4e3194116be2d78236922731d469e86f0914b148c3098ca68e8b149439ec2571d791ce60728cec8e6b19245e947318b22381a396c71f15911c8e2cf80830521123632c848d0bc11c8610e8c8c811f023c0e682b30e3f229435f471b8012190461e863e8e333c7405a82cc8e230024388801c8e2b0c4c02247138012138c546870a8e1b06bc61f470b89c633da04ec58d01391986271864b0a39) (ReplayFast.packedGroup 6 0x1c6e16f802f006e22b438d8c1d151e17dc510489f9176190410c88698542094238dc02f1ea239fc01b8a208d57018c1278215148d17de1bc8cb8806f00dc456802f05be37d454740379fba22b2019c033006e05f22facdcf09da2a321d6c6490bea1c6c2fb421f805e3d74017821f11a207841d68065113e21a401786ab197228826b5cdf71bfa200a468c065113e21a401786ab1ea2288244fc02f043e01943248e411dd61e1c6f688d1014921a67e3821f843e348c18982d31cbe21a210fc02f0c320e9c16f8557043e2f6c29e82d3037e227c1e34a219442284a521cded089633521e7c111079d1e1e1a18cb480cb00bc032878706260e0c74b85711486158c4b68957099e38e44964a43805e01943c383831d2e348c08288288f0f0c741898d2314861e1c6b5856305a624f26b5c2d312811e1e52183131ad6158c3c382d3005e01941898a431ad6158c26689571c560dfc7024e2b897632cc21c8e049ad70b4c1898d23005e36242698930948f0b7c5ed853c948701942b8802e8f0f0b4c3c341138b3612f40898fba8fbb31fc6e187dc90cf0c4c43385631c5528963ea84cd0f8528862b18a0f941e28842698a429427289452384cf142528962668a24872b163c027897705be358c712839505b63daa23ec47d073e30f2547c1f303c20072032c02f115a01944b6c383196d22b6169802f1b1237ba454c4d31b491fc644884d70fe1159e26987ee80cb0b4c69180650ace0194691831310d321a42b1886c913f12a43b145678ade159c189896c88cb119445447f5915a133444f40a7812a028c22640659a4600bc0538a8f070625dc29e87f500ca2a3c01783830a7a029c1e283a1187a07ec7ad87f587061fd425a83ca80cb00b403281bf1c7e15523fac53d00b606fc3fa8556951f0b4c6df43ad85be2f6a053c02f014e02f62ce806f1ad5029e0178a8f1a463624737858f089a025471f80c1017a3f2c2a983b3075a14f47e282d3014e0532547c417151d39be29c838706ea30f26f7cda509a6217a68dc3131bdd03ae0758d1a9c9f135c5844e07866e24726edcbdb0a7136fe6d286191fb5312e22483bb077205340a487431895348e60e802e9137035c77b40918b7202423b5cddb051d1d7e73784fe8887110c21980a48b0f025c05081b4805f1dac017858711361d7c37d8fe30abe226c017876b0ebe161c37d8e4e92770d1427786428f6731242cb893b0bfd1d7e3af889b0ed6390470384e909421ab23afc75f0f663f8a3afc89b0ebe00bc2af8d2305a62df46c84d238ebe226c2c3802f0ed61ecc3dec651088a3d7c2568edd1e2637b43dac4451ebe2f3c2fc8dfb1eb11ece3b5802f0b0e226c4b286fa8ebf1d7c3da8dbf0ed6226c7b187b31d3916c62d885b309ca32a23d9c31d09a61eca3dac75f0ed6226c2c3802f0f7a1bec18e87b48f7b0c743de4c779da2348c28c47bd9136161c3af89650f6b1d7426a87bc8ebf1dac44d802f0abe1d7c7b18dbf18ee0c7426987b49b7f1dac660889a8ebf157c3b5889b0b0e00bc6df86fb0ebe31da37dc4450ca212ec7098cb30df6108c28c4dbf8abe226c2c3802f12ca31dc2c3889b12ca00bc3afc55f063a1d7a418c4d310611d7e26a875e9a6f19446248597087e36fc2ff4a0f899a133c507493b8b4634da44dc89b12763f52779c4b508c23f9c22f4a4d89a21d7249dc93b11363f8a49dc93b0c2e24ec2288313149924ee44d893b1fa929067e18a409277226c18984cd05a624ea74ec31d0f7933de1b98cf69137226c017855f1c9f0b4c6c8c3131c5531de18e87be9857133449e4a718626252a4b8c31312e1226e189855f005e226c1698957099a185c49e489b8abe00bc44d82d312ad226e44d8451149b0b4c779489b8abe00bc26884cd1079161e01782d3149909b62c3826d099a226a526ca4d1f82159c7ba4a4d8abe15b47b7489b949a159c44c426d84da229a416c4b51c251d2e263841f1539161e2af856d105a1196266889a85ef134c520426d8ace29c2110c26d0b0d03de26684d31125036e0498e9c80a316342d685f4805f0b4c0288c77096a1dac07b82f701b616e46158557043e1d2c01740db896a1554110821f0e9611940c784cb08be11840c480da88cb088410f84650e9712d47ef818f0996117c230846f01b7036c6b842f780a231dc25a876b05ee1d2c615802e986f1fcc2b688448e9716b425a874a98570e842378c3c85ef014463b84b505ee06242a987f5874230f217bc5530ed603dc63b805105ee04342aa821f096a0e841da80eb02910bde2aa82f708cb17e42a9821f04420e841d280eb17a230ac61b8c3d03fe0e1401e42f781223f7a017c3c1005e0b261b98c3c83130e141e5802b08c901461698050812308842aa40519c9e0bdc727822101221dac6c887db01ee186460180510b6e1fd40c48fd90ca212ec76e41898c3211147ec40519f1e03dc3b58d910fb6300c7278221012218643fa809300a217e41648d151fb10146048876b1b221f6c6018e4f04421fd40c4819300a2154a727c0910ed636443ed8d951c9e06542aa85b50b721fd2727c76b1b2a02446c887db180615542dc8e4f0feb13fc0528651097606bc3fa409185a602427efc437089202927edc4cd1add02463b58d910122186407b8fd99ade3f462668da480a30ed40284fc58c323e4616987629ca7))) (q (ReplayFast.packedGroup 6 0x15040ad80a487f310ec421415b80ca0b0c21d85f90e361664031824d0daa37cc0ad83f9078a3e1c128424d9206093238dc2c30b320a4c14781dd1e511ab603284ef00c638cc69180631c663a2439483a708762b4c6268f71189513be7a4802f09de335442e44ef9c5612ec1c98be484db23a44fe406580ca1ab41368e3d17d909b644986ad04da01942778e3d136d13be2228c9b0e5e12b47af86fb09de1c6a4dbc0650d5a224c6f389b7012e3bd24dbc02f00ca09b435688931bce34d416a89b7036908a61148250936f112403084b5136e1c5a0b4c52702d1224e7d886ad84da192468780650d5a224c7b18d349127311c757826c8d5b019413688930d5a3dd437d8d349077378c41d46ad888a13a4775820d094231d435687910a3526de03186491dd626dc6f686e704a2319465a8228936f12a464e8efa884b181c4db413f805e04fa136c26d19aa109269bc1e71bb6006468f44958f3212544d24cd585ae0b64637cbdb0e9d109613684250b2a31bc01b8017897a006400b4c6f9f6e09b6212826d00ca2fb630b8d348f7b03cc754426d84da019469a426d884a00bc6f3826d1ece1ef47b18994943f018c0728ed11cb91ef62cb87b588763582136c065084a3d8c13642f7941a0bdc50f44258f6a165421287bd03e214ea3dec0651f8219442228bed0f6910960328fc10ca211143da8cd50b2a345437484250f7a2a325f6ccd50b2a31bc68a47bd888a12ec7098c6e8f6b3f040328de71a6e1ed475387bc8f6b3d7c7538f131bf62fb43da4be58c322f9269bc0651f8234dc72f4de780ca348a41dcde7107520f67b2883c9f83224c71e80651f823adc4498d231deb06d469ac02f06120c7469a4eb79dea3ada691c02f1a453f064498fb19c7a3dd60178065027f186409f4d239d82157c488c3090626244240ec9a909aa207209fc8b7005e157c2b68d2280cb04fc0328f751f2301047c7c38506e6328a7bac065027e00bc745c6171da5019609f802f00ca3a2c7b187371e913a2e0178065027e0054181c5b510161552032c0650b2a33140328e7f0e9e0dd409f8d89005e264400b8b11060639267478e8a97eb039416c8ef093db1c3c26989a1066a27b2032c06519822fd26fbc309066e25f4269897e97eb00bc09f8f63063a0c243c984d30f29019609f802f1bee2fd40328a291482388a032c065188f00bc4cac309132326444ca84d3134901965fa8df71c9204fc520843b0c0a00bc30c830900ca306462384c11ece0dc41d083c09ecf39ec0f78ca2988f3a042d186310e021b346234e49827e2fd46fb8a41005e00547024bf5805e18647b7462d945239243168bf51ece264626784cd13213dbe6eb8f5b899a360a7accfb91e4238ba6fbc02f0c3222dc184856d1bee3116266887a821f043c6224f49805e1d9277bc0631f613b460728f429d3b0b646394e7b85d603bc6514e499302258c7b34e2386123aaa702c31d0b9d37f610d8fde988f0e9c62383710702328a623c43b0b2e10041e283cd1c4621aa520c43b00c63b5416b82d903de0074421c37107420f120c4c3a7188d04fe520813f108638142228651095a3d7c75381891dba06c40308dfc9c0b29044218e05005e285e18488139026134426b89949087392472f4837942e210c2698836942f135426b8a169cbf00bc6494e49805e224c1c984bb1c830c7461bc309113f1e5426a8758912700bc3f7c3090617227c4d284d1102904fe520830b1c7a381409f882f0ada224c26884cf0fdd224e417856d186e135c4494e058b2e10ec1be84090cee0f141d0846301ea328a185c02f1c0a36241854be58ace15b45f24e2b861200bc44f8df69c0b00bc30c87ed09aa0c246fb4be59bc62f9426b883a9bc713546f1430b8fe20c2c2b34e0396ee300c0ca85b510160d1c2ac829f0e6615020dac06301da12d40a68149030a06d209fc445095a3d7c2308189027e37f61e48071079536a617582d71a920e840704c9386121fc2520c02f14820c4c4838c0b89ae3162409c813099e2062102ca3d04091cde6018b77032a1114649873694873f7c2fc4a41805e18642cb840f1482375c01784d518b200bc18184d51485290621d859706fa31845ff8409095a19dc1e283a508c6302c0188da909fe2fda462c31311891fc63f8899109ae20523f8c4d509a6204a2b3c7f109aa159a4facf49148122b645689f5112d37de01789a70ada21da4dbc6090c1626da691c30910fd1dae3b5828c98d316dc05247a186121e82069c4e301a52aa630c8a8a81a7034c5834a8f83e23b52546c02f1da5291e0c784fe94870c4c3ff4a2186120192489c59b18b523460a984e30dcd22ee0f88f50906713542698832915b135426687f2913f1354701415b82b6132a433c651185111de07284771da914e63258e7b1225019618e879a806f2174017c02f006e019460e83830a723a5c44f81f310ce37d461e45398c323e44032c2d3006e00bc1c180650a7239242cd8f2f10030c4c400489f806e3d840174037805e22b41ca82d3006d1c6e27681b100c21c5a0f0cc69098900de0f080371a46219a355c02902f90eae04b82cc843f2aa412641e1806e22b410f8065005e1c6c325893b0d56078445d80630976227c1a1833d161a32cc7098bdb06ea0eac63c80cd0c8a3bda45dc64b12761e1c7bb8a4301491aae45686ab005d) (q (ReplayFast.packedGroup 6 0x3b947554777860e1dda278c81b09e20a7a43ec3371ab113c61d38f5909e2399240dc2d5103520b625483a70e523b442a98deb0b962c4a40dc29f00e2206c62d85a1069f10e41a7481b86122aa44c8479588363992279c9a709aa206a24ac3a709e50a7e0388037092a390414f8c930872395c394836906121e54335830d1a5a389c35c88150db2135446c89b1104f169c741479592d6269a14fc0630c9602a46e7821b158e0a7c128466b903e13544d5461d91b213543fc434f8c96138c61f834f160d15be1848488892b01c43f741b586121252038cf910ade3a9c02dc0ed096a330c0da80c100b619ac038882c8adf158c2b6cf8f196d158e169815b86120c743ac84d10f31019648c864f1c5d00de017856d0ac615bc184815b006e21fc4818910806f00bc0ad8619104e36d401b8a2110fa056c03287950c3a00bc0d58d890976358c4b04a21805e0194184815b1b1226424d2cc4510ed019643e815b01622694032487d90fa2a32487c31d0f3921f601787651206056e184856d0ade15a4017887d1442056c25d890f0f2a06ac77b8ec082b70c242b6802f0ad200dc4e0890f099a056a487ca210ada00bc184856919a2243a510c02f0ada15a451049638b4e258a526ca4d0f9d2b560d48a1e95533d9c549c3a106e22dba44bc64b09c632bc58b81530dcd224625d81ab1ded03de07b8897099e22424f8cc2b12ad269625a80ed198d25860318a4b01ae12f420984471cb6349a449ca5f13e21a7c47a4843925a134c49e456d806e00bc30c8a8b006e00bc184856d138e210c7c88851899a26b2421c037061200bc2b689c709a2208241ec4a9196601c470946af895210bc4b0456d8d5e0c244d284bb006e00bc421856d107a3a9c031879510a22fd23cfc627051918760d5879f11260e9c30e8576892f12ec21c84969497018c0d58a92908700bc01b884293fb12b464749bb82f6364c0c142d186e23d9a144c28905a126de2508848934b00dc01787a0928f12b422f8bff15d235ec1b983e48f2b01943ca8d891206251c2b78566928f00bc01b80650f2a210e4818bc4904f240c4a388428f2b00bc01b88270ad21e544b5c4d51aa121461d38729086a09ec7324827806e00bc3ca84d51e651ff641088510ffa1a7c413494b861226ea4a3c1fb1495240e4818e9706ea328a3cac30902b501963ca8065062636244b68802920707cc52548e9989a12841d38c728f2b0c4c0178c59061200bc268890c892f0dfc6594495892a124424b8794858b23a416289a491d3124424589a28cd712d465944f389e619ac263483f927a121c4a548178976330a40ac815090e205a41ec02f139e157c4eb4831907a3d944184803907e3784401483f89aa3792419c833107d224e7408e7d055601d2441c491090e251a357c02f006e2aa2356c99709ae206a2b6c02f139e15b4441460b98ea327c106447f934e121c4da427b888e0e9c63a84e9041a128460f847e843f182430589ba833b0534064814a82b700bc4d68569134d019601b806480eb106c2e94065805e186454585691d8100de03a80371f2200bc13d815b00ca00dc3248c67043e06720adc02f00ca01d413d8037033a0b0c557821f0876313c2fc8ad5188500de01b806502b609ee032807504f61ab444981f51e92328c1b986ae912700bc6d4471b86fa102202dc385096a016c1e546ad806e09ee032827b155e2cac16a827b84f601d401784ef97fe12d4769427b80ca13bc1fc8065058613bc2cc8075005e09ec35644ef85aa00bc03a8e8b05aa0194161859900ea00bc6e6827b83ba3bcc76942238586088a03ac06500ea09ec21d8d9b09de04fc21d8b4b05863ce469085f915aa192462144ef84f601d4032843b04220e041b884ef194600da277c0830586002c2fc8df31f161c6a13dc4ef112609ec0ce80648ed7157c13644ef80ca09ec03a84ef0ed6224e03284ef04f60b0c0f48aaf0e0e092a3b5c76b03ea00bc421cca3074235223b5c065005e0b5c6a4896b074201f4651424d8b320b0c0f48aaf049a1c1c1da85590e5f17ac31444ef85aa09ea162c487136509ee01786191bae134c483408780fa2b3a03ac0650b32021c22482c50bf209ec03a807b05260a3c20481c1184a0dc4616440f87920f2c1d0839084f7019404382c504f620aa111c5991b9906766bc813e810f01940ce82231af2021c6608e2a8447067401b41c585862abc0f486a882b7358c6914087805e01940ce80871af22172043c02f00ca056c0ce813f086e028c2cc85b71b2a17e4111808703890676032815b086e0b0c6b1819d0bf2018c2db8e331a45056e017806509de16646b1815b081e192479c872f043f0b0c2cc821f155d1cbe03284ef1ac616640ad840f1a45056e277815b03391ab6481824a833b067469a421f978e07a410f419d80ca067454683f996562aba0cec2d51519056e03284ef00c638cc69180650b3213bc161819d0ed609540318e33005e0fe40e5815b0b4618647608dd7120e30d466c843c82b70194277815b0b320b0c0ce876b04b2029424283e502b90fe603286ad09dd05760ae84ca833b01940ad84ef0586166421d85f907f23c4462183311ac206721fcc4ef00ca056c03183f90e5e07ac616415b80ca13bc0ad80630586166478a472f80ca1ab61618d1682b7019427780631c66348c277843b0d5a) (ReplayFast.packedGroup 6 0x6ec29581c5052a0dec1848f5d0fe10dee2ca8e250ca210fc1c685ff10ce31242fb865f058e108400e84f501490a56184852b0376010c01b8ed300b6116c37686b90aca33043f841c586120714769805b008618e429581bb06f6207428f84d5052a26b21bdc49915d60dec651463986123b4c02d852b0376010c01b845b0dda1ae4720856589320da46968c610d5914e65e987f08a5706ec0ad445b9a62243a0ddc3090aca18e40218ed30a56016c01b81bb0a7218ea0ddcecd006e1bb437986eb0d9a19645e681bb0cf2116c43f88e11f46276a33cc679131518e62b280431da614ac682805b061200dc0dd863b0dd62f3416a862d09a6087c31c467993ae279419b8dc08c7326744be89991c762682316c9ad135225fc71d89b08acb14ac3288d0f0612010c769852b0e7e1594682805b006e3ab4269862d0d9e1ad4698863b1d5e2662316ccc111ae265c4be82571ed232422b2c0431d9a14ae184852b1d5a0c742668798838b3b4c02d81c48a573b4c3de804288b72354413898e86db28442678a44852b3da464a41bb8c9613a430580a105aa1b9a0cfce9d073e328a021c043061232920c2c5250dc5010e7698043030a016c18487a1063a1e5c3ce844f08b5010e0c280371da6016c212861b0dda0c240cf804303761fc436684d5103a133429387b3103106ee1848ed3030a0c747b384cd0f32134c22287930b2e3582021c42505ca08b430c827303d23a241618aaf09822f1c5b08b75171e06ec14a80430cf219cc0eb81d506da389a0c2c309033e3ab208dc29d045500fe08d8cf1162a024c0c2803e833f067c21280370c361bb41848ed3120632947698f910d720c743cd8d2d06d232dc0ad451f8c320c745dd447785a611da275c29d1fc110de258878a800302ac000438f871e0102207c4eb137d054606081508303192c49d4069830201a200fc3e9003d0c5e488831687f3347c73d430d9326133c4d9419f80b63b4a0cdc19b0eba067c4224281807203e2038cc5b0fdd016e02d807103d223ac7a782d30fde016c038832d01d20a04651806309760e841b883c685e3086c15d82488503016c169807103d223ac7a78c9280e30b54038424d8b3e01ec6c3421f8b3e07a419682d7032e03e404081018526040414841978e46002c080c2bb04e101d654e83e5014204043a5407180e2016c03a81e9032d01d602d82d303d20b5c16c821f04f601d41d38553092a019203ac2d300e2093403a8713132901d6126805b05a60cb458a82d7043e2cac03880370c320d2472080750486264459482f1176101d60f4827b065a0b4c6b18f6701de0e842a9855700ea193c20785190d42189c7a2424d80e2093430c84c105a639041698896849b01c4126427b84360aec125424d806e0b4c18684830c361bac5e68e231c8238147b3863107423e3210fcaaf049a150413840d381a62c5a0cbc32d1656065c391801101f1065e2cf8b2b1566328a038c05b0c3201c410f8f5517a60fe4329407180b607a416c82d300e2046410f8bd306fa118c325804101ea06cc5958ca31d9631541d082c10aa6155c1b3804b0c6e18e40cb421f9f1e01041698cb7142d01c61d3849b18e5016e48182d305aa087c038805b1d4e194403184bb088a1c9470983a103120e442cb84410aca24fa0c4c1ef1a11016e038821f00b606243f782d91daa30ec0f780e500c629041d080b30aa633c42db85b90352050a0c4c05b00e2087c7018349074e1ca45698ec9087631341378729086e0e9c56984a900c606246618f7f189606a47168ded1f7d06261d38729095203a454181891bf9016e10f8f9100b5087e038821f04f60a04660851f0fca14ac3518c928a57354c2698309132d147e10f807104f61b22140c27b00e2087c32880370d921cdc28f843f189230a42a087e50b4616dc1588281153213646548e40850300dc18687e50c361bb43668f810502263c4f08f2d11c10a0601b843f0fca3e04186861b0dda1a3433f862d11261ddc1b484531b7601b4140852b0dc5147e222830d0ca200dc3f2861b0dea1a5c7118df7180a168c37e85f909b20ac41ab851e8fcb18642b746c98ca20e9c250844507820f2447480610b2e24fc76e8afe84f70b5410f827b00e118b601b830d1f02389c18387e484f727f43288946843f087c13d80151c8109ee10f8071006e18643f7827b04861304181830d0692186c5d886eb179a2aa4316427b836a040c01b83a704f6165c21d8d611ecd09ee5148f5909b2154c2d18a98843f3e440ad41038b6a202c364407185a625ac03880370206087c13d89611296186c37686b90d1a0b5401b8d9f1dc613543fe80e51daa06ac0e581771592053c4ee8dc71405252e4a58ee284f73a9c16a821f006e09ec6cf861b0dda1ae434689c70ffa3b5479a8040938f134474d427b81da334a081c96b00e20b54081827b1521040e08189609297121c4a5427b98ea192c27486f104f626fa4b5c2d300e21e82428c851138d258674d84cd1dc521fe6ac8ee5056e1eb240dcf6706ee01022d0c9a7099a2702278c0e118760baa1c5c997099e270214fc2d701c20e2c651407185a60a7c30c881b00e2018c07282d915223bc425d86530c5216847b383a106e2154c732841b078901c616a881b00e200dc30c84f10612122443f87ad11ba3564470487f806e329430c8489056e))))) (q (q (q (ReplayFast.packedGroup 6 0x93c12982bf04560e842784813849e094c407c29d0599202e183899e8ffb095c11a47f193da0ce43f84137826e2c7c0938aba826f04a409b8aa084e30b5416b81e905e2187c138862705211fe637282e90f3a094a3f2c04310691f76636825282671f74099812515411f76582812715551f5616a87bd994631743bb479b8fbe0c243cd47b38b1a25cc2c14199803206623cec09f01260b323ccc31d0f2f0c1c41145dd966e2d042ee8b3a8f2b2c8c0928b3e8f271f1426987b68f170f8c54e43e587ca29423bbc6b119451d7636a801c8eb30e84242879507910bbe13482ee83330f8c0cc4739907620cc41886b3106d1cde0528b0d074a0f22392c4a1033d06460ca81908e1b23f40b489fa8d630f646384681877a094233fce6d098d124e24987e68cd728e42698a608c5b189c33b83bf077a10222acc4cd0fa914ae53f84cd14c1147e20d8d0a85170a2c14985931f1113ce73d81f5194511e623c8a7488ff27044fb8a7311ee344453c4479899a293a09ec481027a11e2208c411008111a61568558848b09142ab43df87b2328a179c5330436160c1ef80a485df3e4c2c242a7854e09a204dc09b05e60bbc58f409b99ce2d9a026c04d013500ee07c82ea807300e401d82ea88b7169c689441186ee0a7a207c1cd0e590ff612b88f287cb1354426436f874e3a721afc2a10ba10a0614082ea867b12940888fba82c3060419e84e30e16131421083e5162e00640b0435d901e13544a2433d867a3aea162c6b90d9a34b474a886a83ef06040548eff08621c3405241938a3e0d8c265418580161c8c14d8f88828f324421e835d08220dba0a2c35f161603661eb81570039010e06c8309028a016c02181471d4e19aa06cc1450612016c40f84d11389016e1848145008607dc16281450612064c06c89e1008606ac01b89cd028e3a9c07286f5135606140be88dd07ea26e40368cc11312121c4ee83371a52361437689d50cfe016c68e8880858b064c0a283090086266c2698b7d135507de61a831b151e22020c9c1450612064c4cd80431d3e30620c9c309028a133c4e24147986a05160a383fd0b360b140218145092e0dfc21c8eb3081e064c26f8daf141607dc042800d02c20fde16a885c83ef125c0fb885c8327051c1fe859b058a0dfc75981450086064c1fb43fd86120b140218145094a0ff40a387f10356137c28e86270e6e1c9439c435186a217820c9c4391b3505161fe8147061205146c487f0828b064c0a382c5028a010a1fec2c512da051a0fecbf10a55051e0218309058a1d647538147030a1fc46d78c830872103a0c2c739094a1bd43ee414780860c2416287591d4e051c27983fd006e010c18482c50eb23a9c0a380d30fe233040c284d5102a1fe44108d01104906161848043058a1d6475381470fe233041fe803703fa034c18d89a3135a23644d888770b4e0adc02d8e831dca26a436c86dd08d206121fec04306120b143ac8ea7028e034c18d87f10b3e116c1fe84d5102a11fa1fec75900860c241628ea7006e21dc1fe805b05aa1c14316447f904237e441243fd935a1a044d8414780860c2416287591d4e00dc0d580e502fa051c4da89a708fe182426986b10c36265c66086eb07fa273c5e689d3130a33821fecc3f07fa316a0a3c759058a010c01b81fd028d1d6676082c50612010c01b86190a4a064c25287591bae134c26a89071836137c63f8c5f19760f345458849085604e42d383fa8eb318645f88c1b09ae31844834193858a0c2402186190eb2375c26a819318351d6630c8e8b1836135c72389068bff0aac3204425888a32ca0a3c1ab01ca3b540bb81cb19e2051c75a430d8872395a162c0430c320c34162838f1ede0b642ff438f896a0e221c5c8d9099a236a162c30d0612010c30c842507161b9c18582c5063630bc1c78f66871710941848043006e1d6418585a11daa072c75a8607071613344e1831b00b621ea1c5c31b07151d66212830d0dce010a212c30d0612010c30c8f6f1b06134474f8c1a871f0dc41cf8b6e861b0c24186899110260e3c30c8d83099e241a1c5c30910ee016c73b41fd8c1218640fe805b08490c361848043006e26444098bf101ce0c34304846108c6120c1b48e27071510b62168bca86db0db426984cd14451d2e0768be083ef07dc2cf8e7903f2328a29cc3690a711ce60d580e502fa0fde2528c7f09be0fdc65d47378c3236d47a180d709791c960fb8ed4828b06ac072817719e2051237ac1ab0e711b9e07686c99d8e0a7a35ac4d311d91ab646484cd11991a8e4418937091624e233cc91b099a247231cc397078518760318e32832718646da81ab09763a2c0318dd702962c840c98c8509a610e44c345ff8bee15965888f50828b03940d5817702fa12ec6bc81450052253421c84c3190914e60e581ba8a5706ac07384b11ccd147e78684c680870c74184851f113e0c24021851f0c3212242418ed312b23d9c008819e8a3f0c2418e80430906147c3ac84d717fe1e4a28fc0430906323c76944f589a213543dd43798b360de478741c5871e071222dc30b0ca214e2021c0430ec9045e00581170e450dee2fb83f8852b08446b88b4a838b325c777804080870c240218ca4837724bc00540438612010c01b81bb038a0a5431c8ed300b6116c3798f5d0cb2187440e8ead008e135441042958086) (q (ReplayFast.packedGroup 6 0x2f5431d41d588360752000c04b00463d9c00d800103d2325c1b384c1077a046c17882530582322a000c0231f22012c000801b04271ecc192415180b604567c88b488003012c0008367077a019603282ab10d101962ea83ab0451000600c84830692012c2d180230a863e4426089030e4e119c1b3821b077a01942ba800105d23ba424084d9022a0544109866304e9084e58e8213163505465cf8213174904565048a2903662a62000c0231f2213042338019069208b4129879d17be04540a88133000209d609b8b4882a3173c0d9804c8097008c0a88f4f1ece0d8c008842100c609d414683c5016e2adc2248a1f04a2068c025428d86c610842ea80a7078909d60318f4f0aae0f1410d80b715a905461ef862307be054419681e900463d9c00d858106c601042108349094e2c5413a861f0c4e0a44146807702e605c415d85c287bf05440118f670036160455784210ca618a42c98e650b990ce6514833913210f2e4c08546864b016c5a441758d42173a0a8c0231ece0d8c210815102ea0754111c5e70e5d07562268061078d05d60118f6706c60f020a8c0231ece0d8c020801103aa130c13a8223077e02dc0a88ab704a60ba40ba42758842130427f8ce307c62462111c1d50986008c7b38363078a01840148fb91cb106ce4c281b3141107560118f6706c6010421081d50982338c11183e30b99088e0118f6707c63992012c34904ea1eb45918bab173e2e645da802515b907567ac802280ab298c52c8a5e8077017c0d7814a80470b5401d8e310076062402a802319460dc4186407396820d545c6402380e607a4111805500e607a413983490076047c172822d00c612ec0ea80431412008c03181890eb2328a117c365073a392a0eac03b03120c920decf4705190156039803b0c3a01cc1e5865317a5008e18085cd16be2afc01180550cba19cc0ea822f037a2db45e38b86879700ec03981e911d620aa1adc58d0b5a3452039c03b00e606241ad43a790221354153408583120f7c04281df02c90d6e36a8ca2864b066465142fb946a2ab430a899e8503010c6ec4073807601cc3118fa105010a9e3878337067225fa14ec0631a2e203c127428199263762039c03b097600ec71880728237094c08d824e810b0bac07487bc80e701cc1388281010a07bc0ef83df02c90a06039882a82cb164463882a70b05021601d82eb01d201cc42080430f7a20aa039ccd100770b540b28bbd08ba02140f4832d050200ec0188b5100e630dc6ec419f89b2377c192413783661e6a039c16508ba2ef404281e9065a00ec02e8349033e282414e8b15026e04cc2858073098d0a762508e9d026e0e9c372809f05f6093a0cfc16508ba2ef404281e905020cb401d805d0086164c0cf8b15053a2a5c28b83ca853b05945de8085065a11740f4803b00ba010c2c9819f162a0d241ad829d02650d6e28a8628853b05945de80850086164c1968e8908ba07a401d805d033e2c546bc8811130a18a428a835a833f128439e4085853a11740cf8165010a3754021429d88ba0a74244435785620d5a14ec1651baa021622e80851c82067e3e284d50ec1066e3f387e116e61f7a042c19b03de0d2422e819f053a0214244c0430f321354758408581a2059422e8085026e19dc7208dd9087216441ed8404810b03440f7816508ba12246ec86d10c5a0212244c45d1c810dbe183848881a3034408c4085810a145409b429d9412010c3ea87f0833f11740cd81f103de072c1a481650942067c1b7829d082e333c39c4417808617341808bb302522c9214ece411411066e1a4816508ba0bac16b8281007601740cd85cf113e094c1278f1b0f3a0a741158b0d078a154420b8fb500860ee61dc87e2882f0c246ec43b98f561f9c3ba8cef0fd1066e22e803b00ba105c17582811d2e0d240b2819b162a0ee409944179bf62f7c12943b9902226145048253049e0a745ef835b809a15a4353419b8076017416b82eb09421fe41b78a971bf62f7c79b416585aa066c0f781df08ba0b643ae882a81570f8c7b540938ec213443eb408582663c5c7c282e9012602140b24057899a2722000cb9f167e2af459180ab00ae000432d8bab0d3a0ee41ad8b9884e3010c420419f81a2067c08c416582ca1e620cdc45d05d60b5416b8281007600c402e819b159e094c12782bb0456105c1388fb510551a9e26a83071359105e12982c10ca61c1c1e383cb082e1a9a383c65309820e9c2a983c508361a9e5e9844c836715a43d0419b80ba3a5c16a83490366094c127829d04561a9c58a8707152e188c2e7824316b62e5459e8bb10a5a066a383c05d04a6130467188188d4f0e9c2a98ab707891a8618e8a088b3326143b58a088aff3e3c23144f187c60d9a22ecf8f08ba0ba4231445d88ba3e3c22f445d85ae0b5417584ad0966117427882c30b322abc1258dcd01c21c1c1ec8c4e89e3194c3148bd30b261f9222ec45d077e1f7412980c31025117616a82eb095a12cc22e82d709e219dc2bf8dbb102a0e6435085f9055608ac35387e4902b0b5c16a824b1e3617a43f2858d0b0915fe27883b705d6126c256845d0966194c314881d102a0b5c04f80a101c208ac1b384850afe399240ec4ad0936092c40cc79d102b320c33f44f185d6117416b84f1012a03841e2824f074208aa278c2eb08ba0b5c16c8813078a) (ReplayFast.packedGroup 6 0x2bc205817f024a06841e886a50cd900861758023003e3d9c00882d905ae000408d871107c6132c270816d1c96189c1518223076e0ed4290401f85aa00040208023003e03940d58f96803f008c7b383a1003e0bac0f8832d00022ef40208023045a154c2ab82ab009a0bac2ab81bf0aa60aac00882d902320d2428081630b821f545b4817d025a02dc2e783e31ed6189c29084ad00ca2af459f8b2315f600842a6401f8742154c2ab82ab003e01366bf8276803f154c2ab82ab004600042e0801f00c234f4052401f8aae008c00085530556007c1e48d3d1619007e174825300820b642ab802301e600045de8553055617045b4854300aa007c2c982c11a7a0bca00fc04f02320d240b182cd156e02d41e28363009a173c00f8065826e1e4a00fcabd174a2e7c5d5801f15b901361a4804d036604ca020c0010082008a02ac0110faa16441ec85131695010663f84df1ece0d946c68f5880030b54000400782b2000e1f184ca8003008c7b3800319c6008c0008003000e016c7c8804106e22d22020c0230002000c003805b1f222d242cb843b1e1d001e2c68c868007000c1b880010006008c003805500820f5c2658b6f098a054c1ce84fe80831d0402d8349073e2ff4020405580460004001874100b628245fe8b6f048a0e742658f95098901063a0830117420f9c23383d700d62e9a01fca5d07fa27ba013c05514aa294a012c1e9032d001e00084848007006c00083490046000c12283610082009c1cf839d004a016c01f800703d20cb47a7811b01322c543c983b7082d001e00d800306c23a5c1cf8023000209141ce802500820d24137806500060d8400d8027073e008c0008245073a009401f804100b62d2404c81cb000d00fe01f80228133046c1db8622807f010419c40278742000a012c0110032006c2c1858b0b2609a404f84ff0e21000e00d8023007e00940138151000607a408d83bd0c45000e011803f02a2188c00d8025007e008c013815117fa000c25f83bd02360ba404d817d098a036c33d40278002154a012c00306cd001e5148a130d66283a002c0950451000e011803f00b60d6400c801b00020d24172822d06c6010409a87490aa62ff4053806100c6046405c83bf004a09cc0f4832d0c3e189c084810102e219fc04f822b030600140038099004e075c00181da804f19c433a869d0d2a33cc2b985db1739001e5d08b9b175a2d7c5b6840d004e001a002c1b5013214b45c8800516c906d65cd852d16bd060e5dc8b9f16ba00145b54109930a0a9c13683cb0a46113c3098a2914260db430185a90aba123205cc36307820f74226402586c600042a980a7005200fc00d826f00c2008c008834907ba00940df824705d20abc0be8183016500961a481350e92006c01f826f00460d8c02083cd0002154c5fe80a700c60efc0da83dd005202e40128b9b17222b645c98b9917022d5c2ed854504f223fa05cc34900cb11e4506847e804b00a400d826f003204641a4822d00ca092c115809f09fe02e4012852d169a0d54599406580520d6400d82250f3a02e4032852d16be02665a38b5901320422032c795170a01945658770836b2614153826d0796148c22786130d861b3c5148ddd06d9029e1e284151a16029c114413580460d8c0208325007f004400c801b00020f8c2c1858b0c4e164c134809f01461c4427f8c530022000400c83e30b06164c2c58399003609a4051809f00460254044871109fe156c1b38369014e3c6c5bc83491f221a041258251107a072c05c803f0f4a06d4249819b026a1772032cadd17560fbc5cc400180463d9c0008023048a0e7c032424586ca3d9a121ca5d13de1d1447942139ece012e62e86b08003012c109802305a20002109c2230045012e011800107ae3d9a000c00119c6012a032c4c50996109c523404b80021d2402580231f22088c01c83910036090c0f482450b9a01941de86250c4e084a122c1e90c3e155c31382ab1ed609da121c0010e92008c7c8804b044600e41c8801b05d6188c30f83bd0c4e046c12782530556090c160824504ef193c26242458a661624141824502da132a122c15302f1090e7b58e3f0599084e72580a305dd062604a80970ba9026e6c98bd70989000601180011e9e026c0318ef71c26068c55b8ea11b89026e01180011e9e012c16b809b0f66016c25a8b488137008c0008f4f0136018c148409b8046000403184b509520c9401180e51e9e062404d8cf10165026e03281430aae086c2e081a88003026c0f482d700020b0c5578f290d5100060118001191e026c16c8c7304860cb40f4834900960374109824b05560a2c0b98b38842709145ee84c481bb0f2428f82528137008c0008c8f0096026c06e81df042507561a482f117162b6c13b8b8281bb0754000809b00960f1c1dd80290bd203721e3c0230096088a146c5491ef1088e1b38f6683ab000404d82230791026e0118001191e012c148805d005201840ea836907760eac06e81cb03e206fc1c8828d007f0d2401f809b04eb2e8c5d48bb118822b6a04dc59904e900fe0118c8f06921c9c01f809b132103760118c8f05d60374639824305e2092c1cc8acc87570a8416642f186921eb45d18ba915b60fa439d41d583aa0f02148c023078e0f2401a841b156e113412980c105d205f2146c1b5169109d64c28a090a6a))) (q (ReplayFast.packedGroup 6 0x23e2059c8af09a21fda047ca7d14f6023c53b4061917e22f442d888d0a6e2ae2020c001003f010c3b6400580021db43b2800185aa0b4c0308001003e001441680610002001400f804101d202cc0f48ca3075204f427d84fd022902ce002801f0002040c030804105d21ca414e80c31a2d0106030801f00823d0c3a1801f1e860014394810f1b8a3a02030c001000a125400f4041865a000400f80051dbe083463a864b0de21e7416c81910752154461d824a803f007c30f86470341007e0d082d3000a03bc07a81451ece006c00c80110606056c00f81e91e9e05d40c284c1090a0e8413d85c901ba0184052401f828a3d9c00c815b023a0014008801f01ca018c2428a930286172c2e480b302de3f5a00fc041000a05147b380f51d62134c549801e82eb16fc2c9812e828b0104077884101eb3e442bf804101de03d465186d5106903be16980ee822b3c7468b40ef8002192c2718b1717f2190a002c1a1145a0b54002405b88621012002c1a1022a016c002817505d603bc16b814482eb045402d800503be07bc0a24005800a06820b3c3d70996131411e81711e4a1012002c1bf00b604540ba80051e9e087a002c2d30082045402d81bf000a0394758834f099a272418387d6800b010408a805b1d5e05d40df88bb05d6072c0428093000a065c2668166832f133453f416794f622945334005832e059c002409393de024c52b417580b60454553821303d23d3c0ba41bf822a206c02dc05b034106d61ed816480b70454757805a812723cc5288a6114ba0adc2ae872c80b7016c08a86e70082034c420405b85a601040da80930f2e0c1c02d41b5822a192c21c84e3154e30fc7898dfb0ba2191208ac2d5022906ce269899e835b1de438b4115822a06820b9c2ad0261045651681ad008204540b941ad85a602140b9c17303430b4c0004005950e2a2454280051cd5066e25d85f4800b0014543419793a22a1c4fd869f11f9060e278801c82e728b40208835008215b46ec416d84563ecc2ff411b86d232da07cc64919b9021632588d1162d01061698001008601042df823702d9010604282d303d20b5c0b9808503d20b5c196816d05a6010c2c981830082046c0158d810eee03e41ec83770506101a0c1c08505a6010c2c9800118b607a40bac24d0106002c39182bb04be05d415e83d902ff0dc42fe4175937605f2064c01d019211ea020c08505a6010c0f4824b178e01020b6c08505a60004021859302da316c0f48c97132905b604282d300860cb416a816d01d21e2c651416d82da158a0b9c063023505b604282d30086164c62d800082b713e47844151830216ea09bc4d909b904d61a28dec8267012c00e413198263cac263412f990e0072096cf1b013904a610c824e824f0da417a408585a60212090c1210a610496304860714d1048635e86f30c3604663038609063a1f2a084c5230a9d04062138e4a81e714cc2aa40e188562f9a068c5a91d05031e25288488173177c05bc42b0589026e75d84e30e160d0c0f0408585aa000404d8043010a138c7908f670036004438840af8c721002042c0010136021404d800100862a9c649409b80860b5404d80af0426265205ac5bf0aaa16fc1cc846d0b0a319472640af81361fba053c0691791026e7c88cd102b502660cc82d701c215fa042c4ad1b5501ae1ed8d391c6901a612a8ed880cb165c21d871a80b713444e4405583760da47be404d8b4608da020c5931e8900a63ce8e8680473be4590402199ea08ec2c4401f90161eda002c9fb04ae23f2000c2d50002007c660802103e207a40008023003e11dc02080d11baa3c640f7834900b619445de84451f22282402a8005005202cc7b3814f0f2601340df82470bf2168c032851909860dbc0ea40658692282402683bd076e0d9c1e6806500d23de4035870d150d01ae504824308aa0dac2918a3713d623bc17d8d5e80d3048458c406595e22bbc579828d15f501560118001003e375402d8bbd1412111401081e908ee010406883490ca215040148f67074212142ab85a30b6e06fc654804d09b21eac3f187e90ffa1dd2014c2e90043008c000801f1baa0bac16b873f1982008475b811b005201540b684cb098e0d941b1850b1535015622286511872359c69382a3076e130c1b340299ece008a010c4450a8200846b384e109ca00960528ded0c4100862228541034a06b47b38c690909007e16a80231ece0004011889100360084012832d04de008c02d8001177a28241a4801f0b9a0c0457e801900aa0ee408c812116490096011802100b600045de8a091f22006c1a4801f01ca015458a80651af200943c9805b060217345928417005204941df83bd16822ee45d68b9b02e628ac1f78ade80cb016c5de8a0906920c042e68b15164a14040b1826f0772105c0148125077e0edc5a08bad174205b4285840d165e2edc063847100d1015600080110e490136331812e80532c940938abe8043007c00080231ece00440108f4f01ca3b540d58085000a05f2010c001177a008c00f8f670002004401083e305ae0b6438881f105d2072c020811906b215d41a481631f2205d402680290ade04c40cd4029803e008c7b3801103d21f5417481f1000200140be850b0a1e09d2002c289011200a4002404d95ca2bd40268af90ade04a40cd404d8a0214242858af715da) (q (ReplayFast.packedGroup 6 0xa06031828105b63b5c60a8248851300046e8806305023b5c5b18248843f0c4c10f40dd862603740224285862635aa141c001027902ee18980ba850300046ad82df160509ee18986a280fb185c00086191612133c038403d80fa07ac02e838501e200f213cccf708bd09de1898e6084eb018c21b420396960f640418591001613cc101827180fe355a12dc00104222d2c1ea8201034a096a100c08319da08040bc426f80fe301a12dcb691e3a096c690421780021c6410b8252800f001c025426d8b220f6c27084e5080a01e46c780a4820304042c142178e321bbc10b8250849b00145fd40cb8106164408b8723001633b40bc825b04be35d406582cf080a351420442478b2232fc1ed8f6a848717f41ec84f282ef3c8438840b78b4e338422d80b70e0105560aa80d702ed08be27b8f3084570e84117420d87fe38a2100c0cb1dd9063648c8c111afe2d2a09fc195031a3f32059c01b1b4100de29480b3040215a401b8001027e08ac5e24037840200dc2af856901661864545820d062d080605982470402090c30c800509dd091e30c8201048600147b780b30086080455382438c32221c0008138842712c40768cde840318ac059824700860fdc07f86190002375c7ad80010c32375c02182470166333c1008213090e34a4376830904862312123c0b300860f6c1238d7b098a120c26c804d1531091e30c824700021fb426a80e8848f010c31580b30c32375c2668d83199e080424383a7046109162418bfe84871ae426a87ff041e1164782423389b23852118c04d180908ae021820d8b5a08da07fcbff095a083203dc3db0b2235042658ca1031e08ac202807b014a16cc07f422b8b2217ac07f8442844b194436842238b460b1210fc941090e253a109c3db1e0d08361ed859118c20df42628cbd031e1d7a105c3091d3106661898e2081d7066418980eb006a3882075c0eb03330b4c05940eb81d602cc017861910be2c24400813d09620cf4389845f06d2018c0f88ef30df6085412482b1062624d4496893105ea16a438e41359a2e359463d813481d703ac40084cf09ae000418d87f2832306040c8863f0c8213b4729416b8b1a05aa075c0b305a602cc30c80eb027a135c64484b105b601d2075c0b305b602cc30c813d09ae066464482dd01d5081e16e8ef281670c6c10380b3040e186426b87ec840f0c4c30c80011816261a100c3130612242a0f8c21d1d8902b652d846b015907be03184bb0e6d07a625d84248147163c05141b583a208ca051c0a31b1d065e42f8dca817724b41b5893c810b39fc45a821d1c8a093c05d83aa806b00d429e40718626398a01ac3830a7a349401a807103ad00d6038803506ea0e1c0ed8483032e01c404281ab036a07a408e41b580c6226c76d824e811f134c68d403580e2076c25d81970356047c0da804f02c6023c29d8627006a081c78f8b3883d3212c6f741b580e2076c0278197097606d45938e8483c30c4c49e41df9ae213120edc61903a9075e1898e4883ab346c0e2c4d31611019e1a182191dad00d629083bb006a2d845c48ae104f2019a0dfc4e3158506d60d587470a3906260c48a1c832f3d840cb41a1918e24c4068892c832f01c409e4189943238ec4f4417f8626123a0bac4d5191105460a8820c82df192c30584e9165a0f3a0a1c6090c0e29c209ec313100504766d2848710c501d66bd846108be0d8c03a41158ace0c5440140f9928a250449b8e93127103761ed82371c96109c26240b587b608dc72581890836308a055c533025d024e314817d0356194a038c2d300e1023e0278036810b013c021407185b20b5c0218bdb1f5d018642c84cd10ad01061d88536805b19dc6008a9e803f192464c400585a60b5400f8005065e0182002c071005a3abc0008061003e0394002814319da045c0f181f515260072002c071003e03946d18061005a000400280ab0402047402080e500021bfc7778d491ce601fc1d283b3080610247eb84c30c4e172c31f4041947a1bfa00fc001003e0102030c071005a3abc000806101063c8c04280e519da045c0f181f5003a022e1eb817e810b05d4030c07100820394042802d1d5e000404581cb0156045436480430ac203740308093099a023a055c07106f600b2045c0711daa01060208085805a01c43688fbd009600040558e7b154a0a1401c81d8805b02d40168085011500160388ed5000900b60b7802c816b01c430b8004805b0214016813d0117010c5a4402d832e04f403880f9010a001405a8001059603dc76a808b005a1bfa042c08500e1065e05580708323171c2e280a482eb05bc020401f803e05be03885930c5213cc00d801900221c4431b812e828b133c3a840ab8b1e02ac1fc40dd911a239c50389ff01ba28120a1c01909e504f60818070822b01c43258968805b00b4118410380020712077c30513b102ce184887480e301c402180b3108202cc03881030c962f4c14040b3822a03bc05983051392134441140b3800202ca077c0ef022b01c40214099961a1482038c1030b26316c04c8841020602642c98070821f004463c41038206043c06986d5053e09c2087c10305ae06d2081c0d30fca034c04c882a81eb0e5c1e040ef80023a9c3b640e9863637a206ec2b50b4a178436c86db0d9a1aec7d1820b1319030e26b899e80c30184460408f811e) (ReplayFast.packedGroup 6 0x1be407540ad85a6076c0d080ad10c60474068803d005e369430483130636215430d86f30cb2186425d84391e5e0e4c438886d09aa3a0c3f585a70aee09b433740d1815a076c6df40af887212ec05783c30c4e104c1cb84410a32100c0878e10816b16441ed8be7085e392a056c0ad1e5e085c0a1802f03b609ec30d86ed0d7202b418981a1051a072c05a85970876192409a8d9709f22bfa05ac217028600bc0ed827b0c361bcc32c86ed0626068401e80b501a2011426689f1119a011c4ad40d1805e00f40ed8217062609ec0a1861b0dda1ae414681a104960da40e5859100c60f6c0ec80d1042a0b6c0b240d18e32092205ac6b9062607844648ee705ea011c5e5836901c20112056c313042e018c0ed81a1007a00bc0f784bb08721bec05a821f107e254c29180ad0d723df41b48457015e232431388390db902b62d486d9015a3a0c46540b5807a10e425d8313005e14a414f86ed0de61bac35c8659179a034405a804509aa2b246968369015e189c209851906ba04dc32b40b5887216441ed80b5020215da068c31303c2289c46480d11dcd07be01781db04f60a7c3758bcd0626085c0d0803d03de088402284cd13e20a144af83f50b56381c6834221805e076c10b831304f60a7c37681a104960da4110843b17cd07be13d829f0dd62f34189893712720a1410781ee844306840ed8063042e00bc01e831304f60a7c37686b9051a072c127821904960da42c883db17ce10bc2ea82db04410a3667289f084971ae417a89f0842f0c4c0318f57056207c40e5821d03b600f4017821705b632340228f2f04f619e475a872d0c12232a10bc03d043a07c40e5806303b606840178529042e088e0318f5709d608740f884bb087206ec1c98e130ea60e942aa81c11db2174a10bc52904f60a7c37686b9159214d402283690b223db410b81d880a3165c21f865100a231241118044841f32fc1fa41ef8626133433c85ed144d07a630d86ed0d72389c107804483b7391c0d0c2d3040e068409e41bb83d2018c72b8f57088e13ac16641a1840e06ec0178def007a14a403181a11bea07c410e8f731cae3d5c55b8554834306ac25d86611ec60c4c42185230342087c4a985a903b6115c46489370dba3a0c2358fa90db5076e2d482f51a321adc2158bcd1f5a15da0d0c843053e1bb437986b90cb20bd414684d3034224d20ddc2d303ad024677086fb034e06bc04881ee829335cc02241218356039c3558436817731b4202407d852a17ac3a0403d85a602ec03e803d0c321d8c0178e89094220a40908d1b0292167c21c88491b3a1354644808304b6336c38a41498176076c090c07d007a126457582c880fb02ec0388119017601c405d8619007a015663084cf161100f630c80bb0ec6015403e8df5007a346c2698b09056a30f202ac0bb00fa18643b1802f1d1200f468d805502e900f6090807d0c3202ec3b18cb7007a0b22090c07d017618646448f551c9d01f605d8121017601c430c876300fa03d46fa847280fb02ec03e812180e204662668d1a80fb02ec13b86190ec601f41618d91005e09dc69886f30d8a1bb435c8523023218643b1852f02420da40e5824b04a6082422f854f077e383a03ec0bb00e236440178d310de6196437686b90a4618643b18829178214bc0e5836900fa06ec07ac4d1191101f603e80ea817703d43ed80ba81eb052407a88630c1202ec017861909760a8c15a8bff023a369430d844f057a1bb2151c0f50c32065c26982071b49052607a86191ade05247238fd082930a8c07ac0bb01bb0b7c6fa8df303e102ee05d833d01761cfc07a80bb01ba06ac25d8149010610e4141c1791976130c5a541498c32065c26986171b4903d605d80dd035612ec031814b021a03d4586810b835a32ea07ac2190576094206ec10b028602ec01784bb029210e47aa811d1e5e03d41b480dc81eb03d462841498c32065c26b8d6881bb389c2cf80dc821702ec14184bb00c610e415a830d035a1c5c1b88149049e08540858b0082930a0c05d84390976018c0d6830d06e237cc085c10b17ee0522141c0eb03ba3bcc141410980c606b438b8cfb1c2502ee30c80bb02122fc47ec80bb053a042605d81090556318415342ab8a5237bc075849f05550a2e25486af1ba20a2468b80fb81f637c2084c0bb050a318407581dd08e902ee05d8dbf0c2e02ec30c8d6f09a235a205dc143005e0b0413d82c505160b0c05d800b03960b3c161827b013a0a7c37986eb0d8a2f3408440bb85160b0c160827b028600bc05d8d1703960b3e75a8714817700bc14582c3013a0b0413d829f0dda1ae468b81cb0a6a339405d428b858a0b04017828b03ad0b16160828482130b0c04e814300c610ec12885f90412168c08489710c5e136465042c18c2e391c40042bd987a1b8c1d083710a4a0d9c1ec866e856b02041c08b50855704440598a3d18790a9e45683151ad50a8e1698619032e133c6b74059894a044423d84e900b102e62d380b8853f0c4c6ae40a1813e02842eb429d9ab6038c254811108f9015630c81431a3620a46c8817f09a6186c291812116121bb437981cb0d72196402a429192b613344a0428b828609ec30d86ed0de61ae432c831313e20a2c67282f5099a072c1b481bb12b50a364928941128a0fb467f40ad8d821c04056428b928224f4672853905e9)))) (q (q (ReplayFast.packedGroup 6 0x2c343258191012e025401e80010026067c2718ca902e9034e01e8001002603140cf80550002134c26a8b09191210e41368ca0817f031402a80d3027e06040548eff1f9e2c340528f57017e30fa09fc03d0002004c0d3821d0cd236742d382db023300f4000801315ce05c46ce860f034e0b740cf806506660a9434d82570342134c26a8b091912348460a8aa3027d034e16d803d0002004c062819f00aa000426984d5161232241ed843904b60462062c001002601540628f551611031602a801300020b7426b8c89095a1d5c13c406585be0bf40678f83098d017610e80c505fa1bdc0694055807a0004009805502c9009639580011ef6056c37c802480ab00f4000801300ba04a4032805482e3254418887cc81ff16ac3068ae7066e341c34d80f1835a1c02032c03d0002004c6e484cf16123abc0098001007a37242678b09199a13446448d9d189e019407f83cd02e2069c11984c680ab03c401e8001002601546e440f185b603c2094c7e1062225ba078c05d007a00040098dc90a52133c2688b0919120df46668bff01e2037c0de815b05ba00741eb85fd09961be46a18403077e04a461341bd9b92133c58480fb0cd2194c6ce80ff17a62a540d3854b037903ee33480fb0aba0c443f041bd95ce0cdc6708db90d361c0448081ad86421a345f741a79b32011202ec03d0002004c02e816483431dd418888d280bb37d461e821d00ba0e1470e824e833f3a8c3e241659e7e0c4409bc95d021313344a140db887212ec0b2401385b6004a063c6b70d722f3436c816e808f0fd41368cba8027004c103852901ba011c06380c98df6192c25d8063021a04245868435088e0d0c10c81910c820d7c12840478a52081c00980dd19d200f403d804701b61bec25d84d509a604dc21c830d06d203242278ac102ca213c29188530ff505960d58083050504de51c8a3b143628cc4f58a95089e148c2fd8e3a81b71bec5328a5714c227bc7818a950a4616a42ae8d1301b60da41f6830d142901ee4258136808f018c00086fb00f612ec269804708721c5c0d68f3081f725e42ae896e808f23bc51c8a3b146624cc02389ea80f701ec4a140dd800203740f881bb0eaa07dc11140db8a5e1adc5e6868b033e18ca064ca6d13e629bc53581a11c7501ee5328a5714c223cc4f78047866e3822009c01319c6081c01e8b491082165c21d826f1ac230f201fc07b0da1004e718803f06d20594103804705ba2804254810f0b0e0a2407d80db05ba043c0008d5b002612a45008d17196607ac5df80c881b7000416e810f0952044429482050515011e1038165007e06f41b4803d034e011c06d84cd14f6148c2ae8841010617f410881d9079a10ac53e85a507f5036e1b4803d147e295c2ae8a491082020c10880db03b210ac36b8f9f14b9011e000820702ca06f40d3803d008e07244ae8a7b14ce23e4291844f0c26074465341c9807a081c0b281bd034e1334023c001128623cc52b81d1008e2f020dece3105be081c01e806301ba3d5c0f88df509d62f7c5588841053205f201fce31007d05be2d4816e834320247be403f82ca081c01e81bd007e072401e84cd14f6148c2ae8f7d0d6e2f340d08a67089e184c3fd41c994ae3df4023c6b70d7e1ae434186d9149200044a18841008e23cc06d829d147d036e363868b179a3a4c53282db13de08bc0ad8f1d1a4209541948e6b029e32f452e40478aba074415b804704fa3a0c52e82550b4633e201fc063000203747ab81f105621e742758bdf059a072c3ed8c27007e2104266820f12ba23e44fc80db0e421c7c53e40db899a299c54080db0c1e32843428a7c807f29243ed81f10396018c7ab84eb05622104107823b039214142818b351db200fa0e4c8f303921c8401f8a5d04fa3a9468141c993de28fc5248a65069a036c26d83371ea62e5c1d78bae837b081c0d3c03d0a55068653d8fab19623eb4540416f86a234ca0b2c207007a38c45a44145828a1ad4478410d821a1e3a0a1c06302863bca0a3c2dd1955050e0ee8e90826b07240de40f59e7a1dfa079c3690169034e10e80f2815b2b44458405191f6133447a403d85a602b4028803d0c32322426b84d51612318468d403d815a18640288c8901ea135c26a8b091a36034c1228313015a0c743c08609005e18640288c8909aa346c26b8b09007a1dbc07a80ff023607a208cc2dd02c9014607a80ad007a0c4c18e876f0232346c028861909a62c246678ecd18fe36bc38a8ae7079a053c29282570afa1b4c4db8693064e3672028cd1b007a0c4c18e876f005e18640bf87810c12134c30d8b090dda1bcc32c80511b3a060438581bf0b463a0c4144051863a0c4c017813506260cdc60282310e2a21f42d5882900a2364208cc0f5095a32dc3ab82c881eb02b40388119015a03d4038861900a903d6056814300e2186407a4143815a01c408c80ad0c3201c4189831d007a1dbc13b802f0f02182430d86ed099e2c24366845105b6091c573871503d23ad412b81d3028d04d616d877a823b06440b740ad85a602b419e811d0c3235bc294803d015a03447e8811d8a5200f405680d1023a04d406381378222129401d8a01034e0a0410c80a509ce0e8c1e74135823a14a401e80ad01a20a1208ec29d0159043e0888d5b0952035c0718cad003903864af84cd128903466308bf105a6) (q (ReplayFast.packedGroup 6 0x2405c8d6f0ec6004c6a6806710c6122c01786090c361bcc32c80df071e10b40cb40678952019c1a5803480cf0dfc2cd84a9069614fa016c0090172004c6408d6f0ec600b426680b1181100b60548840801302d4016800900e2041407d402d801202d40098ec2804b034441740098012307406280090f0e02d400984d1099a3f4c0128ebe8013002407c8009018a02d40098f3b119e031c16e811100ce28042548d5b021e0b6c248826917be08140168acc801302e405a8009099e03ac07dc1d70b3639ba075c105070632e45844009816a004c79d88cf01d6002406c40eb80263f2479d802f024a0c4c4a482b70916186c37986591c3224ac07f80d9899a3afa068ce4713e9031606280eb01b203443a740eb818a03ac07cc0b5099a3d7468d829d050903ae06280b901b203ac6ce810501c103ae06c80b5018a15c401784cd099e03444bb81491c6e24dc71c892681b30c4c05a40d186fe0e0c72440c5816a004c79d80c505ba044406884a9021e081414580ea818b004c09d802f0626252424584db0dfa0cdc16d891e801312d40318df503e23d5c2758bdf0012053205ac0b50172004c53b8dc9020a36245a4400d8b2a12f40068019187902d605a80b90026031460e8966818b02d405c80c501f2041406c40f98e9e0e0c0b240b581f215c407c80b901f604141ca82db099a2d2453088f314ae297405a89ee81ff12d40a340fb81f202e42678b091c72059207cc0b90026259c6d884cf099a28bc7238a5081e70c4c69f40df86363c0206cc0d91691031626784cd09a202e400980c481b30e342fb8c3c810b021410e81f30e99031e0098f3b01a23afa062c84d14a228bc1888e9f0fbd02e6718806b0c3e189c73740b59ea20adc0e58ab880d7004c721806b099a37fa02ec01300ba01ae4aa83110f9d0176268880706222932020c8f9099a23ca009c2d3002500f62c983e3020205da009c013018a3cbc0354013818a01ac02e8013007a010405a80b901b6065c5be8e8c817321bc7b189150a5233ac0ff80b911a502d602e803d00822034035820709aa250a020c0c500d60174009803d018e02d406f8040808f036460440418a5207fc0698c0901b23d8c16581cf0082369c0d58b3106a62d3425d8439088232ec5a781950bb62d5402386de816b0174009803d018a031c03580b501bf2df460480db01b3134c0cb40b580ba004c01e80c500d63d8c29480b481a73a7c09040c7807a004c02e8db3018e01ac01e801300ba36cc72380cf89ae065a063c4d51811031601e805d00d603144ae8847099e24cc74f8108818b01740098d6f007a0314009805d1ade031c03584cf1d3e065a063c05d002600f46b784d11b6503162668c08817f22bc26688a0817307341658b52816b07fc0e782cb00822d4a054ce47106901ae02e80130ec501765de82d31c6201ac009805c80d701ac311409b9aee3e741fd40798e46002c1b4829b1aea0842035c4bf0c46133400984b300f20c3c035407980f2218204bc42b19f901e6188876680d70c643bf40658b2201aa02ec05d06320c3c3c1405d8ed20c44432405b85ce250a02acd210106002c2fe81c102f607ac06c4053870201fc0ec401380aa2ff402a8a2d00aa2ef402a8ce300b602d4062861f0c4e004c00080c700a6019403c80a900ba15743068311008a392405b82db1c0d0196266809b012e0194188855d099a03e40228e8f0e021c1432c80b880a7014c05f40c7862235aa029c0cf0002062c16f80531c1903167218054816b0154671805b0026188c25980b5144902fe10e82db05fa05cc2aa40b5800203d405a87bb0fb21f2422787d30a4a169c3e4860f017e17ec31840bf866e0b6c3d440b589ea133426787c70f721f043ad87af09b6169c30785250c5e34ac38083cd0d721b342bc8255016a340c1b485fd002a1dcc6a587a6816b072c0e887230ee502862318dad01be00741eb8167098a132c11e820d1e4a100a02dc055145a01545fe805a812f0c444a0405b80aa2ef404b805519c6004c000805b014202d405f80c5099a15742698311018e24a40798f7c818b133403c40bf899a02a2050c0b50ab2157405f84d3099a02843d840bf899a1f6205ac4cd00b902a6188895a812f01545de805519c6004c000805b0c4612cc032809701360c444a08e490aba028606381270169026e1888944812f1eec3dc87c30f8e136c2ae80c71462133c17a842b19921eba03cc31112bd01963df8311127901763e8895680b7338c10e86230aae0b7c16d8df5076e3d5c1278df30f3a017202ac05500b626dc02d803d0002004c062819f00aa004c0008d9d007a01940d38fc7025213546448ecd01fd0196000801309a6333c584405b80aa025c328805b03021e1c7bb8ded014a112c0b581810ca206fc370816080b700f4000801300ca025c062805500f23a240cf84450ca2134c26a8b091912165c624826f0cbe1ba4050842109c2132402d8d471acd01e601e801300aa0004062819f012e1634328800109a613545848c89087e0f6c20280791a2a197c2d84065812e0154032818101523bfc2da880480cb004c04b821d00ca15542dc82db0261025e0628055017e025c04d803d0002004c33480fb05b600f400080130252069c2d28d9d15ce034c104811881a72c3c36287051c75025e062805501a6192c0c08191012a) (ReplayFast.packedGroup 6 0x146da405b8012256202cc009006d015e0048e68808f002418b403f80ae26ba01dc0a1007e278c2d78cbf131a058c1ed803f13c625d44ec89e71f6e18344e885231ada00ec46f806b00de245c02389af098a1a24381404780ae00fc11289e2807f36244e8807b104600fc65f80470c96138c02c404780f6208c65f8046807f00fc4e484cd06fa26ba01fc07b10460f6c2fe82468077208c0418597007600fc1ed80ba807f10ec101403b9046020c16182611a42263439a825513ce35b4191803b007e1a4c4e489bd0e1217b201dc8231ec600ea023c5d91ada279c4c6805d008e136402d8653194200bc5e988de808f011c11a863504aa1c04384868d0d2e2fbc0a78ed9005e237c0418d2106ae05e202ec99f011e133c4e48b7d007700ec3b6402f93be00bc4cf809113a2352c03786cf099e1a6403389c8805f00bc4e4805d099a26ba02ec02f1392277c0388c6113a226f46a58c0d12c500be02e89af005e028603d882280bb277c2d3831f04e6134c26a899f1046017402d409998fa028c11d4091899e2724269896d135d023e26989ae810b134c7c889ae80f7135426889af1eaa2722038c37f0c56318465b89c909a2208c05081c303c901ae1398103135e01ac12a825713be3b640d9406b8002256476a81cb000a279c19b888500e239d403589e319aa2742038c67d0d160c8a035c06f04fa09fc5e182b300da278c4428001122e0c8c34786931caa1a64384807113be01ec4ec8d0700d6168c1f88237133d01ee4ba83db06b6185c4c840718d221b2c347869900de06d46488d03133e0f341b48eb880df07440e6891700022212035c1d118d5019e5718d03023626ba02ec57511be138c4f3805d0e021b343468067135e134c4cf806b131a0fd44e8859b0a1a0de46868c2c80d71a3412b8e7080cf15d4033898d182e095c0a7857b079a132a033c02f02b2064c65b405d89b2137c6a7862e80b333044f180591942277a02cc05913ce10e40028c331cd101664c6804700b21c045e986cd1a96237a02dc98d008e016c3808059047e277c6678d4e80b71a346ef8bee80b301644c68ab5047e18d426c8d3a80b33b346a7862f09b232ba023c5a30b4e08dc4ef402f805e011c2088e68808f039c0d5817c805f00bc0fe87a280770004734402f8106047c0818e68805b21cc4474025945a0012006c22b030500261698009017a003200bc3f30995004e03781f90039003600680131a9a005c00680131901005e00680131c621e12007ce471de6003c0e18134801b00246b18013001a0094674802d005e005c01d84d3125500ee0098ce9005e134c517402d801a050c0044025804a005c016402f9d7e2942016c01305ed009600686170049005e0068009002638c400b830d06fa036c1f280471fa5005e0068e310026009474f801701b2004c0068e31004a005c74f8878804b00340098024802f3b0c53b400d801200345de801703da25b46be80351612134c0cf4017801a2ef40098be2801b0024016859d001a04ac6be8016805b004c0358be2804f191c5e9400d8012003402e8239070620aa006c0091afa0172004c013001a00b4013800900ce3532004c02d004e044400484a505ba00ec23a802f02a201ea017c009004e00b416e84750222129401d805900f6192c08e4027801a009c0098d4d005a00bc42f805b016222a202dc00d004e00bc0168115002604146a6402f801a009c0098d891a99009e01680090122016c01680090976018c086800d005e01c42b8896d019202140d5889b029612f4313858f0826147404c842b09b2086416d82f904a20ac4047821f0bca1b5c5e68027090e134c0c44027944e009c14b408f968a0d4c5d84085801a0024038805b12da04f2038c05b005a00240068013125601c413a84d31d7d01c600680130331016e016800900b60e041b88c3c80b7018c0dd80ae808f135475f402d801a002401680131e7618644b6891303a900b6006800900263cec023802d0ca216545e784a1088a31dc68a402d801a18643b180131e76011c0428d91001220a40168b0912da023a016c00d0c323674017802d1a521bac5e686f30cb205ba023c00d00263cec0048049001a18646ce802f0012004c79d80471a521bac5e686f30cb21d8c414857102de3642023c96d02fd00b600680131e7618643b1800909060e2402d817e801b02a4006800900e233a40168121008d00b66c4802c80e300340388008815300b4004800d00e233a46c480cf1ba501c65de8762805b002400680130f0a33a4640400d801a00244db800d001200b45de896d00f6067c0e2805b8942044a006c02d001a00b42b880b90012032405c80b5001200b45de84970cd600240168bbd017202d40548bbd092e018c25d810d035606740a684bd01aa189c2c7841301320c0421584470432349c128824f029e056415881cb00e2178c36c868709a6016a05cc009005a2ef405a819f1b12071205ac02d12da0022016c009002600b4251896712ca36c2016c013001200b405a80b912ce29446d8806301ba004c6d884bb09a628bc21c810a81732ef400440b5801200b4009822712ce09d46d8402d8012004c5de802d109902a66c48dd880e327ac51988ef02d228da016c4d509ae29447aa8a2e8013004c004802d1a9a01c471e8fb703ad01c6004802d017235bc0798fd1005a))) (q (ReplayFast.packedGroup 6 0x1a024c61f00cd00be6f680668053016c017815d00522f4462a84cb02be165c02487b51be5012670b8048805300bc2cb8433005202046b08c2c80b700bc01480810996057c0ae859704ba096400e84431ac100be2cb86291c2e00bc161804985aa019a017c2e307ae385c2cb802f038637cc00e81f500cd00be149879f0102097400e402982ba165c20280bb0152110a005c5a70b3e002a002c009122e00a44e882d5001226346bc88df000a279c02d8065009600bc4f1804900c1019616c856480b700246bc899f00b626bc08184d71045016e00481b28053002448b805b0f46019446f80090052208c06180090052208c3a584d5135d00a60048069005233144e4806d0e96001a036c009099e267a014c0690052267c26984cf135e3a9c4e440698b3e02144cf40658a5200243d1827300120184032882300673b540d580330dfd019600484d709aa267c10989ae80c300244e4800709a2040c411405b823e0132027c04d1c86013a02bc49d0c45013e027800680a31864026404f977a013602d8056806b380401a403f8c3200e60048a8a805b009c1ed8591080a2d2c032807f0266099476c40298dea093200bc21b08d1002e292808319b610ac04d40078016001c18282ff19c600a2005c0b1001609cc00b8015000e00b418282ff005219e41488045066a095c03c8a2d01c100b600082e50162002c1398017002a001c182805100c200a43fa833504ae01e451680ac8053001c1768017008604dc00080be802f005c2c880290b5e00b40038309060e0bfc09b84ab01e900b63148647049900a600b800b04e602c4009800700720004016800700520bfc07040398072001c18280508073001c0148305015900a60038017004301340344007802e002c13980b10012004c01c809710a20adc014807b0002269416580070b4215ac0e6840f00da3064046859107b61cc401080af06920cdc5a6400781620024014807b012e005c00582730b36315c1268647007e001c1fc403f801202c400b800b04e6004c01c80af066e0d2404b802900f600041658851056e306412b85a716f62f645c640298012025c42880b1002e002c139801300720c4c01f80290b4228b402780af18320cdc03e402980120c3c4d28313007e02c400b800b04e6004c01c809710a20adc0e8806d011a28b430f80af0692189c19b802900fa3062014c3db083a008467a8ed9169a0e64014406d8016002404b8851056e02c400b8273002600e45e0855d0a462ae435c8c0f18321b64036859107b63bf42f240978012005c04b89a51c2e0c6c01f40978012000403d80170b2e0c4c66b803e811b00244d484cd1385013e046804e802f005c07b80971c920b4c1828990812f002417f8990811b0f6c04c407d84ae01e203dc90d099a242203cc5a706463af434986010e123382030c8ab099a2272028c88b099a222201cc97f099a260a005c0090072002c4ca8b488073002c01c84cd0012375c0308039099a002c0048051135d018601c84cd001601060048dd7000203a201cc00b0082167c058800900c2010c6c182430072093428384f30036006403e4061807e0bfc09b805180020c1405f404180160144020800506261ab2028c00b00820514028806109b202e41768ca10085018600580410c0a02c40a28013016a0cdc31987010d1a00241c580a70085015619b85ab0a4e341c0788ebc8017002402a800b000202f435640558016018400483050715009e0ab8cbc802732fc00a400b818a02c40058055004e01e40628027016201542cf8013001601ec059808d012e00747d282710066054c0608e31036d025e00580b100aa070c03dc0cb030901e600981591e96045c0598fa5185900b617f8678804f02c402a8013001601e4013802d099a0c1444c402d80260c14453402780f202c402a802705a60b54009800b01921fd401680b7099a222c4588611012e22ac29285a719c201ec38082550d721b8c39184531f3102de0588055004e0b4c16a800b019200b43fa80790b3e004c45188890c22025c063889d0b4e02dc03d855d04aa11943918d2104821552064c30500f1025e0418f230b3e032c03481f503c6168c0974079816201541698013001621444d285a101620154169800b057215ac04b80791831025e04180cb07b607640e58b4b06d2025a03cc0b100aa009c005852500f21ae436c85e10b4e0b4c057c9b1099a272a03cc5310a5e072c03c405580aa00244c8405580160c1407b400b8016005e00480010191002e51680010162167c04180171ac208445a583d300aa3c7400580af1be50156058808302a63ee47a5817b158a068c7908eec802f02c4217801702a63ee47a58ac5098d005e2178f1d0016015400b837102ae37ca02ac00b0bfa01541eb80cd1be503264c882ff1c91031e06382a10319031e00587891a4103163268f4d18ce051205ec2ff071502e6004838a816b238c26688e480d3184419d86310e021a340348c208163002418580b105fe35aa058c0090616000418288ac802717dc0098083015f055c066817a8147002418b80a3000222f2054c259051d01be308806e8147002407740a1801222da02dc00100b502460048dd6811f0024760407b86461a4434986cb0e123af421e86010c6222e2038c0ed096d01be7cd833b17d101ae004885c80cf00246da405d8012) (q (ReplayFast.packedGroup 6 0x5e007801500060b8404080139f4e00740aa804c8023316c0478006801f0044007815917e60132007ccaf001e004c27b800f067e0202008c011000d004e0098259001e056426384f709f2029403b808102f1004e0ac8330801f003c008c2d5001a005a007c01300ce00c40ac86530c5200bc19882d504b20a1c171817902f6132c2638d8b083e00440d48ac5001e03f2017c031005e0cac199802d02b20b6c26584c7079a370c01386551c360aa42ad809a806318f40338652805f00bc2678052805f0154009c9210026194a013c331032a318a00cc019005d005e005801700d600d200bc00b0062022a005c00b007e09cc015873f002e001a005c02b007a00ac00580271db1002e2ec803b0b3e2f4c0058652807700f4015400b805600b402885d9009201d4314803b00e6134c0458083001610e415a8b5119d62d2c06d820107a606942888f1d00ae02aa01ec08b099e134c03d807300772df4026403989a601ca01ac05b000d00c6267806100f500be016807f00a201bc01740178082005c39f803a805f002403c402b807200ac01e80348057135c015802f006201b4665403d8002023201ac03505fe026201cc05b0063002401c8dbd006100e601884d51b6d00c60028031000200d426a80728063021426a8022805f0114003401f800a011a00bc017001200ba00bcf7b0c92187c3248039003e016401882db0cce00f42fc85bb00ba005c114403d858e37b427b803c80bb017c026403d8c9218fc32183410b7500e6004803d002e192401c403d9ef600f42f885ef075901661a0809f00b100f601e809d0682027c324805997d6063c321403d9fbe00f42de833f16e20afc02e403d80c2001c2de833f16e20abc1318ef3009900e60e3816c805f28b4017802d007206e409681b904ca2d0a01cc02f005a01c402e402f80c200bc0038059099e016c048402f85fe00940178f7b002e026c293806100f2010401c83eb0b460502017c0251209005e01885b5005e300c01e85f914860aa43998016805f338c0128b77007a13dc017406b8b3e316a033c2d500cd018e002806280cf004c39f80930e7e3dec01d8006808b016c049403b808a020c026806701ce00ec04381dd02f6055c6184045801200ac01c82ff099e016201cc07b099e022a016c00900d6001417f802d00020112006c00d007100a60068028813700340514097801a2822049c00d10690246006899e811700344994085801a1fda03fc00d124501e6006891680e700344a1406b801a277a031c00d1185016600689c880ab003451d4053801a2a02028c00d12f5011e006888c8087003444a4041801a234a01bc00d10b500d6006880c805b003445f4023801a228200dc3f518ae01d200cc00d12f602a401f400d8012010c00d861900ea0034705809709ae008c1848098801b002430c801b00ea010c01a81fb001a0064651400d83ce07ec012858f18de2f6c0068b1080470024021801b0c3201d401a858f1a6e18640268009003601d4021858f00ce382c25e809701ae292c2678078803718640118009009a026c02180370c7a192c01680e500360baa016c009004600dc04d8619009a019c03184370082036c016403b8106167c0918092804f014c045825f004e0072011c0590136186402680d30082008c016c4d3012d008e30c804d001212ec021803b0a52014421c8067005a008a01dc619009a016404d82d50c32019c25d80ae80670004019401b83563c9c78581f51baa006c651403985ca013403f803904ea024201cc0ad007201340d5803b02b23d2a01dc2e5014100e6172804d16fa0244030800905ca02b402682ff131a134c015806b00760b9404280090692282403f81ab09a600ac02a8cc11e96031c023803902a612ec2d380731e3a10d41d283d3014e10a2010c4d3004200aa057c0091d9a008a056c2e5009a06ac25d8b7d015a002402684bb004601fa056c09109be146c21c80a189a600aa011c1ab102e018c0718023029615dc5058cf108723b3a03ac0a1000201d2055cf2103bd016e02d8bfe80a3000404d803700a21bd401940978c3200ac00080968153169c02240a78832108c709408183520132038c2c3013901ae01d89de8093358c0334031804a19240244005860a0c3c116803106360012018c04f006201c40534031861e0024040803100d638c448b40a799d2001a035c22d00d500f656b8b768037164c0ab8153003602ac01e409b800e002401b8619011f185c0264081823e013a03ac08f0102259a02bc6650525003e02b804d020e01d42c98bf1001d01d61b9846f185a2fc424d8bff00e902660048c1a812f0024105408d80121fb2042c009027102060048d54803f163400f407f8012394201fc03f12f101ee03c8e31009d01e60048d82805300e4172800100522302030c39b00c201e433040618012138c0308b0680f312ec026406189c6192c03c81af00c101e60c384e30e161e441568421068e12bc0cd81b080c322cc25c804c80b712cc25a804c8063016c0308bbd0061018602d8bbd000d016e028878c80631e0c2678d2f0ef900ae004898680530c14002401398ce016c63380610c9a118c0368c6700c2118c3268013006200ac70f8dbb0be6094c033401398ce194403080290026165c0348b7e80db03b4026406186fa0182034c3d718590186633805b8ca2) (ReplayFast.packedGroup 3 0x278e310056023c01580090002003400340018002000c008807e8007000c00782d5002500060058001002e001400a8022802f0c7c0058025012e001c00b86f50099005e0038017004a0004031802900020c7c002804d006e00cc032807d009600b2005c31f002e01cc03c800700c2002c02880410042006200bc04d00563d8c003401589a6010a009c03901150046000801e801f189c00785910035000e0ac8629002a004400182e1098e14440094011899600543148011001e131c28881791f4e005c0138c2d012a0f5c044401780d209aa00ac00f002a007400b83e1099500761338f410661))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23269 : (runProg 6 (evenMask 217) (s23269,get4 s23269 0) p23269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h89 h94 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s23269 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4941,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z5580,Z913,Z913⟩,(R Z1971 u110 110),(R u57 Z2939 57)⟩,⟨⟨Z292,Z5098,Z292,Z292⟩,⟨(R (R Z1102 u30 30) u54 54),Z5852,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2241 u105 105) u123 123),Z3531⟩,⟨⟨Z492,Z5305,Z492,Z492⟩,⟨(R u28 Z1397 28),Z7167,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2454,Z3882⟩,⟨⟨(R u7 Z720 7),Z5422,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1751 100),Z7652,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2761,Z4790⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4963,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5733,Z961,Z961⟩,(R u71 Z2019 71),(R (R (R Z3120 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z331 71),Z5155,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z6755,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u100 Z2273 100),Z3647⟩,⟨⟨(R u28 Z549 28),Z5336,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1461,Z7262,Z1461,Z1461⟩,(R Z2506 u110 110),Z4254⟩,⟨⟨Z780,Z5463,Z780,Z780⟩,⟨(R u100 Z1794 100),Z7781,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2821,Z4810⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,Z5768,Z997,Z997⟩,Z2071,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z369 71),Z5190,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1220,Z6866,Z1220,Z1220⟩,Z2291,Z3786⟩,⟨⟨Z585,Z5379,Z585,Z585⟩,⟨Z1595,Z7460,Z1595,Z1595⟩,(R (R Z2612 u116 116) u122 122),Z4562⟩,⟨⟨(R u65 Z843 65),Z5488,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z7852 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2863,Z4864⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5078,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1058,Z5786,Z1058,Z1058⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3355⟩,⟨⟨Z476,Z5221,Z476,Z476⟩,⟨(R u121 (R u89 Z1279 89) 121),(R Z7032 u116 116),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,(R u109 Z2429 109),Z3833⟩,⟨⟨(R Z646 u69 69),Z5403,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1689 65),(R Z7562 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2670,Z4749⟩,⟨⟨Z894,Z5505,Z894,Z894⟩,(R u109 Z1911 109),(R (R Z2900 u54 54) u64 64),Z4896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4947,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5586,Z917,Z917⟩,(R Z1976 u110 110),(R u57 Z3021 57)⟩,⟨⟨(R Z296 u69 69),Z5105,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,Z5860,Z1114,Z1114⟩,Z2246,Z3566⟩,⟨⟨Z515,Z5317,Z515,Z515⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7198,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2485,Z3886⟩,⟨⟨(R u71 Z740 71),Z5427,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z7683 u116 116),Z1755,Z1755⟩,(R (R Z2770 u113 113) u125 125),Z4795⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4978,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,Z5737,Z968,Z968⟩,Z2024,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z338 7),Z5173,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z6780,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u100 Z2277 100),Z3707⟩,⟨⟨(R u28 Z556 28),Z5366,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z7288 u116 116),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,Z2560,Z4286⟩,⟨⟨Z795,Z5468,Z795,Z795⟩,⟨Z1805,Z7787,Z1805,Z1805⟩,Z2830,Z4819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5042,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1017 u92 92),Z5772,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u100 Z2075 100),(R u126 Z3292 126)⟩,⟨⟨(R u65 Z415 65),Z5198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u96 96),Z6923,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3800⟩,⟨⟨(R Z596 u92 92),Z5384,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1601 u96 96),Z7508,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2623,Z4594⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z5492,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,(R (R u100 Z1869 100) u116 116),Z2868,Z4869⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5083,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u69 69),Z5802,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2190,Z3428⟩,⟨⟨Z480,Z5234,Z480,Z480⟩,⟨(R u89 Z1322 89),Z7050,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2433,Z3854⟩,⟨⟨Z657,Z5407,Z657,Z657⟩,⟨Z1712,Z7602,Z1712,Z1712⟩,Z2677,Z4761⟩,⟨⟨Z901,Z5533,Z901,Z901⟩,Z1928,Z2908,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4952,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z5713,Z941,Z941⟩,(R u7 Z1993 7),(R u57 Z3031 57)⟩,⟨⟨(R u71 Z319 71),Z5138,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z5869,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2254,Z3594⟩,⟨⟨Z529,Z5322,Z529,Z529⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7202,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2490,Z4014⟩,⟨⟨(R u71 Z748 71),Z5454,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z7769,Z1763,Z1763⟩,(R u126 Z2806 126),Z4799⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5007,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),Z5744,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2058,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z361 71),Z5177,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z6790,Z1182,Z1182⟩,Z2281,Z3756⟩,⟨⟨(R u28 Z562 28),Z5370,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7400,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2582 u54 54) u58 58),Z4330⟩,⟨⟨(R Z805 u96 96),Z5472,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1848 100),(R Z7792 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2854,Z4852⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5051,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5777,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2136,(R u126 Z3304 126)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z5204,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R Z1234 u96 96),Z6978,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u62 (R u46 Z2364 46) 62),Z3806⟩,⟨⟨(R Z621 u45 45),Z5388,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7518,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2658,Z4666⟩,⟨⟨Z882,Z5497,Z882,Z882⟩,(R Z1897 u45 45),Z2874,Z4884⟩⟩,⟨⟨⟨Z269,Z5087,Z269,Z269⟩,⟨(R Z1075 u69 69),Z5838,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2207,Z3488⟩,⟨⟨Z484,Z5270,Z484,Z484⟩,⟨(R u28 Z1347 28),Z7137,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u109 Z2438 109),Z3861⟩,⟨⟨Z683,Z5411,Z683,Z683⟩,⟨(R u100 Z1739 100),Z7615,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2690 u36 36),Z4773⟩,⟨⟨Z905,Z5550,Z905,Z905⟩,(R u46 Z1942 46),Z2920,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4959,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,Z5720,Z948,Z948⟩,(R u71 Z2012 71),Z3071⟩,⟨⟨(R u71 Z327 71),Z5151,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z6733,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2269,Z3620⟩,⟨⟨Z543,Z5326,Z543,Z543⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7257,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R Z2501 u110 110),Z4058⟩,⟨⟨Z758,Z5459,Z758,Z758⟩,⟨(R Z1789 u36 36),(R Z7774 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 Z2813 126),Z4806⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5014,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z985 28),Z5750,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u100 Z2067 100),Z3246⟩,⟨⟨(R u71 Z365 71),Z5182,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1200 32),(R Z6837 u116 116),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u100 Z2285 100),Z3776⟩,⟨⟨Z573,Z5375,Z573,Z573⟩,⟨(R u32 Z1560 32),Z7440,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R (R Z2607 u113 113) u116 116) u122 122),Z4362⟩,⟨⟨(R Z810 u96 96),Z5477,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1855 100),(R Z7796 u116 116),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2858,Z4859⟩⟩,⟨⟨⟨Z181,Z5066,Z181,Z181⟩,⟨Z1051,Z5782,Z1051,Z1051⟩,(R u46 Z2154 46),Z3335⟩,⟨⟨Z469,Z5212,Z469,Z469⟩,⟨(R u121 (R u89 Z1271 89) 121),Z7001,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,Z2401,Z3827⟩,⟨⟨(R u109 Z635 109),Z5399,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1659,Z7532,Z1659,Z1659⟩,(R (R Z2664 u116 116) u123 123),Z4736⟩,⟨⟨Z888,Z5501,Z888,Z888⟩,Z1903,Z2878,Z4888⟩⟩,⟨⟨⟨Z288,Z5093,Z288,Z288⟩,⟨Z1082,Z5842,Z1082,Z1082⟩,(R (R Z2236 u105 105) u123 123),Z3500⟩,⟨⟨Z488,Z5296,Z488,Z488⟩,⟨(R u89 Z1379 89),Z7141,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u109 Z2443 109),Z3868⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5415,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1744,Z7631,Z1744,Z1744⟩,(R (R Z2741 u54 54) u61 61),Z4784⟩,⟨⟨Z909,Z5570,Z909,Z909⟩,Z1957,(R Z2927 u116 116),Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4942,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z914,Z5581,Z914,Z914⟩,(R Z1972 u110 110),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨⟨Z293,Z5099,Z293,Z293⟩,⟨Z1105,Z5854,Z1105,Z1105⟩,Z2242,Z3534⟩,⟨⟨Z493,Z5310,Z493,Z493⟩,⟨(R u28 Z1398 28),Z7189,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u46 Z2465 46),Z3883⟩,⟨⟨(R u71 Z733 71),Z5424,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z7656,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2766 u113 113) u125 125),Z4792⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4964,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,Z5734,Z964,Z964⟩,(R u71 Z2021 71),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z332 71),Z5156,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z6760,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2274,Z3649⟩,⟨⟨Z551,Z5338,Z551,Z551⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z7263 u116 116),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R u57 Z2509 57),Z4270⟩,⟨⟨Z785,Z5464,Z785,Z785⟩,⟨(R u100 Z1796 100),Z7783,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2825,Z4811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5020,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z5769,Z999,Z999⟩,Z2072,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z370 71),Z5192,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,Z6878,Z1221,Z1221⟩,(R u109 Z2336 109),Z3787⟩,⟨⟨(R Z593 u92 92),Z5380,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1597,Z7483,Z1597,Z1597⟩,Z2613,Z4570⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z5489,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,(R u100 Z1866 100),Z2864,Z4865⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5079,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1060,Z5787,Z1060,Z1060⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3373⟩,⟨⟨Z477,Z5225,Z477,Z477⟩,⟨(R u121 (R u89 Z1280 89) 121),Z7038,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,(R u109 Z2430 109),Z3835⟩,⟨⟨Z652,Z5404,Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z7586 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2671,Z4752⟩,⟨⟨Z895,Z5506,Z895,Z895⟩,(R u109 Z1914 109),(R (R Z2902 u54 54) u64 64),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4948,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5710,Z926,Z926⟩,(R u7 Z1981 7),(R u57 Z3022 57)⟩,⟨⟨(R u7 Z304 7),Z5108,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),Z5864,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2248,Z3589⟩,⟨⟨Z522,Z5318,Z522,Z522⟩,⟨(R u28 Z1403 28),Z7199,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2487,Z3986⟩,⟨⟨(R u71 Z742 71),Z5428,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z7701,Z1756,Z1756⟩,(R (R Z2771 u113 113) u125 125),Z4796⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5002,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5738,Z969,Z969⟩,Z2030,Z3211⟩,⟨⟨(R u7 Z339 7),Z5174,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6784,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2278,Z3716⟩,⟨⟨Z557,Z5367,Z557,Z557⟩,⟨(R u89 Z1484 89),(R Z7292 u116 116),(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2570,Z4298⟩,⟨⟨Z797,Z5469,Z797,Z797⟩,⟨Z1817,(R Z7789 u116 116),Z1817,Z1817⟩,Z2836,Z4824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5773,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2076,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z418 65),Z5199,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1230 u96 96),Z6937,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3801⟩,⟨⟨(R Z597 u92 92),Z5385,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1602 u96 96),(R Z7510 u116 116),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2632,Z4602⟩,⟨⟨Z864,Z5493,Z864,Z864⟩,(R (R u100 Z1870 100) u116 116),Z2869,Z4871⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5084,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u69 69),Z5809,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2194,Z3443⟩,⟨⟨Z481,Z5258,Z481,Z481⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7059,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2434,Z3858⟩,⟨⟨Z663,Z5408,Z663,Z663⟩,⟨Z1729,(R Z7603 u116 116),Z1729,Z1729⟩,Z2679,Z4762⟩,⟨⟨Z902,Z5540,Z902,Z902⟩,Z1931,Z2912,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4955,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z5714,Z942,Z942⟩,(R u7 Z1996 7),(R u57 Z3032 57)⟩,⟨⟨(R u71 Z320 71),Z5141,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),Z5871,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2255,Z3596⟩,⟨⟨Z535,Z5323,Z535,Z535⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7206,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2497,Z4022⟩,⟨⟨(R u71 Z749 71),Z5455,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z7771,Z1765,Z1765⟩,(R u126 Z2807 126),Z4802⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5009,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z978 28),Z5745,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2059,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z362 71),Z5178,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1193 32),(R Z6791 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u100 Z2282 100),Z3758⟩,⟨⟨(R u28 Z563 28),Z5371,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1553,Z7402,Z1553,Z1553⟩,(R (R Z2585 u54 54) u58 58),Z4334⟩,⟨⟨(R Z807 u96 96),Z5474,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1849 100),Z7793,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2855,Z4853⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5054,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5779,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u46 Z2141 46),(R Z3315 u96 96)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z5206,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R Z6980 u116 116),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,(R u62 (R u46 Z2365 46) 62),Z3809⟩,⟨⟨(R u109 Z629 109),Z5389,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z7520 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R (R Z2660 u113 113) u116 116) u123 123),Z4670⟩,⟨⟨Z883,Z5498,Z883,Z883⟩,(R u109 Z1899 109),Z2875,Z4885⟩⟩,⟨⟨⟨Z270,Z5088,Z270,Z270⟩,⟨Z1076,Z5839,Z1076,Z1076⟩,Z2210,Z3489⟩,⟨⟨Z485,Z5275,Z485,Z485⟩,⟨(R u28 Z1349 28),Z7138,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u109 Z2439 109),Z3862⟩,⟨⟨Z689,Z5412,Z689,Z689⟩,⟨(R u100 Z1740 100),Z7627,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2692 u36 36),Z4774⟩,⟨⟨Z906,Z5557,Z906,Z906⟩,Z1951,Z2924,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4960,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z5723,Z950,Z950⟩,(R u71 Z2013 71),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),Z5152,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z6739,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 Z2270 100),Z3635⟩,⟨⟨Z544,Z5330,Z544,Z544⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7258,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R Z2502 u110 110),Z4062⟩,⟨⟨(R u32 Z770 32),Z5460,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1791,Z7775,Z1791,Z1791⟩,(R u126 Z2815 126),Z4807⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5015,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z987 28),Z5752,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u100 Z2068 100),Z3247⟩,⟨⟨(R u71 Z366 71),Z5184,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1209,Z6852,Z1209,Z1209⟩,(R u100 Z2286 100),Z3778⟩,⟨⟨Z574,Z5376,Z574,Z574⟩,⟨Z1566,Z7456,Z1566,Z1566⟩,(R (R (R Z2608 u113 113) u116 116) u122 122),Z4366⟩,⟨⟨(R u1 Z814 1),Z5478,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),Z7827,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2859,Z4861⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5071,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1053,Z5783,Z1053,Z1053⟩,(R Z2160 u58 58),Z3351⟩,⟨⟨Z470,Z5215,Z470,Z470⟩,⟨(R u121 (R u89 Z1274 89) 121),Z7005,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,Z2407,Z3828⟩,⟨⟨(R u109 Z638 109),Z5400,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1663 1),Z7535,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2665 u113 113) u123 123),Z4741⟩,⟨⟨Z890,Z5502,Z890,Z890⟩,(R u109 Z1905 109),Z2884,Z4889⟩⟩,⟨⟨⟨Z289,Z5095,Z289,Z289⟩,⟨Z1088,Z5845,Z1088,Z1088⟩,(R (R Z2238 u105 105) u123 123),Z3505⟩,⟨⟨Z489,Z5297,Z489,Z489⟩,⟨(R u89 Z1381 89),(R Z7143 u116 116),(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2444,Z3875⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5417,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1746,Z7634,Z1746,Z1746⟩,(R (R Z2743 u54 54) u61 61),Z4785⟩,⟨⟨Z910,Z5575,Z910,Z910⟩,Z1963,Z2928,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4945,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,Z5582,Z915,Z915⟩,(R Z1974 u110 110),(R u57 Z3019 57)⟩,⟨⟨(R Z294 u69 69),Z5100,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,Z5855,Z1108,Z1108⟩,Z2243,Z3563⟩,⟨⟨Z503,Z5313,Z503,Z503⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7193,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u46 Z2467 46),Z3884⟩,⟨⟨(R u71 Z736 71),Z5425,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),(R Z7658 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2767 u113 113) u125 125),Z4793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4965,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z966,Z5735,Z966,Z966⟩,(R u71 Z2022 71),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5163,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1169 71),Z6761,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2275,Z3663⟩,⟨⟨(R u28 Z552 28),Z5363,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z7264,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R u57 Z2512 57),Z4274⟩,⟨⟨Z788,Z5466,Z788,Z788⟩,⟨(R u100 Z1797 100),(R Z7785 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2826,Z4812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5036,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z5770,Z1002,Z1002⟩,(R u100 Z2073 100),(R Z3261 u125 125)⟩,⟨⟨(R u1 Z389 1),Z5193,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R Z6879 u116 116),Z1224,Z1224⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3789⟩,⟨⟨Z594,Z5381,Z594,Z594⟩,⟨Z1598,(R Z7484 u116 116),Z1598,Z1598⟩,Z2619,Z4582⟩,⟨⟨(R u65 Z849 65),Z5490,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R u100 Z1867 100) u116 116),Z2865,Z4866⟩⟩,⟨⟨⟨Z188,Z5081,Z188,Z188⟩,⟨Z1062,Z5788,Z1062,Z1062⟩,(R (R Z2188 u110 110) u122 122),Z3375⟩,⟨⟨Z478,Z5228,Z478,Z478⟩,⟨Z1288,Z7044,Z1288,Z1288⟩,(R u109 Z2431 109),Z3837⟩,⟨⟨Z653,Z5405,Z653,Z653⟩,⟨(R u65 Z1698 65),Z7597,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2673,Z4753⟩,⟨⟨Z897,Z5507,Z897,Z897⟩,(R Z1920 u69 69),(R (R Z2904 u54 54) u64 64),Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4950,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5711,Z938,Z938⟩,(R u7 Z1984 7),(R u57 Z3029 57)⟩,⟨⟨(R u7 Z305 7),Z5113,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),Z5866,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2249,Z3591⟩,⟨⟨Z525,Z5320,Z525,Z525⟩,⟨(R u28 Z1404 28),(R Z7200 u116 116),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2488,Z3990⟩,⟨⟨(R u71 Z745 71),Z5429,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z7704,Z1757,Z1757⟩,(R u126 Z2800 126),Z4797⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5005,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,Z5740,Z970,Z970⟩,Z2044,Z3231⟩,⟨⟨(R u7 Z341 7),Z5175,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z6786,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2279 100),Z3722⟩,⟨⟨(R u28 Z558 28),Z5368,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u89 Z1485 89),Z7298,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2576,Z4306⟩,⟨⟨Z799,Z5470,Z799,Z799⟩,⟨(R u100 Z1845 100),Z7790,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2852,Z4825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1019 u116 116),Z5774,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2080,(R u126 Z3301 126)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z5201,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R Z1232 u96 96),Z6955,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u62 (R u46 Z2360 46) 62),Z3803⟩,⟨⟨(R Z598 u92 92),Z5386,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1603 u96 96),Z7513,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2634,Z4614⟩,⟨⟨Z877,Z5495,Z877,Z877⟩,Z1871,Z2872,Z4874⟩⟩,⟨⟨⟨Z247,Z5085,Z247,Z247⟩,⟨(R Z1073 u69 69),Z5814,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2196,Z3470⟩,⟨⟨Z482,Z5261,Z482,Z482⟩,⟨Z1341,Z7073,Z1341,Z1341⟩,Z2435,Z3859⟩,⟨⟨Z679,Z5409,Z679,Z679⟩,⟨Z1732,Z7604,Z1732,Z1732⟩,Z2681,Z4766⟩,⟨⟨Z903,Z5541,Z903,Z903⟩,(R u46 Z1935 46),Z2913,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4956,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z5715,Z945,Z945⟩,(R u71 Z2007 71),(R u57 Z3033 57)⟩,⟨⟨(R u71 Z321 71),Z5146,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5872,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2258,Z3613⟩,⟨⟨Z540,Z5324,Z540,Z540⟩,⟨(R u28 Z1409 28),Z7220,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2499,Z4042⟩,⟨⟨(R u71 Z751 71),Z5457,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),Z7772,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z2809 126),Z4803⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5010,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z979 28),Z5746,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u100 Z2061 100),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z363 71),Z5180,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,Z6807,Z1195,Z1195⟩,(R u100 Z2283 100),Z3763⟩,⟨⟨(R u28 Z565 28),Z5372,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 Z1554 32),Z7429,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2586 u54 54) u58 58),Z4342⟩,⟨⟨(R Z808 u96 96),Z5475,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1851 100),(R Z7794 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2856,Z4854⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5057,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1023,Z5780,Z1023,Z1023⟩,Z2145,Z3318⟩,⟨⟨Z440,Z5208,Z440,Z440⟩,⟨(R u121 (R u89 Z1268 89) 121),Z6988,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,(R u62 (R u46 Z2367 46) 62),Z3823⟩,⟨⟨Z631,Z5397,Z631,Z631⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7521,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R (R Z2661 u113 113) u116 116) u123 123),Z4730⟩,⟨⟨Z885,Z5499,Z885,Z885⟩,Z1900,Z2876,Z4886⟩⟩,⟨⟨⟨Z286,Z5091,Z286,Z286⟩,⟨Z1077,Z5840,Z1077,Z1077⟩,Z2212,Z3496⟩,⟨⟨Z486,Z5276,Z486,Z486⟩,⟨Z1358,Z7139,Z1358,Z1358⟩,(R u109 Z2440 109),Z3864⟩,⟨⟨(R Z699 u94 94),Z5413,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1741 100),(R Z7628 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2719,Z4782⟩,⟨⟨Z907,Z5558,Z907,Z907⟩,Z1953,(R Z2925 u116 116),Z4915⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z5724,Z952,Z952⟩,(R u71 Z2016 71),(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z329 71),Z5153,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z6744,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2271,Z3642⟩,⟨⟨Z545,Z5333,Z545,Z545⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7259,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R Z2503 u110 110),Z4086⟩,⟨⟨(R u32 Z774 32),Z5461,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1792 100),Z7777,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u126 Z2816 126),Z4808⟩⟩,⟨⟨⟨Z87,Z5016,Z87,Z87⟩,⟨(R u28 Z988 28),Z5754,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u100 Z2069 100),Z3257⟩,⟨⟨(R u71 Z367 71),Z5185,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z6854 u116 116),Z1212,Z1212⟩,Z2287,Z3780⟩,⟨⟨Z576,Z5377,Z576,Z576⟩,⟨Z1592,Z7457,Z1592,Z1592⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),Z4546⟩,⟨⟨(R u1 Z817 1),Z5479,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),(R Z7830 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2860,Z4862⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5073,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1054,Z5784,Z1054,Z1054⟩,Z2177,Z3352⟩,⟨⟨Z472,Z5218,Z472,Z472⟩,⟨(R u121 (R u89 Z1276 89) 121),(R Z7007 u116 116),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,(R Z2423 u45 45),Z3829⟩,⟨⟨(R u109 Z641 109),Z5401,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1666 1),(R Z7537 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2667,Z4745⟩,⟨⟨Z891,Z5503,Z891,Z891⟩,(R u109 Z1908 109),Z2888,Z4891⟩⟩,⟨⟨⟨Z290,Z5096,Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),Z5848,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2239 u105 105) u123 123),Z3527⟩,⟨⟨Z490,Z5301,Z490,Z490⟩,⟨(R (R Z1392 u92 92) u123 123),Z7144,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2446,Z3880⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5420,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u100 Z1749 100),Z7639,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2744 u54 54) u61 61),Z4788⟩,⟨⟨Z911,Z5576,Z911,Z911⟩,Z1966,(R Z2929 u116 116),Z4934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4946,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z5584,Z916,Z916⟩,(R Z1975 u110 110),(R u57 Z3020 57)⟩,⟨⟨(R Z295 u69 69),Z5101,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1112,Z5858,Z1112,Z1112⟩,Z2245,Z3564⟩,⟨⟨Z514,Z5316,Z514,Z514⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7195,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R Z2479 u64 64),Z3885⟩,⟨⟨(R u71 Z739 71),Z5426,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z7659,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2769 u125 125),Z4794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,Z5736,Z967,Z967⟩,(R u71 Z2023 71),(R u126 Z3201 126)⟩,⟨⟨(R u7 Z335 7),Z5172,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z6762 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 Z2276 100),Z3665⟩,⟨⟨(R u28 Z554 28),Z5364,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7287,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z2518 57),Z4278⟩,⟨⟨Z791,Z5467,Z791,Z791⟩,⟨(R u100 Z1799 100),Z7786,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2827,Z4816⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5040,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1008,Z5771,Z1008,Z1008⟩,(R u100 Z2074 100),(R u126 Z3291 126)⟩,⟨⟨(R u1 Z398 1),Z5197,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1227,Z6892,Z1227,Z1227⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3799⟩,⟨⟨(R Z595 u92 92),Z5383,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1600 u96 96),Z7492,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2620,Z4586⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z5491,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,(R (R u100 Z1868 100) u116 116),Z2866,Z4867⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5082,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,Z5800,Z1064,Z1064⟩,Z2189,Z3427⟩,⟨⟨Z479,Z5233,Z479,Z479⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z7049,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,Z2432,Z3839⟩,⟨⟨Z654,Z5406,Z654,Z654⟩,⟨(R (R Z1706 u105 105) u113 113),Z7601,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2675,Z4758⟩,⟨⟨Z899,Z5508,Z899,Z899⟩,Z1924,Z2907,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4951,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5712,Z940,Z940⟩,(R u7 Z1990 7),(R u57 Z3030 57)⟩,⟨⟨(R u7 Z314 7),Z5114,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),Z5868,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2252,Z3593⟩,⟨⟨Z526,Z5321,Z526,Z526⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7201,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2489,Z4010⟩,⟨⟨(R u71 Z746 71),Z5430,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z7728 u116 116),Z1758,Z1758⟩,(R u126 Z2803 126),Z4798⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5006,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5741,Z973,Z973⟩,(R u100 Z2057 100),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z343 7),Z5176,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,Z6789,Z1177,Z1177⟩,Z2280,Z3752⟩,⟨⟨(R u28 Z560 28),Z5369,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u89 Z1490 89),Z7369,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R (R Z2581 u54 54) u58 58),Z4310⟩,⟨⟨Z802,Z5471,Z802,Z802⟩,⟨(R u100 Z1846 100),Z7791,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2853,Z4849⟩⟩,⟨⟨⟨Z162,Z5049,Z162,Z162⟩,⟨(R (R Z1020 u92 92) u116 116),Z5776,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u57 Z2086 57),(R u126 Z3302 126)⟩,⟨⟨(R u65 Z424 65),Z5202,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u96 96),(R Z6957 u116 116),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u62 (R u46 Z2362 46) 62),Z3805⟩,⟨⟨Z599,Z5387,Z599,Z599⟩,⟨(R Z1604 u96 96),Z7517,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2635,Z4654⟩,⟨⟨Z879,Z5496,Z879,Z879⟩,(R Z1893 u45 45),Z2873,Z4883⟩⟩,⟨⟨⟨Z268,Z5086,Z268,Z268⟩,⟨(R Z1074 u69 69),Z5816,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2198,Z3471⟩,⟨⟨Z483,Z5266,Z483,Z483⟩,⟨(R u28 Z1346 28),Z7098,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2437,Z3860⟩,⟨⟨Z680,Z5410,Z680,Z680⟩,⟨(R Z1734 u36 36),Z7614,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2684,Z4768⟩,⟨⟨Z904,Z5549,Z904,Z904⟩,Z1937,Z2914,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4957,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z5716,Z947,Z947⟩,(R u71 Z2010 71),(R u57 Z3034 57)⟩,⟨⟨(R u71 Z322 71),Z5150,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z6731,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2261,Z3619⟩,⟨⟨Z541,Z5325,Z541,Z541⟩,⟨(R u28 Z1410 28),Z7223,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2500,Z4046⟩,⟨⟨Z754,Z5458,Z754,Z754⟩,⟨(R Z1788 u36 36),Z7773,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z2812 126),Z4804⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5011,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z5748,Z980,Z980⟩,(R u100 Z2062 100),Z3245⟩,⟨⟨(R u71 Z364 71),Z5181,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1197 32),(R Z6816 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2284,Z3775⟩,⟨⟨(R u28 Z566 28),Z5373,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 Z1557 32),Z7435,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2605,Z4350⟩,⟨⟨(R Z809 u96 96),Z5476,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1853 100),Z7795,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2857,Z4857⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5063,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1032,Z5781,Z1032,Z1032⟩,(R u46 Z2147 46),Z3326⟩,⟨⟨Z467,Z5211,Z467,Z467⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z6990 u116 116),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,(R u62 (R u46 Z2368 46) 62),Z3826⟩,⟨⟨(R u109 Z632 109),Z5398,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7531,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R (R (R Z2663 u113 113) u116 116) u123 123),Z4735⟩,⟨⟨Z886,Z5500,Z886,Z886⟩,(R u109 Z1902 109),Z2877,Z4887⟩⟩,⟨⟨⟨Z287,Z5092,Z287,Z287⟩,⟨Z1079,Z5841,Z1079,Z1079⟩,Z2222,Z3498⟩,⟨⟨Z487,Z5292,Z487,Z487⟩,⟨(R u89 Z1378 89),Z7140,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u109 Z2441 109),Z3866⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5414,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1743,(R Z7630 u116 116),Z1743,Z1743⟩,(R (R Z2740 u54 54) u61 61),Z4783⟩,⟨⟨Z908,Z5566,Z908,Z908⟩,Z1954,(R Z2926 u116 116),Z4919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4962,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5732,Z958,Z958⟩,(R u71 Z2018 71),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z330 71),Z5154,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z6749,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2272,Z3644⟩,⟨⟨Z546,Z5334,Z546,Z546⟩,⟨Z1447,Z7261,Z1447,Z1447⟩,(R Z2504 u110 110),Z4114⟩,⟨⟨(R u32 Z777 32),Z5462,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1793 100),(R Z7780 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u126 Z2818 126),Z4809⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z990 28),Z5759,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2070,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z368 71),Z5188,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1215,Z6855,Z1215,Z1215⟩,(R u100 Z2288 100),Z3783⟩,⟨⟨Z583,Z5378,Z583,Z583⟩,⟨Z1594,(R Z7459 u116 116),Z1594,Z1594⟩,(R (R Z2611 u113 113) u122 122),Z4554⟩,⟨⟨(R u65 Z840 65),Z5480,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1862 100),Z7831,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2862,Z4863⟩⟩,⟨⟨⟨Z184,Z5077,Z184,Z184⟩,⟨Z1056,Z5785,Z1056,Z1056⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3353⟩,⟨⟨Z473,Z5220,Z473,Z473⟩,⟨(R u121 (R u89 Z1277 89) 121),Z7008,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,(R u109 Z2428 109),Z3830⟩,⟨⟨(R u109 Z644 109),Z5402,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),Z7538,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,Z4746⟩,⟨⟨Z892,Z5504,Z892,Z892⟩,Z1909,(R (R Z2899 u54 54) u64 64),Z4892⟩⟩,⟨⟨⟨Z291,Z5097,Z291,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),Z5850,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2240 u123 123),Z3528⟩,⟨⟨Z491,Z5304,Z491,Z491⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7155,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2452,Z3881⟩,⟨⟨(R u7 Z710 7),Z5421,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1750 100),(R Z7641 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2748,Z4789⟩,⟨⟨Z912,Z5579,Z912,Z912⟩,Z1969,(R Z2930 u116 116),Z4937⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23269 ok23269)
