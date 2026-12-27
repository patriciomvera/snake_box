import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s39038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 882802289893998640) (lf 57349)) (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 1103486371437723656) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13208400242012121219110) (lf 7453232278088559411208) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1008906380545622070) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 1103466581167652886) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574799) (lf 882782497342226444) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161191059) (lf 15704342535) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 134705073340448) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 6272631657866327261206) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073885339) (lf 9150548916650155622428) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 9150611993433217990732) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690034775) (lf 134702523154488) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 747687704002871332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3342667) (lf 8191237175415384080440) (lf 1597573)) (node (lf 1026915284114751620) (lf 8265096207105371308084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 1130485979237498892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175128805) (lf 7231952413996934955016) (lf 16175128805) (lf 16175128805))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1130511268676403222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317913796782) (lf 6789194529629104635916) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626131) (lf 119856096591962) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 131956428636256) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038103) (lf 137999715794980) (lf 14967038103) (lf 14967038103)) (node (lf 2056427) (lf 855766397941694486) (lf 2056427) (lf 2056427))) (node (node (lf 103914386186389) (lf 819749698637578284) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 8412724221582542372950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973774) (lf 1103512763743715396) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162395) (lf 882795692287361060) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 107758045757508) (lf 2483200005)) (node (lf 126456052433063) (lf 837769594705231926) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200178888) (lf 134699570298892) (lf 126458200178888) (lf 126458200178888)) (node (lf 61030076604459) (lf 5534689831825006821388) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 85770362912779) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 1053944575842664506) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1130496975293464602) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 6051225691885624573972) (lf 974899) (lf 974899))) (node (node (lf 10256777044238822162438) (lf 8264961085922410414108) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638441930775) (lf 16107159664) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987481672) (lf 134701315194918) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826438225983) (lf 6789149501329412243482) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2080595991) (lf 11543756844) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672799) (lf 8634112179761805312100) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101313244) (lf 5460866824533992112136) (lf 15101313244) (lf 15101313244)) (node (lf 3227943) (lf 7453313359374526644262) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8265060179407863906358) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1130494775867523092) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 6272568601973985820684) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436088337) (lf 1116992772475125814) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 126457528238156) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 137999849668640) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 747678907372978196) (lf 2056371) (lf 2056371))) (node (node (lf 101165137297544) (lf 7822320292945868685340) (lf 101165137297544) (lf 101165137297544)) (node (lf 100617327796375) (lf 8634085142770878251080) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1103512761998884906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 91264834125856) (lf 3350935) (lf 3350935))) (node (node (lf 1297089471455674384) (lf 8486511174787770613804) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13624713411) (lf 1130484879457419272) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 738665108095631368) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391797) (lf 999890383050309670) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 999895880608383024) (lf 548869)) (node (lf 3557072901) (lf 126455917625396) (lf 3557072901) (lf 3557072901)) (node (lf 117111747289283) (lf 1103492968507588616) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007335) (lf 6494019600652427411464) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 9150620988537844842550) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 1103472078725873686) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 7010501415318493364236) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 16107044875) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 136353804124246) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 1130494776941264932) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 6789149499130388987926) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 9150593952646429409308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 9150548947436481200212) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 1130511271360757822) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 6789194542823244169252) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3539277) (lf 999900278654894136) (lf 1335443)) (node (lf 1368103) (lf 8412724202890844700724) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 137998104789004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128777) (lf 8781478916191355863048) (lf 16175128777) (lf 16175128777))) (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 136351925076026) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 134700241453078) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 7231952416195958210572) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295474325) (lf 1117019160754192486) (lf 14295474325) (lf 14295474325)) (node (lf 99517816152213) (lf 128658162139236) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1103512761596231716) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056413) (lf 7453367393773962166294) (lf 2056413) (lf 2056413))) (node (node (lf 121506572181645) (lf 837764097147093036) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 8634085152666482901082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926440472734) (lf 138002265997386) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326235) (lf 999889283538681892) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 999910174259544138) (lf 11074084997)) (node (lf 2617548809) (lf 117659958689846) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 1130525561656688652) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 6124985642184786214924) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695903) (lf 981879282806915079) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 117661166649416) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1130507970409906202) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 7231817312605183361044) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12282159251) (lf 8043618171436002656284) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 9150503904843137646664) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 1130534359494672422) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040481) (lf 7010591495007622332442) (lf 1040481) (lf 1040481))) (node (node (lf 6375596055) (lf 900814491930394668) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 1053967665586847844) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 7453115184498247565320) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 8781478932684030279718) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13490004101) (lf 3391845) (lf 13490004101) (lf 13490004101)) (node (lf 58827831894059) (lf 954863185017077814) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 1103483073708097556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 675616915288408076) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 1116994971498381370) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 13691240524) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 138000520839200) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 7231979442191768993812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12349259912) (lf 8265060165114212745244) (lf 12349259912) (lf 12349259912)) (node (lf 9076653869361651925158) (lf 8634112164368642523208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1130511270421233712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 855785088431357984) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 9150638997438796218412) (lf 2885984291) (lf 2885984291)) (node (lf 1728707) (lf 1130488177992351752) (lf 1728707) (lf 1728707)) (node (lf 1603336999258325028) (lf 74772696530952) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 792726998811541546) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 7231979461982978293816) (lf 286731)) (node (lf 125905692565667) (lf 12080627764) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 134699301928968) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023655) (lf 6789194527430081380360) (lf 2023655) (lf 2023655))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 1080963974583681078) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 1103475377260806166) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110621361578709332299202606) (lf 7010510422517748121612) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46731190509573) (lf 1138814) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1103483074781839396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8781397859094644441110) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 1116978477951549468) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 9150593983432754987092) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 134702925807678) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227925) (lf 8191147092427720228900) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3260753) (lf 882809986475393086) (lf 1089541)) (node (lf 6912663591) (lf 1035926878798266420) (lf 6912663591) (lf 6912663591)) (node (lf 14430101705) (lf 1130494775330652172) (lf 14430101705) (lf 14430101705)) (node (lf 16711983305) (lf 882780299124572168) (lf 16711983305) (lf 16711983305))) (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 8265123232001670463546) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1130534358420930582) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 7231979437793722482700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 128658296356966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 1130500274633703462) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007229) (lf 82469278318614) (lf 2007229) (lf 2007229))) (node (node (lf 990895282651873420) (lf 117659287601196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 8855491117547673960538) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 134705073340496) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 6789194543922755797030) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 3825606693) (lf 126456051843126) (lf 3825606693) (lf 3825606693)) (node (lf 1646789) (lf 1130485979774369812) (lf 1646789) (lf 1646789)) (node (lf 131407411962027) (lf 7010429357724455305228) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 12080021515) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 137999044706330) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007251) (lf 747678904554356756) (lf 2007251) (lf 2007251))) (node (node (lf 14429905047) (lf 119857237147676) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 954873080621727816) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 1130507971483648042) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 999883785980543002) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 918828890439909420) (lf 14966579355) (lf 14966579355)) (node (lf 105015844192430) (lf 1117019159881777254) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772459235) (lf 666607513789169672) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 8781505954281794551846) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 963870384271835190) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 1130514567077117972) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 7010456379322219577356) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 14227767307) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 125358553464916) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 138001460477984) (lf 14698569875) (lf 14698569875)) (node (lf 2007221) (lf 882786896194338836) (lf 2007221) (lf 2007221))) (node (node (lf 50031738724379) (lf 9150503880653881835548) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 1053952272424058952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1130525564072607792) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 104459510726688) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1130493675550572552) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 7231862342004387381256) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 7231952435987167510576) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 8191210153817619808312) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 900818889976905780) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 1130534357481406472) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 792708306576998408) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479093893) (lf 3506547) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 116560715481146) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1130504671606538262) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 6789167508031340363788) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645083369476) (lf 1008922871206674443) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 6863008549520194945170) (lf 14630764634) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856315822162) (lf 1103489671851704356) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8120901689) (lf 828744800177422358) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888187405) (lf 8633886968994110799916) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 9150639019429028773972) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025162959) (lf 1103492972534120516) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227927) (lf 7231979450987862016036) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 999903577189777470) (lf 4630585349)) (node (lf 127005875364007) (lf 7527109351664846848054) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909071) (lf 1130507969470382092) (lf 15503909071) (lf 15503909071)) (node (lf 136354878750920) (lf 999873890375827464) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1187979) (lf 10469212167) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 981886981804605498) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 1130493676758532122) (lf 14966972619) (lf 14966972619)) (node (lf 16175177905) (lf 882782498147827724) (lf 16175177905) (lf 16175177905))) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 131957099724906) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865737) (lf 1103489671985922086) (lf 66526426865737) (lf 66526426865737)) (node (lf 1126034063100707004) (lf 855768595756744730) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2214846491) (lf 126455380754476) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 8486529217773582450784) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288977) (lf 134705073340504) (lf 6510288977) (lf 6510288977)) (node (lf 3244321) (lf 792724799788285990) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333096279248781348) (lf 12214845494) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1663051) (lf 137998641659924) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 666609716570521612) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2214731785) (lf 837769595577647158) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 13422805064) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1130534358689366042) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 81369229426708) (lf 2023635) (lf 2023635))) (node (node (lf 10134659209) (lf 128653330300956) (lf 10134659209) (lf 10134659209)) (node (lf 101717107859607) (lf 963880279876485192) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 138000118448170) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 999889283538255904) (lf 3252619) (lf 3252619))) (node (node (lf 999903581552459926) (lf 963864886713696300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 860289795624386718) (lf 1117024657439916144) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 675614716265152520) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 909818390100131878) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 8412724203990356328502) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 137998642118676) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 738667307118886924) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570256915) (lf 15033171979) (lf 5570256915) (lf 5570256915)) (node (lf 1080961229026328720) (lf 136353669906516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 46734814781461) (lf 16442327072) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 693636808134836246) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 8412670146501176623132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639543) (lf 8265123241897275113548) (lf 8120639543) (lf 8120639543)) (node (lf 14832804045) (lf 1103492971728814136) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 122052099637280) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 102266661453876) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 1130496974085505032) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 6494001586253917896712) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 8781478938181588418608) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3244351) (lf 909823887121399856) (lf 90117)) (node (lf 3557072931) (lf 119858847760436) (lf 3557072931) (lf 3557072931)) (node (lf 112713432342723) (lf 1130507969201946632) (lf 112713432342723) (lf 112713432342723)) (node (lf 1612353544697692198) (lf 747672310303211528) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 24740152582149) (lf 3457387) (lf 24740152582149) (lf 24740152582149)) (node (lf 8633859947400709554314) (lf 8855464076158700388406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 1130488178931875862) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574767) (lf 76971182915596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403111059) (lf 15704342539) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522401300) (lf 138003608223776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 6493992586751244533782) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073901723) (lf 981870489130188828) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 9150639015030982262860) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 1103503966845255736) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 6789167521225479897124) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3440973) (lf 8781532985775163473976) (lf 1204363)) (node (lf 1026919682161262724) (lf 9150539922645040398388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 1103466580496564236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999717) (lf 7453313342881852227592) (lf 16711999717) (lf 16711999717))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 126456320278586) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 1130514567211335702) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855513644349823500462) (lf 7010555458514021908492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 123153758814219) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112755220) (lf 136354475212896) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653068439) (lf 134701180977188) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056411) (lf 855766398478565398) (lf 2056411) (lf 2056411))) (node (node (lf 121506572230805) (lf 102266124582956) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 9150593984532266614870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 1130534361507938372) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195163) (lf 8191264186018032074788) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 999906875724660804) (lf 4630683653)) (node (lf 1035927981531652258) (lf 109963377180726) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126458200178882) (lf 137998105182220) (lf 126458200178882) (lf 126458200178882)) (node (lf 58830516477995) (lf 5682263784414951669772) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433739) (lf 85771236130844) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 1116994970625966138) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 1130500273828397082) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 6125012668180596998164) (lf 811091) (lf 811091))) (node (node (lf 10256777044239291965446) (lf 9150404801462079504412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65425170178103) (lf 16644030584) (lf 65425170178103) (lf 65425170178103)) (node (lf 1794139) (lf 137999850078246) (lf 1794139) (lf 1794139)) (node (lf 14093884494345342271550) (lf 747682205907861530) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4228112411) (lf 7822320301741961707564) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 8855473108646722584676) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843422) (lf 5682227753418909384712) (lf 1843422) (lf 1843422)) (node (lf 3260711) (lf 828753596270444582) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899086345) (lf 3342687) (lf 4899086345) (lf 4899086345)) (node (lf 32438747504683) (lf 9150503894947532996662) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979639883) (lf 1103475377126588436) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 6493929530858903093260) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436219409) (lf 12482723851) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 128656551526476) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 134701583253536) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 765693305882492948) (lf 1859795) (lf 1859795))) (node (node (lf 10067542152) (lf 8265042150715703230492) (lf 10067542152) (lf 10067542152)) (node (lf 105015642742935) (lf 9150593976835685220424) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1130534359763107882) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 91265370996768) (lf 3449251) (lf 3449251))) (node (node (lf 1297089471455658000) (lf 9150593961442522431532) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14161584323) (lf 1103464381204840456) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 747672307484590088) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 1071947978161979430) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 1071953475720052784) (lf 155655)) (node (lf 6778429477) (lf 128654940913716) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311491) (lf 1130514566271811592) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 6789167505832317108232) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1035927978309894198) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1130493676490096662) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291535) (lf 7231862344203410636812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 14362329174) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364932) (lf 1103475378200330276) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130775) (lf 7010510428015306260502) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618172539944263818) (lf 1008892086894460956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 963886876946251860) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418591) (lf 1130514569895690302) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326223) (lf 7010555471708161441828) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1071957873766563896) (lf 1597587)) (node (lf 3691307043) (lf 9150593965840568942644) (lf 3691307043) (lf 3691307043)) (node (lf 8412670172896167501956) (lf 1103472078054785036) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711999689) (lf 855758701360300040) (lf 16711999689) (lf 16711999689))) (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 130304007577765) (lf 12483280954) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 137998776336406) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 7453313345080875483148) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 1080992560946429963) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447573) (lf 131956697071716) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 1130534359360454692) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056381) (lf 882787995705966614) (lf 2056381) (lf 2056381))) (node (node (lf 846763051944411276) (lf 109962706092076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107381) (lf 8855446081551400173658) (lf 12685107381) (lf 12685107381)) (node (lf 1004422578034032798) (lf 1130525565817438282) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375389) (lf 6494019617145101828134) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3227993) (lf 1071967769371213898) (lf 13221568645)) (node (lf 3825606695) (lf 119858981978166) (lf 3825606695) (lf 3825606695)) (node (lf 48933166948361) (lf 1103512759985618956) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 6272559594774731063308) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 981879286095626284) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 119860189937736) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 1103489671180615706) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 693635711844433940) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 8633913981795782049820) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855654) (lf 7896161336625625464904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558295504352788506) (lf 1130500274902138922) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 991345) (lf 828746999200677914) (lf 991345) (lf 991345))) (node (node (lf 6375858207) (lf 8265060173910305767468) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 1080989263351119972) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 630578719991365640) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 7231979452087373643814) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13490069641) (lf 3424613) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 8265105215404137693238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918090) (lf 1103486372243030036) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 6051225687487578062860) (lf 16175177933) (lf 16175177933))) (node (node (lf 96766755176584) (lf 13422362631) (lf 96766755176584) (lf 96766755176584)) (node (lf 7583703085) (lf 117661971955796) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 134702522892320) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 855765298430066708) (lf 2040053) (lf 2040053))) (node (node (lf 12349243528) (lf 8412634117704157593628) (lf 12349243528) (lf 12349243528)) (node (lf 9076653869361651925142) (lf 9150620998433449492552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1130514568956166192) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 101160975794208) (lf 3178761) (lf 3178761))) (node (node (lf 2886000675) (lf 1053936879261270060) (lf 2886000675) (lf 2886000675)) (node (lf 1859779) (lf 134699301470216) (lf 1859779) (lf 1859779)) (node (lf 1603336999258325028) (lf 6125057697579801018376) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 828755795293700138) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 7453340390867895566392) (lf 286739)) (node (lf 125906229436579) (lf 7822320306140008218676) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 1103503963624030216) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892519) (lf 7010555456314998652936) (lf 1892519) (lf 1892519))) (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 1116992771602710582) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 1130496975025029142) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361574202983892762670) (lf 7231871351402665394188) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801187861) (lf 918844280247222279) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 128657491050586) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1130504672546062372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 6494019608349008805910) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236565) (lf 98967589650476) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 9150611997831264501844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658223678075989245982) (lf 138001460691006) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277077) (lf 8781442902787499622436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3293521) (lf 8781532989073698357310) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9150639001836842729524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909065) (lf 1130496974353940492) (lf 15503909065) (lf 15503909065)) (node (lf 16712081609) (lf 8191237149027105013768) (lf 16712081609) (lf 16712081609))) (node (node (lf 647199) (lf 774704907143184412) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 8486484160886587736122) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 134700509429786) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 7453340366678639755276) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 131956831289446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 1103483074916057126) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 738675003700281370) (lf 1941725) (lf 1941725))) (node (node (lf 8117414155484147122316) (lf 119858310889516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 1053962168028708954) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 138003608223824) (lf 6510338129) (lf 6510338129)) (node (lf 3522845) (lf 7010555472807673069606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 3288637449) (lf 128655075131446) (lf 3288637449) (lf 3288637449)) (node (lf 13490495625) (lf 1103466581033435156) (lf 13490495625) (lf 13490495625)) (node (lf 131407411765419) (lf 7231790286609372577804) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 12080734260) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 134700509888538) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 828743699054985236) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 8043744296414825070664) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1103489672254357546) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 747687700647411744) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 8265096202707324796972) (lf 12819095703) (lf 12819095703)) (node (lf 105015844192414) (lf 9150666053121420951658) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789635) (lf 666607517010395144) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 882796791798988838) (lf 3260715) (lf 3260715)))) (node (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 8265123229802647207990) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 134700107169812) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 7231817308207136849932) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 14362001419) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 126458065109076) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043744303020015894674) (lf 134703328296992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 909808493958610964) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 918820094346887196) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 1117002667207360584) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 1130534360165761072) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 999903577189629984) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 100067638165556) (lf 15235063971) (lf 15235063971)) (node (lf 42336097181763) (lf 1103473177297993736) (lf 42336097181763) (lf 42336097181763)) (node (lf 125909316706469) (lf 738665111048454152) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178809) (lf 7453313364872084783152) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 7453367412465659838520) (lf 1138821)) (node (lf 125906229436549) (lf 9150503893848021368884) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 1103463281961631756) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 792708307113869320) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511147) (lf 117660227125306) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886871693) (lf 1103486372377247766) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411994831) (lf 7231889365801174908940) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537312403) (lf 116556688949259) (lf 10537312403) (lf 10537312403)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 1103492970386636836) (lf 14967038163) (lf 14967038163)) (node (lf 1693419988264353848) (lf 828744800714293270) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1279039888305635348) (lf 8855247897879028072492) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276699) (lf 1117009264277127252) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162911) (lf 1130514570298343492) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277079) (lf 855774094523088932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 999903577189843006) (lf 1409392645)) (node (lf 100067236438178) (lf 8043618185729653817398) (lf 100067236438178) (lf 100067236438178)) (node (lf 117661570236610) (lf 1103489670241091596) (lf 117661570236610) (lf 117661570236610)) (node (lf 136355549855944) (lf 1071931485487497224) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1302673) (lf 10469212171) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 1008908579568877626) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 1103473178505953306) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990128) (lf 882782498684698636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1237015) (lf 9150395794262824747036) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 136355146301546) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1130514568285077542) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523735135) (lf 882790193923620890) (lf 8523735135) (lf 8523735135))) (node (node (lf 2214846487) (lf 128654404042796) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705583) (lf 8634103170363527299168) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287299617) (lf 138003608223832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 8781442903887011250214) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (node (lf 1333096278577676296) (lf 7822320307239519846454) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 50033081294923) (lf 1103472078591655956) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 8191020978444014092300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473609) (lf 12214255623) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 116561923440716) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 134701180551200) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 81369766297620) (lf 2023603) (lf 2023603))) (node (node (lf 12416376981) (lf 131951865233436) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669479) (lf 8265123239698251857992) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 134701583630378) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 792724797103849504) (lf 3260675) (lf 3260675))) (node (node (lf 1297054836638056464) (lf 8634058105779951190060) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1597507) (lf 1103458883646619656) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 693629111553441800) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 91265371340838) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1269899) (lf 3539303) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 8486511180285328752694) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 1130525562193559572) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 747674506507845644) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 15301640203) (lf 10134659219) (lf 10134659219)) (node (lf 131953275027600) (lf 14228111444) (lf 131953275027600) (lf 131953275027600)) (node (lf 48933972254741) (lf 16844980256) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 7010456384819777716246) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897477251082) (lf 9150539909450900865052) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639541) (lf 981896877409255500) (lf 8120639541) (lf 8120639541)) (node (lf 14832803997) (lf 1130514569493037112) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 6494001601647080685604) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 109963242962996) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 1130500272620437512) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 6789149491433807593480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 855780692129726512) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 909823887658270768) (lf 155653)) (node (lf 3557138469) (lf 123157382692916) (lf 3557138469) (lf 3557138469)) (node (lf 117111478853827) (lf 1103489669972656136) (lf 117111478853827) (lf 117111478853827)) (node (lf 1612353545167495206) (lf 747672310840082440) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 42334217805837) (lf 3506539) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 1026920779055136822) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 134700240994326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 76971719786508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 15704612970) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 128657222615126) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 134706147213344) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 738672807629848598) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 8412724189696705167388) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 1080976069211586636) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1103512762938409016) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 7010528450110397169700) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3457357) (lf 909828285167910968) (lf 1335435)) (node (lf 8412526040113556504708) (lf 8265105214304626065460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1130488178260787212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023753) (lf 828737103596027912) (lf 15504023753) (lf 15504023753))) (node (node (lf 7527046286980976582794) (lf 3506553) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460059277) (lf 128655343566906) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 134700241387542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913600174) (lf 792710506137124876) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10537312389) (lf 123154631475296) (lf 10537312389) (lf 10537312389)) (node (lf 101716973740197) (lf 15033417824) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650839) (lf 1103503965503078436) (lf 16577650839) (lf 16577650839)) (node (lf 2056379) (lf 8191210135125922136086) (lf 2056379) (lf 2056379))) (node (node (lf 103914386186381) (lf 8043618180232095678508) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 9150621006130030886998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926708973726) (lf 134703731048522) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244315) (lf 90165859713060) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3473751) (lf 1071964470836330564) (lf 9463472261)) (node (lf 3288653861) (lf 112162400469046) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 134699570364428) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 666609712812425228) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 819749693805658123) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 112163608428616) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 1103483074110750746) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 6789095454835348815892) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 102265050841116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772698647) (lf 7822338331533634011208) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040505) (lf 747682206444732442) (lf 1040505) (lf 1040505))) (node (node (lf 6375596059) (lf 8265042159511796252716) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070832476190) (lf 1035953267077333092) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1843420) (lf 630578716770140168) (lf 1843420) (lf 1843420)) (node (lf 3309863) (lf 828753596807315494) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827026571307) (lf 8265096208204882935862) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979607107) (lf 1130496974890811412) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726093) (lf 7231799293808627335180) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940489) (lf 12483387450) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 131955086458956) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 138000118136864) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 792714903646765076) (lf 1859763) (lf 1859763))) (node (node (lf 12349259924) (lf 9150485866255372320796) (lf 12349259924) (lf 12349259924)) (node (lf 135802505322663) (lf 1008916276150272072) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 1130504673351368752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 96762392346656) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1026915281496997932) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542276) (lf 792708304429383688) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473717) (lf 6789194546121779052586) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 999895880608448560) (lf 548871)) (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 134699301863432) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958119) (lf 765686708812726280) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017453136398098442) (lf 3342703) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 8855491097756464660534) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1103473178237517846) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291503) (lf 738667310608580620) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 123159932829786) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 1130496975964553252) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130743) (lf 747680006884605974) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 9150611967044938924060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 9150566961834990714964) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 134702925742142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 792723699739787300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3211601) (lf 1071957873766629432) (lf 1597603)) (node (lf 3691372583) (lf 1026919679543509044) (lf 3691372583) (lf 3691372583)) (node (lf 14430052547) (lf 1130493675819008012) (lf 14430052547) (lf 14430052547)) (node (lf 16712081637) (lf 855758701897170952) (lf 16712081637) (lf 16712081637))) (node (node (lf 253963) (lf 3359103) (lf 253963) (lf 253963)) (node (lf 103915728511117) (lf 900822188511789114) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 1130525562327777302) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 828739302619283468) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295408773) (lf 1117021359777448042) (lf 14295408773) (lf 14295408773)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 1103475378334548006) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 882787996242837526) (lf 2007277) (lf 2007277))) (node (node (lf 990878240020267148) (lf 112161729380396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685107373) (lf 9150593986731289870426) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1130534361910591562) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 6789167522324991524902) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 122052099637328) (lf 10000375941)) (node (lf 3288653833) (lf 123157516910646) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852041) (lf 1130534357749841932) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164155175485482) (lf 6493920523659648335884) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 927837191354318986) (lf 1116987274916986924) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449468971) (lf 123158724870216) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 1130514567479771162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 693635712381304852) (lf 2056437) (lf 2056437))) (node (node (lf 12282224791) (lf 109961632350236) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855638) (lf 8265096218100487585864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287405265141786) (lf 1103483075184492586) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 991329) (lf 8191210137324945391642) (lf 991329) (lf 991329))) (node (node (lf 10671579287) (lf 8486421102795223040044) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 9150639029324633423974) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 630578720528236552) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 855775194034716710) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960827576452) (lf 3457381) (lf 109960827576452) (lf 109960827576452)) (node (lf 90068884478223274941366282) (lf 8634040096878999814198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 1130507970007253012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 6125012663782550487052) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 13690830859) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 119860995244116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 138001057775648) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 855765298966937620) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 8633995046589074866204) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1035937873914544200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 138000521101360) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 882809985133166624) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 9150666019036560490540) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 137997836353544) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 6493992579054663139336) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408183) (lf 8781505956480817807402) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3457353) (lf 855785089639366712) (lf 548883)) (node (lf 99517413499013) (lf 8265042163909842763828) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 1130525561388253192) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 7231916385199915925512) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 109963645616186) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920055308) (lf 1130500273559961622) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090855) (lf 747674509326467084) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182836931262867980292) (lf 1008916274136809479) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824099) (lf 131956025983066) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1103486373316771876) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 792716003158392854) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888236557) (lf 7379508371979579588652) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648923) (lf 9150621005030519259220) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195735) (lf 1130525565012131902) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 828752496758816804) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 909831583702794302) (lf 1409359877)) (node (lf 100617059360931) (lf 1080962875072053300) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430101699) (lf 1130500272888872972) (lf 14430101699) (lf 14430101699)) (node (lf 136355549855972) (lf 909801896888844296) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647215) (lf 810733704162213916) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 8634058113476532584506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 137999044313114) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 855760900383555596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 9150359765465805717532) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 136354877866086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 1130504672680280102) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941693) (lf 747682203089240090) (lf 1941693) (lf 1941693))) (node (node (lf 990895282651824268) (lf 123156845821996) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12684992669) (lf 1080983765792981082) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 134706147213392) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 7453277330577507614758) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 3825508361) (lf 131953610063926) (lf 3825508361) (lf 3825508361)) (node (lf 1646729) (lf 1130488178797658132) (lf 1646729) (lf 1646729)) (node (lf 129207851638955) (lf 7453151215494289850380) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 98964502642699) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 131954818023496) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461164236816) (lf 137999044771866) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056439) (lf 855765297221861396) (lf 2056439) (lf 2056439))) (node (node (lf 118209782210711) (lf 125354795368476) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 8265105225299742343240) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439131) (lf 1130514568553513002) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 792723697592205344) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 9150539918246993887276) (lf 14966579351) (lf 14966579351)) (node (lf 105015844126878) (lf 1080992561886003306) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 882796792335859750) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3408231) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 9150566945342316298294) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 137998642053140) (lf 129206375243971) (lf 129206375243971)) (node (lf 8855504637150434525356) (lf 693631313797922828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5570224147) (lf 14630469643) (lf 5570224147) (lf 5570224147)) (node (lf 131953275027628) (lf 128657088397396) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 134703730999328) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 81369766690836) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738707987) (lf 7896161312436369653788) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825655861) (lf 9150539935839179931724) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 1130507972423172152) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 107757508788256) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 9150404814656219037748) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 1130494775062216712) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 738665111585325064) (lf 15906676933) (lf 15906676933)) (node (lf 3227961) (lf 828759093828583472) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 882806687403638840) (lf 1204357)) (node (lf 810742502000967812) (lf 918833288486420532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840311429) (lf 1130484879725854732) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 8781442887394336833544) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 119859250413626) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464516) (lf 1130507970141470742) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407411994799) (lf 7453250294686092181516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147925139) (lf 1008926172627337306) (lf 12147925139) (lf 12147925139)) (node (lf 1387139475112869924) (lf 126458870415456) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134423) (lf 1130514568150859812) (lf 14430134423) (lf 14430134423)) (node (lf 16712130745) (lf 8781478923887937257494) (lf 16712130745) (lf 16712130745))) (node (node (lf 1279038238836817932) (lf 810742499382820908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 9150566962934502342742) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099727) (lf 134703328395332) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 855774095059959844) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 909834882237677636) (lf 2483134469)) (node (lf 126455515504802) (lf 8633913996089433210934) (lf 126455515504802) (lf 126455515504802)) (node (lf 126457663258818) (lf 1103492968776024076) (lf 126457663258818) (lf 126457663258818)) (node (lf 136355549839560) (lf 999873890375893000) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1433745) (lf 1026906486276390940) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 1026922978078392378) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827023) (lf 1130494776270176282) (lf 1827023) (lf 1827023)) (node (lf 974947) (lf 999876089399148556) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638441930803) (lf 15704506474) (lf 34638441930803) (lf 34638441930803)) (node (lf 12691792317210438565960) (lf 134701315129382) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8523735103) (lf 84667764310042) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228128799) (lf 131952938975276) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705567) (lf 9150612004428334268512) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101313244) (lf 138004682096728) (lf 15101313244) (lf 15101313244)) (node (lf 3326241) (lf 7010591501604692099110) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 1333096279248781320) (lf 8265042165009354391606) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 50032947060803) (lf 1130493676355878932) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224435015574619766954) (lf 8781316788803793485836) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5435957257) (lf 12214255627) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 117661435084876) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 137999715434528) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 738671708118220820) (lf 2056419) (lf 2056419))) (node (node (lf 12416376969) (lf 136349911810076) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669463) (lf 8634058121173113978952) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 138000118513706) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 828753594659684384) (lf 3285391) (lf 3285391))) (node (node (lf 10625756950164884652048) (lf 981879285223211052) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 1130480481410842632) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 693629114774667272) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 999890383050244134) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1400971) (lf 3359083) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 8855446061760190873654) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 1103512760522489876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929871) (lf 828739301008474124) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 15301959780) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011216) (lf 119861129461846) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522516036) (lf 16442392608) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 8191048005539336503318) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897410068490) (lf 954848891365916700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1405189058262908980) (lf 8634085144969901506636) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14832738461) (lf 134702523088952) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453))) (node (node (lf 15235113123) (lf 112162266251316) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 1103483072902791176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7010510420318724866056) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 8781505959779352690736) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 96762929479728) (lf 286725)) (node (lf 6778363941) (lf 125356405981236) (lf 6778363941) (lf 6778363941)) (node (lf 125907571876035) (lf 1130511267736879112) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892579) (lf 8781397851398063046664) (lf 1892579) (lf 1892579))) (node (node (lf 80999653353768227677749252) (lf 3162479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 8855473083357955145782) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 137998775877654) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 6789140486433576091660) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161207443) (lf 16107044871) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 138004682096672) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 6494001593950499291158) (lf 7986667575) (lf 7986667575))) (node (node (lf 6862900449933387776138) (lf 8855446047466539712540) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136351858475188) (lf 8265105231896812109908) (lf 136351858475188) (lf 136351858475188)) (node (lf 69825364451415) (lf 1130534360702631992) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 765702102512386084) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3490125) (lf 101160975990840) (lf 1597579)) (node (lf 1026919682631049348) (lf 9150548929844295155764) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670170696942895236) (lf 134699569905676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081639) (lf 828737104132898824) (lf 16712081639) (lf 16712081639))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 131953878499386) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097415308) (lf 137998776270870) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317645164718) (lf 7010591487311040937996) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12147990677) (lf 1080989262411497483) (lf 12147990677) (lf 12147990677)) (node (lf 101716973740181) (lf 126459138850916) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 1130525563267301412) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056429) (lf 8781505945485701529622) (lf 2056429) (lf 2056429))) (node (node (lf 103914386137229) (lf 8633913990591875072044) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224218816401005428890) (lf 1117010363788755030) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708908190) (lf 138002265931850) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 999889283538616356) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 999906875724726340) (lf 10000343173)) (node (lf 3825524773) (lf 116560447045686) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852101) (lf 1103503963892465676) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 6051198665889813790732) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433759) (lf 11543085067) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 116561655005256) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 1103486372645683226) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 7010456383720266088468) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 7527109337371195686940) (lf 10671546515) (lf 10671546515)) (node (lf 30239992635415) (lf 8043699260418551283784) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 1103512761730449446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040497) (lf 792718202718519322) (lf 1040497) (lf 1040497))) (node (node (lf 4228112407) (lf 9150485875051465343020) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070564040734) (lf 8855491123045232099428) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 7231754255613330292744) (lf 1859683) (lf 1859683)) (node (lf 3408169) (lf 8191183122324250886182) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9731907717) (lf 3375461) (lf 9731907717) (lf 9731907717)) (node (lf 58827831877675) (lf 9150539923744552026166) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1130500273425743892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 7453160222693544607756) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 1053944574500093959) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 136353133035596) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 134701985955872) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 828743700665794580) (lf 1728691) (lf 1728691))) (node (node (lf 101165137297544) (lf 900805695837372444) (lf 101165137297544) (lf 101165137297544)) (node (lf 7010591510958326464662) (lf 9150611991234194735176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1130507971886301232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 96762929217568) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 1663171) (lf 1103466580228128776) (lf 1663171) (lf 1663171)) (node (lf 195719848542244) (lf 74772159660040) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506485) (lf 7010555475006696325162) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1071953475720118320) (lf 155659)) (node (lf 99517413499043) (lf 136351522422836) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747322053) (lf 137997836746760) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 765686709349597192) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098436) (lf 3408241) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055131661) (lf 1053942376819408950) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 6789149493632830849036) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 1032203) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 125358956118106) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 1130500274499485732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 747680007421476886) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618172539877081226) (lf 1053928083168247836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 8412724220483030745172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 138001460625470) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195157) (lf 792723700276658212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 873787397950750852) (lf 3244369) (lf 882809985938522174) (lf 873787397950750852)) (node (lf 6912598055) (lf 8855473082258443518004) (lf 6912598055) (lf 6912598055)) (node (lf 15503794371) (lf 1103473177566429196) (lf 15503794371) (lf 15503794371)) (node (lf 16175112393) (lf 7453367386077380771848) (lf 16175112393) (lf 16175112393))) (node (node (lf 385035) (lf 3383707) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 8043744288718243676218) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1103512760656707606) (lf 7449747535) (lf 7449747535)) (node (lf 7584210993) (lf 828739303156154380) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295670933) (lf 136348771008632) (lf 14295670933) (lf 14295670933)) (node (lf 103915996881045) (lf 15301853284) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 1130496976098770982) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007261) (lf 909809593470238742) (lf 2007261) (lf 2007261))) (node (node (lf 990895282651873428) (lf 116559775957036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685107357) (lf 1008926171754922074) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 16442392656) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 765703201487142950) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 130849266401360) (lf 11074117765)) (node (lf 3825524745) (lf 125356540198966) (lf 3825524745) (lf 3825524745)) (node (lf 1477229061188648968) (lf 1103464382010146836) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131407411962059) (lf 6789068428839538032652) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 94567329153068) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 134700509823002) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 738671705165398036) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 117658213859356) (lf 14429708439) (lf 14429708439)) (node (lf 105015777091763) (lf 9150539933640156676168) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 1130504672948715562) (lf 122610379350219) (lf 122610379350219)) (node (lf 925793) (lf 882790194729222170) (lf 925793) (lf 925793))) (node (node (lf 12819095707) (lf 8633995055385167888428) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 9150666050922397696102) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 5682263782215928414216) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 855775194571587622) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3506533) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 9150548930943806783542) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113813212455107) (lf 1103489670777962516) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 6789095450437302304780) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 123159530176596) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 134702925594656) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 7453367392674450538516) (lf 2007253) (lf 2007253))) (node (node (lf 50029725442067) (lf 8855355975473992138780) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653869361651826838) (lf 9150639012831959007304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 138000521166896) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 104458973855776) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1080958477025542188) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1103472077786349576) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 6789140484234552836104) (lf 15369789637) (lf 15369789637)) (node (lf 3473719) (lf 7010591507102250238000) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 855785090176237624) (lf 548899)) (node (lf 125906229502117) (lf 9150485879449511854132) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 1103512759717183496) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 7453277314084833198088) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 3424627) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 112162668904506) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849541) (lf 1103483073842315286) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090831) (lf 747674509863337996) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981046450943836164) (lf 1008916274136809483) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 136354072559706) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1130507971080994852) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 7010591492808599076886) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 8264952087519248678956) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 1035944470984310868) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 1130534361105285182) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 828752497295687716) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 104459510874174) (lf 2483101701)) (node (lf 127005875298467) (lf 102266795671606) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909059) (lf 1103483073171226636) (lf 15503909059) (lf 15503909059)) (node (lf 131956832239816) (lf 74772696924168) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 8855419042361449857082) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695947) (lf 1103472078994309146) (lf 1695947) (lf 1695947)) (node (lf 16175194289) (lf 855760900920426508) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136283269) (lf 774704906270769180) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 15436071014) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 1130507971215212582) (lf 66526963769429) (lf 66526963769429)) (node (lf 1810621) (lf 828746997589868570) (lf 1810621) (lf 1810621))) (node (node (lf 1302559) (lf 125355869110316) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1117012562812010586) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 138004682096720) (lf 6510338081) (lf 6510338081)) (node (lf 3211553) (lf 792724799251415078) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 3825606665) (lf 136351656640566) (lf 3825606665) (lf 3825606665)) (node (lf 13490495625) (lf 134700106776596) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234498250) (lf 666609716033650700) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957261) (lf 837769590141796359) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1130525562596212762) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 882786895388737556) (lf 2023651) (lf 2023651))) (node (node (lf 963870386419851410) (lf 126454307012636) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091735) (lf 9150548940839411433544) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 134701583564842) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 90165322481696) (lf 3227907) (lf 3227907))) (node (node (lf 14966841503) (lf 954857687458938924) (lf 14966841503) (lf 14966841503)) (node (lf 105015575691422) (lf 1117021358905032810) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772475619) (lf 6493929528659879837704) (lf 15772475619) (lf 15772475619)) (node (lf 3326251) (lf 909818389563260966) (lf 3326251) (lf 3326251)))) (node (node (node (lf 614411) (lf 3424615) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 981884782781349942) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 134700107235348) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 693631314334793740) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 15033171975) (lf 3422773267) (lf 3422773267)) (node (lf 1080961229026328720) (lf 131955623329876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369477) (lf 138002265882656) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 1071938082557263892) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 8265096193911231774748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279136309) (lf 8855401037858544992332) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 1103489673193881656) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 107758045659168) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 819754096684089396) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 1103475376321282056) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 6272640657369000624136) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 828759094365454384) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 882806687940509752) (lf 1335429)) (node (lf 1026919682631049378) (lf 7896161325630509187124) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377182341) (lf 1103464381473275916) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 7010591485112017682440) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 123157785346106) (lf 130304007577771) (lf 130304007577771)) (node (lf 990904631520952460) (lf 1103489670912180246) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913796814) (lf 765688908372852748) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408787) (lf 119855223881739) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112869908) (lf 128657893703776) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16577716439) (lf 134701180911652) (lf 16577716439) (lf 16577716439)) (node (lf 136905708437688) (lf 7231979443291280621590) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86322065875085) (lf 100067101294636) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 981902374967394390) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245099679) (lf 134703328460868) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326231) (lf 7453367401470543560740) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 909834882774548548) (lf 4630618117)) (node (lf 126456052375714) (lf 9150422830154240180278) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200129730) (lf 1130514566540247052) (lf 126458200129730) (lf 126458200129730)) (node (lf 1925227) (lf 1071931485487562760) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 1116978478823964700) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 9150620990736868098106) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 1103475377529241626) (lf 1958095) (lf 1958095)) (node (lf 974931) (lf 675621313334919188) (lf 974931) (lf 974931))) (node (node (lf 10256777031044682629126) (lf 7527091322972686172188) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638441930791) (lf 136355548954736) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900407449987498056) (lf 137999850012710) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523604031) (lf 84668301180954) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375612447) (lf 136350985551916) (lf 6375612447) (lf 6375612447)) (node (lf 69823216672815) (lf 1035951068054077536) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101313244) (lf 1130534363252768862) (lf 15101313244) (lf 15101313244)) (node (lf 3162407) (lf 7231952430489609371686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 1333096279248764936) (lf 9150485880549023481910) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 58829040083011) (lf 1103473178103300116) (lf 58829040083011) (lf 58829040083011)) (node (lf 9224444022773874507946) (lf 6051207673089068548108) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288604689) (lf 12214951990) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 123158993305676) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 134701314785312) (lf 5839151171) (lf 5839151171)) (node (lf 2056403) (lf 6789149498030877360148) (lf 2056403) (lf 2056403))) (node (node (lf 12416360585) (lf 10470015004) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841239) (lf 981894678385999944) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1130525563669954602) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 855775192826560544) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652048) (lf 8412724198492798189612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1614019) (lf 1103463281693196296) (lf 1614019) (lf 1614019)) (node (lf 15772442787) (lf 693629115311538184) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 1071947978161913894) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1663115) (lf 3391851) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 9150593966940080570422) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634004080183119200394) (lf 1130534358286712852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 855760899175350284) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 15435874315) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 16845045792) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 855766396733489174) (lf 8523800663) (lf 8523800663))) (node (node (lf 102814874558611) (lf 8265105201110486532124) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 8855446073854818779212) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 138001057972280) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 747687703466000420) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 116560312827956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 1130504670667014152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1612353545167495266) (lf 7231871349203642138632) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3506491) (lf 882802289357127728) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p39038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c46de89d9027a1e543a887b503ba16b42d890f08f7f229c3df5135a26a03048a65135989a098c8a28d0701a60b64038872b0e5245246b19135229a075c0e981cf1b7e32c466c81b1032a03cc02e90e521ea1c8488a80b70592352411d833b027a1e543cb87510eaa1ed43d181dd02f205dc2c18269131d453613190eb228944d6131914505b2444c62682631a0e00a48878cd9032a45246b1872b0e4e0aec0f68d490592017c01680d321ea01c439187210192075c0e984851b7e32c46d690e501e6151489a514b91521e8a8a4cc4d04c6451468380d321ea0b64038828b0e4a1c8c3908299051234ac014802d007a443c66c8195010e1dd43a887a107aa03240eb81d3090a36fc6588dad228f03cc2a28178a28b1cac39387250e420ae415e807d05be44fa8a1c72513b9450615e913f83de0a2289ed1371b5a44ee2558db6a273032c1ea51378e461c8484e513582f244ce05b91318f46442e4548782903b05e43d187a70eaa1d743c1881d016e003423350eb8e4a1d8e16c83d484c71d8c87e8d631a0e43d488580bb03ae074c0e78dbf1962336487290e921d6098a132c7a711122072131c0f300ba01d439287230e42445405b826304ca2b040bb8ab50f42160c897c751225b1ed40ee511581e6017488a512b80ea0b04890c0df2251442e88583d322420d8c6a48d870496444c16c8d72a253076c893c0b7224b43b43da512382b206ba890d10b07a61c9437086d506da447e17183d4a23b1c94391911980f6062a874d0e9032a01e4626510b8e4a442c88c8d7307aa02ec1795119a1fa358c3b1828d1a560a3c626804f00f2442c8818d072222306488c8191013e43841aa911b849a352288cc05b01be43d416080752226075c0e981cf1b7e32c466c90e5222f03cc05b91158f021e0c3c287510eaa1d643da87a30f3207740bc8581027d444e39283d4a223013c03c872b0e52039410e809f0052057c0d7910f839e275a885c0bd018643f46b1876305b235cc1468d2b051e3134027809f05c635240639103009e087401489d7221609340af8c18a21b1e6c44487c2a2171cac39481aea2131e54453876aa2070dfc1e950fb8f6e2696454878e8fe702dc3c087510fe623263a2837c8ec7232439283d10ec60f52464d10311911d8e3b182e305b235246b9824b048a361c69588cb86fe087a464c7231196232487d90fd1ac61c8405d81d703a6073c6df8cb119b203cc4d290e2a20f22bc44950fd8e4a1c8403e90fc93b303b407989d8a10b01fc84251058ebe1f12881c7230e42075c0e78dbf19b244062a290e290ff22ac43f50ff8f8a02dc3af8788a1df1c9439190eea1fb0b7c14250fba1ea341a10fc21f003e089a87cc72521ef0d5c1e850f5836e1c9439181b90376336465890f380f643ba878c5a71b7d43be081818ea1db229c3c049a599b2341c87490e500e61c9439187210a8a276c4d2826902f21e8c3aa8783016e43ae0708db6a1d306440c9819518fe3134873c04d013d439639187210962438e84e8daca1c31c9486fc0bb21bb02f41ec50db85c641660f6823a8ec71c943b183d093df0b8c4f6c1ed047927a62bf85c093cf1c9403689dd817602f41ea48cf809601b23b1c8cf0e4227743b189e893bb1b54366905891630084016821c8ec7233c4f889dd13da18844f386fd0b9a27bc458876310ee17fa4f7c9f10e520edc3a187490afe16f44f149dd919e1d1c4f849d999b2275e3928723139301ec0c749a9897a16aa467c745119e2724317874b13dd233e39189dd0e4a26a44678dbd0e521b7c36685330a7227644eb850d217a047c0c6893702e2336286cc4bd0a4d435e25e85bc87a71c941e8c3d3018e0f4286ac7250e420b9c35490d381920f523f8c6ef081e15e428547678ece1fc285dd0bb0fed4346377871ea19f07dc0fc86e88ecb1d9445250cd82a20db2865c1710335432645587e0a18f1bc486345198e061462863c30706654316846802ea187013c11050c1875e049c85f47eb915e1faa85fc6eb06120e1419950bd8dde13842bd81290a1922b645690bb915e1f7a85cc6ef061204bc19950b789b613fa44bc30104620d2a428c8970d9120ee450883a8ed31da44288546a16b216443287fea16720dc858c8af10a1210e28c8837115e210a857c72507460e9418a82828f5b1eb43f1c8a10fc542b60fe82e1050542ae16f8280a1530b7414150a78a56429626c84fca14700740158422a1430e8c84d807d03de0b7c141509f8a42146c086506b87ce41aa84ec07f096e0f9c24243a78e4a0eb41d3509b8e4a0e9a2d1c4bd03aa14842d15099887a1c3c21d509791121e6a84ac43d2127181c30886e8a1230eac1848330a11f0314017508d83e207cc374508b8e1e12dc21e5089896e10ea843c07f0e423054842c4b90909420e26080cca10315d4251507f8dae1b8c293507d8956134242ec8a710b941ee2ba84a6a0f327041d68aaaa0ef26fc1d68aa8a0eb03a4036507388ae01b2838c8a7105541be08e820f005d41b616d86a6a0d701fc25b847ca0d31ca42e245a59816151460a45a18b4a03242d050678436084c01750658ce61b7c36890638afa0ed439c50618afa1ce282fc2e1050921a64558868a0bb15d439c505b88c2152a82cc3830e3d415e0858188a0ab1394273802ea0a707d416e8242a0a30de452485311499) (ReplayFast.packedGroup 6 0x98c87e8725118a24cc62e807b22721d5262ed195190606e4643493384c643f41e988c50c8206dc391872506ae1d641ec80cb232207140dc91571a0523160db8ce5037206ec660875919251d56320824d036e1c8c3908be5181607042428be90056275a1e9c24d04c643f48ac83d317f245c43aa43d3848a45648ba89c104c643e4161805f21fa057c4628d0d1916317403a81eb01de0f4c8dd48c5a2ea43f4499807500e22314619837f222124ce8ac917504c643e4161805f21fa24cc6499169027a1e6c444878722d602da499c0490d9a1ca436f815f0a1a46ac8ac91751382098c87c82c300be1cac391872503d60f441bf9111044e08740da8025005206348dd88890f3646f46558c510bf2328427d8c21033224ca8dec13d01e603bc62a51bb80be1e1c3e180b70d1608ca8d5c24522b209348ba90f900be43f439587290e461c946438ce517da46ac66e807502be316407783d1027a0dfc3ca9111043a229c61481b5004a00a43ba803b031a021c0cb8cb4a373037c67d51b784da442e05b910b0f9d1f3645387cca1eb12cc25791371b4d1d5602f8263058e01d405b87830eaa1f3c0f5826d0c8243d28dac7230e4242746aa51b391361f028d8c13d192546be122824d17e146b6149828f1a1946ae02491a9848a33728bdc7b921ef226c3b750f58e461c8484e8c0a80df1c9487b826500de467464790f503763382037c7250e4201bc0398075197a34bc0e7917aa33b037c67050f584ca323c8ce805d04c64694163872521e9469e0c881daa34b12bc69f51a380ba02dc8b18144a33b03b4079919ca343038c05b50bb863a42ec1c847f7915e1fda8cfc3e1094d46768878cbca337037c06d8beca3332cec8cbc745167946560dd81c119691f863f0831ca32722a43bb51918e461c848bb518fa2fa31228c6c5e7220f1b2488388668e771cec5d9518b809e027a891d1232309462645487cea2fb12f48be51878f02229c3ba518580f2011404f51238e561ca489151838e561ca4022804703651d8605b87610f1546063c280b6a2ff1c9437086d506da0f428bec72322ad45ee4eb82df22f300a414451758e4a44528abc5210b5543be3918721096642746b5475980f643ba132c265228a43f4131875922ae30ca3eec05d0fb945ae2578d58a2d303b4079910f1981455e6a580d500e20b1c171872519ca0f441ea8363036e075c0e78c931abe45a4660475984c609948a282e30e561ca43928075059a45ac1e883d506760d8c0db81d7039e06c48ba828f22f212d406a828f0eb2321c8ab8c82a2f3340c66b9157832a24c23acc05d059a01d405b87850eb21e6402e87230e4204f400980f322ae45de84e8ccca2eb30a46108c49184a037c02e9173896a45ba3afc0e3095e1d7a176c2ed016d45c62578c0ea2d7098c132916b186945be07987dca2db017409e516b859a01d4171872519d20f441ea80d306c606dc0eb81cf192a35c46619169832a12d488b426584ca0b8c8b05167a2c602da3eec7dd016d459644d8798a2c71e6444d8784a2c307b48afc61304791f761e987868ebf02dc35882ed8f120bb43af87dca2bb457466b81c9190545760e081c51959454e3208ca2a26b01cc03a8cc084cb0b8c392826507a9359666181c1192910be453879484cb0994395872705c601e489a82b504c61ca405d81b703ae074c0e7915300ea0b348ae823b047a0d546b2804500da027c0d7811b085e00ba8aecd0f191632e466e8d2701be12d488b80790322064c04f804d18b9445e02e9116a1db02dc876876aa2b3037c0718cfaa2ab427467b5153839e074c0eb81b70e4a352c6608c931abe3394163807301e6017425a80df21eb02dc3c287590f3243d41e8514d85c60d5411d42658e561c9c1718079226a0ad413187290e461c8400f8029005a443c4ec80bb019206dc0eb80a3013e12140d78487032209940e9915284cb00a488781e50e561c9c1719135056a01d4166915500ba45348ac8cc31ae235ac07984b50a8a1904235826502f1456e44487a6a2b3094c128828d22ae35ec0af8c0aa2af0b3403a87230e4212cc32089db04da1f3c3aa8783016e037c65a85451a0545366878cb919ba349c68e80f301be45326b2d15717f609546b2515784a609445ff51558e561c9c1719135056a1c948aa83d906aa0d8c64c8c9504a2322a8aac029221e00b439187210192075c0e98485192a322c6418ca3195a0a34320854513b5454e6498ce51a9633046af8d5501be0b1c03980f3229b12d42a2881ca26b1c9439081f50511098e131914f22a2361c6959135228609548a64ba184162e828a8c72506aa0f428a7c2631a5644d48a18d490492453660c9149808a43c622a806c8ebb0b7c1ea43d38eba1e6c09e4263a26a098c15082a91ac635cc03a82c107a606dc0eb81d3039e36fc6588cd91a0e439402e80df016e45248788d48a22b0cec1e850f181be09341258c191b0e43c488a514987a606dc89a82630542358c03a82a91ae60b040eb8dbf21ca074c658805d1a0e037c05b87850eb21e640e78cd901e6031c0f6911f847643d619d813c87a70f4c0c8911d19b244d413182a91ae627646a4824d049630646c390f182be341c0c98c7e93b31c9488f4751838204f21e9cd07226a098c1548d730e4643d406f911301960b8c6a4805f07a60cec1258d8706ae)) (q (ReplayFast.packedGroup 6 0x12d487252318d6e341a917c0c701760bec124923304561d640e786e10daa08a41b881d100b61c9451b8a59245e0eec91892352472349c3a086b71a5548e60e8872923ee357c91c86b71ac635642e087410b6a2a0291cd1f7036e032405d80c70e420bdc35282a91ac630cc25a874100e202dc1e38787246f2224402523599ca47dc66e523381b2037467d5231859e08ac0b6822703a206dc06480c700b61c8490c88890f361eec40283c72442340c3a092091a0d48860db80c100b61c8c3929220a45f08ac0b6822703a2073c0db80c9018e030402d87230e4a33c468b80d923ee354490c88890f361eec910c13d03b603b4910422b82da089c0e7822b069209341248d67245a345a892c0b7224a0782916d1f71aa2032405d80c701821ca439187270e420bec8eb86b71b2e19046c5919f8902467c242422b839e1d64115922b849a486a115c7591466308401981d1195a48940e78c9d059e321c06c81b700b6031c91380b70f0622a43a98781114e1dd40b682270176030439187250456117c0c68191010e48a614582f288bf1d6464380c901821c8c390802b01da03f4242801918a2328c22f8199011128ce3ac8ca10492322c519918aa44f01d40388c93241a3082912c7230e4212c4911d09d194548860c8818ca43f12c405b521d896244e290dcd6706923252519c7591466322a90cc2c903d601d439087870f8602dc11985fd0d0e1aa48728dbea42f03cc0e0807507160d240bb91f1242b45943d247d590c21f5289fc6b70d41343e39087251a1e352c03e913ea423484466c51f783de47da909c4851a3948461c58d62901f226c407520f8d6e0bea906c0790e421c9414e8284a4170b6c904c6b70d49481e8c380b6a40b013c150920383de0872900c783016d44c61c580b7226205da838c0b7099a41c43c051ff81b233828fec0f101de32f43ac8c8ea37b1c8c39291bd027a01ec076818ca3f7352c1c58d66a3f301f48e851f78e421c9403e8299050d45360f6914ca3eb016c068808700ca47ce87b8778a3e303cc09e51ef871609aa8f6c74d16c947ae39281cf0ec547a603a826aa38b471405b47e191561f820c5c07b0e561ca4391872505ae0bcc05d80e70316479e4eb80fd0369470e1758b38844f470c3a28226a3cb0b541444227920a3354030822707061c8459d51d18e421c948e842278eb21b8436a8161044e0daa3fcc8ab0ff1478e02d80d90376076c09e91e1a2ca1ee28efc8890fa54776394872323a9476e41a88070efd1df63ea88610ef9335666a87290e42334465a85c50b762c7a8ecccb923af039c15482f2a3ab17142d051d38e8e2cf28c5c07901ce0aa48c547618ec220d28e8c1f505ba0a228e7ccbd049a330a8e6c2d7047547263f287c991221f228e3c01d008a06d40c65127a24e077a8e2c8890f0d24168b889048ecb1d9441f50e785ae416285dc2451a2d28ce3958729018e02ec8e482f2920b1c843928aa50e42294c3908725060a470c8e2820107a224141b98a332176282a519c9050e420e14873490599921c84482872b0d9a1c8c37087251aea28cc8e38332a3930aa40da406f80de34c28e2c72b0d9a1b848e291c9066d472e3098240a3931c8c390872507a2241466491c7823a049c0c651c5a3861c843928a3307a2282c6ba8d17070e082c594862d0e8e2ce2519c6cd0daa1c841b9837906ea1c7c51948539156214a8e1c721167947063c480b6a37f33243ac8c9c907322ac41c51ab86060c7a8cac303072145fe1448d50a2e31c843928aa50e4245c41dc8b3ca2e31c84529516b8e4e1aea5eac74b17a94566181831ca27344dc6c551119b1612cc6cb510380f61c843929102a21f073c1ec5103850e0a1401480c713ad439e3a28b3a8eb307343ac4ca180f61c8c3928ca09a2701ec3918725006600d461c8c6d194303f40cf818c98ab0c141dc83908f1f1e3c454876c93d733043208ccc815b0ba44f58265015a092c12882571a1231545fa40ad85d227ac13280ad1a6a09141268d1317fe31568a18c07809243c24f5c72505ce27ac1ea45a58b4a2fa24f5c2e7015a1c8406481d30d5218748bf49db86ae0f62499c2531a1123160729184844f03f488740ad85d202b403782e70e561ca439088c5222603240e786a9126606bc092815f05d201bc173872122260324354822704a6183c5fa422785ce1c8488980c90d4a1aa488189db1a12188411349db85ce1c8488980c91333183c35449339266032405d80c11332269c4ed89eb032a183c67049eb8c1e32f24edc60f1861269e05d80c121cd266639487230e4e1c8449b809f014a00840288485093924de49b8999183a064c61249998332065462a493798b232d40cb8c28926724dc3a28934918b1c941c183d0815b02b4173872507aa0b9c39080c907a71834354417385ce444a056c3d3015a24cc0db87230eb205cc13190fd0e422314320909d0eab33dc0dd8ca282e702b41e981b70e461c8439289db134e09140b987551267057462e47558e4a1c844d38373076e1cac36686e113ae00a400e80fd0eaa0cdc4cc830321751d56392821d06fe0f42056c3d3015a06dc161805f21fa1c8c39087250eaa276c4d389eb049a46bc0b9858917f22fa40f589d704da00a400e802b01da03f43e88221210e2f8444d85f918161d5c60383dd008600623aac3d3036e) (q (ReplayFast.packedGroup 6 0x47c28bac68719c13186391872514962c641dc8a9c9333151458c46878e4a1a1c88a86871332075c6a2822b197a03640db805b23e21e5445387b503c216d469f4999a2ea075c06c822b036e0324063805b049a47f41138249198632e48fb8cc1243222243dd91d503b51a1e4cc8c61049a1a1c8fe822b0e42031c0608725050a02ec1138cc319820bdc35b8cd90c824642343cc6113320924126822b0e561ca48fe8cc319720aa40d88686a3fb03cc8f191d583221a1a630c999027608ac0ec81b7018e016c65e8d3701e647c48ea91e30f3230c40c881931136318440189a723fa34bc1658d0987160f0a4ccc13b0456076437086d506e203640db80c700b6266465e8d3700e603cc1a091d5186247fc0c8819318c2269c14591fd1a5e0b2c1c592172316342401b81e91a8609ac3e887cf113622a43b787990f6e019409f852f03c1485e1158cbd1a6e34bc1c582cb0516318469a8073036e016c39587270e4a34c415a917115560cb41c392171a92469433d82eca42f032406387210d52189c35251fda41a0a848fe51ffa3aa30c41158cbd01b206dc06380c100b61c843928d13071634bc144920d03de47f64998d30a3ab08ac65e807301b206dc06380c100b61c84392819503b6344c3dd838b111234bc3bd8285051600cc0434d1381e601cc6898176933326641a4813b21de475401980371872345c8c5922aa3ab08ac66480f30276076406c81b700b61ca439180650ed6229c3ca813f237714548ea517f818e0304390872503ca07ac8bf50ef9b1e11346c9499984561c9419d83d10692332407980d9036e016c0c890ef03ba1ee444d876f0f32266409f85151b1e111406484491b12467e1ef843aa1df1c9419d83d10692364c2dd8d8e93331cac394822b03620644392833b07a20d24664813b03b215fc06c805b00ca00dc12689992435344e39187a50f46226c45487990f6e04fc4c7c1dd0a2a16b42d047778066263a343c22b019202ec06380c10e521c8c39387210eee09343438cc3044e092465c91f705f61adc66c919f13d51a1e0db824d01b2016c03991f10f3622243c387c30d0e0924689468780b606dc8f8879b11121e5445387750eee43bc06c80bb018e016c12482f305f60a2c8dd868705a21adc8ec51bb80e6031c06087210e4a079400382891866263e0ca80868d0f1e1c03981b7016e1f0c06480c70e461c8439282330bfa1aa48ec868723762ecc5608171131d47666b191f71a5543be02d81b723e21e6c44487d30f861e1c03980d9019202ec063872103d60b2405b82330bfa0bcc354828b04da09ac90c86870716075c6cb477781b206dc05d80c700b61ddc03991f10f3622243c387c30fa609341248d13241a0bcc17d91d7051634340f582c90d6e09b405b82330d0e34aa689c1b70192031c3908d0f03d60b2405b823321de17f43548d729333031c90691d71a4e34340eb92171a2d1dde11580c7049a09248ec8cc2845706dc06480c701821c8c39087250456489c917877719c24934697910305120a2c014802d031a12140c88d3b00ee492c8ff81db23c61eec8fe888918c21dec650808718611dde06480c70e4247e492b899924921dda4ccc07500ee46d23bbd1f9039e06dc02d87771aa2339406c89991a2602da4ccd1f90192031c39082d31332358a689d22723f2339406c922f24b11dde919922f244e073c0db805b0eee0014689813d0596459a3bbd233245e489c0e781b7018e030402d87230e4a1ddc0c6802901da04f43cd88890f0e02dc16582cd047a18746cb477780c2496c91e81cf24b649740c89257245e489c0b68227036e016c05b87810f0a1e1c91088a7113622243bb87b50f3220141478267028633a46b381dd0b0a0f2292ec2cb0582359a92dc1cf036e0324063805b0e42496c9199221016e0b2c16689991b2d48869179227036e016c3c08785114e226c3da8799027a03bc9108c291942316292dc1910eee0a2c0c5477781a248bc91381cf036e032402d808723ea1de43bb8445113622a43cc8783028602dc28a82cb059a365c30e8440a4af47e4917922703a2073c0db805b1b2a340c6af80d900ea0b2c92b80b724b31e043c288a711361ed43cc9220a4af0744391872124ab4944929d09d1b55494606480c70e4212cc4cc8dbea49f19046d5522f845606dc06480c701821c8c3908725245e47fc670924b249a34bc8818289051600a401681ef031a121468481911a7601dc92788a90eee021c618920d04a634c2927c7b703b54936115816d044e03240638721226e34ec32083d31a91492e0198035186232846305249896a2664872524785a6358a922cd8b068235ea921c7230e42427468e5241a3f248ec686523fa13a362a91dc0c720b148be19d80c72395489e115816d044e1d6464791f9192644dc6518641146632c2912c5b509a528ce06480c708bf1c844cc422b82da089c0e881cf0eb206dc06480c70182016c39186e10daa1c84392822906e208ac9178c87193a32b406c82cf244a48ec9138a33016e30843c087830f0a00cc45388a911361dd43a987c10492322c8fb8c9303d6117c119818d0bfa064435480871962099c3a08a40a4771d64917824d192948be030922f247648f606c919b19d148ee917822b02da089c0e881b70192031c02d824d049233a4687921911121e6c3dd9220a473) (ReplayFast.packedGroup 6 0x492413182cd016e1e1444d8799222e44546565117a4861a1c8fc925b04560f140ec924904c60b3492a9135036e1c8c3908545213a33dc88b8ca2a48708ac34391f9226a49540db805b24b60f140ec924904c60b3405b878311521f3c3918721032205c49308171032208ac34391f9226a0f1c92a81b700b6496c1e281d92492098c16680b70f0622a43e787230e42151484e8cf7032606546388c3f2316269c1459242878b1a1c92a91f924b608ac89a81b700b6074c92f838b059602dc1e2878311521e8c3e79246a4ab032406387230e42117c91c9254878b064434391f924b6074c92f82cb071608ac89a81b700b61c8c39080b70f061e1c45488890f9e201492483c51b7e4986681909d032606546d58c7b189219044d3828b04dd0f1692f82cb0716151487187410789438e391872121c5497e39187211b2a42742a28d8aa4b746d42a28d5ea49b35441668d96931f49344c79256a22b44548f85259993230848c582551915490e115868723f244d4135826f03d234ac3209242a48f05dc009826b0516491a8eacc931842322c4d381e923a9495e02d813ea4a7032405d80c10e461c8424080a1187e15146245247878e490605d80c705e548ee34391f9045648c6113922193d63362909c64108d9478e0db81da93071c8c3a08545130546461659246a2ab145489cc0f3027d361e8ba8d02958343dc41743c78d0e032406383c71582359c22f826495831a1c8fc83c71a9608ac661838b0192031c39187210e4a42746b5845f1ae628ce320873d15811a06165838b002a005c0be846504e10f1e3438a33078e08ac34391f90e461c84132868122ea33246cb8d511b2a488489c46818d0e47e41e3822b0e421c946838cb519ca0e2c55286410e461c848aa467d8e461c8492943c7a4ae1a1c0648721018e1a94132872b23c60bac8fc922f04561c9c3928681078e33646b19235056a07b434391f90456484466c81b7018e016c12b823b1b0e0cec1ac83c31962464440143c78d0e032406380c10e461c8412983c7047649048b8802d03da190490943c784561a1c8fc9135036e016c33e80b70f0e22244028781114e1ed4391872106760f1c1e1867b19aa2c4c0b881da8d0308ac34391f9226a06dc02d8cc91b2e19f405b878504a6095c918467d8e4219f43408b3ca3c71a1c0648721018e495c352826523f208ac391872524762d0458a8aa71672099c6b18cc11aa21d040ba81710772357c0ea91e3192548ee34391f901921c8406392570d4a0994917822b036e016c89a87210e4a0bb45a08aa716721a249088d96a463345c918889b247632743cc833b23e1495e39392490d7549366ca81d5193949265198686a47b1e0405b52358716268a918cd171aea0d6491d522fa4ba0b146a8522da13a12ac6d552178e461c842589176a2034864661468781921c8406383d30d0d1dde1c58ab08d0f1a1c0e9877721cb439416882d31a6d43966a482cf1b2d1dde919868703a6485c06380c10e421c943bb8d491a0e365c6df90e51ac60a240f782491a5543961158cd900e606dc02d90e5016e1e0c45487cf0f4602ec3918721071607ac135828b21d244040bd4777a4661a1c0e9921704561c8c39087771a8a365466b922d1abe0e2c91784b324a548be9168d5f03d608ac66b8073036e016c3918721016e1e0c45487cf04e21904929522d818e03043908725051226660f782491a4d1dde34381d30e461ddc9169231245e48d469b8d3b0e82266291ac0c7049a343e1248d0ea46308ac8e7522d8eee08ac91691ce8eef08ac39187210eee089c65e9231213a27aa918c22b185b47dc1248cb88eef48b43bb8ce1049248d23bbc4b5246606dc02d8073016e48b491787871112217c3c088a70eea1a1c0e9822b018e03043908725246248f43a08c2d0a8a3554142920d05161ddc61f523d80e6031c06087210e4a3544142920d05161ddc61c4c2d836e163c2da8d590456031c39587290e4648348fb81b1130606541248c2ca4631cac39487231a6e34ec69787410a8a48340d88c31032a260a917c0c9018e030439187210e4a1164242802d051246d2916c4b5246606dc02d8073016e1e1c44488050d0e074c3918721213a06dc3918721245648846c5522b8e820e2c1e252238c822ad2343c687018e03043908725191e488c649828903de092464552278a4e110a911c687191e488c658824d24323252911c687242e32b41158c830e461c8489b8ca32443151439dc6410e75485e34381d5191e093464a92190456320c0eb8c9d0492322c8fb8c93071647f403982cf190e03640db805b242e32c4391872104e21f3c454909d0f06328c25980b6a42f07543438c8f049a325490c8cb10492322c8fb8c930e461c8490b52198192031c3909208a42f190491151fd818e0304390872503ca07ac1448c92a2ff1c8c39084b322a945ce14582848d0f1a1c11591fd22ea45cc65a517583ae33c28b9c07323fa45d434381b70176031c02d87251a060934124917f07a233a491a833b05f648cc1649173246145fe0db80bb018e016c8bf8d671a2e0bcc17d91f723ae1adc916828b1aa230e46cb82c901a212d48db51ff9156225644a86c8a3fb45d4343822b196a01cc1a482cf036e02ec063805b23e21e6c44487d3049a0924674923505e607ac1c591d5851609aa8c8c89b0f32)))) (q (q (ReplayFast.packedGroup 6 0x16c88a5265898236da8aac17500b61c8c8be84bd191e45542d5526380b6486c0a18c9482df05bc930c17524b31ca492ac723249f12f4926c5c50b4d47666b1807d23a2352412491d8a41b0b9422f516f82ea353a8aecd2f049a352a89ec2c5059e34c21e9c72105c20f4a6a7c723098241a42d3475381e60d248d1416f8e461c8484e913d02de03746d9445d85aa48320b7cd4f227a36fc6d584b300e605b40ba805b0e4a05bc6ca87531abe0b3422e8d4505c60f6419d836322ba45bc1e2445da27a1174875c17521d51d4e0ba87250eb905be6a7913d1b7e05bc8fc89a71abd05be6a7913d1b7e12cc03981c300b60b4c05b878311521f3c6a2816f1abe19041c581eb04e105be89e8d451a9e36fc25980730386016c16980b702de11761268d7082df01f43c188a90ea61e044538775227a01cc02d87210e4a0b5490682850512312414581e5006648ac043845d02de00628f8d1f1194d492605f82faa4870f8407384a69b2f098c6cb513d8e421c8c84e913ca45700cc045513d9a9e151491c81c500e6016c6d380dd227a0afc05b8787111220149158d552486362c17182d922d148ae06191d105aa45a289ec5451b4e03746a78dad24720714039805b0ede355416680b70f0e2224402913c9577369c39487250b8233dc2da8abaa27b05d4392922b22791dbe39087250edd490e2a28dad24570714166922aa46b43dc3e84d4fa46a353c16d82e51ae209346a2523b8e420f4a4ccc7210e4a47444cc52359a9e0b9416d85450e461c8484e9168a39720ac26751699ad645461268d3aa27b0f546c550ef987e0ae4874c28f2469353e39084bf07a5344e00280648edf01f48e8828903de1dba0b9c17502e5266614489991a8928ce2fe84bf0d511dbe69d82491a391a1e8fc8d5882eb48cc34380c9018e1c8c3908175213a117c91d43c79b2a08ae39d8d8a82eb05d4115868723f244d40db80c9018e016c39187210e4a0f1c0eb81d5131e4924519909d0ede353c3d188a90f0602dc8f1911107162ae455a8d130d12341a6a7c17902f603cc1c58c9c8edf031c064868703ae263c11591f9226a06dc02d92430ede02da519d249078e075c0ba87230e421c945198d4f213a44441c58ab9156a1a2489e4d4f9466492406380c90d0e0f1c0eb898f03aa05d411591f9226a06dc05d805b0e461c8405b87810f06229c454876b0f461f3c40c90e9213a353c079817d0716362c8779213222b00240324d4f993a328c34092129467492406380c90d0e0f1c0eb898f03aa47e492191ca878f05d4115868723f244d40db80c9018e016c39292491466263c0e98263059a324c8b483c702f21e9444d879922290f1e34391f91466492406380c9131e098c1668ce5078e45446a78191249928ce924868724aa05d411591f9226a06dc02d87230e4202dc3c188a90f462064519915103a6098c9278179002a03cc649909d24c1493e115868723f244d40db805b016e1e0c454881902ea0f1c3918721249e427492c801501e649869098ca2a4b31c84391909d078e493c115868723f244d40db805b016e1e1444d87990f0622a440c8781114e1dac0ba9259190e33dc909813f0a2a498292cc7210e4642740c8822b0d0e47e489a81b700b602dc3c2889b0f321e0c45488190f02229c3b58175078e065492c92570a2a49849098d7b187e462c12a8d1ca4c3032402d83db001210ec2228064a49f064434391f919ca353c926c1951866462c12a8d0c94671e0c45488190f9e1e8c89a81b70e461c84519817b02f20054923838b1b2e42749098d8aa48f1e1c444885f1aa233946af8d630e82163c2da8d58946706dc05d80c10e461c840c88a3321d2491c678909d032606546c58c6d18721904026846b090e0282923c7230e421c941c58ab9156a42748a9c741249d43a66838d9721d20e2c145817d002609aa519c7231aa2357c6b1874116311e2e3c580b6934f0e2c390872514650f166568545194509be6df854521c505d634381b70192031c3918721078a075c0ea826f131e05d48a9909d08be44441c591e31a26269a8f1ccb10966328a689c05b1a25454e8fc845f2485263e4c782cb059a117c6cb498fa3f2354422f919082eb09bc1e281d504561a1c8fc9135036e0324063805b0e461c8405b878311521e8c3e7909d08be1dbc0ba8177002603cc1389153196105d61e2826f0ede1e1444d87990f02229c3da81d70afe06dc39181750716263c678476f8f02229c3da868723f2478c672426f878a075413792490ede269e8bf8d068edf1a1c8fc9243016a05bc0b88191078e08ac89a81b70192016c0c98195227a12cc89b8ca318e230fc8c589a71a3a0a2c01b81e904d61f4444d87570ede1e6400c806524ae0f6c22285150875490e8da84b31ac509be1e281d70d0e47e4924826f18a34644926426f878a07549248171032208ac34391f9226a06dc05d80c100b61c8c39080b70f021e0c3c288a71152226c3da87a30f9e20643cc91cb213a3144683917519ee1a04320846904de121c042828b014a30a2628c16f02e206440ea83c704561a1c8fc9135036e1c8c0c9819518a2495c28a85a123ab16b40f04c5198a230848c591d4a39708ac34391f9226a06dc02d80b70f0a226c3cc80c7192647c488bc33b23950f16115868723f244d40db805b0e4a496c92a83c503b2) (q (ReplayFast.packedGroup 6 0x5cc11587270d7612f41268d491a8a1e2639186b10e822ed2348c22b0e4e05cc35d816f00e6016c39187211ace35cc55781c3213a0b4c03e91d11ad602dc698878511361e6445587891ae21d0444a86908f1305d439185ab0a4214549314691838601cc02d82d3016e1e24430888b0f0e222442f8783115220643c088a70ed605bc3a0858f0d22132c264911508cd22ae115807d23a234c413080cb1a1d22565d98679176905ce0b980f781ee190e25f920c81ef05d439184bf01ee0f4e0e181c1123903de32180f701f3093469b40f78c8619dc0b7807300b61c8c3908725058a02dc3c188a90f460f4c1c58ab5157205f407c80f70c1a2acc2e686fd0bfe47fc43a43d38c8612fc1e991568c8719dc115816f00e6016c39187210e4a359c0e1909d097e0f4c6b5920d1a9647ec89e8ab51572183405b864315661e0c37e88a90bfe1e8c43a817d115603e407b8894a2af093469751539b1619045d8513982de01cc391872502fa2adc00982eb04d52abe39187210e4a47ec6b98ab51572164e33d8ab688bf439493c914e845705d42c991f905ae08ac2548aaf08be48e489c8d970966454a89cd2392271454e3918db31b4e49b42d34aaf895212bc255920d21c508ae2c982d702ea2abc115859305ae47e4039817500b61c948a983d906760d8c8f8845f04c6455c6ac51f180e6016c6ac91d922af0b3405b878511361e6402d91f0a2a708ac2c982d723f205bc911845f1b1e454c6ac87230e4a455a911c4bd097e35648ec8d8f0eee482e391872507161d0455c51d9897e36da8abc38b15721d046db422b8b260b5c0ba822b155f070c940491d9242455c64e43c78b6a2472115caaf078e164c0ba822b241a454c92c8d94a2a747e489cc16f02ea49643bb498f8a2a016c290913919251dde39187210e4a357c6df909d0716488c6d5422b80e6016c1e3859305ae263c05b91f902de1c8c39091530eee35446cb909d0455454e1e3920d0b251dde3c3888910be15fc2c991f902de1c8c39287770e822ae42c7838b0b6a33921e3c59305ae05d439283d5078d444e8f081e0955f164c0ba82d722251a06391872515722ac42c28aae878f0f1c25e8920878f164c8fc84bf02de1c8c39086811aa2365c84e84bd078d1a062c991f9097e3144039805b016e1e1c444885f02de1c8c39087250d0216cc8a9838b156a2ae434286131565454e25e8d5e9243070c0e28d948b2705d439287630b251dbe2da81e08b27164c6c792610b264764905816f0e461c84392909d1b6e1dbc1c58ab522a62ae23b7c7210e4642746d98921236a0b543b7492182de05d43918741124249c406682d51ab149c60b6872b0e52039c9388cfb036248b60ca8982a3b3164c0b787230e4a12fc6d98d3f1b6e1d0455c838b1ab247dc1248d209abb20ac269473b915220622c9c59302ea1ca4391873b2499345e03e82d50199344e03f84808e7712f42c9c16f00e6016c39187210e762dec2c98d951a6e071484e8d8b241643946cb80b70f0622a43d188191a2e4a2a5bdc7230e4212b491645938e76482c87287210e46427403981c300b602dc3c188a9103205bc3928d13089a164c5bd838b15724a346de4b7b8f0e222442f8783115220640e1816f00e62dec8ec4593888a01cc0e1805b016e1e1c444885f0f0622a43d1816f07b6005421d817d0a2a0e2c2c991d89a271e0c45487a30f02229c3b581c302de01cc02d92891aba0e2c689817ca51b484c9474d5d8e421c8c84e87871112217c3c188a91032070c0b7807302ea476494687410b1e16bc6ae82d50ede4a4423384c917694a46390872500fa0a144ccc2f101991cee0b7807300b61c8c39080c5019612a44cc8d95038a427425f8d8b21ca365c05b87810f06229c454877510324a2c00492910e763542948c7210e4a11741428c390516122c045528ba426119c6a8848b08ba30e268bc7210e4642746c5816f00e61ca439383db002a0f740bc8d890492064468b84510bf2015c8c584a308492666254816f00e6016c39187210e4a070c25f90e5016e1e0c3c388a91112206442f909d13321a049458b7b0716484c55c928f8e8236aa5bdc7290e461c9c94687410b1e13142338b7b236a1174251528d9b56357c233845d09163122945c05b02de12fc25480730386439405b86810f0e222442f928d13321134222878511361f041ed80172516145421f85fd04660cec630528b838612a42c9c5931b751a063c188a90f9e1e8c0e1807321c64764340928aa51b070c2548d450b6635224ccc7210e4642743c3888910be1e0c4548819038612a40b79289251626642d9c7410b66163a4ccc4a9019603140b7807313314a2e3c188a910321e8c0e184a9017e03140b7807321c64764233838b090e1224245817b1b4631340c88051014126664cc8dab2426357a2c9c7410b254a263c088a70ed644523bbc7290b8205bc39187251b7e341c8ec85b50eed2de62458b78a50f34fc1268d6ca50b02dc8b1813ea50709346b3520b8e42482a940c16d0e4a06e462e8cf124ff0d8c1ec527d8e461c8493dc07f090949e616382d11a6149de1a492758c8228f2939c2d7019949c6621845d1ab149be22484cca4db01fc3918721090a0f84240872705ae0334073907aa4d748346d684af1b4d49a68be8cb08ea7070c0398752a4cf02fc06582f2a22b) (ReplayFast.packedGroup 6 0xa407b8265044e01dc2408d3723f235440b986411b2e0b943488687039236543bbc4c124191a1e02d8687016d1a46254920c8d0f016c3c2889b0f32447a240c0f7250608ae3918721213a01bc1138789045647e434887590d0e1e2411591f90d221c8c392807b02ea063c07e80ed005600a407b82650eb2464402d8481194631c46aa803500ea1ddc05b84a924d51dde02d87810f0a229c44d876b0f32019409f813d088a145419d877689031e2411591f90d221c8c392807b02ea063c07e80ed005600a407b82650eb2464402d8077090222ac05b448180de089c8fc85b300b61e043c288a711361dac3cc84810c8231948d880350676019409f84450a2a1dde11d8593819610ea240c78511361e643c088a70ed6016c63f803500ca04fc22285150c2610fa115c0f709021d643c680f722d21e2487280f7090201ec3ac82650e461c940ba818f005203b411587770b2622ae259913a8b27440c14580770e461c9403d8175031e03b488e819104ca1d6402d80b70f021e14453889b0eea1e642c9824d2496021c61882a11265164e02d8c950b2634c23bbc7230e4a01ec0ba818f01fa03b4015911d03221d64455877682df071c0b7917d190516ce2d98cb0931f35ac6a586411ae508ae390872501960a241154789897e483407b84810eb21e243c6c1c7037a321a3c4c0f7097e120403d875902ea09943918725031e48ec17080ed227a016c3c485ab0a2a263c6978c8f1a7601d409f879b11121e1c3c680b6931f12fc39181750f1216ac28a80f7090201ec3ac82650e4a063c076913d049a35ac90d8c9500ee468c2558d6c912b0d240a2478d81ee12ac943478981ee12fc240807b0eb205d43918725031e00ac30686d50dbe489a242c5150885120603791ce84cb036406d8ce882e749749178d4a81ef01bc11387230e42117c07b8d9702e6190491f417381ee05cc16a8d5081ef117c0ba87290e461c9c39080f70f1247e416b82650d2201fc2408485248649ca3c4c7230e42427422f90e501ee01bc113817500b61c8c37086d50e4a225403d8759223a063c1328371032200ac07680fd05aa1e242d585150eee263c3208d3b194631c40f58349006a36a40a087950f36229c444878d0f86045c11984fb0bfa24746cd498f8eb2355464981c711551dde02d8cb118fe358c6a481c7069200d40f587771b7a1e543cd88a711121e343e18117046613ec2fe8da3123b114421e478985aa1c8c392807b02ea063c076875900de089c02d816f0f1222ac8da867d1a76328c0f587410692290409e82670f36268444482ef0f862a4433c823291571c8c392807b02ea063c076875900de089c02d8077096619046978c93069204f43cd88890f0e02dc06c8ce48f1301bc0b787230e4a01ec0ba818f01da1d6402d8d631b7e1ddc03a92390f3622243c38789016d22560378cbd185a1a423c4c0d91a0d099639587290e461c94132469180de48c207bc06f044e1c8c39086910f1247e48ec80f71ab11e2603786910f1205bc06580c508be05d439187210e4a43946688759031e00a40768289213a48cc115478981960314037822702ea1c8c390872524ca12e46688da7031e190401482891ab11a4606580c508be01bc0ba87230e4a12f40b7878923f24644348818f0052457a3c4c06f097a05bc22f90e501ba032c06281750e461c8439286910eb2063c01480ed05124274115c4a900de089c02d822b00ea02dc3c2889b0f321ddc3208d3b0b26328a3bbc05b1962164c6a4422b8952032c062805b045634bc6498077069202dc8b191b08d23037425480cb018a01bc113805b0e461c843928cd9213a27ac66691f708ba0a1403b8cb9184a0a2c05b80370916461c0454687838e32c465185b38c82324a2c9c3490279117e39082db097e48221e9c2cf1a5d099603d911d031e03f406680e7036905ce03781750e461c843928cc91aa201ec0b9422b80de05d439187210e4a33346aa8173a2f2063a0b7c1c7039632b43ac8cd680df48cc03740f78c8203da07cc4bf019901be0b7822b01f201bc2548d6d241a117a0b7c06f01f21c8c3908db7096603de84e8da680df08ac1e980f702e6099403740f781f2363c2d980f701f208ac0b7838b0e4a1c8c55c8721156a1c9c35d85931b6d16ce07c868707a603e422fc24d1a7d0f4e07c822b1ad903e607c84af09562dec8b790e281f308ac0b980f904ca0f4c037c257049a01bc69a43d3845605cc07c8265229e117c39386bb00e605b40ba805b1a620f4c05b81c51aca45f46b843d38f0622a440c83d31a960b7c68743d38e421c8c84e8d6b02de01cc320921308d62ec41ee84c71ad211445ae40f984561c9c0b986bb02de01cc0ba805b0e461c9434885b301f247e4628891d038602dc3c2889b0f320f4c3588789156e1ddc1c5898f0b550f4e0b980f923f23144039805b02de08ac39386bb0d2224740e180b70f0622a43e787a302da22aa07cc5b302ea1c8c1e9869101f205cc872807300b602dc3c2889b0f321a4411587270d7605bc44a8789049a45546a2489582e6446c34845b38d2208ac39381730d7605bc44a91f918a224740e185b2923b1c8c3908d971aa21ac484e91528b6701cc02d80b70f0e222442f878311521f3c3d191f904561c9c0b986bb02de05b425e87770b6622ae6b192112271225634880f902de))) (q (ReplayFast.packedGroup 6 0x1bc60587210192031c35286a901762ea45bc48d98e4205d406480c70d4a1aa405d80830dc21b545d781d506e2236449f838b175201bc3928bf517ca0d2451b493f83aa44f449f48d98dc21b540ba80bb01921c8406386a90d4a2ebc0ea88d8975f020c4ec8aaf175301140ecc62900d905d60ec8d5507161ca4391817516f71c8c3928a9d15561ca46d585830b7e2a7a5bccd551ad61cac393872521dd2aee0ef895912a21eec23191c495731e1c05b4ab78a8a09ac6308ab582ba0dc2557c72b0e521c9c39282b903622abc1c58ab5156e15148748c48956f1c8c3928a9c956b1c8c3928ce9186a35c40ca854512912abe3918c3319ca357c51cc1950a8a25424ecc06f0e461c945fc85a507162a720ecc1d91a5e0e2c39487230e4a2a742a281751a891f1625591a08f471d4c8c78c2084d71b8436a836918c1076604181d9227a1ca439187c502ea05ee072805f038601cc4d3838b03d628e43c188a90f461f3c135828b230a27640c8817b02ee03cc1e24a3993d635b467d8db301be487a4f5c4ab016e038c0708ce893b3039489149a78e5217043918ce51abe35644b6c545126716d458647c58e561ca43918727094606c40ba87c491b30dc446c47c58e461c943e2838b13d6151454e47c58e5217046198ce51abe356424585b515bd07660378bf907161ca439189a702eb130492640838e421c9404180c1018e06dc0ba8cc9199a32f403b805f059e07643c68cd923ee117414284b319723094145803d04de05bc0698cb484df122c66841d985d244020bac083018e030403787210e4a05d460181d9155e35420ecc08302ea362c4ec8d970c8209bc0ec917500de300c05d91490cfb363c6c5872b0e521c9c3908c39094606c4245819512d909be0ea867c8457011405d80c10e521c9c49941758106031c060806f0dc21b54390872513b243941158c0b1a7605d41b88ca3069209bc5578d5484df34ec02f8dad00e606dc3908725071607ac5208a3d0d121a1411987c510c20f4c8e0417593b208ac6d6806f1816020c395872903aa053467b8dab0e8209bc1c58d5508ba30fc0d8815d032a05d449e426f80de302c3928a4102ba05d2115c7250106031c39080c104de0a24142828b08ba47dc4ec8073036e08aa137c0830dc21b5451c837113b209bc05d914911b108ae232822a956701bc39587291832169460a8bed24162fe422e81b1156348b45ee4a39810607544ec80c701821c843928a73029a28e4557c465051128e651c86918d2212062a2920b090129ce39485c100de1c8c60c85a5182a303c5f68a3b8e8216d45d749d9a432020a499c933014124fe39487231ab233946978c93095603848dd875291b31cac39487270e4a128c0d8893f0716236451d83491a7e33844ec8c3094771c946438ca713b2308249fcd5919ca34bc6198c93091606541a4893e94731ca42e087230e4a3564672925b1abe16d45398baf07722ac24f5c7251892340c6d989d9832a122c4a349a78e52170403787230e4a169460a8c0f17da26862da8ab091b31c8c3908725147a28ec2308a3891af1ca42e087231ab23394619925b1abe16d45bc468782be06ba22fc38b24e909be0378bf907162682041c06f0e421c94041807d05aa0a24137846517d109be39280830e4201f416a828900de09bc2328c0284df01cc137872501061c8403e82d505120a14145845d23ee070c22f846581d2007c878445f80de302c115c06f183212cc5fa805f045509be04184bf0e420b5494886a4845701bc5fa8c0f17e22f74167803d0916035c0b7d2070115020e041822b02de3322115c1c3038224848be8c9c810744d439487230456117c3c6826f0106362c6cb864108ca493433ed25f0cf9119625e868681071b8436a8371044e1c8c39087250716020c69d8ca31b5a017c0f580f30692290451e87410d0a36ac11984bd0b561f1428a88610f3a0512041c6e10daa0dc4113838b134203a404189d90692269c658408387161c8c390872511ae236451d8a3d08c615142d9864108ca03cc6a48dbf097a07ac2d585150ea605143cd87991112226c3ad87d30f4a006413581770062020c1458191013e31324ecc9a71a91268603787210e4a2fd45f29277183109be22f878d0dc21b5411583711aa234bc6498d63069249641374933a0e61272137c7231abe496c3a08a76845708ac22f878d22fa09bc6c5925f0f27365c320867d9b2a33c439487230e4217046c785b5175109be8be878d071609bc4d387890cf909be8be826f090336fc39485c1090236da3c6d22119a91a1e3438d8b1b5636b41c587898e822aea343c7290b821a1c6ca8691934e36fa343c7230e421514911848119e2365c2da86411751120639187250716482c55885b51a0d0f4e6d380e119ed0f1e6c780e119e1098e0378bed01c2303a115cd550456358c2598d2f00be3304113913519ca098c8be8d630966357c2a2924684c702dc0708d588457356416d806f17f203a46608d550e521c8c67284bf1a9e03342e08d5f0a8a0f1a113c22705960b2469b422787a635420bacd3b067e35ea07bc8890f2501be89b80f700de05d44ec406f80de089c11580f709020b7c173898f04c64574320915089031c940ba83d501ed09962558cd0845743ac07bc7230e4208ac91f806f045646fc66487230e4a01ec0ba818f01da) (q (ReplayFast.packedGroup 6 0xb5c390860f227d023e07c8d8b010647e46a8808f08be365c3208d670e4e1c8435d8d8f0d622ce222fccf10e521c8c6c7920d098217044b68d9481f3023c04191f900de1c8439280f9181635545bc838b008a03945558aa516f61ddc6d6867b0d0a2a9c0ec8aa282f707b411040f98106023c0bd91f901f211941c583d308be43c43948723017602fc92644658e4e1aec6a58d631ab21ac439e8b4088bf1a444d343d38e521c8c39387210e4a011c0229183009624dc2528949129611844a3417ba3f227643bb817a811f023c6c5808323f2354407c8d970c8201bc60180e919e21ca439387211b1e19f4022806d08ae364c2e2849d1b1216ec2448b7c811f023c232845f00de302c074808301f236b48fc8d550386314416b91350f12369c1e984af016e1abc3d1445f80ba117c65147a381d20b5c3c188a90f9e48a48f746afa3f235540378c0b03ca07a411e8d1d00920762232c08301f211943574793804210f2232c2d708ca457a3c4c0e905ae0bea357d1f902f512061328cfb01ae30a2132c0e101a6310a047c08323f2023c6c58d511b2a15143218792811f020c8fc808f1b5635541c586430f1236b2047c92101060b5c8fc913501f22acc07482fb23f2023c02481ed03b208f2047c48104ca340c07084ab011d12066d984811ab1023e39485c123221c84392808f04ca36fc6af838b0c8207a4473826ba21609c2132c7290b821c8c2a284811ac628ec67240f98c86020a047c7230e4a34346938cdd071615144d04083811e33340418cc9227a330c65a80f904ca33646618cc90dc21b5439386bb19a21ac4135837108bf07548be4265999232f4132807708be037c0de805f016e1e1c44488050e421c94176828b0d5e330403e905e8d5f01bc5f48cd50e4a099c14783c3154e309411880e517522a8a22fc4c10e421aac306869e81f3020c0478cc9197a44f46618cb501be333403b81bd00be335c90b80b70f02229c3da8cd7196a037c3b78cd0811f03e40418d8b00e633c40dc808f2222117c6b38cf11a6e365c39387210e4a1aec3d1807d0d5e0a240f790ba8d5f031c06586ae8f47037c02f82c3016e1e0c45487cf0e4235440f58641238609b222fcd8b1b2a15146ca8d9719e2359c39487230e4e1aec6c785c10b6a1ac45d5408f811e117a3afc2e10d511d4e024806c811f13046b38cf101be06e469b82c300be01bc60180730e42363c4f58781114e1dd435780c701761aa43528ba903b230e40188049032a122c0478aaf23591abe39487232499117e6788d950a8a1ca43918d8f0b8224ca135c72502eb2a9c5a083b914a903e607c8083227a070c03986e10daa1c8439281750182031c1358d3b1ad636b467b805f01be28e46d581d506e2328c8b88349146e29641c586890cf635548b982ec84d705d406380c1010603e4390872504d6075422f8285155e0a843578ce1235233a2357c28b0dc21b541b88c61227a070c039875301be45c4231875f0f46323c02e86af05d91e8e8b8805f05da19ec1228a590692322a3afc7a31a911d4e37086d506e234c46b9921b1171117e37086d506e244f439087250ea61d7c6708ce51a0e321c1a4845e8ebf31840e1807301be45c423185b300ba02dc3c38889100a1d7c32089831a5d1d7e0e18d491ac60d2468447538e421c944c791fb154905d604180f9227a070c039872302ea34ec6b58dad19ee017c06f8753147236ac539875f0b4e47543dd88890f0e43d405b4a739ad633dc06f80730e561ca43918721187e06c455781950196257c4ac85a70d1216b48934a3999ee36b40e180730e461c9491c8741016e2c64555878102e2225645387b503b51d4e6d687270e421c946aa838b154a2aac33d86bb154d05d604180f90e521c8c0ba8ab704d61d4c44a8ce1249a01f4390872501960a1415091a893070d2445cc73d14b1225689e81c300e61c8c06f88951a92469425e85a723aa1eec4448787016e01748be8c8e912b037c0e180730e46017c44a84b3016e1e0445387b50ebe47542d3475f80be01f4390872501960a1414582a10ebe0914690489580be037c0e187231172169c2d5851523aa1ee444d879924d203cc44a48b980fa1c8439280cb050a0a843d1c2451a551d4e2bf913d0e561ca439181b1155e032c2d385ab0b5a14543d18ce11a0e45fc61480d50ea645f464347a3838601cc06f87a31862065445c89828f47070c039805f1306065462684b30f45260e3918721157509ae07c826b14e624fe072914884d71cac39481b1156224fc395872903622ac46838d030a8a260c135815f126d24fe51c893f1892065439e895e94731c8c6df8a3918992ebe0ca8950956301bc60c8bed1562305255bc06f0e521c8c5fd893f249e35c2557c07d0e561c9c390872522820a1249fc6e10daa2ada0bac72924aa05d246cc74912bd05ee03787210e4a30645fc864107162a920bac08301f2269c55789d9227a05ec2408d4481f305d439282e10e4201f414481ef010603e469d8d6b048a347207cc0830e4205d403e82e10e4a0a240f7801f01f202ec06486a90d4a23640ec893e91b3007c03781d917f503e6393872b0e4201f41708725050a0a240f782bd00de03e426080cd01ca24fc5fd40f991b224fc07280f8927f01bc8d78bf491b31ca43918ce91ae215142e089331ad905d6041817511b2) (ReplayFast.packedGroup 6 0xf5439587290d0e08aa05bcc5d0cfa1cac39481b104ca057c8de8937112a1e52047c06f17ea2fe41648641011e3062041c0170e4a0b641ea81d7019243e462e867d0e461c846478c83190e47f465683c5096202dc0418b12816f005c87c872505b20f540eb8c83078a321c39587290e4611740d88baf1841020e03b8721192616cc16486a9194e17f407090ff0465005e037872b0d9a1b8436a87270e4a020c0b68759002e02dc1b58905027a302c6519245146e05cc8fc8d5504ce267c15c82b51942011407281ed066608fc0368625044505ce05b8017027a35ac6bd824b1a7504f60418017016e05b437086d50eb20dac4828643031e1a4409e91f902e5063e0b6807b0e461c948df8cf11aea359c02e81bb049634dc8fc818f1aa2275c0c681d103221e04895413d8106005c05b864302da1b8436a875906d6241463084630d2211940c789d7018e07441e38341027a33b20c7c759031d190e04180b70eb21e24113c7290e4e128a0c7c0fd02c902de00b808302da01bc11391f902e602dc8df8c031b1633c46b3805d0376057c03b80df18da03bc6c9818f03a236543c087ce831f020c0b691bf19e2005c6b38d8b037601748fc81730f1a447205bc01701061d6403787290daa1b7c05b8c0b1ad633dc651815f01be36a40c781d11b5616fc2938642831f36a43ac8ca318e203bc02e8cf70eaa44740c881db0f72226c3cc813f0a2a145c8ee8daa816f005c11391f902e6020c05b815f078e01740e3818f018e07443c0813d18b233fc68180ef0a2e1e1a09ec6d50eb21b7c29387290b7e071c39f80df02791e062589250827b017403b807b0e461c9409e818d032244a239fcd6f1ae2190e28b85b115fd04f602e802901da08ec19d873f0279063e04180170e5647e40b980b7078e071c02e807b0e521c8c392911d031e06d407680e50f02190c3c287878e7e04fa3c2ccff0a2a145c8ee8d028f0312a406682e51155190e041911d0322005c8fc8173078e071c02e80772242020c02e801723f205cc0b68c670c86263c482833b03161cfe3cd88890f0e1f021e3c077002e47e40b980830eb21cfc1e3864323c51cfe8fc87211202190c2d940b780ee1d640378bfb23362f945f6805d038e1cfc5f080ef0f8a074460a84b1016e1e043c288a711361ed43cc81e1027a04fc19d858118c11f16037875917ca017403b8723223a06440ed87b90f76226c44487990f0e04fc05b8515095212c42d58c148e7f01bc5fc8bfb0e561c9c65080fd17ba0ae44eb828f03a2270439f8c14844f005c041875902da01bc33e8227237e300c6c58d3719e2359c0dd815f00ee037c1618c6d01de364c3e2911d03a2365490e87cf8a2e4a123e2cd9319e234dc16181bb0cfa1e360c88d8f0e7b037c03b87c50b7644bc3c0422781061d6433e801700de089c6058d3b1ad61d5467b8ca302be0d2406f8c7103161e546d488a70f6a07842dd8da6844f020c3ac86e10daa0dc400b8c61227a05b4482867d00ee118c1e381c7044e02ec06787cf016d089e04180170eb21b8436a837118c205b44828463044e057c39e846100da11143ac867d227a01dc1e381c70f821e043c288a7113620ac3cc87cf03a220640c8878d01de319c63a8c7918f616bc26680df18b120660e387590cfa01ec3918725031a46f40768349027e350c28b8d448f9f1d6433e807b0e461c9488e818f032203b43c647c180ee27ac05b91b91ad91e360e387810f0a229c44d87b50f3204f41a48d3119c246740ed43c78eb2321c64a81bd01be02dc3c088a70f6a07840ed8cab0b62064465681d12239089e630816d120a118c03b913d0eb219f403d806f0e461c945fa8bfb23362f945f68349038e02dc3c08785114e226c3da879903162f8407e91a70319062e077813c802f089c8fc80830eb21cac37086d50e4e005c6c5818b02da46fc0378c030e7a03a40af8c6d01de364c036844519e206ec8fc8d5105ae363c1e384ab0b761e3448286410c86365a3c6c05d067604f417d87950d56229c6ae418b86d6062c873878c802f005c07487c101051e0e0158428802f089c041806f1816190c60c806f23f22fe432084b305961d645f2805d17da06f403b82d7181e098c05b878311521f3c40c818b051609b400b81e908d22fc424591d717b91dde390872523c911963bb8c60844f020c2328d8b00de300c6788d3702da46fc3ac86e10daa0dc403d872b0e521b3439187210e4a1b7c113845d05aa0a2401489d7031a07440da8d9502be35d46c9871f0b7e149c1a290510b6229fa113c07719e205b48df81bb0eb219f41138d8f078e12ac05b8781114e1ed40dd8d93100b16ec0f046918d223182232c0830eb21b8436a837108ca03a43e0d0f10e7b011c39e47a388aa41d239ec07b0e561ca43918725238d1a4623086910e7a29123c6c2bb0f1332840b2477788c2291239ec341069234d2357c2db241d1a466478c99067e291233ec05d00be323a232c16d120a1d6403d806f0e461c843928bf518162fb45f2805f059e01dc0de8349011e3064259864117f2440c8fb845d05aa0a241458bf117ba00a4069803d02de275c23081d114ee1d0460a408f80ee017c03787210e4a0b6c6078263095602dc3c2889b0f82023c11981e503d60a245fc408f85b61c845194083810647e404786430f19117e016842881f3))))) (q (q (q (ReplayFast.packedGroup 6 0x31462ce84e90ac131360e68103030d31262ad87549887021c51d81dc987f04241848186987303a461ac04b20e530ce274856b0b2a1582618c21f076630b610f822106160cca614c3df0a420f12446c2c903d62232612c0d7007e123c04549d98cc62762610c1872232042c2b042698bbe09a230dc02b01fe040422186158c2a186c3744c198bc21ba260ac57b0e71303e16c82f898170fac1f486e8980701d4165913097ff0ecc198426b80ea0b2c1c5826a97f715d424e4bf990aa151a5fac4db0a8d2fc6183833097db12f42214be9895a20fa5f2c1d301992f8616c82f297bb47cc0444bb58cca19725d9c5210b512ec6217912c93b7074c16c89da96270f541eb83af16252ebe02390f09757115421e4ba985b61adc17b4b7b8716070c0bb4b7987ae2c4e187909a9577075c5194ab78d4e1a94559c5d70cb92ac627087f0955f1a5c0664aa581f6055a53bc5fd087929ce0ee80891477464c3db4a39898222e2519c2e7210527ae25e8521088127662e8865c93af1e443bc49a78cc219724d0c303071d263e35586369307123c044496d8af214324a5c5bb03b92526228843a928f0c941114937827e44341194019827e425c00c4933817a02ec1eb4921805a1092482c6eb0e7124062d8851703ba478409f48e7907e472a46bc4fb022d22e617386a691070a2c44148af87be110a454c5790e71229e25f88a187be10f244dc5150bfa110a15bc66705690ace15b8735056522661ef8451084d225641584cc91270f7c21348918cce0ae2446c0870efa09b2445c3e507c61ba2444d1090ea1221e3f587de9107064404f436fa2ca1d421b3c3670db60dba0b7c07102dd21f6845852690f304ac837487780ea47ba439c0dd24dd21b6256922490d701dc909486580e247d2431c7252141062e0dd818a90c306ec92b485f80e248aa42cc723210d019602d806482ef01cc0bb408b80e2022a136c07504d905e6039817882fb01cc0be408780e2021a234c07708d108ce02f8232828b01740a2413f80ba04fa0a0c05d0281050e02e814288cf01dc233446b80ee11aa044c071011109c603a827088db01dc236485191422142427c8a110ed2136450886a8eaf226c3ab484b9136212a3fac89b0fe91e4644d8790907f229c91e4817914e221a404c8a7102d200640488008fd320243f447db90121f6a3e5c8090f951ece40487b2906b219442c482790ca20fa412c865104d1ec643287b090432244441481d912221e240cc89110492056448881490272244436475b915e1d6a406c8af10f9201e45788728fb3201c44647cf900e218a3e2c807109d1f0640388348f77201c40947a790c2222a3d0c88910bd1e6e444884c8f3322243dd479591522032364c8990d911d6e44986c880331d6c00c47578eae00623a8c0f300ba1d42137c1b904dd1e3638590d08f130eac85f4787875642e23c2c07d21591e0603e90a88eef01f4855447d80fe11f2053c079014d028e03c80a2866b1bc419a43378de20cda23fc07f08fd120e03f84828cb31c8432c428980fa0a22140c07d05010a0e03e8282850b01f4142428780fa0a1a1d1c72507451436377850c8ac71c8c2b1465d8e4219722b2c7230ac9159e39185668ac31c8c2b040a180f2028204fc079013d029603c80a48bf71bb42fd45138dde144a287c6ef0a1d142e377850a8a231bbc288465b8e42196a32fc7210cbd195e390865686671bc419943398de20ce2198c6f106611c7e375871e87531c941d443a58e4a0e921d0c72507411d5603d9056831301ec0c4418780f6061a0c6c07b031915a6391856881071164041473f8de24242366c3e721111a4602490748d0f01bc60c468180de303a33ec06f1815190e0378bfe8b6701bc5fd45a580de2fe2240c06f17e911960378bf088c701bc5f6445d80de2f92201c06f17b90f4e0378be8878f0f7c1e2c4bd087509be03980f1032605da134c5dd005d0996332873884570a543f281ad91221f620d5c1ad0e6e06aa113c6730569063e339849c827b01cc0be813d04e105ce2d385a909d2159a09ed1df0f4d023e125824f1c2d020e00b91eb002e1c9404183d0811b201c41040838e4a005c16c86d50dc2020c1b681d307a9020e19d801705b201dc39587290e421c9487c83d518ba075c041808d011e47dc22e90fd03620a2c0b9813c811f0cec0468725002e0b641ea80bb018243e439587290dc21b7439386df011e063c02291d700da057c0ff81af021a00bc05084030939063e39587290e4206c40b9c15f126e2562047c33b011a005c39282d907aa075c03787230e421694589408d8106005c39282d907aa075c06090f918ba19f403b83b70e561ca404791f708ba43f43bb81b10516007c09e822702be46f449b87950f32229c44d87750f4a023465a91471b0d0236145807702e63094137808c82e701dc079817924a61184046c0d3011904f60378be917da16945f88bdd01e600f40ca80d3010e05e43ba80b7914e1e82047c0170e4a0b641ea81d7019202ec06090f918ba1ca4390808f016e04f4164864104d232f46a2914f07a61514354806d0b8210cc340413d802e1c9416c83d503ae1ca43938cc1027a128c46b40b78e4a005c16c83d521f23174060808f010601dc1db813d090202dc65a8d8719f630a40af80f3096215142458937103904f6392801705b2) (ReplayFast.packedGroup 6 0x432419151d18af233b285dc071006602243bc877522ca20fc116916c93af06644eb4ddb86920b3c6b84dd18ce602742534dcf838242ea6e2c20b22b1370e6e18dd11b8206546e74dc39b8637140cb8dda9b8706640c98dc293af02244eb8116a3770ebc8dd51cf890e10a28e5c5c90bc9146626c8518a38f19c439c51c58e1a0e0c38f51c3848a092470d4d2b9a56357a8dfc301041617246af8705220d46f6386871e9ad70ed46b551bb8ae206040d751b987561ce28dac29905e546c62b88738a35f09341248f88a35b19c410b91a99a4e0cc288fc731223d469e3898c0aa21344240a151a585120a0c8d0c30f233b0eb41d1519b8ae206d28c8c57b0a15463e407881aa31b423c21e5187897e10f28c2c2e324fd460e05f80bd0d5145fe24c917d87c211f22adc55b139145e6867823a903f11a434787a7103d41861d79060a2eb15140be4dbf858236fa8b9c3ef0dd145c605c83e100aa00ba8b7c55d20d545a6164823298a3041c28e815688e315bc2388c50a2cf039403651638dd212ec32783ef08fd45764108856a2af20343ef5155847a0094066515389c2454638986e8a29f0fe445bc5cb0bc91afe35f86c1116d45261bf8d6ea28f0fe46835141904a21ba89fc5d104ea196289ec30d02460cda89dc6790b9a191289cc407082e00ba3c1c01d0f0544d602880a6956701fc03e8ab2a2633eb47e086411f9144be2e585e71a5734ac4384f2780f201f4338821705753c763208fba9e233c9c78e833f1e2144b610385ec9cd344b473484891cc944b6245848d1e551b26364912b904e13f2769c65d0cbe19843534ec59da63b140ca8e4ea253179c891c8130fc94486180831ea20315cc6764ec79d9e06547234ea385220a347514e7f9d120a3c7c5492580fe01e425148e58b96179a470c0c3018201fc1ec801691bf1b9419b48c38e9a1d1449248bf88c2151a459c07f00f615b445948bd88c2192a45bc4ff063e22d63f488409167138c2b3434d91be442c88088e5004603040ab813b018602e403c807d079e22dc1828ec706e639fc45f8385116a230c1a687ed21920c74100820b040a22f445982b30c5a0bea461c701118522de01180c102ae22dc47090f51cff056c73f511f98ce0aea88dc8210ff943fe40985e49ed3081c6af48df91ca446c46f4ed59ed23d2273fc07900f639c673890ff1daa065c73f511d8ff21fb288dc3b9122139c67388f38a22b0aac17b511180fe01ec887c4e90acd4436019806523e6217a880d10122171d144885101804603048808ec702ad440603c807b02b606aa763d0f5121939d60cc81931ce939c676381991ce143fe0c981951ca143e60cb8e84a1eb1c2c38f4f699d4e06547b450ef85ba07d411e50eb85ae27b2874c051014543963fb838ea1c707ec0fe86e8a1a31ba40fe909aa17f01d416091c087c70f8c27084290c4a108a48ec3df123942ee0798d94a17311fc93d856f1a8942b603b84b1107d42ae0958338a15316bc2c84eb38912123c75950a181ce0a740515091839e0e740c3508ba03e11248135089897e1102843c2d50532420e0f78280a0e71d2c5a0506fa0ae417e5a18747167d415e3a5874516814146275851f07d61ba2664c4e919913fb62e585ea9e9b122c2448e529e4b197c332847c9dfb00cc24580889b7f0a3c6df4e178fb21f5a6dfc0870efa47a26dec61d048536de8f9808691af010c46b4db380fa0b7c0664dada13a41ac6d5c6650cb11e3e22584fb0f1e01926d4c39b07a1369e07780f31c85368e16c83d68f1f1e3c08b4d9b821227226cac05d250905de0e08177242a04fa6c9c057005d363e2ec8d8b8e221ba26c4c0bf017a1a926c3c5fb0cde19c40534d7b819602fc11e801f00d935d60e6810302ad35ce25e84409a6312dc6984d718376459c0a14d6f860e0ecc19943818e1a0e0438f42fd81ce028a17ac2fd017a0bd26b6c2670cf63fb26b5c57d013a06d26b4c2d907b1359e1c283329acb15cc2e24d639f8a0d047874d5f8b92179a6aec80710cd35662e4918c9aab15dc2df4d51870a353e09383329a9715cc39c4d498ae6142a6a2c4e90ac5350e07e81869a7f0b7c1eb4d3b89c6142a69bc6610e7134c61f3843c885719b431b4421884200842154d2f80a212641f084229a571fa418e4d278dca17ea690c5950b7934761c2871e9a1f215c40c84929a1b15b4271850c9a130c2484d4d07907221a42f286c309f9340e1fd84928a9b161c2a64cff842e0cda67dc71306d533de2098cf189c2143a676c4e10a1933a6183833499cb10642fd4ce18e2605441b54cdd84f60e9a66cc67b0c91335e2e8865699ab15bc23b856099a315c46644ccd8e2605442934cc98302158a661c5d50ba600ba660c4e30ac126661778998997b0eb439c4cb9826a0cda65ac1290a1932c6089819c995b09ec32c4cab84f60e82653c3030725328e0f78282994301dc03a8c9d8b96192a64cc4db0a95325616f839d221d324e03b84b3107d323e00e821c991715bc2b34c8780a202821e4c38b0791320e689927b07c241ea63fc32d00a6088a63dcc7f038231ea63fcc7f1df607247a64c7f838e070c0e58efc98f707140e18f2498f300ec02e80d318da062c638c42f0ee931b60cc808698cf1bc4376822298cb175c32b4c6181aa123401f816e98bb15ac2ba8189003a028262cc0450141)) (q (ReplayFast.packedGroup 6 0x17343428644a603021424952ff85d21aea92dd25b075e06040d852fd8ac61b4439c52f7841a021414a52df8fd20c8295cca2d0e9228a2903c2f325510fbe1f783e1240d4a562fd862f0845469602780a08aa70eb439292df252a154c95c89050aae0e9484d8315061e4bdc8d283d6a5ef02ec064847f0042028415d862d04454ae694392df23324a5495c48878696221c89052b9a5aa49c497b86ed2572044c97cd2af12b94ae697c8ae725722cb297cc74515d22cbc95cc3fb04163cfc363c86f10e21fa441386c70641469605e80cb05de11fc15c8021014132763428a088d8f1b1c28045e18df22c2a2a9c553250e1bac97b92a08aa74b7c94a83ad0e4a4be4375890525ee154c2ab862d2526098422c929b254e32744408885107620942dc89530c4e044c22c8261254e327444087e304ee17848d28a4d06ea44828d2c27704e60c3c8d283cd257117861f785e08b731d244af8ae902260fec2dc52fb8e9a2c7a2dcc5030b72124297cd2f125a94bde2b58cbca5eb13c40c28562a5e7082c6af52f18ad616f2977c3fb21494bb6392830f1b1d49a61f39268a52b15c40c09294a5bf0eb4392856f25bd2de60c48b7892ff14b44bf52eb861e0f341d052e98742073c0c452e785ce1aea972c749121d32f63928cbc909b21347f652e381920f5a970c881109a22da96fc7390dd64b762de92d4a5b72c643a28b16872742d41c952d9a5b21d343a58b20a5b32cfc3a78b22a5af15d42de52d5a5a24b4e3a6874516494b465a1874916454b3e16a8288a59b208464e52cb8042088a964c4eb005d4b1e2ba8904a58b1404961c82710dd4b0625d82e1051200b493d52bf839a040c0c452bd913e432441c831f0d8e13fa95dcb390cfe2cc295cc6eb0e4a1ba48ce870d07ad4ade1ba8a54945f19ec3428a2e969714c429d8b4aa56b00bc18b92b389da1ba2958c4db193242cc27e52af8e8a257a473c0e311cd422e8458e26a55b1f8c42a52ab8d961ce2954c4bb0d7548fe91f8168a54f2cbc3a48b1aa54b2aac3a48a9ea5472bec3a38af6a5432bbc3a48afa8c9b1734342864c8c972144440864aa53f4a7c3a4874716414a7e5a0874f16494a76585874915fd4a6e9418a04a5330fe48535297940a1d3c50651d3a3a62ce2949d293163d4a562b186d10e4632f2949c74916794a4620e928f843217ea5eacbd50e8e1d145e94bd597aa2f5a946ca0d25171d1c508528985c21aea6b8c05d1ae1259629a853712c94a1e57d874515f14a163a28b2ea5071d24508528183ea0b74144527f8e9e1d245a0527981fa04e25abc5350a6e14a45ab5275a4ea16bc2dd8d00a4ef073c0664a278a6e14a4513527599fa16d46dc52738a6a14dc50b5271941e48c63a28a10903f12cc40f4c4381a6310a480c1bf1201300e0e18c0284d7070c13541198086046290ec0dd2461447e06c921c9d471cb488f4dbf81aa36fa73fcea31cfd49be06c81dca15312b485443c985960f2230dc4bf0c3528ce03c8a32a42f199c90b51f3807a47ca8d7c24f235d45d60e29174a2a71bbc8a9498381ae260a0bbc0f302ed31762bb8c5c98db00ec636454d89ba153243bc2cb10ed21b6070886c90d712cc435486580662192932c57124c9492e0fb924aa44712ac911526d83a2482a6a7c3b31a9d484e0739212a3ef00ec8fb4dd18afa374289fc667227d46160e991849aa30ecc6a84dbd85ca36f2664c5711991062e02e818a90bf034442f485980de21628bbc0730e421c8c03b9176a4d71c8c392818d00561c8488c80c924f6073c00b52538612494a66bc66319ad156e0e8855aa42b182490a4f2787623c9a8a4c1272291459e02291669893074462447858ca21e12470c72511c1496e92d80a3003e008414180cb08fd49a625b847ea4cb06042b252638e6a1ccc0c092618ac61b9c84d525f80e601d4653525d8e6616f292dc0bd017e0a0c016847ea4b3130492bc2e1019949563a3890ea4a70eac1d0525185ae0902927c8690f8d046627d8118a49b00a400e8222855b0b5c07382aca4970d4411f524783da08fa792cf250cb14916373836ca4870c241d583a2a47f2a940b5523d898248ee0eb85a6a2d307ac8b450f980a604e279fc3fb1fd939de73b90f91e7d48e62b9850c96db1c4c388843e96d32da45b6867916e12da633f867b16d148ce07482fa9353146c4d4455b8216156a519c0e5146548c622685bb09a531660728c58a45f07bc110522d89c6158a915c1d11a8548a606b84af02dd489e374888b244b176c017522387ba122423352218c1a461a3c0c1f50f01487e085855f139148760e08bb10ea146b61d891aca43719942ee84750cad4866179866d05f5478e2bb83b523c51a860e983d68d3f1a7c06586a0a42f09ec15a52158dae1b3c36e86e3219e0b5c11e5213853a014404f52118af21442906c4db09f9482e2ae8188a41306ec06f8d94a40f08742fd50bfa3d21f5485f4c95867632528fec4f30dd139de0cc81931ced47ee68684228ecb1d9438d51f98ade128a156c2ad05e547de0cc80d301110dc6389837093af00ec06989d6a3eb1b8c28851f38526022a8f8c76109a142ee06c90ba8ecb1d9427e50bb81e642ea8f7c20d23d70c8c8f2d1230bd9478e33687388107020c33e51e19c6a12346e551df84923e5285dc195217547762fc8c7ea3b33e941248fdaa3ab) (q (ReplayFast.packedGroup 6 0x5ce9618f3e81334db4953936d16c62fe4860817301324a4c94f8b0d253618cc10581b30af644420d9cadf253e4a4c950842109b60fec2308fed10ce42c42a3857f072a0fec230821f1f3d05ce8608bf916c61bac9b683af0e4a05cc2bd87390cea06cc9498adf161a168494d8461072a087c57f8b250416161c7d14cc9a2463fb20b9d0c117f22d8c0d9929325422b7c58684db08c247142e5929b161a2c9457f8a4d0b0e05ca5b1c6eb26da0ebc3928749199215ec39c8b630cea06cc58c8ae92526270423090c11422083466891118f1a0dcc92d4cd18e922704508820d16324a742d08581072a087c7d14b63999215ec1d7872516c533263a48bf92542332458c8ae925264a7c9a8863315b11da63b48866999306cc5fcc3af0e4a15f45b1cb63253d06ce04c81b28b3b2ae43d0858c82e74c9c5fc4099999206042ce85710b3e1c940b983af0dd613a40c0870b19a215c488892690ae206041d7847301324d02993c3010e0e21424cec20b13394bae0878201066d496e9998ced07e2043c97550d1a4021cec9114b638cd624125abc5cb0c8d06ce2b88181075e06cc37393272136007c5ab8b630b5202fc05181b099a31c94868932696af15c40c0925b0ac906ce2b88181075e33442b38b6316ad049614a87db10e10266092809903654e06106912ea49f493c12f535d87f24d729bfc5cd0e0a19e49bec2310c0145768ae8644a6f700b427953798a024b0c45b535da6ba4d329bbc20d25f94dd68588866a6e7302c221537187f648349b7d2c30bd944ae1fd912aa6db40fc96a536b8a4e12f42d3503f8c5a4a7a75dc3f5208240fc2458eba8f0b1c943c25369817e16a29b3c4eb20cd4d9625c8d12a6c713ac374536188b20fc424e535fa1624d2a9aec855107648325ddc301040a2eea3c0c78106aa0e8269fd09b1a7e0e8a9add2d5070646f496a535985d626d29abc4b908fd4d561fa90a6a6a707bc99e535189b6118429a83f5098a13f4248934f903220f29a6c4db0a910dc60a88370a697136c82d5349803e00b4211534782a22d2a6c5c6ed0b9e362a939c40b0bf529fe1bc89f2942f29fc29a8a5e942b4d1c5774a139426285c51585351445284e50a92730a76284a50aca150a7228829a3c53b158d2996532853914b942be1bd8b9186ea295a5b1c0c1215d2d5e25c85a896972d8c5ab8b4b268d2e1e9a083a096c72e1c9a48b62970f2e1c5c8853316994d26296853916a92d8e5b1852b17454d1e5c4852f169d4d1637a86fb0dee2a2a9a1c3a3074a01f49a0503980f601f41d24f73a68640e42dd8f72a68716c42d78f6ea0773dc481b85b520754d0618a8317005d4cfe03d807903654cf616a82828f0b0e843c286e8a677045c87d81dca6730e1c0b053238af64c8a99bc66912094cd6102831ca66713842855331897e10ea857c0c703ae42ba997c6ed0cde2de2996d08d0439489e392802f062a489a995c3e109054ca6026809ea64704a428952f58cda32f23f8d1231abd0e5684e92690aa64c8c271856d0ac61bbc392866b0e720e5497a807f0fe21c24285841b244d1fc62a984e30fe234c269dc56d1a752ede20c850a975b2eb43a48bb68bb71c442ed86e890530c3c41480fd21354c9e84d83a305be0a0a992c24d1c494c8e2a992d5264315cc2de531f8dca0e8298ec3f10a214c5e087819ca62b0f8402a8424a6272ba404289c0a6231c3c37452eba5ba3fb2440d1290645213e440884f0c010fbe33483eea25744ac45b52b187f2453c895d12b10dd498e39b85770312426a92ec3fb26252e7626c8b9ca0c31d342968afe9a0f0fec9584bbb86ea0c725bcc72520c12b8e5b9874916c527866aa92f89377015c213498b87f6341a4acc197092520a6187909b25d60622411c70b0dd1154e2a9909c8b7306245bc83a48aa7154c2dc925d254116e62a9866b0cda116493185b912b219ac3998a0b1052262c4118ae2931719a45e4874924ba2eea414c66d137516e62a9866d0cd6498c22c931113c24c54414820d07f63cfc989886f104a209c2dc874924ba254a2dcc66b24ba16e44c548298aa619a43998828a62b154c98a8749262d4c6e26c875aa62f19ac92e8adea62b19ac574531382261b1c7f649e18aa64c444f093130e8a19b431389bea6274c5c2a949e1a6264c54336873308b24c5c3a4931b10ce203498185bd13c14c6e1058f3ea62f19b44e053158cd619b44e8874924ba272a989c6690cda27943a4925d13bd498e399925b24c54c462a9925d253517fe2e686850bfd154e2a992690ade16f495052fd86020c7296ed1230645154e934856f0b7a154a83cc71106d9154e2a9862d25a9154e934856f0aa641e42de88d991b2254a83cc725075e060497e4553a4d2154c2b785bd2525154e2a99269262215bc989931525ba41e410685bd02264c5c190830114b21d2452652dd8b96044c83c820d25ba1c34894832326330dcc38f53178b9644a283cc725071226fc48290790e9216f44da53158ade20a2989c745165e270410685cb022644a41bd8322993b327450853118ade16f494d530f892645042f5482387f60214411530d8926450445b530b85d24c2633b86baa60f013c05353058e2e4a1a8b9c3ed22e520a62de92a69047044c2498823105220ec3d985011962135c0b6856287df00b401083eea40f032c05f9206a607) (ReplayFast.packedGroup 6 0x3dce7b9903aa91707d416e823aa91312dc1f38442a90f0b6c924906ca90b485487585faa8bf0f849ab53e98cc6517a3abc4b50d25137e8b2875709be4fa2a41c477191552061728240a8ff165c2de547d82264482a3dc15102d1117e02b845f044951e625584cea8ef4f14017811d066551be1d58336a80f0dfc183940728dd51d6097850e9adf04d46b75473897211f2a01c6f128054aa695486970cad51c639b850ca8df0dfc67d50b5a16a1522825c4b1095a12d4825546d8a8a3d025bdca1106ea2962441cb7b110621daa35d0cf047d51a6309891ca83300d4078819301b205e4a0c806486b7492c2219373005a0d6c11f54678392145c9f441fd850a0a040fe8656a8cb16c40df926ea8c7040c936478f806a1e3aa30c4fb07f9517e2e88658a45b15b4916545d8692405aa2dc77100c951662eb8caca8af194c23f545581b2076ca29d17b00c95146181875aa89f3574301544d85fe1d6aa25c86910fe357c5ab820104c20ad2655c3ad1955512613d9252a88f32b413d931e995b199c6565445a1ee0192a21c61d278551061118221287f0ec4183943d86fe0cca1e4c1c307914fb633093eca7670ecc9d953f58aea171265ac57b19694a463399290a583194c9604ce58cde3392519c1d71465485e1d69216a3e703548f94c6d81a631b26a2c56b1a8942ee1d593f49bb7017c6ed44a180ba42ea24fc4a10e66127aa1dc1bb27d150e6224803900c950de0398dcea86b01248625433907a204c8965431822646aaa17c3b10e7150b602a8422a85705640ab830d066550a69fb82f6a84f01e403f84a4a84b054ca11cac30a4d50864f193cc86ef29641bb8a10a83f0394051540fa81e2be2a0ecad10d0a2b4aa0dcb370b9a2cf2a0cd14b0ed9505e1b4814d07a9505626d850094b7075c1ea4a1794b6285aa09c5d51f0505fe017817f26854d8e3899362a8230aec15e82ef0511048610d8120a81f2b5c2958b08a81b0dec4fd540b8e8a4ee2a04c37b13f9087610e940783da4332a02c37b1405500e1838d8ea7a31a649fb86baa73f4e7c2968539159135162ca8d44a2af099c9e891570c8d02b62d980ad0805500639283af27494ffe0948d0c841308248ac53fd881a139428853ed8d2a1962959c70f25653e0e33493ec9d333f947c182931d314fce80890210e82408a74fc6690bf6015474f53ef80fe4fca7c3c3b3024e06d2752c1d707453a7e33493ef25293a367468fe91d4a0a447c74e8d9d1a0a341498e9e9d1b3a341478f86a7f7278c8a853f98172030c179515189d245428f3c73923ce06c29fbc2d505b6196287ec267071d3abe7cb8eaf05263fda5d4d183175102b687e80ad051e16924c1c03f13050a1e0f78286a7eb0c2419949c9839e2722647c029191d4fce1f0802ea7e3120c2e993ef87c217ea9f6c01f005a4a529f5c13f001e20fa9f4c0ef027d4f9e07389d4a7bb1904136527da4fa005a532c3ed08f9296e532853b14b54d9e37693dd0dda4f349b353e59c4e3fdc1268fc4a70b02ec9c241218766048267dc151219a33ec9f1c2e304794f860cf816aa7bf0b9c3544ac3897a10f24f8cac313e14f761839150973b11ec66b4b8d97122e745c64a5fa7164b5252dca5b14ba14dc52f4121a0ce4f1409053db8e22278c374412182420cca40fc641103d4f665558267167946be33482872796335a6f7d1af1bdd4f5e1bd8a00a7ab0dec4ff53d3840a09629e8c20522b14f3e1b681070dd12b0e5eb826715854f3638992b2a797197434c82809387271429b89c2a78b0c2c186802e93c70c449e249d5a3061aea4e3c9c713c614d44ea53c983aa05a29e3c3870292058a9ddc59b0b8146be9dd91aea78b0c4c01753c385ca08f286ad0d5002d4f0655483b914ad4efe89e8337061600ba9deca530d0a294264ecc9d141549869308a04a777094c1228dfaa77328441bd8b42a76f1c4c27683130dd14ed62bb92d4a19b1c4c86653b3824e0ce2533c6e706d1285e50b8a66942b285456b8af90a6a2c8a50aca150a7214dc56653b196864ebe56c853915f546be7d891af1c214eb654c83b9148d4eae58b858316454ea607f81010dd14e2633387210e714cbe37a9388a4c30dec591426b83d609aa5c8c9f3077227e2589ca7f172106061da85d10cce09ec32c932f030215c493083a505ce075c589532fa65e1744333827b20d619729d3c667076a1c849d24b919722283a9d2c5770e714e8e3e687b494ff0dec53f53a185aa0bda641cad90a662c2a237d081190611bc842539f958e14cc575539d93821d1c4de539b8cf22cda8f2d1e506394e663e084ce872b0e5482d539787be10fa6dfc03f1b7d4e562e586449bdf37bc7be824d1f112f5638b8bd4a727227c38d538186024e029c8c4db09b22bf25a4c3fb16914e3e1fd8ae6a71b02649c5c5770b894e2637f870114dd4e1e39d882ca70b02fc2d5538396324dd63a38b1496930fe45a4535f87f244b25c4c4db09ba2e229a8c57b0a19430e0f790c29993332418e5327895e0b3455c531b88c24b32912c70f0dd217662ec9224a5d7176c01752e180ae10940168220a5871f043de525b87e24c8a888d31b10cd026604c92d4a17f13ac6c74fa3a3b613327cfd0b1269933469af886697f34b845ab4b63858242fa57fc8691072239497584fe8ceb19ac5bc4395a6ea3fb20d9c20d1339)))) (q (q (ReplayFast.packedGroup 6 0x3f45f18be7038245b43cf87c102352d1637586f1070e301208dc11b168a038426a85bb182130165898bfc968b00ac00e86ed0dde121c21480a1180a123c5ed414797d6038437886ed249a2fbc178801d0056008c37782ef0cda1aac5a286b7182e12bc0a3882d099e121c2148c050912123c6048bdb097253b40504147982e2f7c01580230d9e1b4c368828b2312464c6368bdb053a19645fb82cd03d209b43208c0909724214066855d028e04325a2cbdf17d6038439785c1182621b42da882f106245943cc86eb0de249840df81dd03262d14662810302c92d1637886ed249a1bac1c3833b0292062c6448a2102262d146548a2b8a5a28aaa96d1db099d33d6245819919e954ae87790eb05753a8e01680211d4553be02894eeaa531cbc37686ef0842015c25183e1084d549e2538c3b24d2217c2458d98aa4b0374a5a94391a310e9e1d381cf0741548e0e88551223154860848186aa3f2b643a48acc8a9f03a44674497892e153ca53551d803e00b4213542789c24c4299fc135076615ec99f4ec986fe33a227fc4d90a5a13fa20cc66f083139de73b8ec8883315e420c9426aa37104c999551980360094111515d80f201f4448506388c245742a34f3385961f72559c66715653b3e3399062956f2adc32d4ec780f201f4a8c82b89d833b1c7604e799cf23ccc0cb8eceaa3301e400d807d004a19c411182b2924b19bc4924e7b832e39eaa8bc0c301720beaa8ac5a91da715ac2b34e07818a030c03f807d1da537de6fb86411c0d544e0ca81dcaa2301f403d83ad0749342603e807b07563422a87cd310945524e016802b063124163368904a3eb15e420c91f519c9322e01584ef1916524c2b0550d92b61d1c4af5277875a0a7416c92772135542e03e807f13b14a3e338841f251d542613d83ad242e541615d950381ce0282a78c5d5042233928a0c73f2176014ca715061a1de485432c4ce78a6201025d1c74b160d2d361fd88b694331d1450c4b45808232a4a1d8cfc945312ec45c4a278e8a2c2a50fc37b1611265e37586ef0de2265c50f4a2584162e4a4cbca27144925965148207132d0106087804102d61bac3788965070d277e105820513bd2596087804102c60544a7886eb12ca14dc5844965821e01040b1815129e21cbc2e28964892b12548a085ec92cb1bac8308ba28fc31f843f6472d81b20192020d4f1021e1cbc39884fb0e5a2d14020872f0b8a1bac3788964968b115c679496588ae36742dd92608083010422a810f0e5e1cc4396d167036a171437586ef0de2284c0898965131214e45a640418e5e1bb437586ef0e5a540c020845522ce18e4613861319be339c61c8cf319f2129c223848f1689339e1228ce6808353a4a818a210b7601040ae8d7c8083115451085bb194a459c51085bb008203bca1d8797134a045c0cc8c40aa075414a818d1102ba3224077943b0f2e1e7c4d287c52a12459c615803b0332045aa84c4450a7a541e2dd8d1eaa071bc43769502aa0b1bb43788cdb2a07087c024822303de2e3e398872d08aa1e8c8b382b894431bb437786f1171e082c51055018b9253fe88385e4a9fb112c2268d9ca9f7464c8fb4b4d969a044c4b154f98f8a1ef24c6c499085125e637686eb12f22632a7bc451180953d606e9438a9e7121c3c153b18e8a4ec2a78c6eb0dde4a1aa77c6ed0dde224aa76c0cd03a206baa75c6eb25a926160a7816292f31bb437789790a6e2612a74c72f0b89539e33394e58bae1962a71c27b04fe08829bec70526f931268e493d28f0b0e7c6248784a9c3201c3ef4c158dde0ed460a54df84160dd4180912ea9bb0fb42ac927aa9b748ac2b054d984ee0e9a490c01f1241535e02680a6a9ab0c2c1985001889240025dbc579176d5086a10802ea4cb11dc93254d3898212e46324ea583a23a92532c4e914c9534611883050695533e4dc8b3104ce2a8aa66c0db01be038c6f341df8b6a077aa65c0dd01b23d92a64c05b01b60b0455c54c7805a009400f83af170d53160f68c7ea9871bbc391856d0e714cee07781bb267553062b58577031152fe39987370571463e1ee8469231e0ffaa0fc045283d52f693e83e1002d52ee0ad8cec999b1384666476989b6172c1fd85e508c21da2a5cd1010ae64fb602a850a9087429426c88429e770ee4182838e917f137445f4f378bae4fb2737cf3b1cde065c79b54b781fa04042b145118af61442996c69518c906be398872f035d3cee0cc8e6e9cdb06640c98e6c9db71bc4199872b0dd1299e36c8a669daf2cdc55183b914a13b462bc85129d9b0fdc2f24e819d0232cc0cc8c229d03065c0c98c269ce739cc0cb81931d0139ce73981991e7539f673e8e489d93396476681951db53b0e76481951dad39f676181951da139be73e81931cdd28ee024932c83c7034c0cc91f71476078aa5ac03700c952ce17386a4a963009c21254af81e604faa56d08d18fd52ae8718280a95312e42ae917c9843073c1ce8c20a94f12e48be54a583ea528e307823ca9431634076949f8a8606221f2c3e50849527616291249df706f477d549ba4d60f4aa4cc79903c1525e0198064a8a7514c0f05495820e055aa48c01d29210e461828390a92707440c3549180561092a47c02d00560c64445548d8376444c8b647bb8f761dfaa15c3751409252e070894aa07705740ab942b2499) (q (ReplayFast.packedGroup 6 0x45946138142944306f405b81e90de21bac4cb838706760a2c2d685bb1442050c3cb918910ee333a609c15b06b2304a61ec6f10dd6265c1c380b700c21cbc087816306b230f41248d40988f01d47994c23895e28aa609c24918bd30263cb918910ed265e4cb8ceb01b202dc241829d1a9a07a402d86b71afa36142578c090ed652d4a1c844529de35da604c2cd00ea0a2c3e6883f04da06dc0df86411112360c25c8d78943f0fec26c9378932f095405b45538dd6288450f8996890702dc01b8c090aa60374032876b085e120c6098c2318361cbc6228c3d8082309e2e28a2098471bc4375838706761cbc0ad8c45183e171461e8c269827095461b44838aa6037460480b7006e01943b6919300c20a2c8868c25090e122c24182551825120e604828b10ca06442a980dd016e00dc032876d23263094886876b085e19b439882010576016c08d872f0dd61bbc37883870676120c611813902b601542e28cf31b3e327c61eca21187706ec0a14c2398120a2c2a980dd221a121c05b803700ca1db48c98c250dda1bbc6118c6e8907064424380710e5e1bbc37886d1033233d47408cf324da42441f08d0119de120c25681cb0ca620fc1698d04984711442104c138dda1bbc6bb8d7907c210a402a816a8aa730243368731016e080415d811b0dde1bc41458c13184604e40108055188203448868865292e1dac2a9909119f206546674553890e0344038805b0e5e1bbc37886d11b1a33e42a981bd032a120c667865324da36d46d882d3096a20fa611c19110ca3102609cc7318120a2c6208865033233e2604c0b70dda1bac2228639181209243098d3c9813111405b844d0dd61bb431c82490c263502602c0570851154e6d2848d1b39120e23f9357090603242a981870ac526360268138899f1224604864103cf20b439d8468816f0bbc05b80d901a2336c8eb8c26816f1bb4375866d016e079c22286b70c72133c15494ef1a31133e2678d1f089a348a267c4450e5e1b3c14582992a5219646ce84a71aa6368416695270c2649a43ba8d391b321f340f593dc83cf02dc37686ef05de0a2c0f38d1f1b3a475c14c805718823a8c8e7910c83cf02dc08d86ef0de20a2c0f384cf131a33cc61d88650322066487c8c6e931b015c37686ef1131207e25481d11111133e37786f119b6346461588650322066462d826f80aa04e20f3c0b70dda1bbc1548d1900a2079c1f0898c83cf02dc1548d1900a20a74685807519b6016c08d872f0dde1bc436886ab1a3612ac1378065000a00d462d8139033e064465b8567180606e468a85c503ce1ea43c58179059a1514694923d1a49079e25581e684df12ac3b981e78f82487469140b785de0a2c35583f1007230140f382a91a3e112403290f70ee620bc05b8c091a3502de15480650ed602dc68f829d1a16046c37786f10d561f044368d25103e41ac2438dd101361354267813924da16b42578c5b196e34a4137923d0716345240fc5430aba32dc0dc86ef0de20194a0c877118b61e6402681390322252c69141e785160bbc602803907e2046c39787310dde1bc433686ab094e079c6208c2b08920a6475180650ee61f044368c47103e13046048c3d08fa150c2ae8c23036206e4a0c90f9183530262449478903f1b3c6258659095e4d5c26784891879079e08d86ed0dd60a2c35581e7088a112431c86b71a3e36d42fe82991aae3cdc1669269103e36920f3c0391812079c68f4c0980721bbc378806510ca1db40c88199232643e46128c72980b00e466d8cf923ae112461381e783ce309240fc3dd091a207a444c6ed0e621bc4178866d1332345c3c1c0792a320aea0f3d4450ef1046e37686eb0de21aac926811b03ce03ec07e8c05070e0cec3c18d23191232dc66d87510f3e425c3e087711a3e036437686ef089a16eca9294f309a91e0e08d8c130dde1bb46048783003a00ac213872f03ce1bc43758c050b8a11142438387067603ec08d80ed0d562224a5a8a210ed61dcc21787c10282321465285bb09a9302608d86f10dd630141c3833b03ce03f407d8c13111230246658c9f0ea2425c3b894fd2969304e06e80d919f1302637886eb180a0e1c19d81e701f6046c076872f1112112ca5a876b0ee610bc3e085c5144205046428bbd8d561adc6528caf095e4872444c6f10dd630141c3833b03ce03f407d811b19a62ef46548889296930160f380fb02362e86030816883cf079c08d80610de21bb492680ed1a4600dc4c2833b0292059c6548ba122da425c3b88bbd00ca03746d74bbd823600ac00e86ed0dde11142138d9f089236ba5d0c1c7049236441aa8d40930b1bac3788387162636020f3c11b00c2008c36586d103ce26140a590d91331079e08d872f0b8a079a515c0dd089a134c560806483cf01840f34a259a2231a4511ca210081079e37886ed249a1bac0f38a211a3e336c2dd9261278e344208dc01d0f46046a510c6eb0dde1bc45128a210a5214c45114a21944a1bac3788a2b1441289637686eb144a2884296820b1779289637686eb0dde14a42988a2483cf1bb4020899718b631cc62b85bb1741051e37586f11b5e360493a9260823730345a2814917c60cec37886ed249a2fbc07686eb17d6046c22286390d6e06ec8b685fd182e1e74882861317e60b440f3823282372fac5a2833b05e203b4355814701f6) (ReplayFast.packedGroup 6 0x1c3ca1b8e4318121334243916f14ca149a604c82f105645949f54c07895601dc0708455186a1d4c0368e531e9a391c01092211cba3004724805f05a2091c727815d1cb239042dd8447037641c2600c4550c2635ec21e4bfd81d203325f7ce4517de016c03080cf1cb205ac1ac83571c92394416781bd107e092403a80031c8e392c51582990d560bd25fbc1bd058a20fa5f9c075059646025f7c1511cae12ac2578e551cba1834a444beb8c1a4dca5f3c2550492393c1ac8e4897c7222c6c94bdf817a02fc3534bdb857e0b0416182c71c963924a528e5c977b12bc72e4baf8e8242a25c7c2cd04da385c3474b4587ba30d47294a6181c6395a512c4af1cad288e72280eb037a2aec7284a219c8a06e40df8e431cb614846ba4a178d22391c0ae82471c9d265e2289220930b16ec2d78f5892f339bc762493f949e0ee45504889933e268c1dc89c09107146c28f90ce903f4f045a147d7949a0ee454f46d195f62c9429b8b428d9713a429341a183421ce21d3c3ad074d167e2cf8291051a398a2cfce5f051e3c0a2a9caf912ba044c50744d58a4a1ba20aac15509071c4c29341af89ba418a0c5caed15b622fc57541479e9a3bc208dc11b1de6123472b411b891e122472a40b7805a07e47c18428808302dc0208beb0236010462b8a6119f9046e020872f0d961b4c37586f10da20bc40af804702b201b42e28ceb19fa2c4c1b6836b0316336c2a985270862075c4444041816e046c37586ef0de20bc4355814706760e1c5898b450082011c0ac806d0272325c2228191130a06ec6be80e10b76252c3de87c110da134c26a8d83095212bc2558487111236146bc926920d60f9c34a859f0885010637886eb028e0cec589838718d20a2c0d78c3718da1dec3cc8199016e2d1439786ed0e6235f42418c97130a17140208a25129614540db903a890731b43bd8799033206ec4a58984835f1bc4375814706762c4c1c38c690e5e0aa468885c5144626120c5c0490fad051e39785c5031606bc241888302b2051c37586f1127e01a43eb8a251626054440f493f8dd61bbc9a38a16828f1cbc2e28985028e053425e88889107062c0d782f1175e059240fc6eb0de249842a99506835f25e40b4418b890602dc08d86ed0e621bac378866d070e0d641aa818b17c6058c60094c517de06bc309952a835f1bbc378828b053a26345fb819f03d228845f3418b82be120c37886eb070e0d640c58c4f03760d546358c7702361b2c36882f10cda31cc49f85150a4e050c25e879722ca22248c4914b0f7207444a58c53032a03cc60d829d008a06bc63181e51105062e0af86f10dd6120c1c3835506b20a2c3558a611952265c6c881bb01de062c14e82a922ce1e5c3cf8d5b1a4611148c487c103d221dc6698daf01c221b4623881f1b7129860208515127f1cbc37586ef0b8a11545a54751897e1d423ebc6ed0de207b41114751a88618740168442890702dc145848317e61d440af815d18be323463c893f185d1d4605b8bf31a821b2c36986eb0de234cc589836d02b253a462f87d724c1120e241875112f302dc5a2814d111212a40a886eb0dde1bc414586ab182253a45a58445181a03842dd926109a62ff4416815b23262f7c6368a2317b60aa45f7475189061bac378815902ba53a43a88c7718d249842dd8c728ea3120c0ac94e902ba02dc37586f105de1d4493086eb0de222363a493b88faf1bac377804119ce14a457c47519b021cbc39882e90516288c68891d7053206d461b8d4d01a6066401d888d12f2493c47244838906017c05b872f0dd61bbc355875117c62f6c0dd807101a630442e28c0d0b761adc60b82d1095e35c48f88515091e53dc5a5475189061d440af828b132e1cbc39881b50dd61bbc2e287d70b76298460f8c4f033201044bb852d1311298639785c500be0a2c0dd8a6118361adc61c87a318fa31bc01882d1091e48a2530c2f10516288c63c8c071855265e6228ca918f231da3ebcc4118e631e46524751816e1cbc36586d30dd61bc4178866d05160db45898b45186e325c63c8c69008e01b46c085c508a635f42538d770b76123c53041af80f21cbc022916702be114c01781af07ce127462c448385520a7405b875109062fba3a8c751053a1adc60480b709061cbc5f18bf7181a01d407084af1ae2309c60847518d6e0a7405b8c17090701145c740b782361bac37880b709060a744cb838706761f5c1aa8357177a1adc124875098130b241688d608ea3036402d8d2d191a1d4469e8d4700ea06ec84b93268ea31bbc3788c8d03161d4462f8cbb033e26325dec9970de21bac1c387d706aa02dc1248cde8faf1bc43758997070e0cec241829d016e018408d86ef187a304c0b1898d0322067c3eb8cbf1922356c671911f0b76355a3ebc48300c21bc43758997016e0e1c61e8c1302c61bbc08d898d033e0cec14581e90fae33bc6428a2119651f5e24180610de21bac4cb80b7070e30f460981630dde046c4c6819f03220cec3eb8c9b198e364488f85bb1b191f5e05b81e90906018437886eb132e058c377811b131a067c1c3833b05161f5c6548cd3144330243a847d7816e07a424180610de2058c377811b131a067c1458a21190221dc3eb87c1177928860de848300c21bc4375899702c61bbc08d898d033e06441c3833b016e1cbc510926f0f72))) (q (ReplayFast.packedGroup 6 0x395c05887610a460d8c720833b01da0d548b690970ee242ec22c80290ede510c72e476f86de00740148677059a335c725827b0ede089462047618a460afc352c02904750dbe29182bf005208ec29186a51cba0b34725928105a639441ce8e430056008c00e9341071203b4057833b06c6390408684f11352427472d8e5522ea0dbc3d246a58a460afc01494a28a470afc0118029015e392416882c3059239747268e4b0ec2148c14189990d49148e72482c91c960b3c72887bf073a00ac011801d26821d841688e5d005202bc60e8c1b0ca2288472d8b5d09da4ad4291810c96bb304427885aa944339241648e4b05a239743298e550c7e0b3c72887bf073a390c1c482c31c9a02bc01182bf0ec22ff46e08e451cae02d405880ed005616d42a291750f4a1ea487b808d0f9e11b42c680090a2a4cc4222872c8f7f392405782cf1ca20b243ae8e4a8ec3392416884bf1cb91ae625d864f2171176e0e58a2106ae3942282cd311b8216bc2568c4f08a2394ca1c84310ed61dcc42e87c10b1a21cc2a1848720d510c60df8e4483eb016c2568c4f18ad079e2828c1d1836220c72d81f91cb216bc72e81f51c960b3403a84af189e00b400f8431087a51a422284551ca6370402d81e71b5a13a486785251c82072462b41e7895e395408d8c690c820f740f344319cba392c1668075189e02fc25b84311caa197c320858900da37022c4c5af095e016c2268b6118662da45b88b5d09a616243b04505805a110ca448c2f087e12a425e8e551cba396c2828e4903ea392c320845508a239646e08e531e9a16bc1ee81e710e5141625e8e5b095211542288e591b82394c7a685af07ba21cc41682490e76391c23481ef0c82392a251c1e5005a007c60e8c1b0bfa2f9c19d83110bb608dc28e8e490f460b441198dc10f7e1dac72b8c4f287209247298e470bf21144490842708761b3428280cb017e128c35c911497cf395c014801f015e307460d8be71c82055c628870f211a433c7238e490f4631ca5f3c5fd17ce31b401280af18de01d403b8e4b1caa0b540f784b71c8e2ff4639c2491b8131be168805d095e313c0f280af230246cc11983491b463942636c1bb1c891d460e3805d189e31bc3b7876b21ee10bc0a1916d0a2a003c63687511cb91dbe627876f00c931be0e3805d189e000c002803722da391c8b290eb0c3a3974636c4af05a64602635c05f1c9601d43b5883f184739440de8e4494471f3c22285bb189e288c72d84ad037e21b426686b1090e3974835860d0a86522428a858c9447394c2dd84551446370472e80390d62308a511c4450b76313c25f82e908aa183448e8dc11ca650e43b887730f321f04634807f14460782634cc4f1caa046c25584cc98c712fc05782db17fa006c3d1493780ee12b46278e45015e145c6ed8e510e7a393407489368e7b145c02f8077037e12b42dd8c4f015e0b0c39e878b1b9e36540c887cf2942390a62fc5150a86163262dc2cd27b91f163e2891380421e8c7268bdb1c8a037c1f38e5500ee0f7c72983e9005602bc60d8e57093e046c2558e590b76111c2668913105a20ac39d883f17ee488c0dd81b91ca2150c7208e4313d614840ab92ed13911f1656187c517cf184c7244b47815e0afc1638b468f8b12f421d85211c82146c28a8ac30bfa02bc60e8c1b1cae1f1462786070c1a425472e82d1286e239c7218e51142e01ec1cd806d27b643725a3cbfd1c991f1672b84af24423972057c7c51b8202bc2228e570176396446784471ca51f160578e570edf113472c41b7a872394a057ce5917ce392472b80af095a396c0eb8e5103aa39041a48e4503a2369c62785bb291902be72b81b71c8a02bc72881d3039e075c7208da71cb616d472c8517027e1e7c3e087c510da1d2c29f40af9cae313c5a380af1c8a2f9c724805f036e0b3c55c879918b639040ea876f1cb5316e5f38e4900be395c62780af036e0b3c8c091b3069208cc00987dc815f395c6278be71c9201cc0578e43039a073c0e88e411ca2396c61e88e698af4604629d0f72871313e0708e44968f17f46278dc108aa391472b8be71c92032421e84411a620f7c1f485151caa127c03b8f4d029e39046ed8e51039e075c72185691cb615145a34c4f989e2f9c1178e48989f17f40648c4f123a394a627ce5717ce392402f81b728721dac118842f107e01cc0078e4322da07347204c4b87ce4882623d0e3051131162568e56988300dc7234be797ce184c063823d005a30025f3c0c71b82184c4f682411c8e2f9c12a8e411c9e0d5472280c7222e370406c8e510192031c60e8c1b1882391c12982551c9a393c6228e5d05a6184c11e90ef06b6392c28a888300ea396c25a8d70988b02ec063920e9883031c8b04c3d8a2e396261bc5591e4a5372617c4bf088530ae0e98156984f0ec48634c1f89560f742344c1787ce01fc60e8c1b0cee1ac47268613242a43bc928948927f636b249bc2e7244212fc01380cc91cf071c02e8349002246048d191b3002608ca008c00f002224da30bc6b111cd090e1718c1d183600a408486170dd24f3438782428c2f00a417186170479304e2908e5a9823075c32995150b5530362eb93da942f012472382451c9a285c0748e4500be012c7298021244239741688e571c8206ec72c80e1180e111c2dd84af1caa1b3425b8d310a2a) (q (ReplayFast.packedGroup 6 0x8f419d82e30286071c72841419cb21134627802d07b60f7c1f38e531caa12ac87793c31c96397435884ce827b49448758e471cae04f412a8e4e827b0cec1ac83551c821d44728410d806e1cb4722410b8ba217ea05ac3df132d02ae0df90ac8153043472080ab015239241a48e51016a370419d80af07ae0b641268e4c8153184c05440b588aa0434015801d0f8a01b405f843b213213b429340a99cae04347208c6d005602d4221810d0216370462785151c8203b409f80a9212e12bc3b88e5d2872265c729410b805602d45d540a9805602d421e8445088614540868e41015203b409f8d95212e000ca2d40b5821a390405480ed095212f425b8e5b1caa395c0e48077189e36540868e41097a30f472d40ab815612f472d810d1c8212a40e48e57189e03b405484b71caa01dc3ee40ab9cae00ac055843d0bfa10ec0548c4f016a396c72c87c51b8204f40a0844d1c9a1e7484b810b220a1dc47248065000e08ca09ec02b015610ec0a090970ee2051412140b5989e00ac055843d0bfa10ec2768515021a390405480ed183a306c0e484ad234601cc0088e431c92042405a40ab827a425c3b8826b1b8202ac724810b1c9a395c0a2ca61287251a4729410b8052042c16b8144815709ac6e0813d212e1dc412681b71c9a02ac085426b827a1e7c3e0844508a6391472b8e531cb216ec6348a231c9a042c6318bbc836f11440db8e56827b04347208c6d027905060868e4101da14540a0413d821a3904076916c82170434720805d015203b4015810b05ae0b6416a8e491ca2392c0e38075027a0dbc8c0410b821a390405480ed0056008c0578c1d183603345fe80cf1b8239140dd916d0fba425c03980030ee2390c03281090216111484a4145944a528c72e413da2ca46cc0a2889b22d1043605480ed0056307460d8103020a041c7218073021a09ac1418e5d05b60b9c17082e51c9a39447258e4914c20e2c02f813d0792396c26a8e5522ea12c4899413d850604f472e4283820e041460e8c1b212604341418e4d05ae392402f826b0206390c03980a907520d941b792008753040c721810d0506393416c8e5105aa392c1c582d71c9207ac13580cb015203b40159189229609c40be863f0c82150c93d8e54850704340658107020a00ac0148c1d18360a0c72480b50886054c11f4283821a02f400e824d21e23702135c1031c8606e47224243849a392209ecc1b183a04140838614821b008c057813d019a090c728810d1c92041c082802b183a306c84a84551b82093c7278357126504f60868e4906de09ac72581eb095202fc1218e5100be040c7218073015203b425e84b7097e396c72a8e5d038a1514320878b027a02341c4886b168a3704127824d1c9e276c726426b8206390c13581c5050509ae25b81031c8601cc05484a9021a392402f8ab922b612fc07680291caa09ac144838922ea0a0a135ce55095201cc054805f0f16023431f8cd704d61514141c4bd1cb509ae254802b003a11b423583dd090e394c22884248487090c25f8243020e041460e8c1b0c2a00ac12183c904860dbc0818e43021a39240158105020e148c1d4915b076e03b40148c1d1836396c1358e5522ea0e2c72582830ca21ba42928c2e84d7390c135927b08fe15bc2b1426b80be18fc329826b1c95148e60e8c1b0792396c2588e5509ab30bc35c84d48793148461743a984860dbc0818e4303860434724805f00e6041c08280a9183a306c55c8c451cb6395c2558e550a421854a44424384860dbe6278e5684873974121814b0206390c03980a903860434724805f06ca1e2c046802b06de396ca44843f1caa114472b85452446394a1b7c02b17d90d960828103096a12cc72d8e55213e5222121ce5d021a392402f81030bfa0dbc36b870f0e22090c512863f0bfa397472181c3076e01cc054802b003a00a48e08ab90f4e1e6434987411cb60d9425c94d30cbe1cd4333934305010d960e180af0b5216b40f08e448487040c72181c3076e0434724805f00e6041405480ed005600a41418e4b03d60e2c1218365067e21dc1388e4f051619040ae8e551b82289455c915b049a05f4726854324ce49ea1b7ce5d0206390c0e183b7021a392402f8073020e041405480ed005600740148c1d18361ba42eb85cf0506392c1d481eb07160d9443b82710516190472a8a251572456c0be82210a86391c84282071cb61d0455e436580e602a407687d32312456c900817d0966150c84e8e5485070a248ce82828487070c1db805f00e609841c59169075228f43e191b3246e460434483c8821b052435240b58c32187c37440a986de148c60e8c1b021a395405a8e5d05a602a472840b5805600a46de861d0c9e0c4c3d240a9857e148c014823b1cae043472a84b706de0b3472586550a4602d405880a901da00ac00e8c1d18360cec189836306ca4f343748e41087613c48b6844520d61e7c60b8487273104361b78523057e00a422c876106261efc72883630ede043472e82cd1c961ddc3338c6504790436015861d185e13b4121810c8f7f0c4c1b785230056307460d82d305963974725861d0ca21e969e68c2e8edf0e243b0833b0a4602c407683631c821dbc6e0916d0f2e452c3d284bf097a397472d82cd22ea392c1ce8e428f4b148c15f802b004602bc0668b4700d6397430e843c8edf) (ReplayFast.packedGroup 6 0x22667c582551c252206040828f1d3121ae605843a909f123c2469034908f112ca32917b0e59206e4a590fb11ad1f76078878e8fb30fec9bc464782024b221c7c64722360e3a3eac75f27be0e823e9c30728064baa3e2d4db221d1f0e07e81888f7f013405047a9981610fa3d2c20b11010ea6399873707521e7669383368f271bc49e2927d0dd11e2e32e82bb097645fa3bbc20b0b220c8a3b7ce111fea11247f847618ec21dbc6f282491eb51dbe12982451bc51d867aa8de1049a3d4a3a8c029003a088239ec66704f60eb415d46b9a6160962352c66b20b91a56330906b26591a4e3908d368d131a54a2c46558d322aba328c3b1278a0cda327c3fb0bc9187e20d92108c3b0c1c1bf812b06691866183837f19c1164689185e88473054429182370472176c21b85908bb70c1c1bf8ce117e21cfc1ea8737277516461bf85510b13014c02481668aa300bc08e94408a470c1c1bf90cc8a0b082c89744d58e2e4b6a251c3b119fd11b637691c688634c0c2e6884e881f38f471f87411c590f963308cd707ca195a1e4c4e1176d0ea6206841f0a124efa1b7c6f1285d0d962078ed086c319c42fd435d876632e21aac791022d0bde29692ee85bb199c13d865c846711dc5da422f842a04dc19b422d8dca1b5c1b44179895a072c41f408d89324caa004c4ad01ae122c2a281790f52456c046877b08ce0024044414181c22fa209ec49f0ce642742b784a681531a7c35384bb0cb90046054801102c50436184946e815f0f7c4a440ab8b6a1642054c0af02a208cc05780111b8202a4724813d0e1e0432054c1411c8a02bc2908e5b037e395c2568e590b7600446e0844d0b8602a4067805b015608bc2198a5d122e08b2117ca7b11fe08b6116883e815705047228e57015e39642908e5b0152145406780111b82016c2fe85051caa08bc055410d828202bc05e8c1d183614748bc40a99cb202bc0a080111b8208cc16e8e49027a1c3c3b58e57019e02e40548c1d1836113408694391c8e394c87381ed06c22f8a16ec8470ed605047228e57015e145406780111b8209247238e59089a16ec39694390a7a00c472984f504d717e444c40af9cae02a40578157028202fc0088c1d183609ac72e816b06ba0d4c5f5426b84d608ce1198e4c84d700446e08e59089a02a405781570282033c05f80b9183a306c722816b0b760d741a98bef26e6302c3b584a3005e00c403242338022050417480ea828308cc0a08e49002209346e041f58aa206220a2c6690d7505060a08e57028a0b7472582e51cba032c1198a6100223704a3486131ca634c41358e548283051415f82dd1c96395c03a80111b82184c0fa81411cb509c602b85f9128e2f8a0a2ce570c26051430980af097e4552119c0111b8239341198e490c2604f2119ce571c9a02bc1b28233095e12ac72e8e5505b601fc06642339c9a08cc3578e5c8467393411983551c960b2472b8c4f0022370402d836f00ea46048d9916906761e2c3e78365015202bc1388e5500fe033416c8e51069239040ab85150a4239645d78e5a84e3393411983551c960b2472b8c4f0022370402d836f00ea46048d9916923821f543c587d903d60bdc32082d90d2609c41dc8e5086df0d941aa8e4b03d6393411980af0166308c16c80cd0d5e0bec179807f1cba1aac1458e550c822e3a1b2c3551c9607ac16480111b82093c7278e57189e3934119805b019612a425e84b7097e396c72a8e5d05ee176c0e48e4085ef190403a878b23821f643ea868f18b61aac14582f686ab00446e082491c8e3934141c2d52369090ea4590e7057508ce72b82331c9200446e0824305aa0bcc14c82491c8d090e62786af1cba08cc72485fd048634c472a807705a200446e08e4b0c8209ac72983df123a10fc56180cb1cb6486432d85891cb109ae32084b30072112408d83dd231e133c2f1898e848711141198e490d5e397416884511cae394c12180af1a2e392c0088dc10072395c62782331c9212bc135807f019a0b64635806484d7395c2578c4f0022370472a811b07ba19042348c531035090e25e84b71cb6395403b81f588a2394c0088dc1086207d2119c5fd002204f46e041e7a19e08f20dbc06d1af61e4a008ce57036e39040088e5d08aa18349108d31005a244c72a94431cb6392449b8e588023395c257867704d639345ed8c4f1c8a06dc72081bb08aa08cc0f38e49048601d403b80731c96395472186cd1a6214542fe801111ce3254728424388aa090c72b8c4f095e06dc720805d04d639345ed8e4503761e2c3e786770466079c72484550d6216d48f88487050639543668c5f20d50a0e1358e4d1cae06dc7208e450e7a39620f3c4551cae307460d8613180235ec92581e707d611049b1823e8467115472b84af04d639345ed8c4f1c8a06dc72081bb00ba393c3e28e5b0b6a08cc3da883f00ea003c1258e4b291a392419d948a84d703a422a806d004209aa121c7c51cb506de0db8e56846729840f041b7848639140db81bf182506de11981b71c9a11543d183e704d7300450b8e488487391422a87c50d9a396c0df8e570467395472281b71c9a03a460341b7836e313c22a87c51cb6170c2568e4503c21ed45ed88f911ee20fa0dbce450b7639620a2c1e722bd050609e84bd183a306c72681410886145429088831c8205143b5842f047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f411e494d80fa49624a2c51718a50e6e0e7839b2a4124e62e4820b0bd122d62c1858116b122a637788a890fb2b0c83f483b8a7214dc4e247e3840e26723e2c6610d75185e25786168f5b06ac8cd8c7c8e632ebc5d546d1a392097a2dbc55b2456548c28644a5856217248834471841624da158c5c91d99066e49c8d1f1a16334c23883b507620eb439b87310e561cd40cd8a9f161a254c5918b1d02e2281457781130b6e2c6c31882b1197650c2158c11309b61f7c3f390b10f62209c64c8cb10a02116404083f1094a25320cdc471076a24e468f8d0b07620eb439b87310e56066c58b895116222a745028aed02260ac458785b78b92082c5e742b1833611c46858b170c5a0ac20cdcd2103361cac3988737075a0ec468f8a0519a64a820cdc9391a16334c1da83b1075a0a2c0cd88d90e6e044c85b8837108242c43d985b7116a41da2dbc171219616dc9a6419b8e9e24e466983b5075a14d40cd90f506e61eb43688a950c662a9a3d6c87d0c66256a368c1710f5a50c42d88f9f0fbd066e27a8d0b19a611c41da83b1051641dc4ae8a1502e2066c41d934d10aa1f8c3e2837319c5066e685828b20ee24e41da895d02e213d41d885530336465466983ad27821b4245ac98f1976251454c8cdb116a42da49cccd3076224e494b4a05931e1c2c9998d19291e1144561493988e20ec41da83ad1272281267fc6330c5a348a49cca03127205c44fc4a0599a611c41d88cff140a34545014d198e16138468c4cff99fe18cc66984710762347c39b862d1a464ae45028a0313f627fc29a935c9a471c2c27093330f1a52ec5118409284520ee9d58b4283371fec3ff883b0f6220d485b819b0b624d3268fcd1f1a43334c96a4d1f99a6346e313929e9a331e34a5d85269a2b160c50842b18e9e2c52152d291076a0a941588d871a5e2ed2688c4e10a1634146664ce382a20594671802901fe10cc67d4d0b99a64b4a682c3df158534062708ced194a0f7c2854cff876249c267ec01b296133e67cb8ff7048a3f1254cc10f128a27e40898ced153133d625d847c99e7189c9464cef8b92180a0aac59b02a933ae1ea82d925cd25f639b90d692cf25f429c896699cf00ac010813899c705440b2947b008e04e2670cb2f0e8e2caa3d6c17128621eb40cd4c658d3a319266fc74714190e460b884db216a0e4266dca3728fa27e2177c2ef0d75334e39b85c484d7015c1354ccf94b21d1452b4cb9928a32e44af4ccba14609ba663c745278132e61dc893c959b13846a444718e6e348423892d48f8b154c8d58a0e8a07034c0454471876a0eb4238870b09d235142ca8cb888e31cdc1d683b1076a11c43e292a1253e4a6c46c92a5022618cca8f90f506e646ac3f287e71026209c56685030a0214d4361862d15be193c9534acdaa3e0fd44a6874915d1253656f83f5159921f64a6853512a51f16274933319da21f43e28a23096e10cc48e4471875a0ed42384cc58dca079a238c73708e2189c690929e88e70c0c28244718e6e331423884730879331639b8d21198318cc94f4cbf95e61a1457a4cbb86e643d265ccc4d0a4d32de16782cb1f5921f6a8d84e9266633b43c6840d0f8a056c3118ac310f924fe49f8b2e996704146154917922e159a657c6fb0dea29c2654d32f0e0e2a4a652c11f025a00ba62bc1b918ad180637e8600993f06e4a0c48478072211a645c6ef284d11ce2398c8a993701d4a644c978ad651fa61ec6612551307e2448c1e8d9f1b3c61e4c958542430a117c3b1045d02b68a280ac97f719ac5fd4c9181b6532a646c0d1292d32262b68cc0990b19849964c8189c252e263ec1cd21e505fe1d7817e98f30c4c9e74c778cc24f2a639c66d282131be3349294894306ec25041b3863606ca636c56b24c531ae391915096a719849e8458596a62d7c2c28b5a98d3195c32e84bf24ad318e10f822303de52fa62fc0532189315e069951298a70704a574c51896212242da9223270e21ca627c05107c2126421241f583a203f40d181f4988b157484242e185c2194c6514c418db2491261ec6d70dca1b743d44c2385c609025e9c5c90a5a2f4a60ec12f19d9306e38385c9182f08c43014b798ce62de2609c70529a130461fc8842980f15ec9994bd397a642925fec1ad052d2fbe09684150a1d2fae11b81fe97d35254552850c97cf10142854bdb8ce632f25ecc5c926f92f5e3778d4a97a743fc41e4bd183e617c463f45038226140a0cdc11303352f3e2f3912306412ef659d837b14152ebe5d78bcf0d0a2f4a5d7c67b0cfe2f321bbc37716852eae5e88bd90cf22f5a5c7c37f28ee04ac86346018b9a1a143004b7195f6044c4af4b698cba195c17086a696c315e4285489b80ea46da2cfc89b0b3e39825aec5950b852d1e64790f8968b173c9884abda926302a55cc27f03fd0c861818320955f1fc419141e786d60db417181e694c30e1487a4a5d866228f636d871e944b17243274a2389c233b42858a2180aa0f7c2124a17860e4d9a4edc66516f1042e331810a843b0544458858913c6087212dc7c704b5269e12b8e02932f0c148ff417ba18e2fc4095817a8f7700fc1fe87bb0111263e1c190f4929309a44d349478376077235ac6b50e7124de18191e48c1f183ca404917830e06340e88560922738c42458e2e91ef39a4794489b8102167c78082931e25) (ReplayFast.packedGroup 6 0x47d2654c43f186f0fa42854c098dce32ea5fbc5cf1d51276e2be89da953f038c54f46f98df232a2055c4ad015502de0f680b687db12e41f641df81c2077a5c3c1cf1b612d9e1d68b6693a7166c2e1478586be32ca26fc72b0e52011402381b4873b0e743c240f581ea137a3c5c78b0cb115462a88222899f12ac26749c78e4a4ad23d2c37b0f4910c634284308fa71bc43e949c380ba302230bc2c70c2d25de03c927691030ba4440497581be2fda0a0c1bf028102ae0df80aa816f007c05b43ed87da30da473c2cf11cd20ee333950883bf06fc0ef45378a6e271a098d039170d048609081308a771d147694537938620ec29d89d28a6325dc29b853112e9406644f889d15ff172c26c944d15fd3ea63368bd69d0739e423f80c91a863a0a697c88b085301542144b8b8c4241ba1aec6e91116141ca164135a67e04d47d4835c96b3030c69745338a662d642968b508a6714cc29c8b8aa0270804196931d0bd932ee1858e590c3e4f12575ccbb15d53fde58084ff15e13fce0979100925724ac650892685fb0aa417e4e7d82d239f46154fe186f2295279ac3ab154d2f1633d8bc49cfb05ac07d816897cf14345f38ca4973f42dc27f8b9e8013405480990191e9200247534e7b93320a641d3418b83162bd2736ce7d1cda39ec79a4e4189b639027d4c415080a4f127cfd3d913813e0e9c592d282630ecc5ff833902624f127bcc37914b13d6e029802e9eb31d1452c4493a69e124a7a9c59526413d460a58ea89d833b0415a4f4d825e043279cc16d03393cce73c8d0c915319cc4544f2f994a33b2369c3ad0cda1c941d382b505721b4c8f191a49e530ed42364efba1de3bea792c23706d13c4e027805303693b162768ec49e230c1c097943c9e07161c4214dad8ce236b2780c5d30baa396277fc0cb08853bee11e82d705693be61d993a49da74c4c9574ecd8dda1c842e893b69d7b3af47a881951ef125fe87793c30cb125de4bf89769d8b1c4ca124ec1a34a0ae25dfc581177d3aa62e9887c9b8f1c946e34d778e4a35da751c56b0e713a16016802104413a0e91684b91cf13a060fe865a9cf3138c2b68917922e03f42b34e6f8dc61582735c0bb26d139a637786e90e521432733c6ef0e46138c37440ad810602b255acab506d10f3638b940a87970f2c1e680cc97cb0da41b683cb17c9398e2308adc9cb304dc72c4e618af2139482a8ca50836144a5abc2b516ae0ae272fd3ed0a19397639985c49cb732042128acc9cb3048c0174e578ad6171272ad3850b85394e3a38b2e9ca30ec4183943f06fe21e41984e4f875a511a726c4eb2449392e7248ad68d9716543654b558e8a47b22c1c5850b06161c5aa4e498e8a2b620d8c09d0afa06c2723c12f1a1937062ba8dc08d371a6c34e80cc87270c1413383929c8b0ae48468b57809e088a2a5c3011a550e4e23084dd02e20e4c2a5480d90ce20345ab4e43a0aa1432720c17120b538fe0978ec89b9338fc6e4848b09123aa26e4d01b091e3aaa489c91323c212242478dc89c7f3ab4812848d2039213617d82b28ff721343fd4e2f856a0aec70bc0e705f53796a49886a9bc715ec2e24de183121f0c3a8810c9ba3039c0524dcf90fe21d26bbc6f11aed371e2bb83af23c61a4c9c64dc18ce60dba6dec2691959276e5ed89db2719348605280e70d75341e37883b30d25262e4c5939299ab11645fd46c9a38a290a1c6c5cb08c2136c1fd8d2125de1b2441e838d2599308622c8d06830b00a49bd4093a906061466a84770cc20e744a4865b1576024c8fc4b6784f64c7c16e4b4f814e44d4027810a8ccb19941ce94828ccb199423b82330cb6175c51c456599aa4994371856f08ee08cc610856496932d3c5a48b669b730fec5634db58cd641ea204c40916c136c61ce91188efb00f414881e9010e1df443b4daf8a4a1c4422149139226371a6d6c217057904d609a835d0dce14426d3cfa91c7a09247f04da58ce611fa6d0c6670cb1367e2b586929b3b150c23e4d99876a027433982bc9b2b049c85d4d93837e07726c8c24b1bd9363631e8d858c6e360e384871e9b030d047884d7d8cda0dba6bdc52d214935e61298e049aef0eac3524d7184fe426a6b0c4e30ea9356e374839f2955355e8728866942b172450a4d538e6a129a4efc04700d925964ef89649a8f351c7604d4d9a9a065c0ca8ed89a9b00440c98e829a9719047f94d479cf206640c98e6a9a831d0481b4d3d896e29943664d39895e12d42599048851b0a347434d378376071c7b74d2f818234241ea4d2d875a0e82694c48708fd349e40386029a4b18c4691c62f20dd34862308d069a3f2c245a18587162d32be37c8cae811712ac24584cd23b6022a68cc0d701c23a1268ac3b9154d342e9b1942099ff29241bc8b0899c73294287436b860e0dfc1b54cdb96161d1c5834cbb89ba2bb2600c02b24d925ce3a28972979f1c8c3748baf89e213bc0174bab949e0de45964b2387da500a47bce6911ee399c2478f2e9637170c76985aa95df0ec41994a9f895e1ac42694a9d820243e254cc62719fd2a5687c826f0bf528564098815103a17a422782490c05281616e84bb19590b260f582c904d9271633385df04f219620e1c1c3038206ec0e38f38838727140dc81c31dfd271677d8ef8933b0eb413d889092a312eca2b41b788aa3004309802d036e)) (q (ReplayFast.packedGroup 6 0x195a1f2d3ef18ee0f92703c2811c392ed67038d0a88eb11d45da438f860a099c342838e978b19e45e24c4785660af43338c469c2b459c19c82bd008e41d2689cacd07be396a641c7290e461c9c3908017297a344a5dbc47513b1023e0478c832262095c5db4b5596aa25e26ffcf19202a0d247e14b559b86093c73647598eb237fc125824d1c4a111c71047598eb22d54225844d1ffd2d5670c84471c291d665aa8e1a87a706e40dd83d30eb211726e6c5c50b86166ca604d199e36370a3becddf1c5a38dc6e68e0f1bea37a468c81950ef93eae81b84492061393639085d7256639340174f7b9a62461c66b4eefa2fa2da20a3c11b028e3bba645c7210bae322a7a9c02b084d3cd628587330bf53c769958017228a43848d24f1b9a8e09247364ed38d9a422466b4eaba916183c9f44e6382164fbc4ec4dff9bfe380c2258fd29bff11342238dfe9cc3008421f4e299e6e4fa431c4e23a45e382270ec0a90cb1382e366860d19ad382632c865b00fe09a26bccd79238637d41268f8e9af33ee46bc8f809c0301542134df7a98217125aad001200d2b8e5aa8ae2894312cc2504d4b81a6449227fcf7d1d1e0a447d6408f811e092c12684fe811f023c7f28d4b1ff1023e127808e9b734f946c7cd8f0496093c70d4d8f9c0a095c7dc4d639ac6363ca2e8f1a9b1f0d1419f8f229ac7358c7e74d13894e344a5b2c29926a522d6605908f10d5161612b8255049e3dea2c1c5830b0a22d45b2408f811e38743208e089af700d4019801099073eac78e8fb4976f37dc7004ba381b2078257fc807106d1a8e16d86a295d70fe49b792988d971c4c0a886ca8a5b1c8c2964ae19986278c8a94add90d221fc45b936127292a1e6c785d927b5265e33d8685150d256610082948317062c7ac4651876219447938217235a0cc4095907a8fb301f403c80b901860bec15c479d8d8614020c5c18b232d1d9603e80790575194610b8673066e194437292728ca3085c79383370ca21b949484645a16e483408783f10f3916fe2708b6089ef13dc8ff418b8316165638b8377a7ea4b520c5d05703164b4c1bb938b132e3fcc37d87170e8a1f6494392db15d2136c7bc862f15b214e41fa876486ef415c0c592d31f06265c2ca86fb0e2e25643228745250e0ddc50892db0b7e4be2322c18b25a616547c189970e2e2b3489a932b0e8a4b6c7698ae906ee118432249598e2e1d141bb905c90a71734342937c8f0719b403e87828b2b1c5c837818b25a61c5c429859512b2085c4cb867127e21d14317862128262cdc11f928715d24b6c724823108c214e47ec49598e2e41bc0c592d310a616543a286fb0e2e297c4cb8a7f250e284495792db0b7f0c04a3e84db0fbe1d6c310941a8b2b1c5c2df906f0e2e1d142ca8d7d0fb31d1438b9287165e4abc57492db169a0fec26d846110ce21bc3ec90b1104a25649a549ad8a72262a2dfc7451422537c59745958aee16fc9438b2f15d215fc2ca876925b5265e9348c32917f0fdc6dc4853a5a6062c38b8acd20de4c847a9866d294e15cc377819b17ae1d2e97a864987a2005a322c3871d5517962b6951a8a5b19c437691b089ff388c71486411c15128e8b38c390579105e0428e96880f085c79383b1235a0cc420384172789062e0c5905688331064a788e61176d062e3a28f790e8a1794969818b0a5a18bc9cf8f830df61c6c2518b0b113e21fc41c87450cd21bec38b928709b2429427f83f1021e1884724874b10a635dc6da8bfb2316116435d86770c8a19242e694ce90a7227c41c93551146207483b8ae10d8a305a3a5c6690bf604342e389971555128e3108b0b042e228c40e889f10721bec80d8d7b09fe0fc408784a306c118062e18e5727091796296818b25a615cc097862f27fa188421f452d8e2e2c4c0c58f830df61c5c84b862f273e1c6c44f88a32192207494386210a5a51f481245478a8e4c12296c60112ad062e0c583658e8a3de20c5d28506ca3fdc37d85cb0e96062c57b8b0717461364296889f113a265c79a8afe83174b4c7fb836503161d1437d9305117e172c43485e511ca193c8a783f11c92214c56e852d1359062e3a586fb0762062c57b8b07174614b480c418b8e8a1bec982818b117f227c38d85478a5a2c2a0c5cd7d0a8e0ec42e5886923fe239417f820103160cda429d08517f5062e0878853107235f42a393f50b8615fc0c587d920c5151e9c88aea86cb3fdc9698379250a04bc37d85730a261d141f88717116e219c40990b111461c6c641812f1c8e0d942b9850d09ae4c842bf92db117e398c2a348bfa5b622fc574509f841e19427fbc7171626425c7c190a9140e2554578909f02261f9c4138ff6a1531c5c93883010a09427e503895528fa2bc283fc3ad20fd425e6b292d2a123172ca7f44a38dca128a80dd01b15e542163149488a0ff0c5413b909b074e1f0a83dc40b278941de41c84d923fe1734568935515c12e8e38d852d1745418e27f8adca0bb1d1438b9271250a4e044e0504984164bf2360c31d0d821c6a81dd3c5066140e615d92cf05791806118860112bd40d620693c4a04b282480dc5cd182d3fbe92894810d753c061188a089afb1c8c2b58d7c9df309347f749ad840e26bc4c589ac9d53082c103899295b72b6c2308aec9b631d145744ce581c24cea65dc6f11df132ce67284191e02) (q (ReplayFast.packedGroup 6 0xcdc31086710dda35f45eb86a50f163a7c8778cd702be1adc6bc422d86fe2fc20c2c71714be06120fec23717d641e4533814d0eb906160c2862120ad06160c281fd06fe1cfa0fec7171a4606141bf8717045a18ec0fe8ec90c3a04742ca818517e21cac18683070dda4d2489a835d1d3e0f9448b91af0e8a42b429d8f9f1d390cae93386ba814b02948c18d20845b17542e9837f1d92187408e8dcf218a08b2186ce3f03090a5656692d483fb17ec334863a830b06140fe810d0612062c2e8810b1d562ae41ef8dce83fb1c5c0c281231966062c08583f108221d147ac906f250e39247bc90850df6188429c871b166e227c451889d046220e440e87eb069613f436181fc83ff14e490641fd982e3b5a0c2d50b0315048e09181850e8a062c94292f91eb214ec83792d515d2270433082071fe62bec1fd912d10ce21bc4388807104a1f6c980829508b2098432d8c850cee2f6459b41858e8a048c1e8818b1eb214ec8378b4f0c4218bc7558b3715b208c474881851fee3a5a0c2c12f07523072091c185024607f44c08ff903fe2d24596412382461b94837862f0cd218849cb85fa83ff0f4440f8e89226a3e620c2c18503fa1d146578f79250a4a1c2a3870683fb048c373812f065506160918185061a0c2c0c5810b22720d941f88745195e14cc38d889f1072392494390a716150616777818a8247061400e80a703fa0f4440f81ff030a0074091906f0056188463785c70ba20e3a0fec123030a047419a837303fa1cc40918185003a029c014823f0e8a3d6429d8b370462151c74b41fd830a047419b87350316048c015801d005217440858c6f2146189470384f325b1048e0c28123227a139ca384185830a222ca6b81fd07a2207c5c581ff93023fe474441fd8726222c0c2812b031617640fe87451ef21cc20fec7210de2042c33186251d564d241ae81ff27de182c63281fc93133de46f7488b830a0cd41e883931716222c40f906f130218a421088e91f3126066f089be91170dcc398d06f0c52392c65787450a661c6c44f8afb228e4a12383c98b15d115668358c6887270614723855920de1a541c9455983161a54837432ba4724b520c2c715030a1c1c44585590656062c4c0432b8e0e1c540c2888b0ab241bc4c0836507a2535c398832b0a763a9a195c6f106563a0a2acc715030a1c1c44586f107a226240c5881f0ab2504c0958bce93131c540c287070e461bc42e8810b06ba18bc72b92d891171c8c37881371cce09a473c4731927e2e04398874507f62ba2398c93f1dae40945e98b808ab30bd434f8a750e623ff2279c3370e6e1cd439187150de2174437484f3282631dc2ac85bc89e7174497885970ab22da20c2c88b0e0e1c54378898920de04ac279872104d206124c4c12f0e0d222e38387150de204bc445818b0725222e390888a8e0f431c96a44f3831640049438b8d0e0e26220c2c6e909e606148b98c76a18f334c19b4baf84f21e2a445c6630ba2222a3e9cbaf0fa543160fc8cc3018608f25e7ccc3179d418e05c80c305f64572720c2eb1f1d213603e80790172030c4264e0b8046009c2794a7594ea2cfa6f0c2071659373e08e812b005d203640688e499a30c241d5909b20c6378260ccae71676118458b4ba5a11a306217ec04f05f92afe26d8abe969b1c14118944f1ed110a62148c05066d2afe1fd94fe95131fb443491ca90a311844284a7585d626fa4ecc26108b22762177c66d05dd28fe41a905a90ab18947054851a276373c9bf47078e0e28fc4a18a6314ea05c46688b4c8e0f1c1c573885510a22cd242ac3fb0b962afc118944f2395214618285cd10a2215458b8e4112b929be11f924729a91c1e3838a6f0e062a22383c7050e0e2e92777d50b152e042a4c0cb2d13022be24c4c18b167526064df8a57166a2c2455483050e0a17248888f6892f726244bd852913013b0e1188e969c471d44711488b911617ea20ec66f0dca4f1420e85fa9d07367c96a4b49a71e4a1a474c8e91691381e70380cb1ddd245e36c86db0dae0cc439a87370bf6245c9a493ee92d3132c26389689cf33a0c8b98e789ce739cc7618010a18709e45ba439587f60e521c9c9bf12ba295c5738b0915522c5c1c98b3aa173172432750b7864e0d72323c02f0c8e03ec29350b59076013439e4e59881a3962445c88b23f942b638b874525b646642308ae8845b2d6411650a98caa1962852c3fb2a010e3e0c5881f137e2cd459d8a5716860e3c554508f959a4a1a3ebc7d71649398e84d90630f8507fe2e881ff1cc5366e2b88d9aa10b2aac1828a588c9f0fec962864e9d4b3a940fa8d3ea0f7328c83bc3a107ae418e1d081cf2135417669888a70cad3a066988e81206b00b482e45258a4a05a27a4c74715b125f64be84409e2f4f2491f4a97883e40d2522ca4507722a5a6a9c41d20f531ee39b8d52801331ec78b8f4901e600225cdc0cb25c5208e2758822972b2e645ca8685173541762ee8c76a04b2c2c52483b91535406e3a28ad69727032491f4b75aa0a0ad2474c8e916ea2e4a80cd285165940060c58b2c9ff34be44df808515cd3fde40f853917034eb457d4b7587ea0fe45c048e987ee0fe45ba48cd919a099c4744fe594b23ed63a38a549f57062c40f42658e420992751c7231d453c6e7d58e2c9d0310f48c38d3101963a0263bc66118ee) (ReplayFast.packedGroup 6 0x4a1c50f8b0886c70d8c0b04b9fa38a49c49ad938b05ee47149ad820b1aca4a1c2a993f5148a0fec36385ec956718a455949958416081c4ca436d860e0db41b54a15a5321c0c50a4b53a532285650a883c9313081c4c44585964616146c88dea9647094412382551bf12c6e4348d5e82e705cc5b849ed89b214ac9584985861e32aa43ec5dd10f9230e8e2906e9147438c5ba4597930a3e9a17bc2f7003600942cb85e30442230c451807f00f2452411681230e6a4202461c8c305ef1c5c2f182f7079a186429192d505c6176c11c89ec85ef1c5c1bb82f683fb2a1c2ec81fc8bc31bd42f04ab38d9a321234dc69b1b550bde38b9097079a452409182010e8a4a1c5748b0b07f64dbc17b4a2f945e282a1b3cd7d1caa0d9a52dc72118191f4e39187d2857301f403c82b8826709dca634097812e04ca38cd3c321d61aea2cbd2d30bc6165c1e685db280e18645ac82388b2f0f341d8822d04020dcc613812f021e4b4c82b8d7d0e32296c559859694b7415c38c92d3079a35f41d8822d04020dcc613812f021e39442cb89ef8e422c8c6424719a5a60f3482b8d7d06e6309c097871900f601fc06080c51c162c6a38cd2d3079a415c6be85e31caa0ec41168373184e0d9c6be8201025e043c2cbc7190b2e1d145cf45978e2e20f440988e523310d9e6be866d076208b41078c27023a04ac8a4859704d22d4c4bf89ef06ce053485480cd053230f24f7ca5b0b850db64f7836c973f2e7c57d4beb9f0614ea5e9c04b084d2f3e3658c5e970b1b549554a7fa43636ac13f802e83671d140d946cb805a4b2a0bfc6cb02fd165e1d585968a771c5c1bb853a935b2cdc7b489c081370eb413d92170e7a11d403c809b268204c45cd8976912b09ec83b46cb84fe04c234ec8091129024e23b82dd16ce1b8c049453b8bc614ea2acc27b28b21a7483b453b8e2e14ec96a41ff87f207fa29dcdb10e2e41bc0c587210e2e156409182010cc214ec1d88d7d17ae1d147ac92db250e3de49b883fb0a7217b456c886710e218a440387cb14fe2cda29dc123260e3a1429d8d651eb21bec3a28f790e2e4a1c60283fb131614e456c8629135a491c3654a7f84621ae635c8bd890770214365c2311d251a26184827b19ba266c1d3802b0311165e85d91410612398a2accdb114fe1d1409182012462087c0c587171eb241bc5c283010d1234ac59b4479882a144a020d21708f201046cf447988f220ec37280211335048e32281232509055636586e70dca05542ac435d86ba40e20d7c587035d048e6d892d30e8a165c0918bd31c7e2f3a5e9c7450b2e0dcc0918717179e2fc42ed928716160ec41fd82f7286627025e7c7172771176e30c85db05c6148a5b8c3fb0a01165e5b88db088f31cf441d8cdd1956485c4bb801d039e0624a608a050b2e11e47374b7196e2048c3a2837f045a18741d880a70a7627041038e8696e3425c3a2871724624a1c5b883fb041647aa5c2c7450e2e2aac8378303126e34ac1fb8b85166d2e5e6b292d482470d940914abf8a8641aa091cdb11eb21c5c3a2812304160c045708d2b0fca204c2f683f71c9226b68378629166d048e38b874512be3d6437d818b0e422844488906f25aa19844d68ad90c522cdc2e48b97024642141d88d7d17ae2c6455f8afa972f1bc418483ab021a1a4c5c5cea50b8526b60c586610e4211141fb8b8b07622f5c4d68afa9717244432287172626048c4e0810d1e9a081ca6b84211d152e163148e4896d334c46194b4d8b922d32411c6eb10452d2600f909e95c30dd48244ab980563b1254bc3b11b591be628a86f887db1b8c1f644758bba11d2204c4e508110e763918721213a005c25e906924750e5e1cb839c81eb017407a46d381761b4a332d1031ab50a962e882a4899f0f7426745658b9e3d42049c0930cca1592522d40915cd10c637e843092ef039c4bb47e186061f84609499b85ba281423e49898416266a4c0c3fb0bd9152e105854a83cf01ac075415382a6079a1c7c38f1df5022e06b808a8c8b3e0c32247158dda138438a815108261cc479a491786f62822451c37b11a50d76026835c913b1384671488b8ae63442322d0970c8a06141e645478e8a151a322c71720de191438b862f27612096317905c8c8b061432247eb96e22842322c71724e24a1c32292ae8f170dec506475d8196434a398c6e30dba331220fc41f081a2b8238ac4e1199a05445618bf7081a3cd2099c57b026606d2383c4e10e2605449b546c382a22fda11ac2351c3914b61da852c8d7f08c45cb464582261afc95e871a8c172ff43f24533948a2e12279c2d12451107639b82bc87cb20ec028873c87530f8466b439382961c521c7d0ef046a38ba0c2cf8302170614793905702161b943178361152e0e4c1c7840b08390e4e3a293ae871f042c18381851e4e1b941b08a9720ae18bc0c586e10dda188437386db28d619c41d8838f064e3a7c70a8cd70d6e1d144c4438f8e2e4b540c283b106720dcc82b8d7d0e8a415c310871702160c1c9a2871b113e20e40c28f270dca0d8454b867107622bec32292da861b09dc5ba410b830a0ec4198838f030a415c1d883370c5e042c3a293af030a0ec4198830d071f0dfc0c5435d96ea1efc05e8288861b1c5c18692d48217042c02a86711e4e0ec465990c31cb10c3682b810b0ba21c840c283b10662)))) (q (q (ReplayFast.packedGroup 6 0x4d044f183d887a706440ca8f4101fa482a131cc8d1bf507f63da80db1009071639886312691042e833810a81f3216404140099daa0022056c017015a436c8a6814d0c8502363948671011a03e42fc82a1094d03e63928721011a4a040d8872b0e461b8436e86d50dbe121c338828b182e104420584a329361194240805f01f20af42018083007a4b0442c86810d0e071427940f98e4a1c849408481053a09142d9408d8dba4a4439587230e421c940d8867105160f4c15d8d87044e023461c80170106169433e846504c607f41db918501f207a44558d9708ba1904166805d11350f4e33887230e421ca42fc909d093907f61e9846283631bb41da809d1ad606c407e8b791d9e14b40fe89c90192320a049c18101252766a1887df21621fdc64c89d9194d30be9fb8ec08c170bac5dd82050c151e76413879c984f03648934c178dda17ec39386e8981b1c1437e8a928ba711142e94c05861241da197c309065d2ff67ed9007049a38da5f8d0f71919174e2fd85d324412f362ae9472979315c42d34bb78a86168252dc725226e1922514c72522ce01b405f90df190515667a48ad482633ecc1278e128127174494886ed075a024c13d8cad05ba2edc0989341145233741d385590eaa296a5dec61d00d92e7e175823118922eea1dcc3b918252e6636c8d1c971b2cac17589b68b7b529c2de4b858c8a2b5a5b9c3ef16e611f25c1c0bf019619a417986ba96e719a49034b6f8d6e0a649f44b6b875a09ec2dc4ab38c5e1884698421984320844017497b829a2c4a298c53112f517062b5855d0b8114a629487d6948b18bc3348a450bf630e435d4a458d221aea50fcb6b16e61a145b749f19d52281c10289b693df1b84395833693d316146f7498780ae014481c428581320a124bfc31d24e1213e4278eb31d69245e9338c3c850f0a1c52f490d8a364252143c62d050e087a3e2c749166d0a1e48681ef0506430414082870d321f12486c0bd2182420a190c11302e20c849568c98919b1b349cb849c9187379421d48b3a6fe5384890488d8a3e146c846488b99fa52444908270908b18348444235a1de08d44bf478b895612244394711a17a4744643470780720194a7a80d91ec117fe06385fe8c3335a416c85ff81760bea28cc275057511be15582f486d3435c43542e3a91641dc171925286c7032c924432fa0ee0b6492942a5803a3d4a10ec6f1216d05360a691c52216243210dc8cd1259084e06088b30e0d05361b9821d060e0534389821304361b7c36e8edb0a4608dc21b8dce8437053410e83070de2084c85f83730c32148c11b8dcf065d084e0a6821d280e176c0a9c98f25a904de1098713060e1bc42709153026e433c0a94213860e1bc419a83330426086c39581531a15053615288c30c420532197c1b706c505360a682a51186189c80c42a5854a0cbc31788c286cf19a4195432f843a0dcc15291c520de19a4197832b88824224195432f8762085c5f842a5829a471480c421da38a05341b4821d0c5e1e2a10ed1c514be05348e28369043a188450f421d843a053419791c506d219c41b982a502a21b0c4458366854b287c19791c508de27c444689ef0a56245c381814d06d208749dc8987054a29141fa89e910850a96237870313de261c29586ed25ae15fc28c8845103a17fc5de8693054a1c446da49878a5615d42b58a45130e0fd47814a1fa38a1e2e3c58747277122366b2832e86d30da4596432f865e223493049f1a7ae2c224f7d3d515f1261ea028b16922f245c59a478b8f162cfa4b4cd4d1e7a353473a8eca92c7142c2068ca482a71bb437186dd0ba6054a3e9c96312d2261a0a9c71313c6054c01747318ce2175410885fa8e331b8c94790548e2b423445143cd885a329210ec3cd043a471452f421d843a1c5431088c2843b1c5437683730e321c4c0a8821d0e62230c334862f06cd1c6638a91c520de1c64933862f08811c66334862f21121aea05bc669290a02dc11e4715829a4714596471187e2210a31acd73291210fc1f485608b2715cc680446fa81a2b5a1bdc5d11c390da61bd8a06843b087438a436795722a540b2432fa07e053495342f7896e31a211cc1ed12fd07f62be866f23cd05ee33f8bc8829b053417b91c5121905365cf85e326b605342ed8239280d05365cf914926b6471437882f706e60d9c0a68c2707623944087811d025604bc5f8802d04021f4c5c688c313de05ec0b9d287233205cc573417b8aea1a94237918b0c1a45aa0a6c3670e224d6c5cf8307238a0bdc2f1837303fa3a143a8906f065e05ec5c7907906d207bc0a6836d07aa31b42e2436d8c52164a197d06f0bc60db410091490e6e0eac19782870c524fd498392e10a26178c47489bf250e2c2497c919915ce3fb4042886f1d36209c4f8935520350db6559906e83fb2e7c1b98367060e1bc45f8873f19d21874395811d03fa2a1c1f4802e86cf2e7c9ad91c505ee0dcc5cc8635184e043c0978367118635f45c6836d1706287c573436d8cda083c1d89149060e1bc42ba8dc11aee11bc5c2871923160da41b682e722d50d9e2f1836720dd18d65cc935b238a178c7428eff0c6911be35285bd0cd61c8c2374635985e178c31a8bcd0e661aec2b58e5505e52f365f685bc86db0c1ca0b836c97332e7c1b98bf10e6e17149ad4b8397322f3485c8b82943f) (q (ReplayFast.packedGroup 6 0x47ae800501760394747803d032a06647a08edf021230fc0c480471a7604e2003c0011f7e00140018f5d04c63f0c0678191000e06440008fbf000a000c7ae826307b237ec01c9454807b00047df800500063d741318fc3019e001e0728e8f13061dec3cc81da80033f140588dfb01ca3a3c0748fb1000a000c7ae826307b23f0c06780bb0b7600f40c8819503fa3d047e080952a4212ac0458389073e00040038b631f5900f60588dfb01660f7c01e40b39f863d74002800304c6252c3db91930b7602c46fd80e51d1e03a47d880cf18860224059848b07c23f02131c1bd03763ef43c28f08807b039474780050db61b9c05c8d331a6a00f401d8f7d1dbe03fca1a40b180c202c40b441fd83320f4a0f3cc9f1e8102c6030816b000a000c05d810502ae0c1c188830f0f0a3ef47ae8fc322e23f147e08077095602c40c8826f1e664e12058c1bd1f86252c0fe87b91f6202c40738e8e8167001405e80b905160a4c1478f7d1f5a07c402b9341050102be2a18262812b001437286db0dce02f4699828b051e0252001c0051f8614540018fbf016637eca7a876b0ee21dcc21787990f8214847e28f09015e314c7de8f41038e04240f38f5c84c7488c7e041e78b7649bc3c5819124da3f02059c0031f7e145400283d91f86033c05d80e901ca3ec47478f5d00e2123c2908fc51e1216ec02e81bb0806185c76f8fc9008e02cc3bc877b22ca212c3cc8c530a7a251c7a084f5032230fc93c40b3800a1b6c7e18d33130630940c8819505160a3c7a08fad072e48aa001cfc3000612bc20840958cca3eb2001cfc50006001405980951e1102ce7e18f5d0b76033c0dd9113015f3d7428a80051876314c19d8da91e8102561af893280073d747de8fc5012a37ec0748fb1058a06f40018e8f07b23f0c2dd80711a96079c4754095837a000c74783d91f86033c01980951f89000e1ec8fc3019e03940738dfb1f623d740de8fc5012a000c0fe40958b76514a002c3d91f86033c04a8fc507fe37ec1318e8f1eba16ec0598fbf015e102c00283e30e5a3ef43b881bd2931102e6998d35095e12ac7e48fc10a36147c24c916287c702bc1318e8f01663efc0288fc507fe37ec7ae8fc30b76039c7d8809507b2033c6998d35000a1cb451587730d561ac43e08fc9099a28e424383e30c2900160028fc90166102a002c005000602bc28a82631d1e3d740738fb1012a0b1c90485211e1107f602d81bd12ea07f2057c0b31f7e02fc05740b39f8a0ffc6fd82631d1e3d747e185bb01ce3ec41ec87070ee21dcc3cc87c1093a02cc5d1445d89563f02131cf5d07fe37ec0198fc5012a0f647e185bb0e5a1db43b8877323261e643e08c571e82118c7df845d090e122c131445d87b23f0c06780bb23ee02242668edf09561172231c3ff1bf63f1401983d90e5a1dcc3e0876d23263f0c2dd80950176123c4c1878b23ee118a1e9c3d31dbd0ffe7e2809507b23f0c06780bb01ca3a3c7ae85bb07fe3efc24784a7032206640ca8edf1e820f4c3e18fc10a8612ac34e9222894f03947478fc307fe3efc2478fc51eba16ec1ec80cf13061dec3bf87990f821334059894a87ff025405f8d331a6a0f7c229890d08750b863e18f4085833d04131d4a91f8102567e18fc7012a16bc7e240b187b22fc204acfc7094e0ffc7e083e701623a3c07280e71f620b1c1608fc91f5a254404a82e113d102c67e38fc3095a0f6405887790efe43dc3e0849d1f6203a413140b19f8e129c1ff8fc107ce02e40588dfb01d23ec47ae82c705823f247d689510ca6121c84e91f323ee15bc7be8edf296e07bc7ad40b187fe3f040588fc3095a0f640678d331a6a3d74279876b0ee21dcc42e87990f821334269848720d6150c2c6858f0a2a1a0ca448fc90c2a3f142af9465032a3d02279c3d919190ffe7e184ad07b213cc417882d21ee203c39d919307fe3ec407380e904c63a3a1ffcfc3058a0b1c1608fbd1f923eb41ff8e8f0816488c4c185430a8a06445c38f4087ff03946fd8fc907b23f0c05a8fbf007212241ee8c1f07fe094c40644f387b23f0c06784cd091612247478fbf01ce3ec41638410894f3f0c7e384ad001a3a3c07280e71f6212746fd8f5d1f860f64067805b105e20ac87b81410006019224ec3d91f86033c2698a9f0d563f243068bde88d3145c7e2400d801a3d72208c0b51f91102e05a8fbe801b01c47e18fc7095a0f6405e840b0a2a1044404814100b600040068dfb01d23ec424e8fc10916022c234828b05260a3c31f8f7d19463eb224ec05b1bf601ac366441187b23f0c067876b10561334247848b1f7e3f043668453292e37ea205cfc7037e01c47e184ad07b2033c208883f0b3a20ac2a184cd090e122c205441187b2016c6fd806b0b8624521eccfc3017e34cc69a84451f8a11342238dfb1f7e03a407283df016a3ec47478f5d08763f2435885bb0a2a0b1c24e8fc707b206fc84a84110a3a0174784449d9f863f142268dfb01d23ec42238fbf016a3f2416384af088a02fc1ef843b0a2a3d742dd80e51d1e01c435880cf017630a4784805d037647c420191270916118e76f845d87a63f021eccfc31f8a111c7df844d1bf6012c1ef80b913c64d047ae85bb0b860f643eb8fbc88233f0c2568071019e47c42ce84870916150c205d06b1f81100e0cc8bb128750f6605d80bd0172) (ReplayFast.packedGroup 6 0x4ca44c68fc71f8214841f38e511e2d02ce7e180b31bf6077c07e8f41027e3efc6998d35031e53d4257876b1f9210bc30d851518a502ce0ef8455000200f409f81790b8612f407e80ff0056007401180291a6602cc561843b1d1e39346a287bf213a15d404a41df83be3d040e08f5d027e3efc0bc803d0b5a00047e180af01c207ec747803f032a29ca0fdd3f50f7d077e0ef85c30079077e03d805d027e3efc0bc8001097a074493687c3019a3f042a182bf00ee3d740dd8fc30956038486841cf80721cb209fc03d027e15d428483df08a250b20e5d067027106867e2844d191a1dcc3e087710f3203440bc803d0b5a133425684ab1f8e3f0493681a11e8104fe2e2803c816703ec78480fd1e8207040768fc5007a16b4059813f22ca1ee40d0cc571eb9063e0bc803d0b5a02bca7a8ac110e505f6243849908ba13320bcd38b0079022e0688c8d01161dc47e387991b2504ee7e18dfb089a3f12073cc8d01a22f72058c2bf0199022e0708033191a1db43b891930f32022477e8c57090e0b0201ec08b1f7e114401e40ab85f63ec2045cfc51f8600f422280e71f8e16bc2568f5d01163c240ac8dfb29ea211c3b981910f8202bc439408b837e038425685af0a2e02c4055858d0a86022c7a080f3128a24043cf81910f8202bc266408b81fa022c0578189099a073c41789c31f7a45941df8142811706440cf808b1d1d02c607087a10f9e20c43de84cd0162251a073c0e71e12075425e8bb281cf00f407384551bf5039e09d8ba081630644057c001090e123c3df8e8e80ab0ca487c403d807a3efc7e280b11bf6112c571803d1f7e000402a90f51f86277c2d085431bf653d43b5880924463f0425c93c90b5101567e390f51f8a3d7401e8fbf0d9a3f0402a8dfb0896160c2a18c511f85015601e8fbf02b23c247e18517088e2b2201ec055007a34cc69a889307be108c24380af1e82039c0bc802901da03fc07d8f0902fa173c95993a90e122d2c7e2417d83820f7c698843f087a2b0c4538f7b1f82145406584a91f8e314c2a2879722961cec0be846b07120a24898417982f2015444983df084619bc000826f278a419c085865106624ca439b950f0c46188453a82f51f6105e602a83df0846224c012807d00460314a85918d1f5a09bc21d86230ca23424291818b0435039e01e805507be108c449857d124a00f402a889307be108c000806d036209ac1ef812101ce3df47e2800105e6032c48e86230a6e081450940e79bf63df41298fb0815f000401e805511260f7c211866f00f603f466180af01ce2a5462690670e7d039e01e805511260f7c211866f1a6634d42be81a0815f233c0b4403d815e00f40b440b38a2a145c21d84bd1f8d00f601e80b18002277a057cfc51f8602bc22681591bf502be7e28fc3007a02cc7e385af025205640588dfb015e1b32059cc291a76168a058cfc11f8e32245ad92bf28d902be7e28fc3089a13d428a85211f8e16bc29e884b1eba1ee40df8ba2807b3f147e1803d08a23efc69d84551bf653d43b987c1015e1e2c7e0948920d618342438fc9095e21ca057c5bb1eb900f655884451f8613d4000845508a237ec7df8d3b180e00e4a7a906b0f7e1db47e08dc90f2a00f204ac49f031e231201ec3dd07f90036a8c8bce800f035ca968088800b123c3dd400397fe1cfc0c3400180063a3c0728dfb01ce3ec40008fc71eba3f0c06780071f5a001415089e8800f06fc2da84ad2932326a002c0031d1e03946fd805b01ce3ec40008fc71eba06fc7e185b5095a001437286db0dce033c05e8d3303f60a0433283991e823ef4039949c800700047e38f5d037e3f0c2da84ad07b2033c00384cd10621e640ee800d1dbe3d7400180bb0322065417040079f86123c0038fbe801b3f0c0008fc71eba16d425683d9019e00ec0cc808b1f7e001c7d18088800f000c7e180bf090e122c8be8fc08007150c00180071e82003474781951eb9003600080050dce150c00385630ade1cdc399922d0ad23d04001819101723d740c98edf01fe0134a6b898d06520c249e2830b08f60d72003c00303223f0c0008fc7095a001405d81090736061c7de839f03963eb40038e8f01ca039c6fd8fb11eba326c2da87991745001e002800303220e6c7de80011f8e072c7e180cf1eba16d400681e080073d747e180011f8e12b400280cf0b6a06fc0018fbd007a3c24003800108d23f1a045c48f1f46260a001c0011f8e06fc7e185b500063a3c06781dd001b00047e381bf1f8616d425683d9019e1ed43de885d0f82163c43684cd0e821aac2458fc91b123f043298cb70019000e7e180011f8e12b400280cf01ca039c6fd8fb11eba016c2da8003007a3ef416281df0f6a05e42e188f8807b06fc3c28515000f16343e787bd03b9000e7e180011f8e3d742da80e71f6203946fd83d9019e02fc78489470f721ef487b87c10e0e2a7c7df891d0c1a3f22000c00507b2000c7ae826300023efc01e8dfb00725154001938501163a3c7ae80951e82064c76f804d000a03fc0008fbf007a0f646fd87070ed620240038fc30172150c9118fc107ce4f1469d898c812b00047df83d9007a37ec383876b1012001c0028fc3017604240c4926d015d022e0008fbf07b200f46fd87070ed620240038f5d000a3f0c05d819503fa3d047e081090312150c911403d800e))) (q (ReplayFast.packedGroup 6 0x150c0c88193257e3d02057c48d13ad004e0028fc100ee3f1403c8fbd037a0b4c0458dfb007a3b7c00980ab1d1e034c24694fb240102ae222916680273f1403c8fbd002601160708fc2802700147e08077037a0b4c0458dfb07ba00f476f84fb008646049008c930f22203c8c487b507fa121c2468e8f008a3164a0f8191051602ac46b8fb10026428462d8fac8117016c22580d921da073a03ccfc51f8e00147e0803d1dbe00047e1803b01c216ec747807915763f240458dfb006a04fc226872d14563efc3b587730d6201443e687c11f6205f405190a105fa0a2c7d68f7d03d2316a045c03b1d1e3f147e185bb01c23f1c04e800100f22aec7e481d7000a3f0425e808b019a36cc15f82d91f5a3ec454f86b11066133c3d38fbf0d1e0f7c2298a76813b3f1401e8445088e3efc04acc2902c9022e00280011466075c6d99130801f459c6fd400780e606e40c98c26800b00f40028e8f000e01140078fbf0932114c045400f81ce00147478007008a02747e3800f1e823f1401e8edf0002028424c8ed11f863efc22385af09f602bc29e85410a2a1c5c04a81090a6102be01e8edf01e221244d2810911ad001e04e8fc708b2001c7e1409d807a3b7c0078f4101e200147478fc5016212647e18fbf013a37ec06e81090f1d027605880051d1e040c04e803d1dbe3f1424c8fbf09f63f0c2238ed1001e3d04057803d1dbe04260c98f5c820700f476f80051d1e02c424c8fbf1f86121c0078f4101e2000408180e7013d040e01e8edf1f8a13ec0218447008a013c6fd8f7d29ea1db43ca89a50802082c08c40b1807a3b7c0588fbf0972003c7a080051d1e3f140818021008a11f46fd85430896327c7ae410381623efc0028e8f00020284073c1911eba00f476f8fc5001e3d0407881b910363f0a058c0051d1e000469990e9092e517c6438089876a4e22007c0051d1e01fc01e8001001e3f1c25c855d03a20334044819124da4464014801d0056042485d80a1013e3114655849b04e60eb455d82d9227e2d5a044cfc31f8a0014747800f1f8e12e42ae917f1f7e00f476f84fb008602247848f5d0b763392044c00f1f8e0014747946327c20014747800f1f8e518c0d2855d18fa040c25c81d1000201fc06680450112126c1f38c4504fa05fc55d8e088113003c8b78fc6801f3f0c0028e8f1f8a116401e8edf0b5e001c08a8f5d037e0f9c07081dd0f721ef48b287c128ce3c240e68103001e3efc24c81df10da022403f8001019a039c23f400f81c216bc0df81dd0f7a1f043dc87910f6a01fc22c803d1dbe000422388d710da002c00780890162050208ac0051d1e11647e18007008a3f142d784ad00fe00f476f80010322316424384991f7e010c27d8447022a13344179165101e212ca3383fd0802150478483db0a7612dc6268daf13c62f9208acfc301c23d72003cdfb01ba001a073c63f057e0114a0f802f051609d40f289c51f5a09b49d181a0800b00f476f80051eb900ee01e8edf000b066400240079f8a3f0403f803d1dbe37ec01a805b00023f0c22685af095a0194515876b0ee21dcc21788170f361f04a3384cd1e12121c044803b1f7e13ec29e851524d241aca44863f0a8634342fe860d000e3f2406682bf0eae162c04a8919107d02267e084bb0d5a3f2201dcfc51f8616bc6fd844d095a00f476f803500ca1dcc3e084cd090e1dc43cd8a2b0d5645f4686845103b1001e01e8edf039a079c7ae4005811204ec0448dfb000a00f476f800701e23d047e1803b01ce121c2458fc107c22f347e381fb1eb900561b1843a800f00f476f803b000a00540ef80891bf632343b689a5022a0c6c08b84f510ca0a2c0738487000e49a40ed805708be17cc0fe8fb1051e480c7d641fd8cc60004a1441db8516020400089e9274213fa0ecc48715aa022c21086cd0992015c28a86450a7d0226044800481170f848fd906a802b001401e8edf00763f0c7e28fc1091600546fd8089800230d200ac44d01cd00167e18fbf000a111c7e240059f863efc01e8edf1f8a260c3bc879101ae13ec46b80150009001e7e180d7007a3b7c01d8fc5000e3efc22384fb130600143bc801506a9001e7e286ab1f86035c01e8edf007600041ef808b1f82122c2558089000e1dfc222844d0f8237ec268804b03b216bc5618fc681170f7c7e286ab1f8600f476f803b03be022c7e385af095a001c51584871bf641ac025845323f5022e0ef8fc51f8600f47ae85bb011637ec22981db02c907ee01e8edf033216d404541df888a0004467813a83b7148436641a185b63ec4055c0df03b502560008095186a3f0c04a83df08a21b347e0818f0876032c9cb8dfb01ba16b4000826b015641f4416919313d20684747805105f6188421341a1807a3b7c8fb8f5c815702547e183df08a24cc47e4843b0196000435586b10155063e243848b084601447474179807a3b7c0ea81d11e123d747a08193128d04fea7a8ac10f1502ce03b84ab091241c204ac03d1dbe3efc7e180011f8a025478480ef1eba170c0dd881b0332064c7478f4103a231742e24095a716170c7ae8fbf1f863f14223803d1dbe13ec0b58095015f11544b0409583aa00f476f80010332064c7478f41008a028462e9463012900f6000803d02f204fc7df80b31e1203ec7e180af1aca05646fd81a1031e3a3c25684ab00f2) (q (ReplayFast.packedGroup 6 0x39e2e886210cd220942fd40798cd21c842e8830901560eac03c873f021a17ec317821d0e262e2a03cc62f0b861c84a8583090ba2285c3348cbb015615ac3448b4f0ae60eac2cd8d3f1bee01e485180e71b621d1456c8afb0a723aea073c6690e4232ec31785d12a16285c055856b0c4208e42fc8689169e15cc3168b3501ce26fc52b8ad715f225741fa883a81cf18b457340e1939e1a144e640df809a013c08640b18dda2d12057c7e313ca081451640ab8de246e2051c12727660ecc2bb8f13185902760a68a56811705343a48a5880f330045e64051804a01f400d807f044a199c32e403d800601e404e8003007a01e40458051024e363c1b98cb90146381412a8f81231605a474b8c4d032a3d12051c373048e0cfc1278a371bea421c707838b1bbe31340b44079808e1e8c1b9803d000605646b188dd14b2236c0288a370636028c1dd83bd01563ee47ed80e30fe612ac25780791fb102ae46e88db0636092c7b3900701c21fcc25584af200a01e603c84551895028e7e7824b1ff502767b1824f1bd1022e7e7824f1c59014601e837324a61cfc85d92431a1207bc02980fd005e01441418b65053202eca7182f5050e062435b8b9c80a300f40288ffb00063ee4167833f07120c6c7b38a59037a0f0c40187f5119101461258373217600f492183890636000c7e782c500a21c5c045803d00063f3c1b98d631e1e071c1e188030fea0df2045c373039a43d4552405186ca295c6dc81591ac500f6001837312660f4401e873f008a36e43a98051011618a4837408b80a202741b9893307a200f439f8003008a36e43a990bb023a0c246a7805307562d645cd808b0c5e2eac29d8b35014601e49ef82e729c63012051c6770d0a2cec3308dbd1c45022e5cd88b90116028c3a38379167d014604e837307a200f485d800312661cfc0228db902b21d4c08e83091a9e014c5ac8b9b0c56014445c808b01461d1c483895b1666242411886850d161a347b18fb91e1e4aec06f81bb04d236f41768a7f2652105c57240a394aa19fc528409d86e60f4401e90bb000624cc39f80451b721d4c08e83091a9e014c5ac8f79168618ac02883731b720f444998b9b013a22e41348dbd14fe4ca452c895f166e4c4c761409d973652cc0458b4127362cf204aca91151619e4547404587560a0c197403d86e624cc4bd803d008a014687a863300da00740238c2b02c9011601e897b12662e6c02286231172014435080a305be4fa2028c37302ca011c318806c808b00f45bd897b12662e6c0018051008e01b431588b9013a022c33f867b012a01141ba8a5080a3028c01e80ab0006014404540ab86e60b9c350816480a3027401e837316f625ec1e889330cee19fc022837502ca2944350862b28b20b7c16c875322ce0142022cb7b013a19fc33b803d12f60f444998a090c5651643a98c0f008a27c472040a3807a2dec5cd80032966022c04a867b013b4adc506409594160dd4529408b80f20b6491940799fc6092c80740519d1a01164c98375133d00f6001803d05b2363a01ec3730d4205a2001d48b06e600f4589803b24a6011487391cd05ae01e400f8025005200b40fb825520760ec4156924105e6000c074877c808b522c1b9803d162600ec9298045248e01e412a825100a10116a458373007a2c4c01d9253008a0144128807920b206dc04582e51c5a18a47148faa80f32c4c1b98f9d00f2207c0c28baa8117522c1b9803d162600ec9299059036e0b94716881f03163f84a7382eb111101e69d98f9d0a76207a028c1b71c350116a458373007a2c4c01d925304ae09547f48ffb1f1e183c304881f20b2403c7bc83790316030c05e80c70e8228dc755869b0cbe539c806838b1d0a2f347a3403d86e60144022825704aa00f47c740519b064942022c1b706e6386c1288df5007b360c923403b87a2436c39f40358a562d4a009c451272d003e2ba85770245002e35f8a68800300047ae400589824f7a000cfc300763a3c01a8fbf0002002c2438c8700a2028c1da8013000a3f0469a83df031e10942bd846c801700ec74780130016016c007400b80163f0c2da80e1000a3f040df8077007a05043da81e0807b00ec74780351f7e002c7e185b501c200147e084b1037e02d47e482c7059a3ec47d6803d24261aac0c884d12586077201ec2bf00763a3c00082cd1f5a0a7417c4035802600ec747800b1f8616d40028fc1027e003a009c00b1f8616d407080051f8212c401e8edf088a11447df804307ba1224266882f101e51847e2400b800a3f0400584ab1f85002e7e3809d00263f2403c8fbd037a3f147e380051f8201dc01e8edf0002002c6fd803501b21cb404a8771196e1e644a680ab02f1002e0098fc900f23ef47e3803d0002011400580af196e039c4a6400b9f8a3f1c0028fc1007a3b7c02e800b1e123f0c0458fbf09f6122405840e783aa0592057c0791f7a06f47e280051f8201dc41f87b503c202ae2dd8fc2812b016c04a40139f8e004c04ec09d1f85004e03c8fbd05a606f40028fc100ee00f476f80131bf6016c01a80d9012b43b4396401380263efc7e3803d0117114c04a401380f23ef416981bd1f8a00147e08077007a3b7c27d808b1bf6004c02e800b1e1202bc74780ab016212247e140b1800a3f041ee803d1dbe010c1fe880b1022202407b8467022e) (ReplayFast.packedGroup 6 0xa4ca858050852733c4147831106260a24390841f04450a3e147872122a60544678845102f90a3e38982890e42454c08f85dd0ba2177c333872103361384377800d0eca3292144c19b1e21008e01480230056329400e87130c8e11442768313054a2ae41ce8d8a816302c467d413384923e8204cc13301310a1e289804b1c850a0e99786f9174d0a0671c8fdd049a402213ec5b10b2d098e13183c484eb0904065835a84e7522c92882b484c718ac5f642558d9a127a127c15b03ea149a125d0532496308c696424789d21d5211cc4e119e234142934227813e02840cd8226844b17dc215821e843b175c306906b0cad086e3828d2683fb0af40248c6283f7120426f8a2883870dd40e141f783ee112c2238e3883ef410c2268e3283cf08c41ba800083c30fec9b78b7083bf425c2a341dd83ba092c1278dd683bb375412b8f0683b7421c8a08b6483b30764125932483b3269c00041d5a3be38920e8c3b1042e0cc20e7c74f1369072e2e88da106f62f7c61741c38602221a0dfc3df005d06f62e48ae1041644a20dcca6f00010696089820b06461ddc3ce87e6834305341ba8a46832715e454c418f8aee3ca20c6c1cb207506261ba8b9e830b199c28c4097876a025a0bec5d710f905e60a68cfe81ff05345bd405581fe015203cc6f700f105560a68f78828b00945a44141829a42ba09fc7231e3904ee17382ee826f199c5d7411988ae128a08bc1d502ad0456081869905dd04263a38ad482070eb444a40fd9ed2357442940f9829a50ac52640f785d60814368933481cf0e149d940cd84162c6a05bc57517b502b69fb8e1680cf395c03340a5865a43e2033c5c301ce171439b8103016e019c9fa80f9019a188407e8ba90afe166c2cc86690c5a297c05280ad166a03dc343862f021204542fd91a90dca2fdc0ad8336822b1664310891c82134d942fc85f116ca045c6d1832f103e2b9c4279032820702dc2cd859901f20334310862d14be03f40568d650c5e25ec93885c502061cdc03393f50c5a2cd4a09933d022a042416c8da3157216e208ad199137e17348ab8aa881ef18b452f862f01d21d4c522806d17c2345c36185650dca2fdc02380f681fb4fd4334806701f20334310862d0b32297c052862f0b3602dc2bf86bb13aa1d7c9ef80fd0ea6233c03686450bf61b0c2b28047166a1b945fb80f78b8a30340c48c6d02ba207c19a8e7101ed03f633486bb0c4218b431780fd170a18bc33488a70ba503f62cc93f500ce03e406686210cd21aec316862f0b36040c2f885f90d520b949b290d527be1d7c376811724a6062c40f8ad72442414478d83250eb103362cc859b00ce19a44cc80cd0c422752066c62d0b32166c4cc819b14be4fd433480cd25123b0207cc0250036008c013862f0c42463205bc0b7018203142d580b70cee19a435d86210c5a19dc3178a5f0172006c03680c3004e00942bf80670cd208f407c80fd03164fe40cd8f2717ae04ea07ec929125e1a1449640b7a7ea019c08a80ad023218b43108b35028204fc0a280b701fa055205bc6210cd23fbc16b8137016d055608a93f5027e16642cd89990cee02b408c862d0c5e297c6e881410cd2188403393650dda26a42908ac3123a2fdc01590511a92372452285fb031201545aa8970828b0454317813f0b32166c4cc86690c421484561891d17ee22c42fd41418cee045408c86210c5e05046b98d650c5e171439b814501d21d4c0af88df1489051631089eb27ea1bb45fb816302560c9c196905118dd050633b862d070e359409f8a5f027504fe08a80ad0c5a35943108b350c5e15fc9fa8067143e2e5403c8b090a56210c1fa8ae6827718843178669157205443618a95148a058a08cd3f500ce4d943348725002e075c67540ad8c5e4fd403393650c8a046417e86910159046608c86210276166c6b9413b897a266208cc6450d22019c933818b248217c42fc811700ce062c322871714be16ac5668b4702a2058a08bca170b55045633b814481fb03f404e41098e6e0e841d283172981040e458843c81fb2d0c1188b3b183210c2055c7250155039e310862f1ae501e637e8703174d019e9fa80790c5e188403385d1187a1102059c17113b101e605980670c5e1b32033c06700f202ce35b8cd680f301e42e08d4480f3019c05980790ba2039c5028b7281cf1744334847d22fa0fbc5b785fa80cf2acc66b950b00ce274c32a406799a602ec3768669016650042e882dd169e197413f80e700f218b4a85872117ae1a4c075806712f60e1c49980fd152a53041d189790db628ec322895c81fb00740158c8f18dd03de49a8943132224ec3a188ad1775019e36c84eb00ce271a073c6ed0cd202cca0085d12a161c8418787130dd24d8c635899b0d2a2d3c48b8a650cba335c13f90ef0d6e2ed41b883cb01d6012c02485fa816718bc3168a5f0c4203dc5b48ecd031a19a40738acd0ba201e454a814d0bf608e4a8587210dda3dec83593630cba48140598dc915ce25e44b940b396d2080456685ad06a60d3c0aa81c3019e03f40598ad712ba39dc4b484471ce502ce3a2810312ce39b44b48e7300be0b3c2238b5f14322d4455680b30641040e73b895e81fb39c497c40f78c5e01e431087210dda3deca4990510b85039e2e886690c42209203cc62f00f2039c10b86690c423a02078cef91c3d))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc6b3424f829a090e3a78a4c811705040d08375011506861ba831b029a0dcc07c8a590e3e43d43848243034215ac31a4243829a18cc7da41a1829a0dd452c81a10c5a3ed20d0c14d06ea0dcc18d80f921ea292438f8a4314b208ac2c386f3149e090c6b281a0848714ac608422b829a292c58c937504560dd45018379162e0dcc313824316221b6c198862d07622c3c5a689b284570de458b837304561c7a121c37926322c5a115c37514062c641bc8b17029a0dcc36d870b0e12491c5888243161e0744318862d04622c5417a867f045621147dd424386f22c5c58c874704862c543198aca84871c2458885c90e161b6c100837304860dd457e8a0318362d3443a89b310d20ec42f4833307f204bc5764243829a292a117cb190e922c320fed16703f908ae17589b2843308bc82a41e784620334105825a839734c466b41b987620e140dc41ad9d3222041488f88833b0a8c91740df977208c453c40a7824a3cfa049c753177901de06f80a680eb0d443c0407384f6024c0e5407180e21d14487407180e623440f388dd00ee231c038807517760814115407383ce237403b88c7121601cc0388075070a243c0ce87af0f5606b43fb8c5511c6256439f419d833a01cc03892e511f24c5c48583850e3e1b6c6698d6684270e146698a5c83cf4714485419d848622ea03bc2191216090c039807700e2079c48f88c10426246c64c885b0f6632c40ce88d5021e0ec41c28a3d1acd084e97281e71aca248a0f3d2e511f2079c03392551211079e10c88f5052a4b940f3824f00e601dc03888fb04260a3a127c90b0dd601cc03b80710a9a215c40c824f271215cc47d8d0311e1093e03980770a9a216c40083b1075a0a4c46841e78cce242c12181e700e601dc47692c7075a066c12788f30ffe20d42a6429580e601dc14a8885106a0a8464c854d051f090c0f388f1051e23ca150c21911e90a56485807700ea0a544818cd90c9a24ac31388fe852b240c485807700ea193431188fe851f15cc0584219921e4b9410c866712161bac12181e700e601c445d88f90ad632f41b788e311a2497c3ff87b1196223c498b8d0c8433240c92a821912124b9447c8d7d11a1086614782190527497c471428fa4aa01dc03a87fd1042328432688ff12160a3c3138926851f188c485424f8486079c47188ed11f2497c6e088d084330eb4485824303ce495448489050ad60862121d38b04334b9447c421399320fec68741e7a4d645da04bc4e709c613940418097005d054e18482e2826f053438d86c10d7a44a203fc07d00fe030c0628ab68183066c85e8acd2202320406083c9081a04dc08f950b0ce20864861802e826f15cc060819b00360f245668b5d265604fc23640c196ba054c84e815300fe04dc2048b5d19024404566801b03361384377872103ce1c3c2eb8c8b01824ea44e38c090631079e0a980231a61054e00d8137033622a409fc7250c9104de09b8023052a142498a92d520de006c0cd86ef0e963ea209bd10125a9030684685df026d02d672282b48163066c454802308da288a028c71119e1008e0118ab10036066c27086ef217a2fbc2288acd266633c469d94750e66047c02880c1057210b444e873120fe02d415e80b10f7e1c2c38793e725b102d605a8c63001a316429240c189c22fbc55890bd2a06114499987330036066c1218433085a33c469d805120d6047ca3a80230dde062c060870b0c6218cc87a800d049e1f6402580b0818325ec1c38b351b92286c0f38a6280a3138422894751a762ac40cd808300a218bc3c1813e810700b4041405180a21144999873309c22fbc85e8ab103361f640608b7504f204fe216889c81831144678811f09c251d4011801b0dde02d61c3870b0c620032041c6670bbe020a046c07d0511020e13c828880a31e34837404b805e4d04a6c40239562006c0cd84e10e421c9c36a86dd0dc21c8c39488e11cd24ccc72f84052656005c87090bd1e5e012c3df8b75057a522c011404b8e421c8c995813f03da008e22980828037008c046801b0336333478884bd0096014421b80b50e4649f491d93f51cb502d621b871309c21bbc8469519249a2f8c44e4051999a12f43778d11087a1ca48d3404b999a12f4011808d0036014438984e10dde10cc2168ba50e461ca4109927c8047008c228804a8047008c85e801b0e26066c27086ef19e2142c09687330e521d945ba8c0b21c63292025c02302a20234490949119fa0f7c652802f0096058a011c15109c22ac433985bf12da106c0cd8765011a006c270848307be12f4561842500461c8c93e93f52475008e27086ef00462a1a058c0b506b9023600d808d22a61b0c058801b011a454c2ea84e10e2633dc2098d490bca056c9b580c1079902c600d808d22a6175427080b0811b1ca4a8d86dd251e02343918051029a1384285932b002e054c0df83570872120c109c5c5247506fe4f3864282a71ca468840b5803e228a00dc98f052a0c4418386e10336006c2c980b901863b1c90c8bd68037006c1888313042606fa00dc311061e0144010801b0336138472f8733130e2272028c05103361bbc05a8509271102d6566815280a3199c0cd94c3051e014437284e10c3e199c8358657016a33c2144c65919ea1972028c28f06220c4c0cd866700a21d9401783df19e1014614786e50512) (ReplayFast.packedGroup 6 0x56408b859f068239fc0824117937a17140e7410581f6053400e948b1fce09447c240fb820e0074051814d06e6439c8e6801f004a00b4149903a803b041c00e814d07a2028c94f83ab06120dcc85d814d02f1007601a8379003a00f6051905e803b028c08b801d006a022c1b9803d04b605940b48a0d142204b40368d850c4628245ef82310cfe36047e8403d8146045c1b98d850146022c94686230146045c2ac801d006a0dcc082803d049e03ec5908af70a6a358a07dc3730146188c0828117007a459c54b80350e8e2cdc11880fa820b0bd4a8b9487011e04141d491ac822f00741b9845502d103ee00e80a3006a0bd44e082eb1e0e0d047d9406b8176353c6ca8d9b1f0d00f600e803503ba0d141a08130803b0074051814d007a17fc10a8156807b083c0ac8373020e03ec05183b1038a418c047872100d6068401e89e90c6e1c2408b421586e643d40d0420f820e03ec1b98aef0db61c7c0d041c586e603ec08380a300d606840828d84822f041c3788329181504161d8825b042e19c4328873f27660ce40e2835c80d70dcc0d0801d0146053403585ff21ea055a047c08f076240ec1079476811f0ec410a90aa80d70684083837300d628f46a8406b80d6041c1b980fb080e023c082806b04c20684315810706e603ec20383b104b605641488b23006a0684051814d06e6045c1a1833d170224fc76b85c904421d1c6af88670eb6136487a8b0a844334545a041179646028c01a8117166608c4098cdfd04ae3eca08bce53006a1d1c5558b37060a355c6af41058342041c01a8373217608ac6268c95020a39c2047c0a32a1901ae08381a106e603ec00e9253147a05341a6862b06e60ec40518d4f1ace0564095806b011e199c13484751b422f7c760408f8c56028c1b9869f02620f9c04740fb820e068400e80a3029a0dcc17a80fb022e05640958585044248bc74281f3051e43d46c2862b0b8a4fd40ab87330ad6031c064828920d61a9c0478130851f028c94f41318146474a08bc1a106e6045c36b871e822f0a3c07d8373020e06841158e85029a42ec1a6801d00922e6461693c518623b6c39b8c4d118a1c2c2e28117026108ae51e833481f706841b9801d0c62188c87a80fa826300d40828e711ee6254a082c14d067e39b465c40fb829a055c0648440807b028c0d086310ab2041c0a6837302b200f42c285f90eb101ae09588792075007604580fb06e6041400e833500d5007607d810506e600745778107811601ae051928c803b00a400e8c6701f6041c082802b06e6323c3a890bb066617c439586e900d604c431186310e1610fa098c0a305ea00d41bc814d103e29d4098406b820e04141b980fb191e0ccc3958029003a319c3a885f10dd2053411580bf020e0414015806b212908ae3a986310c4a0e4a0d0d06f0147068401a8379029a0dcc14a82a11aca2be405183ab061242ec0bccb8b0b89028e01a837903420a5415080a3054a0ab40bc8aa9060a053440f938b12ba2d0c3808141165a13641c8822b1afa26fc10386291ab22cd2156c57f25e2347a152c03506f20a54150938b155206840a6881f12ba3fcc5ae8af904560e4408ac57f0b85028e14a8b97028200d41bc8295165a2b5c0d086f115f20a940518179281e136408a872325a2367c3528b3b22562b9a08ac29502f2050401a8379165a0fe41158d1f241a07dc4f68837166a2cec8588c8508b22fd2051c1a1052a050401a8379165a2b5c57c82a507f21bc40a6837301460a846be822b09b60ab418490bb022a043c9bc8b3a855b2be426d866d165a2b5c1fc8b430e022aa4182909116761c843528ae7094a087459a42a1852a4b52051c1a1052a050401a8379165a2b5c57c82a5137e4d7c433886f0fee1ec496a8035052a0de44df81a1168605041b980a312ba0a84554830921761cfc6bb810f025648bc573909b010a3ce2150c2a100690a9601a837916860ecc1d883ab12ba26fc554820726be2bac4338b0925aa1fdc150cc5502da05c46a2822a808b0f444998044852b4c640d086db0e160dcc3198627052a0cc415082a38ea602fc22042a1a632189c3858633088205341b98b92852b4c640d0870b0c66189c39a83b106550a3e1b9816a83ef306c57f929883430684319897a834300d4045814106f20dcc5038a0f13f6189c87a8a091402306c5a68875132621a441c866d056227f494c89ff0af223320a0c62d01f3019c96a4035851e053401a863301f2295201ac035029a290a07cc14d0e8e296204ec73f03b6494a01ac14d013a00d42d680f9034227ca07cc09d01f205340a0874513e9027607c81f70e8a0272149c3b105e907de1b990f5029a07dc524429186e61c7c36d90f5029a0e8c6ba816883ef0dcc222803503ee093e2e2873721ea2974300875283ef00d41b9871f0e121b6c87a844501f205342208d73002625f464b8333045600f42c381f681f300d4222814d06e603e40aa8b4321ea1c7c12d8a710db61c24534852b007a25f46b340f9829a022c4fb4035829a022c01a89f7006a0a3c127814d152218b40a6828f006a2a0412d8a690a6a0dcc1278a910c4e2a2c54290f507f228545384035851e093c0a6837301f2096c3a48a7d2542189c53d86fd0c5a29e487a83f9006a29aa07cc08b250603e2147c09d0e8a055404e425b9a3a04bc36c86db0a1a)) (q (ReplayFast.packedGroup 6 0x2d609b80b485df04dc38a42ed826e2af2044c13701110b9609b890c85c704dc1b442e1826e222a16fc13711190b7609b88c2801b04dc00642db826e4e2216bc1371a5d0b4e09b87a8859f04dc62342c7826e424a162c1371d45099609b8264858304dc6e342bd826e478a15cc13710d50ac609b86a4855b04dc34942a5826e1ad2150c137110509c609b8270852b04dc30a4293826e52b2148c13714750a3e09b946a851b04dca1a4273826e5002134c1372751095e09b93a484a304dc97a424f826e489a11dc137219d08de09b9178846704dc871422f826e302a10ac13720a1083e09b908c83ff04dc39c41f79aca33045cb41e790aa3b4a0bdc56f037d05563a28155028241ca0aad2850a7605549ff817b00fe4a14007853903ce16544c58db083cf1bd437d8a5882ab01fc94281bf03ce003c29c81ff104e22943a2815514b21bec38d41e7a50a4b4c6f1853a83bf03e483741dd826e276a0e9c1370ce9073e263807e837f135411781bf14062c5c8e28a4b2706019c3138b0f037a2c420e2c3f900fd02de09b80b6837f4e0c96d863325b6096c007807f037e0e140e290f515fa07dc6c18b10838b005c52541bf961e4e0c26a862d00ce2eb2097c5df005209fc18a812f04664ba20d6c13707561c940338ea3197633420d0d43b18e247da0c6c44700fd01962228064830317243bb417f81d23984036417b8e8a05520b0c1610d0a19e45e5417997822f145e1416182f62f1a09bc72f0b8a53aa084ce7d248501fe09b8ad11c9601fc316855880ff2b64567807f0006005c2fe81090e8e2b54521823102c2357c4338871100e1f2c35c41618006005c7258207037226aa03fcacf1c9627ec0de86c880e701fc1d6818100e504267a48ad50cda26ac7a48ad50cc22b4c0848f4915aa392c03181370c5a2b3c56c8a4301fa2b4209bce4b1e92189c56a410993f62b6439987351c961c9c09b8acf266e042209bcad9026e2b143358108826f0c6c09b8e4b132a000c3a38ad50cc22b4c0b08cc906021b220b0c66115a6172c24385e30e66392c1f888bf14462b243138d3b283a06bc5654137826e2b620a8c5fd0c6d0526042860a826f1cd472587270e662414084413187e23352097c3151ae1048674c81ad051a3a82007c00f2545024e1d7817e801f003c95040638c66005a007c06715e20484579806315f204bc3368093148e006c44f887f02620804105800f13fe1bc46be83b115f64e2457a8cbf26062b7456d413180c62be40498a470036227c434806715e204846af8af28127018c57c8003025e19b40338af102422bcc19d818b0a761c8465d854b13fd018e0318633158d018e0338af1024204bc00191c515e6291c11881b913fe082c382828b0b921aac47781e7019a2bec03187c70fda21d412c811726fa0b1c1e0868b012504be0338af1135e04bc4ff930515f204845798f6910e21fa45dd91c5148d04be03389af15e20484579812f002e2d34523412fa60a18cc57c41218c4e4a1a08bc003112d042e78089f2820f12bc083407180ce415a00dc7450e9a2c940a6801b0bc2077c38d401ba0ae019c3a28b2f00e2006c57d85391c9210cc59b85c90216501c2ed401b80ce2cbc0a6801b0ae6440456689c1021e0fc48f78c1d142101c60a687450e361bdc59b905700ce2cbc38b807082171c5c96a906f2716019c59792710fd61e92038c07124e2082c09b40718866005a00cc0710031041e038912681eb01c407a410580e2376a051c071107d024e03882ec807b2d0417589c0802f0e0400b8ad7002e3922013c63900ce18ea00bc01707be2db40498027007a0dfc1b58b591b9e058201ec027002e024c1ef8b6d060e1bc40a6837f02a2052432188b500ae1872013c017007a009c1ef8b6d060e0dfc0a8919f272e1d747924093804e0f7c5b68307012606dc4ee8ab4807b0f7c01e802707be2db43ae836a807b10f421d82370a45009e68483ab07be2e3c1ef8029003e34241d5837f22921e1c85d818d084d005e37880a307d600841838027005a0f9c08280171a1600ac1f48a8718161c341bf803d0c7207441b3410581460fac1f480210056009c01683070de205341bf81bf1816342c543870d08821d7439f803d0c7207442fb832a81470dfc0518093017e10ec0db852281f702fc8a18c8281470c1c378814d0c86028c1c080fb2126184c5338c4103a614741e2836d07aa1e1c2e18b4b211503ee1c09221060e18e421e81d11705028e1c0814d0c862db418386f10c7618f42e78d8b0c26074463c8a6705ea2d643b78121021629d201ec70d0c2218ea01dd24704e500d638c89630a19000e01a8379007a05341b9801d020e000c6c18a6e8007053400e948b020e0dcc01d92530de2028c01a83790e6a1cac1d880030dce1b6ca35917905ca539438f80fa8007041c1d88373003a0534001823f006a0de4051948b0076494c11d82e50e6a539407d86230c56361207dcb3f1686207c55489bf1ada2cea001c1070e6e053400e948b06e600ec929803506f207b419a812f01f6207c5c090f5204a000c2e2852881f700740f68117020e0ec401683b306e6053401d80fb014600d41bc8105026239fc99480bd017e09040bc8a75113105e61b990f50c5610ea098c1070762028c9ce4117820e0ec41d9873706e6053400e803b01f6522c0518035118a) (q (ReplayFast.packedGroup 6 0x1fa19fc5430b550cf62a185a6837f158c0df43398ace06fa19bc477037d060e0c181be866b11ec0df432f8aae06fa194c555037d0c2e27781be85cb13c40df42e18ae206fa162c56d037d0ad62b581be856313a40df42958e4606fa10ac21505c909ce2fc82e084cb000c28240738cc601ca12fc00327a5045e382811684bb000c1dc421d800611c2104c00318250786001825c83af000c12f41318006082208ac5a9221e169a00cc05d0031001e02d800681ef000c459400da49a0032045c08b0eed03c604580f68183000c078401d803a33e2040c005289101065048b27154611cc598402787ee01fa011c2ed0879006e83792d50046178c0409199022a06fc1bb81550036009c6899286804f03040138fed10de172c987882710ce42c496a8bf5282a01042bf819713c104565ae92d48103030496a8b5d0101030696a802300fe0fc41fc908e8103009c04092870bda4b5443887db27ea4b5406081350e4219845eb8c810ae62b3401185e302aa16f472d949119fa40d44a483ab04e6098493892f725f104462f588410d8a4b7a040c02725aa008c2f185ed10ce42c431c81bf190a11645fa857f25ae41aa013d2d500460204390906f0cc2081c09a819b058a0ac410e8026810341bc1008207026a0204071c20b24e1020633692d503360b140df80c1250e136c011807f07f246649bc810f13de0cdc08682b10616055400d8c7301024c32011d2d503ae41bc14a928700462d740df826527ea055409884450a2a04541fd91cb10e21f2c43390b126e2136c00185ad0d561da45fa85492332116c390866119764be4088819702f212544258a2b105e097c07184d282634a1c26d81e10c524b5c192857f1abe219c43790b1104e2fd4098941483c34a1c0f08154852b3fcc132d06f004649c413282898c520c946af897b25b909960879101250e044c116d38b25f1076e9c581b2804741bc14492d516ba06fc0ed886f104e219c100819b00464a1c26d820b24e218a419285c902461bf43ad82ff066e043c327941502aa0fc42ba82db0459076e5cb928720de076c219832523960fc496a81550aea08b4132819b0513081c09a422d97f62d7484e41db944a075e21983248277131403f404189b60e52002d2d50cda01040ed86bb0c5204ec13d80050b8504ee02081d70cda09cc1d682510276019c16282b5045a398c636924d287e3012116c3ad0e4a0a520edc04103ae0eb433682730e4a3ea416280b700ce0a240ed86bb045a0a5637386db061202d2116c72521361d5414a863883b7010433680672032098413d919926122fe20ebc0410cda0eb403387251f5202dc06486d304c209ec1cc919920321aec33b87d517f218a414440418082075c2e140418cda0eb416282730276019c1eb81db0cda0eb413980b700ce40643928fa900820ca493841db875a08b41bf943f03b620a2194c20b0651010633683ad058a09cc05b806716d649340204329a3324be4943925d02a90c9e25f86ba8037006c60c428380360a0a192c01b16690c8600d940e82e7006c0b94289803623a210cc01b103d06ce00d85528317006c5c44179803614fa0b0c01b1551055600d8ae6826b006c4df412380362d0a04bc01b152502360b081788107138c0df407da91608fc61194c680e326e41758b3280371c5c96a8071250a06cc00d814d0315006e0d987170b2a0c9409a86e30dce13942718beb0036227c43490c9011a048c10085ed0bce0fc436280970cce020c144807d043225fa04bcbeb0036227c4348595011a048c1008320811b055409a83250366025c3368595011a2f520aacbeb0036227c434832524b622da04bc1b3026a1b7c60a8324811b138c27286e30cce023404b4135836604d40c540ad8cce0ad405682ba826b0c9c192801b113e21a40aa81350b2a048c10085ed07e2352496941358af604d48098d6e864f0c942ca8329024604a41978327064a165419481230036227c434851107e222dc1058a0a865f0c942ca8329024615ec04481b28653006c44f8869064a16540d985e304021b2ca8c85ed07e20c9c0418ce2864f006c44f88690bda0fc41928d4911ca4bea041cd3b01050c960d983250317062c96981370a750c9638b92870036227c4348325040226042ca8db0864b16547c18122864323948cb4319aa322132189c561037d06ce7c1831903660c4c9184319862614ec00d889f219221a40a687170bce1b144bf431382aa14ec00d889f10d2415c31487451359083e365820f0aa10c461fa807e860f15dc128906e85fb14ac03f42f98ff643f20a2c02d02890bce05b92d484b30e0c11f40fd8e661072066c003253a0c3c1798b0705f22c040668a0100c6189c5858a49160608c417e89b1040e0c1c07e87c710ea2c1412c8bd90cc24c2a17ec2f3160e0c3c0668a0100c629243138b03046206e2066c2f3160e0be417e80cc85f30be4187ca2716110c1e4348f69060e2c0a0aac01702a90c1e66d82fd9616189c3a28b08819b2c04105800316060bf45848d2b0602292400d80cd113d0bf65818b010416000c17e81bf061e000c0878d0d001e044c4a791c52376292481287e115350bf65818b01060e003c188810f2472135c17e43119602082c001830f955e2c0a183cb0309b60bf68df91c514910be63168cda85e71d1c5854137826e4e9a13ac13704e9) (ReplayFast.packedGroup 6 0x204c0428adf254e4a4c01388b6810b2edc04280cd06863af2050cd4901373304002409793ee28c451a88511439013600280510042397c04b862b082a143c029804d01fa18cc1b18442812f001472f87370e66008402880970a1e014c02680fd057610ec21f82d5017e189c17d4097800a397c2b98d1b00a24e5a042c581019901e63668066800b4b546b2800480eb139482a8ca508f1019e0418312800b41bc03c8075001e048c938800502c202b418792d509b21bfc0339019012e20dc42087f728a21fa42e485cb064a466479b82611342021410c4097a5aa02b4187809b045902160339019000a058403a9271029a3712002c00f000a035c06684d9026a01d4938807925aa019c80c82c1041a06cc36381110a0101e603a800f25aa076c93892d500ce40640e2901901c60a2203bca89041101d603a928706ee055496a8067203202b418783b1000a048c0b0807723320ab4050813700f24be43148c8502e20c8461040778dfe019c80c866d0b9601dc1b78295071a06bc17e86850c520c9203bc2b50b0e1da203ac3770166048c07c9019001e055409a92f907f6021410380ad061e4b5437f84d9014e01dc1d58309012e46640b985cb1e7e043c433810d21761d6c742886300ea232c2148d75199e3a4c1a38e64812f02cc07c9019001e055409a92f907f602b418792d5014e136410380850cc2025c0d6832504c204948e540a789b2081c04283fb02c2029c8cc809700f21712053c267014d025e642862908b2124c04b40b3824603e49439019276a02cc160833b198e04d40aa82071a0e05841fd9199060a0be2059d149199d028615a82ac8137044c1ad4091812202cc0bd40918ba24a44a1880b30fbe0cdc3fb865d04c209e4653816d06160ce4172802e81032c0c2c38bbe80370ce49ab81be800b41bc00292d5056a0942002c09102da02048cc906f000a077c80c83ad0e4a026c929826105e605542e588bd25aa006c4428fa9031628fa04dc09102da077c80c8081233241bc183809b03660bcc056818b250e05545b890b320b5026e83783ad0e4a03aa048d06f000a0eb41d2826107460bfc8d081df203202048cc85cb0e4a4b5400d82f31f520a0c0c5815508c2192a040d06f000a54440ef8307075a1c94040827b130a2d9c7278cab074a1a5c37386db062e03c404d8091039a060c0508475051a4ce2050c6cb1b39024672786972a2219544cc80911339026e34b827b075a1c9415b809b0e7a0bc415280a1065d03c68378005130a32ac18383ad0e4a03c404d90b481e30154075cfa925a9028605080211b39024613d8d2d062e0eb41d28b6701760244a4f8335268101d61d5807502a5035e83780ad8036035c96a405180a202b419940dd9d5a3d2c0cb8ee6815b050405640c385ea03aa056d06f00a302b46788451015a33c406188a106d202b43c680c30e1608e40a78ced058a13849a891d119e25244a4f815d220202fc028836b11b1030e05691011a3502c67c683451bd902b61af80c3015a15cc52d80b0815b030c0cd812d09c232d41b8810f04b60da4385835f0a2a02b43368a990c4e064c3c6878300761ca4162850905de0dcc0ad815f001a22742938b75045e10d41f382ed03ea09841cc827b05fe0cf43af80bb0f7e1aec17480f101ba4a6c18f92a725262b7c98d87e481bb4a9c08f81d706a20d1406e83531eee3cb481881051fa9075e0eb8227869e47620ebd03d1fa63d3c8228eb91eea1284795411f827623dc0138eb91eea40bc81e8fd301a2116c08240f192264a9c078929b04ca2df2078c365063e1f943e4820b03ad02b61b4825b018603c418c811f025a138465a870b086e0db429380ad03ea16dc1279332815b1384385836d0a4e0da412d80c301e20c6421b8ca50872047c09685d9033632d41b8835f00960f4493e800d046602b4113833d04760b1493493330ce6313c15d42278336031c05d85ff044e0b3a11dc33d058a045211bce350a8a38e2078c37106d218da061cd6501860d7c1b4825b09c227c410f82370f1a057c23283710e162a643138509051e35e41ba818d068a37c2061c37109c208dc1b4825b13e2030c3c6821f047612f40af8465042a0bfc31b86131af21d841ba85bb068a4a6c0788b2084771c2c1b68526846f1384385924124ce0bd454c878d058a056c19e85268187030c0af90f48187096c1b4821f06ea096c1b4821f018635e43b085bb1369030e23284e10e160d7c14782370476030c21b8ca486eb0dc41b48df31f4a3e341a7824d1f423dfc2848a990c2618da1b8c63308a22b3494f43698c461384318870b06d24ccc676840d28460db60ad90f486d739dc6e1834512d10da631683678ae64a7a1b2c74914390d7e8e281df238a0cce00d9018812f003c190831109f901e69da832502c20d7c1b3836507f6136c2e487372396193c43392f900360c3c08790b102e201e42a490a50b0e0bfc182833306fe025a1b3d2d50aea05521b2d2d50ae64a1a1afc2b525a90b0696a82c120dd0c2e185833506710c1e18392d486b7136428042f7819202fc06282f681af019c80c40d581ae03547724313858a0c4a071c0e320310d5e04182c50a1905e62d8946529f211140bc407f889e01fa1aac3f300fd0d4e261807e86a3112403f434f889601fa1a6c4cb00fd0d16226807e868714bc03f43418a6a)))) (q (q (ReplayFast.packedGroup 6 0x40dc12e830500ee172427b87ec80af27cc0028b9119e600be02b800f00f6033417e802e80f70014504807b13261d1c506862d169a281a03dc00500361c2c08580570e4a4e2c00780b7049627f41888fd304e610841f2862d0d3e28bc7ef4057813e337a017d0891ae61104827904d1736350200dc003000a02c4318801b1f2a00bc02b820b165d015e0228a11005f0014058862b005e006c7ca809700ae40ac34f94870cce3fd4122807b0001025e00280b10c62006c7ca804513e1015e0028045005e02c4315801b1f2a025c1058a2f0cee271402b8005016218ac086823e812f025c00280b10c6200bc5958005205602c4318862b0cfe2c9a04bc005016218c4315802f00363e5434f94871fea09145c680010cce01eea21948103f208d2017c0050c6602c200dc005016218cc088807f000a006c01791bd1ae900be00280b10c6200bc92380450d96087c8138589044607bc0f9807b17da40a203dcfeb00023c6414581c90a2e01ec34f863f0cce0b2405487d105ce45946ff814280f72c0c8158da1046202544cb8a6c805f001400d807b1afe01143868589041e088c0f68c408037001405880450c6200bc7ca89f1005e02c400d8057800211540ea401b800a00bc058862b0c66006c02b819b0e3e1c34034c23f048200b477f401b800a00bc7ca80b10c6218ac31980450e66199c339871f0d3e1b64386902b047e0234016820b003628bc04b8a0a80af0e3c01d402f800a02c431880452a321b2c926821f00ae012c01781e503de07b47f5806908aa02c2034c005051602c43198f4b1c4a07647fa85ff05521d8c756901501a200cc43b923500c9015e05890271e9601a402b804f00a6389480e8ead01ba3b9c06887dc8223001431580b0821b46f400240b1800a360c0029027016238941a7901d21ea4e5a058c1b7000204240588f948213001487a82a28163042407480b082130014036802121ea10fa07cc4bf0d4d02c61228ff4806b009c1d6867108321f6401a801f042202c2078c083058a142c073807881d74d0413b8d2c81cf001416280830a161014028862b04c6522403340b1875a0c3203cc051078e01e2057c21f015e00f417a80b1043e02bc01e82f51f1d038e43a8cee81c3009c0289397195101d603a8be681af027c94640c18c560012059c005070a0112055d1c50009028618183011481027e319800480d703844e84063846e3772023d03d0a8a3d3a022c00500d6018c001806b253e00143198047008a002470f9015068a405a047d0f700c9011602283d080ff43d40024047800a011c035806380c64a7a023c00500fe188c002807f0c5a011ca8b82f5011e0f7c8d64047800a02ac03f80a11a4a011c00180b30452522c5379247048208fc0dc83b3017a007c444809f024102ce001800113d209342fc8ff106a23fd2050c00500fe18c4004404780fe011c8d6840703a23c9c6a980a0808f001403f862d0156000c17a8889008e3842050c00500fe18b4055800300d61f5c0508e2480ff0014055806b00fe346c76b40a182760d34299407f800a43d400280a1015624fc035825b204a1c0c3eb83430b922e040e284d909fa20f44098815103a17a403f824919dd028605080048157001402280a18c664a7c035c00500d6027405083b7016618c438f86db0182494c85d83ab00a606745c580aa81830014059809d00d618ac923863301423b5c001800104623f92059c00501420274022800321ea4094004825b0e3e2e0438482fd1c4e4e5c80f8351204d0286002809d21ea1c7c38480b3008a00241e88003014102ce22a8005016618cc04e806b0e3e1c2492390f50006000406085ff247d02ce2e28005013a0f443c483ab0e3e1b6c5c540a19c3e405c1a79397202102761c0800480d7084c002404785d605d200bc71f0009002600483850009002600291670012039c093875300d606aa004c00500121d4c03680470455002600290f5017e02ec0048e6b067e0ad42e24009800a02ec12d9167002e01141e885c3013a05646a180a10fae1b3400180088143005c02283d11ee62e0465c800306823af47b585b5204d027605f80bb002e05940ab802b087501160028017008a0e14050404d800a189c87a8440808b00141d583091a121c9400b83851ace04741988045042e419c2f88823013a079c83d4045800a0e1438f800507560c246b383850662005c04e907702560674022804d1b19028653090bb02b235d4084409d817a1d4c0b4404586120eac1988017008a0272026c6bb000a1c2c4224027800a009c3198366804f00142bc87370e66096c05083670c5a02cc38f86d9009a009c21285090d9604640b540b3800a01441b3862701421c740598013004d02ce002862700a21ca437382d2815b26d494d8b2112a62b7c0a48a4c814f04ec1a68ae4814315cc94f800500a21ccc313832a810b4a6c3a48b1d037a2932013c0051a92009c0508cc1000a1c7c386870900a20a8c04240a1800a009c287850b0e52352438e936d0525009e002825b000a028428587370e66013402880270dae1c24386871d1e6a021483a81fc810b2e4c22040278142142c3948051004e0b1c1694027800a0284028850f0a161c7c42286cd009a46441b98b610e6e1ccc39482ef16ea0b140878d4905fe1b9479a865706ba0e7c94f86bb2a06236494d831f0fca) (q (ReplayFast.packedGroup 6 0x14400d80c12912013c25e8e3900ce020428b85b104620264535404f804e014422188af186d00f605980110036057c0368037002200c4027803c80a70eb439280530d96493415590f90096068c0ff403d9c061c941c48d25003638641228df300a631fc365924d2a32087c01e90f9009607940f78e310322067c7068dbf1b95013e018809f06c603048368e3b05ea17fc17480371c0601b40088d25003602640ad8da31bb238ac7278349012a023401789970416013c546406d806e0044018801b0066380c04c815b1bb20f447158349013e3f92023c23114b100ce0198010806f004400d815f006d00e60239042806f0044018801b0d0200dc02880c1007209d201bc0370036030404c9250800b346c00240658e3a001202ec70d0009016e384800480af188c002403f8c4e001201bc0051a4a006ca628df31c3218cc3158093006e02cc002801b0c5643bc159803f005a383470c898d0706056c9c594cd03220ed46cc819f0352183c03e83d10482376415b8ddd1c7638ac06380cb00ba11fc0798c03022a34e201fc259000900de002802904b100ce0af801a8063001401880110036015c1c18005016618ac318863300361c74037815b00ee3edc7868f610bfe0d8c17a80d9037600cc006803f00da00dc032876b0eda10bc8c9805b005603b4242886080b70364037805b131a069c0d482af03fd016e002828b0c56006c38e8e950a06021c0c8819519ce09bc7a18fd31a86110c246873d0a4e31147eb40339f6e0bd414580d900de006c080805b08de0aa415381ff1d2a009c01980a500ca06446db405b8dce3edc17a828b01b20d8c2ff806f00b601b401b80650ed61db487b87cd2326025c7d7808f03d218644bb83890e7a47a435182cd1fbd025e145829d053e0a6c74a81ff010e06440ca8f43293e0ca2047cfcd0dce0a2c7d78d2d03d20b2c5f9887704da3d0c31f855b243e1a8c8258fdc80ef0014315863100361c74037805b24a25314877860f051e308c1208f8d1e2a324480582bf006e34dc032876b0146324c25a900307da4022036cf7f24a23e3202bc0570166001431580390215015e124801b00620dcc027805725ba001431586331abe2cca02bc0050c5618c4319801b178608c41c18a82809f0dcc02791d5111d013e002862b06e6013c3a38aaf166d013e00286b30c5618c4593867f165d00c612681f7006100fe01384510a1500e60028383003500c62288031016600fc00280db00de006c1298f7f1f421c7431593e3047a492c01c823f1f36032c117833b06b2110c7828515038e4424032403f800a00a400f803100de004400d81390706064431582531f4a3dfc7d08f5704ea211c1508fa6806300c4008403d800a0cb401e403185d200c201ec71d23ba18c414981f100ee2a72018c00500a6006c196806f00c21c745e886310c5609a463f94c50d96034409c815b1fb63c34140819100ae145c0bc4011800a0054318862b007a025c0548ee500223bcc01880b11ba602743658223009e522425b819b049a3b848778b5711223692018c015007e025c0f68ee1015201b2008c0a91dca025c0588dd3002207b405b4011800a005431880970162374c04e924d2a3202a477280db08b200f4145801b0e3a31d411182710062013c77880110236217c047877881a30b7c5f6409d800a02a4772803d002a18ac04e8145047e02de1268ee08163115400a40a9802a00fc04b803d0552004400a8d7b01a2019400280150c62025c05986cb0c6618aca438ef721d63b8401e82991dc607ac154801106c60a2c3b5876d0f9a464c1648c5b10be18fc6948ef2812f02cc76e8097000a3b9400a86330152082c94640a9800a0054319862b290e3bdc01e8631011a199c8308ee1049200fa04cc3830009025e76e801504a600fe22a8dd2807b001400a86310c6600fc17a8ee5007a087c4f88edc807b0c6c01e4093971a082c01ec02f007900fe00a802708a2144a00ac005002a00846e9803f01260384065826b1dba094c1248ee51dc20d8c8af862d2a3900fe00280150042374c31386131dc200fc028919f06c601b61268ee4807f00143098ee10c4600540108dd307be26ec1248edc804300141ef8c35017e24748cf862300a22f4a00ac0051dea3bc41a78dd3001206dc77080151dca008431682451dba0124365803e8043001400d8ef51de20d3c6e981b71dc2005477282c322ce004406a805f00121c74010806d02ba3b6405e8ebf037600fc1f483e71de6051c04b8ef70c1a03e204bcc75192612cc3ba8c6123e60a2c1488edc807f001400d8ef51de20d3c6e9815d1d7e01b405f80bb017206dc77080151dca0b0c8b3801101aa002438e8c75244210ec21e8ef70a2a188c1228edd043e49341118c6303360b6c14682df036a04f469e82471a7250dc7654021802a3b9477a8ef1069e374c0db8ee10092091476e4015800a3bc400d8ef5069e374c8b38011007e06dc770805f01d21a443d1815d0d5e3b640108ebf1dee06ec06982d1012e189c17a82fb05b23bac00a85fd0a2a10e40cd8185027a11fc47384b31de5025e0088d31087a2b0c0a38d3924ce0a2c0b740939dea0d3c48e8ef080f7024c04c40778bf20b5c832821e80af3d846f3824d1ec900be059929b000a006c1c1800519e6001402b800f13e61c04946802f141218b41e889f9140e) (ReplayFast.packedGroup 6 0xe9a001c0030121010600180408093000c0c0404780060692022c00323a9010e00192fc807b000ca3e403980064dda018c003126d00ae001915880030574000402582b60002011c15f000100860328000803b000c18f401b80060c8a00cc0030639005e001834a802732e400a8b81127e044c045400b82824a32002c00103ee004c0058051013202cc17a80e10c1a015c10f8005078e467c99080bf26b225945cd8f911f263e2c3a088cf015d001600081f701c2026402886cd027e0194013850b0dce0b8c00240138e9e002e93f8d651641000602d80010036002c03f80030032005c009803d05ea153c0114017800201fc6b985c28003002c022809f05ea0434692821f0006000459589891f1201c452a81bd141900063a3800080170434001800b00fe005c04f8021003a0094064836302ae01144f48d252499009600e8017013e016c03f802b0bfe0092015c021002e002c02d807f0062110a00ec02100b601fc015804f0886007402281672716339a018c04513d23494365402b803a12f42e1402582ae00ac221402188aa005a00ec09b002f016c03f801d22ce008400b80130b8a0ad407e8753017602fc19f85c2802f1a442a780170dae0d8431b402180fe01540228141004a01fc0108012804b1d4c0248009044500868b380fd0b89007602d801b003301fc012400b80b6043403f80688003006400580c1008a03fc08692510002011c59b4019803601fc02d800b008a03fc029400b80b62cdc0058d25008a008400e80cb08aa27a436580428017008400e80cb017a011407f800b003200e2010c01d0196043411f802d0085006600c801a803b0084018400b808a03fc00082310212007403f810d14e20bf4070800a8063011407f8001046200c2021c07f088500c60868a5880430434120401380860084021803d0026013400d818d22ce3fc436688451b9200c43588b7706862dfa026c04322ce095446780bf233d004e01e803f0036004c011c18d002e01740268b9b0045010e02d8042807b00f402dc05b002d00f694f809f00aa211401e4055813e006c029c17f004900f694f809f007a010e012801a807b40b404f8141008a459c00d86bb0cda19ac1128eaf1f2e259409d866100d500e66dc8753003900de3a38b36806340b40c69022804b004c012818d068a3882012d01f06a2389a011c4bf097a40849f985af164900660c683451142388200acb911421002601680bf001200fc21e40098156008c01c802901760054016801f004a4d0401b80e501f6002405f843d08760854163802100ae0ac449980eb0032087c01889f118f63e947ab827d015900e605d802301ca03ec00a8033007a00a4016801f004a4d0401b8009017e10f421d82c700ae0ac4010893301d6006410f8031048e27c463d8d47007100f601480bb004600b400f8025268200dc00481391266006201bc5c50e6e530469f4019805a009400f807a802b02ec05e83cf0066008c07280cf017e0794016802900a6057c0ae803d00ae2f4c0db843b2442145401b805500be00547b78f211d6a010c69b80ef03420d5400c405f831a3c8c7768eb71ee2123c0d04055a05e40c47748fcb1d623c7c7b6903300be0b440cc81bb0b76041a01bc515170200dc02a87d7068241047bb8f2d1faa0d4c0824055a71637347398cb880a702fc016807f087500f601680bf087900e63e9813b069a25ba019c0270b8a4a7a011c0bf005a008c21e4031805a007c0129341017602f40148d3f20ee527c13f82848047008c01f8e5d253d008e011809900ae00fc6c640238166008c01680bf0876147428d80510052007c01f8163006204e2011c0bf005a10ec028802d003e009401485d900b602fc4998793007e008c09c81630a42170c94f4023805a016c05f893324fa00fc01185210063355494f40238a4e058c011819b034e030a011c0bf0176095c5e481fe8023006c008803102be02cc01193f52716170c6b28ce719962b0c02b803f00a64a8a011c0050046004401883df01c24db47004023807a004400d803102be008c01f8613006600e402a40339c623f4c019824d08de3ffa02ad2a10062008c02b81c5254d00362fc800c8047006c008803102be1a0439a80b301320194011806300aa4a6a031c01b02be018c0598225006617d451040558062006c008815f00c602cc112806501321cd434080e10046015495040638cd619bc31b4023a1de0904611924b0742032c0114055862207141138e371c0637cc1a0820501be19c44e540538d024fd42e285c30aee0ad40fa84bd19ce2afc84c843d0876181c309821504d201544c68033044e244c6e581c51bce37740ca896a807b00c40088039253e050401e4039803601940af868100a2009c094850b01c21b3437380830c2600fc15c8bb701920d8c6b08bfd00720d3c031403d8062006c008815f02b602640598681253e00f401f83891fde014c21e84410d96339c28a803303220ebc033822703fe05dc0d18ddc80a7006c04c803f1fde057c01e80b3018a12f425f8b9b064e499c0298033044e38dc6f38e2b1c7638e43a085b11649019e6ec834f1e6100f61e8803d208240bc5c083410fad00f61e88037206e0d3c71540379702071449f40339c6204cc7e940318062004401b803d004e00cc2e2806d1bb2019c6f3406d82b6006a033ce371c06))) (q (ReplayFast.packedGroup 6 0x2c0038003041617b443887e900220014105800f15c2006c08781131ad60072008c0050d56001c005820b0bda21c43f487db043a000c243800f05ea087c00d81130022268c0ee89308023001400782eb052e3e3c7aa834103c5000e00280070006003c00681c50016082c2f688710fd21d1c5708016801b0004060803680070004001800d013e000e0028007001e002c0e280030022011c9c5895a80234e2c003803f0013001400781c50002002c0238956800700142108007001e07140018001001200fc58e4009807e00043e24003800a003c59080090005001e0008b27007e3382001c3412081000605580130002001c0018a4f046217f4670809f076a18dc336803b03f60af49534003800a004c00083b5001e17f40a08d250ce206c400180ab0076295411881fb031e002400a8b20800702ac00980010006296c79440038026000400185770485000e0028141036219c469283b5001e17f419d8231007607ec0c78f2900120b840088fdb09f60d047e98adf0bde214482e8b1e8003000400980190016000c0a082310bfa007c0398747000a003c4ad8b39007a173410d87de803f00140a082310e0a003c3a3895b0442044c0e14003800a00040a080130ce2349400c82310e0a003c2fe800b12be24443f58b41007a03dc3f28b3d103220740398605155619dc0018cd715d2116418881cf092100060028007001600640078955007a1f9440e8b2f000208c438286048033001c00c814101563f9200ec0ab127900561a08fda8027004c0058015003a02ac00f893d0312256a00fc0050016007400780ab002a0084102811300361f9440e86fd00021d1c52a82310c0900769ce8015800e05044db80ab000e0504005801d0dfa000452782310029004e055801f273a004c005801f004329640c48b40803f004c003801d82822cba009c013003a05040558fb4803b001c00980198156293a009c00700264e2c95340138016000411886fd002600565dd87e5103a1812009c1412739001e00380ab001600540898013127a004c52c85fd2716021200bc0ab14b1005600592f30016082c43887e90035004e00585c90416010c8df823104161c1427c804501c5002e06b80130016281a009c0151412284400285c9001e07140098ea90bda219c40380010031004e005800500262844503801d251a00fc504800101ae02ac4f9810b17b2005c43d86b70c1e1f2c0178fb9068a078200ed28d1416035c01f8a09193a0014503800f038a22dc43388070b9600669be80ab13e5004e508800b0026282400ac03f2519004e0028a0705d2003c000928b141a19b405589f317b221d443d88690ece289412e89fd13f2074c1d680132896282a009c3ad0ce609ec0978b56801b03045994007801e0016013800d0166001c009809f000a0c6403a801f005200b418a827700960e9c00a949f01cd00562289322802700cc01f80e0801b001c3928141000a3ca401a4009814e2b7c0e78b20800f02ac00385ad00a200245db80f08013002401380c11a4a001c1e8800d01060d5c285810f07e23dcc49f8ed70166012400a400d80120304692800707a201447b99025127e3b5c26e80b30e0600541058d590e920282004c013000e16b400483d100a201e45db8f728013004c03c800700a2409400980270b5a2edc2c0800d0032233c05c8009050d00660038051204a0d0c2c085ad176e004c0068dbb0042009c059816317d2032416e400d800e014481283431b76008405980230a0e00346d38613051d004e01380070b5a0f44028850b0a26020c0118bb71ee640941a185811c7a411c1a8904c800f359494f803f02824a9c0598085164900062fe804d0cee19fc34280070156013c0008061277a18dc69886610032195c32d86bb0b8e1b942ee85df02fa0b5400e86a10206066c14c829d01662b0c070814b004a170c8c687ad00b231341f8836b00263dcc4a040018156001c33f80390cee17f433f8685000e02ac02780e102a2003c9de8d310cc2006432b865b0d763fbc37285dd02fa0b5400e8ac302960094000814f0d42040c0cd8299053a103c2e187ad030e0d0468c8940809f050469281cb1519013605580070cfe00e604f8a54803b19843908021045e1aec933843c8033110436782f6800f02cc003867f141a1a145058677002f050450388d306761bf42fe810b169a264c0268b9113f208243f7881d19dd001e00391bf000e0c0426b8017001e009c286850b021e0fc48e588710fd2007200bc019000e1a1433f867709b203342e483010dfa08c410d860310ce21ec3b380170072013c49c40438b22010a027c051013e07140074039876e2ce44de8e4f044100660038039041a1fc2003c6850cfe19dc003804f16562ca4330828b06020c6c4f8801904621f943e492ff04bd013e342867f0bfa19dc0a08b3919ae349469840078d0a1a2c33f868d0cee17f40038141167226f49f4807304c2088455389a1223a045a003c31b067608c418086fd0bfa2cac47e8b29136e271411f804d154224fc10481c30fda43243fc80430262001c79d91950406098413681c11b421f442e380f523fd013633087211c9e32b41d6827b009a2e6c37186e50dae39ec05a4007936e2ca419d8301003a010c100804d07a22a8449f8f0b232a00043a48f5f000e37f2026d2171c9e32b413d8da30dca) (q (ReplayFast.packedGroup 2 0x3040e2804712b607740188aa68013001c00680011666004404f800880230014000800d1666002c003820b0006003c2be81dd154600ac3f28813013e07148968041011226e2006c005000e003c008800d03890046002800b000e082c001800f000208742f688710fd200440608aa303ba255c089801a8023) (ReplayFast.packedGroup 1 0x2cc00080030282015c599800300ae000401b40038016001c001800d00120014105800f007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39038 : (runProg 6 (evenMask 217) (s39038,get4 s39038 0) p39038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h32 h64 h76 h80 h84 h96 h99 h104 h108 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s39038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7708 u108 108),(R u1 Z3 1)⟩,⟨Z864,(R (R Z5343 u32 32) u96 96),Z864,Z864⟩,⟨Z1738,Z5994,Z1738,Z1738⟩,⟨(R Z2635 u52 52),Z6812,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨Z1070,(R Z5493 u127 127),Z1070,Z1070⟩,⟨Z1921,Z6170,Z1921,Z1921⟩,⟨Z2833,(R Z6938 u80 80),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4453 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5619 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6338 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7203,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z635,Z5027,Z635,Z635⟩,⟨Z1424,Z5741,Z1424,Z1424⟩,⟨Z2402,(R Z6554 u108 108),Z2402,Z2402⟩,⟨Z3382,(R Z7497 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3670,Z7745,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5375,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1759,Z6036,Z1759,Z1759⟩,⟨(R u116 Z2693 116),Z6840,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨Z1108,(R (R Z5515 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z1973 u104 104),Z6204,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2873 u127 127),Z6982,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z472,(R Z4648 u127 127),Z472,Z472⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5635 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u99 Z2233 99),(R Z6384 u104 104),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7260 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z684,(R Z5221 u127 127),Z684,Z684⟩,⟨Z1495,Z5796,Z1495,Z1495⟩,⟨(R Z2448 u127 127),Z6626,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3441,(R Z7541 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R (R Z7808 u104 104) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5430 u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z6082 u104 104),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2735,Z6884,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4119 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5583 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6248,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7054,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4959,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1347,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1347,Z1347⟩,⟨(R Z2268 u12 12),(R Z6434 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3231,Z7322,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1572,Z5853,Z1572,Z1572⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6713,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3501,Z7591,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1023,Z5457,Z1023,Z1023⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨(R u126 Z2800 126),Z6905,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4364,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5603 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z6300 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2960 121),(R Z7102 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4992,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1381,Z5689,Z1381,Z1381⟩,⟨Z2342,Z6490,Z2342,Z2342⟩,⟨Z3328,(R (R Z7418 u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5293,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1692 65),Z5960,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,(R Z6779 u80 80),Z2556,Z2556⟩,⟨Z3564,(R Z7627 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7724 u104 104),(R u1 Z7 1)⟩,⟨(R u20 Z878 20),(R (R Z5347 u32 32) u96 96),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1743,Z6006,Z1743,Z1743⟩,⟨(R u116 Z2643 116),Z6818,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨Z1075,Z5501,Z1075,Z1075⟩,⟨Z1925,Z6178,Z1925,Z1925⟩,⟨Z2839,Z6950,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4459 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,Z6352,Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z7217,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,Z5040,Z647,Z647⟩,⟨Z1447,Z5759,Z1447,Z1447⟩,⟨Z2417,Z6572,Z2417,Z2417⟩,⟨Z3388,Z7512,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R Z7760 u104 104),(R u65 Z31 65)⟩,⟨Z917,Z5397,Z917,Z917⟩,⟨Z1763,(R Z6044 u80 80),Z1763,Z1763⟩,⟨(R u116 Z2698 116),Z6847,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3868,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R (R Z5519 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1977,(R Z6218 u108 108),Z1977,Z1977⟩,⟨(R Z2877 u127 127),Z6993,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4704,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1322,(R (R Z5639 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2243,Z6398,Z2243,Z2243⟩,⟨(R u126 Z3198 126),Z7266,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z696,(R Z5234 u127 127),Z696,Z696⟩,⟨Z1499,Z5819,Z1499,Z1499⟩,⟨(R Z2452 u127 127),(R Z6660 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3449,(R Z7561 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R Z7834 u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z973 20),(R (R Z5434 u32 32) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1831,Z6092,Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),Z6888,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4221,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R Z5589 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z6260,Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7060,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),Z4971,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,Z5661,Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6448,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7353,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5257 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,(R Z5859 u127 127),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z6725,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,Z7596,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3776,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1038,(R Z5472 u127 127),Z1038,Z1038⟩,⟨Z1894,Z6130,Z1894,Z1894⟩,⟨(R u126 Z2809 126),(R Z6912 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4416,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z6308 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2964 121),Z7137,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z5005,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1389,Z5698,Z1389,Z1389⟩,⟨Z2347,Z6504,Z2347,Z2347⟩,⟨Z3341,(R Z7444 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z817 1),Z5308,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5968,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6789 u80 80) u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3570,(R Z7639 u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,Z7733,(R u1 Z13 1)⟩,⟨Z897,(R (R (R Z5351 u32 32) u96 96) u127 127),Z897,Z897⟩,⟨Z1750,(R Z6014 u108 108),Z1750,Z1750⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6829,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1082,(R Z5507 u127 127),Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z6186,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2850,Z6962,Z2850,Z2850⟩⟩,⟨⟨Z458,(R (R (R Z4468 u32 32) u96 96) u127 127),Z458,Z458⟩,⟨(R u121 Z1276 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z6362,Z2187,Z2187⟩,⟨(R u121 Z3059 121),Z7226,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,(R Z5056 u127 127),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z5772,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z6586 u108 108),Z2426,Z2426⟩,⟨Z3415,Z7519,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R Z7772 u108 108),Z35⟩,⟨(R u20 Z926 20),(R Z5411 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u99 Z1796 99),Z6052,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 Z2706 116),(R Z6858 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,Z5559,Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z6232,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z7001,Z2888,Z2888⟩⟩,⟨⟨Z483,(R (R Z4924 u32 32) u96 96),Z483,Z483⟩,⟨Z1336,(R (R Z5643 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2248,Z6408,Z2248,Z2248⟩,⟨(R u126 Z3206 126),(R (R Z7283 u104 104) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5238 u32 32) u96 96),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1544 126),Z5832,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2461,(R Z6678 u104 104),Z2461,Z2461⟩,⟨Z3456,Z7578,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z981 20),(R (R Z5438 u32 32) u96 96),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6104,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2758,Z6892,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4263 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z5593 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,(R Z6276 u104 104),Z2054,Z2054⟩,⟨(R u121 Z2952 121),(R Z7069 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4983 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1369,(R Z5671 u127 127),Z1369,Z1369⟩,⟨Z2325,Z6460,Z2325,Z2325⟩,⟨Z3318,(R Z7392 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),(R Z5267 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5868 u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2538 121),(R Z6733 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,Z7604,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z5480 u127 127),Z1049,Z1049⟩,⟨Z1899,Z6148,Z1899,Z1899⟩,⟨(R u126 Z2816 126),Z6923,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4431 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R (R Z5611 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z6316 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7147 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z609,Z5010,Z609,Z609⟩,⟨Z1393,(R Z5704 u127 127),Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6524,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,(R (R Z7457 u80 80) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R Z5312 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5976,Z1712,Z1712⟩,⟨(R u116 Z2590 116),Z6798,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3579,Z7689,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7738,(R u1 Z18 1)⟩,⟨Z909,(R Z5362 u127 127),Z909,Z909⟩,⟨Z1755,Z6028,Z1755,Z1755⟩,⟨(R u99 Z2655 99),(R Z6834 u104 104),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z291,Z3840,Z291,Z291⟩,⟨Z1103,(R (R Z5511 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1957,Z6196,Z1957,Z1957⟩,⟨Z2855,Z6972,Z2855,Z2855⟩⟩,⟨⟨(R Z464 u12 12),Z4563,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1282,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1282,Z1282⟩,⟨(R Z2210 u35 35),Z6370,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 Z3090 64),(R Z7252 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z663,Z5204,Z663,Z663⟩,⟨Z1484,Z5784,Z1484,Z1484⟩,⟨Z2432,Z6606,Z2432,Z2432⟩,⟨Z3425,Z7531,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7788 u104 104),(R u1 Z39 1)⟩,⟨Z961,Z5420,Z961,Z961⟩,⟨(R u99 Z1808 99),Z6068,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6875 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4069 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R Z5565 u127 127),Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z6240,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2917 116),(R Z7011 u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z491,(R (R Z4939 u32 32) u96 96),Z491,Z491⟩,⟨Z1340,(R (R Z5647 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2256,Z6418,Z2256,Z2256⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7298 u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5242 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,Z5838,Z1566,Z1566⟩,⟨(R u64 Z2471 64),(R Z6690 u108 108),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3471,(R Z7584 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z87,Z3739,Z87,Z87⟩,⟨(R (R u20 Z992 20) u52 52),(R (R (R Z5442 u32 32) u96 96) u127 127),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1871,(R Z6112 u80 80),Z1871,Z1871⟩,⟨Z2767,(R Z6897 u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z339 7),Z4316,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5597 u32 32) u96 96) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6292,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R (R Z7077 u80 80) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4987 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1375,(R Z5679 u127 127),Z1375,Z1375⟩,⟨Z2332,(R Z6476 u104 104),Z2332,Z2332⟩,⟨Z3322,(R Z7408 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z754 u80 80),(R Z5284 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1605 u127 127),(R Z5872 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6759 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,(R Z7619 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,Z5488,Z1056,Z1056⟩,⟨Z1911,(R Z6156 u108 108),Z1911,Z1911⟩,⟨Z2826,(R Z6932 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4443 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1232 u96 96),(R (R Z5615 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2145,(R (R Z6330 u80 80) u104 104),Z2145,Z2145⟩,⟨(R u57 Z3021 57),(R Z7173 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,Z5015,Z621,Z621⟩,⟨(R u20 Z1403 20),Z5725,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2391 126),Z6546,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,(R (R Z7483 u80 80) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5327 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5984,Z1726,Z1726⟩,⟨(R u116 Z2602 116),Z6807,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3591,Z7696,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R Z7718 u104 104),(R u1 Z4 1)⟩,⟨(R u20 Z866 20),(R (R Z5344 u32 32) u96 96),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1739,Z5996,Z1739,Z1739⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6813 u104 104),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨Z259,Z3806,Z259,Z259⟩,⟨Z1072,Z5496,Z1072,Z1072⟩,⟨Z1922,Z6172,Z1922,Z1922⟩,⟨Z2834,(R (R Z6941 u80 80) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4455 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5620 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6340 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7204,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z641,(R Z5035 u127 127),Z641,Z641⟩,⟨(R u76 Z1430 76),Z5748,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2404,Z6558,Z2404,Z2404⟩,⟨Z3384,Z7502,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,Z7747,(R u65 Z28 65)⟩,⟨(R Z914 u84 84),Z5380,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1760,Z6038,Z1760,Z1760⟩,⟨(R u116 Z2694 116),Z6842,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z296,Z3862,Z296,Z296⟩,⟨Z1109,(R (R Z5516 u32 32) u96 96),Z1109,Z1109⟩,⟨(R Z1974 u104 104),Z6212,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2874,Z6983,Z2874,Z2874⟩⟩,⟨⟨Z476,(R Z4671 u127 127),Z476,Z476⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5636 u32 32) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2234,(R Z6386 u108 108),Z2234,Z2234⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7261 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z685,(R (R Z5222 u32 32) u96 96),Z685,Z685⟩,⟨Z1496,Z5800,Z1496,Z1496⟩,⟨Z2449,Z6628,Z2449,Z2449⟩,⟨Z3443,Z7554,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7809 u104 104),(R u1 Z44 1)⟩,⟨(R Z969 u67 67),(R (R Z5431 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6084 u104 104),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2738,Z6885,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z325 71),(R Z4120 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z5586 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z6252,Z2035,Z2035⟩,⟨(R u57 Z2945 57),Z7055,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4964,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1348,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1348,Z1348⟩,⟨Z2295,(R Z6436 u108 108),Z2295,Z2295⟩,⟨(R Z3237 u61 61),(R Z7327 u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z719 7),Z5248,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u32 32),Z5854,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z6715,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3503,(R Z7592 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3757,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1025,Z5462,Z1025,Z1025⟩,⟨Z1885,Z6122,Z1885,Z1885⟩,⟨(R u126 Z2803 126),Z6906,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4371 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z5604 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z6302 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z7113 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z4995,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1384,Z5691,Z1384,Z1384⟩,⟨Z2344,Z6492,Z2344,Z2344⟩,⟨Z3333,(R (R Z7419 u80 80) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5296,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u65 Z1694 65),Z5962,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6780 u80 80),Z2560,Z2560⟩,⟨Z3566,(R Z7629 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7726 u104 104),(R u1 Z9 1)⟩,⟨(R u20 Z879 20),(R (R Z5348 u32 32) u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1744,Z6008,Z1744,Z1744⟩,⟨(R u116 Z2644 116),Z6819,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z270,Z3824,Z270,Z270⟩,⟨Z1076,(R Z5502 u127 127),Z1076,Z1076⟩,⟨Z1928,Z6180,Z1928,Z1928⟩,⟨Z2842,Z6951,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4463 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u108 108),Z6354,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z3047 121),Z7218,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z649,(R Z5041 u127 127),Z649,Z649⟩,⟨Z1461,(R Z5760 u127 127),Z1461,Z1461⟩,⟨Z2420,Z6580,Z2420,Z2420⟩,⟨Z3390,Z7513,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7762 u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z919 20),Z5401,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1764,Z6046,Z1764,Z1764⟩,⟨(R u116 Z2700 116),(R Z6851 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1115,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R Z6220 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6995,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z480 76),Z4711,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1326,(R (R Z5640 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2244,Z6400,Z2244,Z2244⟩,⟨(R u126 Z3199 126),(R Z7267 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5235 u32 32) u96 96),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1533 126),Z5820,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2453 u127 127),Z6664,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3451,Z7567,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3727,(R Z7836 u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z975 20),(R (R Z5435 u32 32) u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1833,Z6098,Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),Z6889,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4224,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z5590 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,Z6262,Z2047,Z2047⟩,⟨(R u121 Z2949 121),(R Z7063 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4975,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1363,Z5663,Z1363,Z1363⟩,⟨(R (R Z2320 u46 46) u61 61),Z6452,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7357 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),Z5261,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,(R Z5861 u127 127),Z1590,Z1590⟩,⟨(R u57 Z2512 57),(R Z6726 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,Z7597,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3778,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1044,Z5474,Z1044,Z1044⟩,⟨Z1895,Z6134,Z1895,Z1895⟩,⟨(R u126 Z2812 126),Z6918,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4421 u32 32) u96 96),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u20 Z1195 20),(R (R Z5608 u32 32) u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2123 121),(R Z6310 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7140 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z5006,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1390,Z5700,Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6512,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R (R Z7449 u80 80) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z823 1),(R Z5309 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5970 u80 80),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6793,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3572,(R Z7647 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7735,(R u1 Z15 1)⟩,⟨Z899,Z5353,Z899,Z899⟩,⟨Z1752,Z6018,Z1752,Z1752⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6830,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨Z286,Z3833,Z286,Z286⟩,⟨Z1088,(R Z5508 u127 127),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z6188,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2851,Z6963,Z2851,Z2851⟩⟩,⟨⟨Z459,Z4469,Z459,Z459⟩,⟨(R u121 Z1277 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u108 108),Z6364,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z3060 121),Z7227,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z653,(R (R Z5195 u32 32) u96 96),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),Z5777,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2427,(R Z6588 u108 108),Z2427,Z2427⟩,⟨Z3417,Z7521,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,Z7775,(R u1 Z36 1)⟩,⟨Z943,Z5413,Z943,Z943⟩,⟨(R u99 Z1799 99),Z6056,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u116 Z2709 116),Z6860,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4056,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,Z5561,Z1123,Z1123⟩,⟨(R u7 Z1993 7),(R Z6234 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2901 u52 52) u54 54),Z7003,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z484,Z4927,Z484,Z484⟩,⟨Z1337,(R (R Z5644 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2250,Z6410,Z2250,Z2250⟩,⟨(R u126 Z3207 126),(R Z7293 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z703,(R (R Z5239 u32 32) u96 96),Z703,Z703⟩,⟨(R u126 Z1545 126),(R Z5834 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u64 Z2462 64),(R Z6680 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3458,Z7579,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z982 20),(R (R Z5439 u32 32) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u99 Z1848 99),Z6106,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2761,Z6893,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4264 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5594 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,(R Z6278 u108 108),Z2055,Z2055⟩,⟨(R u121 Z2953 121),(R Z7072 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,(R (R Z4984 u32 32) u96 96),Z535,Z535⟩,⟨Z1370,Z5672,Z1370,Z1370⟩,⟨Z2326,Z6462,Z2326,Z2326⟩,⟨Z3319,(R Z7398 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),Z5270,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5869,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6743 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7607 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z5481,Z1051,Z1051⟩,⟨Z1902,(R Z6150 u104 104),Z1902,Z1902⟩,⟨(R u126 Z2818 126),Z6924,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4435 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5612 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2131,(R Z6318 u80 80),Z2131,Z2131⟩,⟨Z3018,(R Z7158 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z615,(R Z5011 u127 127),Z615,Z615⟩,⟨Z1394,(R Z5707 u127 127),Z1394,Z1394⟩,⟨(R u126 Z2386 126),Z6532,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,(R Z7458 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5314 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1713,Z5978,Z1713,Z1713⟩,⟨Z2596,(R Z6801 u104 104),Z2596,Z2596⟩,⟨Z3581,Z7691,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7742,(R u65 Z20 65)⟩,⟨Z910,Z5371,Z910,Z910⟩,⟨Z1756,Z6030,Z1756,Z1756⟩,⟨(R u99 Z2656 99),(R Z6835 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨Z1104,(R (R Z5512 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1960,Z6198,Z1960,Z1960⟩,⟨Z2863,Z6974,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z467 76),(R Z4587 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1288,(R (R Z5632 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u99 Z2226 99),Z6378,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7253 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5205,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1485,(R Z5788 u127 127),Z1485,Z1485⟩,⟨Z2434,Z6608,Z2434,Z2434⟩,⟨Z3427,(R Z7534 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7791 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5423,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6070,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z6877 u104 104),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4071 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,(R Z5571 u127 127),Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z6242,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7012 u108 108),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z493,Z4950,Z493,Z493⟩,⟨Z1341,(R (R Z5648 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2259,Z6428,Z2259,Z2259⟩,⟨(R u64 Z3219 64),(R Z7299 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5243 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1568,Z5839,Z1568,Z1568⟩,⟨Z2472,(R Z6692 u108 108),Z2472,Z2472⟩,⟨Z3472,Z7587,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z994 20) u52 52),Z5444,(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1873,Z6114,Z1873,Z1873⟩,⟨Z2769,Z6898,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4317 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5598 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z6294 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4988 u32 32) u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1376,Z5680,Z1376,Z1376⟩,⟨Z2334,(R Z6478 u108 108),Z2334,Z2334⟩,⟨Z3323,(R Z7412 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5288,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6764 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,(R (R Z7623 u104 104) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3792,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,Z5489,Z1058,Z1058⟩,⟨Z1914,Z6160,Z1914,Z1914⟩,⟨Z2827,(R Z6933 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4447 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2151,(R (R Z6332 u80 80) u104 104),Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z7179,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z623,Z5019,Z623,Z623⟩,⟨(R u20 Z1409 20),(R Z5731 u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 Z2393 126),Z6548,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5340 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5988,Z1729,Z1729⟩,⟨Z2611,Z6808,Z2611,Z2611⟩,⟨Z3593,(R Z7701 u108 108),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R Z7719 u108 108),(R u1 Z5 1)⟩,⟨(R u20 Z875 20),(R (R Z5345 u32 32) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1740,Z5998,Z1740,Z1740⟩,⟨(R (R Z2638 u35 35) u52 52),(R Z6814 u108 108),(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩⟩,⟨⟨Z267,Z3808,Z267,Z267⟩,⟨Z1073,(R Z5498 u127 127),Z1073,Z1073⟩,⟨Z1923,(R Z6174 u80 80),Z1923,Z1923⟩,⟨Z2836,(R (R Z6942 u80 80) u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4456 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5621 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,(R Z6346 u80 80),Z2167,Z2167⟩,⟨(R u57 Z3033 57),(R Z7210 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z644,Z5036,Z644,Z644⟩,⟨(R u76 Z1436 76),(R Z5751 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2407,Z6566,Z2407,Z2407⟩,⟨Z3385,Z7503,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7754 u104 104),(R u65 Z29 65)⟩,⟨Z915,Z5383,Z915,Z915⟩,⟨Z1761,Z6040,Z1761,Z1761⟩,⟨(R u116 Z2695 116),(R Z6843 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z297,Z3863,Z297,Z297⟩,⟨Z1110,(R (R Z5517 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1975,(R Z6214 u104 104),Z1975,Z1975⟩,⟨(R Z2875 u127 127),(R Z6988 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4672 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1316,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1316,Z1316⟩,⟨(R u99 Z2235 99),Z6390,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7262,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z686,Z5227,Z686,Z686⟩,⟨Z1497,Z5809,Z1497,Z1497⟩,⟨(R Z2450 u127 127),(R Z6654 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3445,(R (R Z7557 u104 104) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R Z7811 u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z971 20),(R (R Z5432 u32 32) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1818,(R Z6086 u108 108),Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6886 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4195,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z5587 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z6254,Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z7058,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,(R (R Z4966 u32 32) u96 96),Z519,Z519⟩,⟨Z1349,Z5653,Z1349,Z1349⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7328 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),Z5251,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1577 u32 32),(R Z5856 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R Z6716 u80 80),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3505,(R Z7593 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1027,Z5466,Z1027,Z1027⟩,⟨Z1888,Z6124,Z1888,Z1888⟩,⟨(R u126 Z2806 126),Z6909,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4372 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5605 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z6304 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z7123 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5000,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1385,(R Z5692 u127 127),Z1385,Z1385⟩,⟨Z2345,Z6496,Z2345,Z2345⟩,⟨Z3337,(R (R Z7439 u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z811,(R Z5302 u127 127),Z811,Z811⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6782 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3568,Z7633,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R Z7727 u108 108),(R u1 Z11 1)⟩,⟨Z882,(R (R Z5349 u32 32) u96 96),Z882,Z882⟩,⟨Z1746,(R Z6010 u104 104),Z1746,Z1746⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6824 u104 104),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨Z271,Z3825,Z271,Z271⟩,⟨Z1077,Z5503,Z1077,Z1077⟩,⟨Z1931,Z6182,Z1931,Z1931⟩,⟨Z2843,(R Z6955 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z436,(R (R Z4464 u32 32) u96 96),Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u108 108),Z6356,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3048 121),(R Z7222 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z650,Z5045,Z650,Z650⟩,⟨Z1464,Z5766,Z1464,Z1464⟩,⟨Z2423,(R Z6582 u104 104),Z2423,Z2423⟩,⟨Z3412,(R Z7517 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R Z7765 u108 108),(R u65 Z33 65)⟩,⟨(R u20 Z922 20),(R Z5407 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u99 Z1793 99),Z6048,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u116 Z2703 116),(R Z6852 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3880,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1116,(R Z5531 u127 127),Z1116,Z1116⟩,⟨(R u7 Z1986 7),Z6224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2886 64),(R Z6996 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4716,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1328,(R (R Z5641 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2245,Z6402,Z2245,Z2245⟩,⟨(R u126 Z3204 126),(R Z7268 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5236 u32 32) u96 96),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1535 126),Z5821,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,⟨Z3454,Z7568,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R (R Z7843 u104 104) u108 108),(R u65 Z66 65)⟩,⟨(R u20 Z976 20),(R (R Z5436 u32 32) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1836,Z6100,Z1836,Z1836⟩,⟨(R Z2745 u61 61),Z6890,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4248,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5591 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6272,Z2052,Z2052⟩,⟨(R u121 Z2950 121),(R Z7064 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4979 u32 32) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1364,Z5665,Z1364,Z1364⟩,⟨(R Z2321 u61 61),Z6454,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7367,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),Z5263,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,Z5864,Z1591,Z1591⟩,⟨(R u57 Z2518 57),(R Z6727 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z7600 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3780,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1046,Z5477,Z1046,Z1046⟩,⟨Z1897,Z6136,Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6919,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,(R (R Z4427 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1206 u32 32),(R (R Z5609 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),(R Z6312 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7141 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,Z5008,Z599,Z599⟩,⟨Z1391,(R Z5701 u127 127),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z6516 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R Z7453 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z5310,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5972 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6795,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3574,Z7659,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R Z7736 u104 104),(R u1 Z16 1)⟩,⟨Z907,Z5356,Z907,Z907⟩,⟨Z1753,Z6020,Z1753,Z1753⟩,⟨(R u99 Z2651 99),Z6831,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z289,Z3835,Z289,Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5509 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6192,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2852,(R Z6966 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z461 u12 12),Z4485,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5629 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨(R Z3069 u127 127),(R Z7243 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z654,Z5196,Z654,Z654⟩,⟨Z1479,Z5781,Z1479,Z1479⟩,⟨Z2428,Z6592,Z2428,Z2428⟩,⟨Z3422,(R Z7526 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R Z7782 u104 104),(R u1 Z37 1)⟩,⟨Z954,(R Z5416 u127 127),Z954,Z954⟩,⟨(R u99 Z1802 99),Z6060,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6869 u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4060,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,Z5562,Z1124,Z1124⟩,⟨(R u7 Z1997 7),(R Z6236 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,(R Z7004 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z485,Z4935,Z485,Z485⟩,⟨Z1338,(R (R Z5645 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2253,Z6412,Z2253,Z2253⟩,⟨(R u126 Z3208 126),(R Z7294 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5240 u32 32) u96 96),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1546 126),(R Z5836 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,(R Z6686 u104 104),Z2463,Z2463⟩,⟨Z3469,Z7582,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z984 20),(R (R Z5440 u32 32) u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6108,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2764,Z6895,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),(R Z4311 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R Z5595 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2056,(R Z6280 u108 108),Z2056,Z2056⟩,⟨(R u121 Z2954 121),(R Z7073 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z538,(R (R Z4985 u32 32) u96 96),Z538,Z538⟩,⟨Z1372,Z5673,Z1372,Z1372⟩,⟨Z2328,Z6472,Z2328,Z2328⟩,⟨Z3320,(R Z7400 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z749 71),Z5275,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5870 u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z7608 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,Z5486,Z1053,Z1053⟩,⟨Z1903,(R Z6152 u104 104),Z1903,Z1903⟩,⟨Z2821,(R Z6927 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4439 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5613 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2136,(R Z6326 u80 80),Z2136,Z2136⟩,⟨(R u57 Z3019 57),(R (R Z7163 u104 104) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z618,Z5012,Z618,Z618⟩,⟨(R u20 Z1396 20),Z5715,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u126 Z2388 126),Z6536,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R (R Z7463 u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),Z5325,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5980,Z1723,Z1723⟩,⟨(R u116 Z2598 116),(R Z6802 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3583,(R Z7692 u104 104),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R Z7743 u104 104),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R Z5372 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1757,Z6032,Z1757,Z1757⟩,⟨(R u99 Z2658 99),Z6838,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z293,Z3858,Z293,Z293⟩,⟨Z1105,(R (R Z5513 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z1971 u104 104),Z6200,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2864,Z6976,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z469 76),Z4624,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5633 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u99 Z2230 99),Z6380,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u116 Z3106 116),Z7256,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5207 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,Z5794,Z1487,Z1487⟩,⟨Z2438,(R Z6610 u104 104),Z2438,Z2438⟩,⟨Z3428,(R Z7535 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R Z7803 u104 104),(R u1 Z41 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5427,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6078,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6878 u108 108),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4100,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R Z5576 u127 127),Z1128,Z1128⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6244,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2939 57),(R Z7031 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4953 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1342,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1342,Z1342⟩,⟨(R Z2264 u12 12),(R Z6430 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 Z3220 64),(R (R Z7302 u80 80) u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5244 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1569,Z5841,Z1569,Z1569⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6700 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3475,Z7588,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z995 20) u52 52),Z5447,(R (R u20 Z995 20) u52 52),(R (R u20 Z995 20) u52 52)⟩,⟨Z1876,Z6116,Z1876,Z1876⟩,⟨Z2770,Z6900,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4319 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5599 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z6296 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R Z7090 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4989 u32 32) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1377,Z5683,Z1377,Z1377⟩,⟨Z2336,(R Z6480 u108 108),Z2336,Z2336⟩,⟨Z3324,(R Z7413 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z780 u12 12),(R Z5291 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),Z5956,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z6774 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,(R Z7624 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3801,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,Z5491,Z1064,Z1064⟩,⟨Z1919,Z6166,Z1919,Z1919⟩,⟨Z2828,(R Z6936 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4448 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6334 u80 80) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7185,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z625,(R Z5020 u127 127),Z625,Z625⟩,⟨(R (R Z1417 u12 12) u32 32),Z5734,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u126 Z2394 126),(R Z6550 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,Z7491,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5341 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5990,Z1734,Z1734⟩,⟨Z2613,Z6809,Z2613,Z2613⟩,⟨Z3594,Z7704,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R (R Z7723 u104 104) u108 108),(R u1 Z6 1)⟩,⟨(R u20 Z877 20),(R (R Z5346 u32 32) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1741,Z6000,Z1741,Z1741⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6817,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨Z268,Z3818,Z268,Z268⟩,⟨Z1074,Z5500,Z1074,Z1074⟩,⟨Z1924,(R Z6176 u80 80),Z1924,Z1924⟩,⟨Z2837,Z6949,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4457 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R Z5622 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,(R Z6348 u80 80),Z2171,Z2171⟩,⟨(R u57 Z3034 57),Z7216,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z646,Z5039,Z646,Z646⟩,⟨(R (R Z1442 u84 84) u96 96),Z5754,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2413,Z6568,Z2413,Z2413⟩,⟨Z3386,(R Z7508 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7759 u104 104) u108 108),(R u65 Z30 65)⟩,⟨(R Z916 u84 84),Z5388,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1762,(R Z6042 u80 80),Z1762,Z1762⟩,⟨(R u116 Z2697 116),(R Z6844 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z298,Z3866,Z298,Z298⟩,⟨Z1113,(R (R Z5518 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z1976 u104 104),(R Z6216 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2876 u127 127),Z6992,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z478 76),Z4683,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1317,(R (R Z5638 u32 32) u96 96),Z1317,Z1317⟩,⟨(R Z2238 u108 108),Z6392,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3197 126),Z7264,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z695,Z5231,Z695,Z695⟩,⟨Z1498,(R Z5816 u127 127),Z1498,Z1498⟩,⟨(R Z2451 u127 127),(R Z6656 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3446,(R Z7558 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R Z7812 u108 108),(R u65 Z63 65)⟩,⟨(R u20 Z972 20),(R (R Z5433 u32 32) u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1829,Z6090,Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6887,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4203 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z5588 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,Z6258,Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7059,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4968,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1355,Z5655,Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),Z6446,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7349 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),Z5256,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u32 32),Z5857,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2507,Z6723,Z2507,Z2507⟩,⟨Z3509,Z7594,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3775,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1032,Z5471,Z1032,Z1032⟩,⟨Z1893,Z6128,Z1893,Z1893⟩,⟨(R u126 Z2807 126),Z6911,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4405,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5606 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z6306 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R Z7132 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5001 u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1388,Z5696,Z1388,Z1388⟩,⟨Z2346,Z6500,Z2346,Z2346⟩,⟨Z3339,(R (R Z7440 u80 80) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5966,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6788 u80 80) u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3569,Z7634,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7729 u108 108),(R u1 Z12 1)⟩,⟨Z895,(R (R Z5350 u32 32) u96 96),Z895,Z895⟩,⟨Z1749,(R Z6012 u104 104),Z1749,Z1749⟩,⟨(R u116 Z2646 116),(R Z6825 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z273,Z3827,Z273,Z273⟩,⟨Z1079,(R Z5505 u127 127),Z1079,Z1079⟩,⟨Z1937,Z6184,Z1937,Z1937⟩,⟨Z2848,Z6961,Z2848,Z2848⟩⟩,⟨⟨Z440,(R (R (R Z4467 u32 32) u96 96) u127 127),Z440,Z440⟩,⟨(R u121 Z1274 121),(R (R Z5626 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2186 u108 108),Z6360,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z3058 121),(R Z7223 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z651,(R Z5053 u127 127),Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),Z5768,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,(R Z6584 u104 104),Z2425,Z2425⟩,⟨Z3413,(R Z7518 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3691,(R Z7771 u104 104),(R (R u65 Z34 65) u67 67)⟩,⟨(R u20 Z924 20),Z5409,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u99 Z1794 99),Z6050,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u116 Z2704 116),Z6857,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,Z5551,Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z6230,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z2887 64),(R Z6997 u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4732 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1331,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1331,Z1331⟩,⟨Z2247,Z6404,Z2247,Z2247⟩,⟨(R u126 Z3205 126),(R Z7278 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5237 u32 32) u96 96),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1536 126),(R Z5822 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,(R (R Z6674 u104 104) u108 108),Z2459,Z2459⟩,⟨Z3455,(R Z7573 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R (R Z7845 u104 104) u108 108),(R u65 Z67 65)⟩,⟨(R u20 Z978 20),(R (R Z5437 u32 32) u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6102,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨Z2757,Z6891,Z2757,Z2757⟩⟩,⟨⟨Z334,(R Z4252 u127 127),Z334,Z334⟩,⟨(R u7 Z1146 7),(R (R Z5592 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R Z6274 u104 104),Z2053,Z2053⟩,⟨(R u121 Z2951 121),(R Z7068 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4982 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1368,Z5670,Z1368,Z1368⟩,⟨Z2323,Z6456,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7372 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),Z5264,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u96 96),Z5866,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2535 121),Z6732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z7601 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3782,Z194,Z194⟩,⟨Z1047,Z5479,Z1047,Z1047⟩,⟨Z1898,Z6138,Z1898,Z1898⟩,⟨(R u126 Z2815 126),Z6922,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4429 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R (R Z5610 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z6314 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7146,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z606,Z5009,Z606,Z606⟩,⟨Z1392,Z5703,Z1392,Z1392⟩,⟨(R u126 Z2382 126),(R Z6520 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,(R (R Z7456 u80 80) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R Z5311 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5974,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2589 116),Z6796,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3577,Z7688,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R Z7737 u108 108),(R u1 Z17 1)⟩,⟨Z908,Z5361,Z908,Z908⟩,⟨Z1754,Z6026,Z1754,Z1754⟩,⟨Z2652,Z6833,Z2652,Z2652⟩⟩,⟨⟨Z290,Z3837,Z290,Z290⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5510 u32 32) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1955,Z6194,Z1955,Z1955⟩,⟨Z2854,(R Z6967 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R Z462 u12 12),Z4487,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6368,Z2196,Z2196⟩,⟨Z3071,Z7248,Z3071,Z3071⟩⟩,⟨⟨Z657,Z5201,Z657,Z657⟩,⟨Z1481,(R Z5782 u127 127),Z1481,Z1481⟩,⟨Z2429,Z6600,Z2429,Z2429⟩,⟨Z3424,(R Z7527 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R (R Z7787 u104 104) u108 108),(R u1 Z38 1)⟩,⟨Z958,(R (R Z5418 u32 32) u96 96),Z958,Z958⟩,⟨(R u99 Z1805 99),Z6062,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R (R Z6874 u104 104) u108 108),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4064,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,Z5563,Z1125,Z1125⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6238,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u116 Z2911 116),(R Z7005 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z486,(R Z4936 u127 127),Z486,Z486⟩,⟨Z1339,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1339,Z1339⟩,⟨Z2254,Z6416,Z2254,Z2254⟩,⟨(R u126 Z3209 126),(R Z7297 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z705,(R (R Z5241 u32 32) u96 96),Z705,Z705⟩,⟨Z1553,(R Z5837 u127 127),Z1553,Z1553⟩,⟨(R u64 Z2464 64),(R Z6688 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3470,(R Z7583 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z987 20),(R (R Z5441 u32 32) u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u116 Z1860 116),(R Z6110 u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2766,(R Z6896 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z338 7),Z4313,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R Z5596 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z7074 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4986 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1373,Z5678,Z1373,Z1373⟩,⟨Z2330,(R Z6474 u104 104),Z2330,Z2330⟩,⟨Z3321,(R (R Z7406 u80 80) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z751 71),(R Z5276 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5871 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2544 121),Z6753,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3525,(R Z7618 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5487 u127 127),Z1054,Z1054⟩,⟨Z1905,(R Z6154 u108 108),Z1905,Z1905⟩,⟨Z2825,(R Z6928 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4441 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1231 u84 84),(R (R Z5614 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2138,(R Z6328 u80 80),Z2138,Z2138⟩,⟨(R u57 Z3020 57),(R Z7166 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,Z5014,Z620,Z620⟩,⟨Z1398,Z5722,Z1398,Z1398⟩,⟨(R u126 Z2390 126),Z6538,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,(R (R Z7464 u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R Z5326 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5982,Z1724,Z1724⟩,⟨(R u116 Z2599 116),Z6806,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3589,(R Z7693 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7744 u108 108),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),Z5373,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1758,Z6034,Z1758,Z1758⟩,⟨(R u99 Z2659 99),Z6839,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨Z1106,(R (R Z5514 u32 32) u96 96),Z1106,Z1106⟩,⟨(R Z1972 u104 104),Z6202,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2872 u127 127),(R Z6978 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4647 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5634 u32 32) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u99 Z2232 99),(R Z6382 u104 104),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7257,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z683,(R (R Z5209 u32 32) u96 96),Z683,Z683⟩,⟨Z1490,(R Z5795 u127 127),Z1490,Z1490⟩,⟨Z2440,(R Z6614 u108 108),Z2440,Z2440⟩,⟨Z3430,Z7540,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R Z7804 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5429,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6080,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2719,(R Z6880 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4116,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5579,Z1129,Z1129⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6246,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2940 57),(R Z7048 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4955,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1346,(R (R Z5650 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2267 u12 12),(R Z6432 u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 Z3221 64),(R (R Z7303 u80 80) u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5245 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1571,(R Z5846 u127 127),Z1571,Z1571⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6708,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3498,Z7589,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z996 20) u52 52),Z5452,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1877,Z6118,Z1877,Z1877⟩,⟨Z2771,Z6903,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4320 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5601 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z6298 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2959 121),Z7097,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1379,(R Z5686 u127 127),Z1379,Z1379⟩,⟨Z2339,Z6484,Z2339,Z2339⟩,⟨Z3326,(R Z7414 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z782 u32 32),Z5292,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5958,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2551 121),(R Z6775 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,(R Z7626 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3803,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,Z5492,Z1067,Z1067⟩,⟨Z1920,Z6168,Z1920,Z1920⟩,⟨Z2830,(R Z6937 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4451 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5618 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6336 u80 80) u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z7193 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z631,Z5022,Z631,Z631⟩,⟨(R u76 Z1423 76),Z5735,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2401,(R Z6552 u104 104),Z2401,Z2401⟩,⟨Z3380,(R Z7496 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z859,(R (R Z5342 u32 32) u96 96),Z859,Z859⟩,⟨Z1735,Z5992,Z1735,Z1735⟩,⟨(R (R Z2634 u35 35) u52 52),Z6810,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3595,(R Z7707 u104 104),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39038 ok39038)
