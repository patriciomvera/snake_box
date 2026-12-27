import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s35178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 57349) (lf 57349)) (node (lf 4228128799) (lf 7084324429206577840156) (lf 4228128799) (lf 4228128799)) (node (lf 12953575613) (lf 8634112172065223917654) (lf 12953575613) (lf 12953575613)) (node (lf 122610379350171) (lf 7674728328156437577760) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 106507) (lf 3473755) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 1053936877919010860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 6272640657369000624136) (lf 48933703852101) (lf 48933703852101)) (node (lf 15637979301) (lf 999913472794427448) (lf 15637979301) (lf 15637979301))) (node (node (lf 1187981) (lf 1116987274916986924) (lf 1187981) (lf 1187981)) (node (lf 3154468903) (lf 9150449851752004452406) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 6272586616372495335436) (lf 6376005711) (lf 6376005711)) (lf 62129856929895)) (node (node (lf 10134659209) (lf 9328918600) (lf 10134659209) (lf 10134659209)) (node (lf 105015642742935) (lf 981890279399964736) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 7969885233938512265236) (lf 117112149942421) (lf 117112149942421)) (lf 3350935))) (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 7527109337371195686940) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1053968764158951526) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 8560145024297365651492) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479126669) (lf 3539303) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046733833) (lf 7527136372163099492404) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 882780298319167496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608643271) (lf 8191291225207982391364) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10403094675) (lf 98965375549492) (lf 10403094675) (lf 10403094675)) (node (lf 12953444525) (lf 981884781841825846) (lf 12953444525) (lf 12953444525)) (node (lf 16040714439) (lf 8560027917512914272268) (lf 16040714439) (lf 16040714439)) (lf 7584211025)) (node (node (lf 50031738740763) (lf 981901273039798283) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 117654187327560) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232641372183) (lf 8560145016600784257046) (lf 52232641372183) (lf 52232641372183)) (lf 3211535))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 7231790284410349322248) (lf 14295802051) (lf 14295802051)) (node (lf 1004422578034032798) (lf 7674728331454972461094) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 253963) (lf 3506547) (lf 253963) (lf 253963)) (node (lf 129204227498147) (lf 8486421107193269551156) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 8560172030501967134728) (lf 44535388921925) (lf 44535388921925)) (lf 8121032807)) (node (node (lf 10182981059645553156100) (lf 100064887177270) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12148170915) (lf 8043699252721969889338) (lf 12148170915) (lf 12148170915)) (node (lf 114912791199888) (lf 8560145011103226118156) (lf 114912791199888) (lf 114912791199888)) (lf 7986798679)) (node (node (lf 8043618172539877081226) (lf 1117010364661170262) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559221) (lf 954875278705459276) (lf 12953559221) (lf 12953559221)) (node (lf 999917878962176150) (lf 7231871359099246788634) (lf 999917878962176150) (lf 999917878962176150)) (lf 3162395))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 6125039683181291503624) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 1044939574134423608) (lf 1892579) (lf 1892579))) (node (node (lf 1302663) (lf 864776894657298443) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 98963563479092) (lf 11611234469) (lf 11611234469)) (node (lf 130305886871693) (lf 6124985642184786214924) (lf 130305886871693) (lf 130305886871693)) (lf 131407411962059)) (node (node (lf 47832447049751) (lf 954868679756480523) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 1116994970223247418) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602707) (lf 720657307998093332) (lf 14698602707) (lf 14698602707)) (lf 15973728446)) (node (node (lf 103914386186381) (lf 136347495694347) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 9150548947436481200212) (lf 106115691405487) (lf 106115691405487)) (node (lf 12691900403601495457864) (lf 999883785980280858) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3227943)))) (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 810733699665920028) (lf 6375596059) (lf 6375596059)) (node (lf 106115624304800) (lf 1053962166686449754) (lf 106115624304800) (lf 106115624304800)) (node (lf 122610245066907) (lf 7231871364596804927524) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1155211) (lf 3211615) (lf 1155211) (lf 1155211)) (node (lf 1035923583015338118) (lf 1116987273641852972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 7305658325498614562824) (lf 48933166948361) (lf 48933166948361)) (node (lf 127558517031076) (lf 1071975465952673848) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 14026940553) (lf 98965106786356) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 100063074910262) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 7453178237092054122508) (lf 7449731147) (lf 7449731147)) (lf 13503521126143666995278)) (node (node (lf 14563860617) (lf 7516782603) (lf 14563860617) (lf 14563860617)) (node (lf 104465886920854) (lf 1035933474928508992) (lf 104465886920854) (lf 104465886920854)) (node (lf 121510330671253) (lf 693636809745448982) (lf 121510330671253) (lf 121510330671253)) (lf 3178761))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 53330676293661) (lf 864776896805077020) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 855775192826708006) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112711552835717) (lf 3457387) (lf 112711552835717) (lf 112711552835717)) (node (lf 1333122668064702472) (lf 864790090944610356) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 129206375243971) (lf 972852292208754696) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608413863) (lf 8191291226307494019142) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 100064618414134) (lf 12013723795) (lf 12013723795)) (node (lf 11678351504) (lf 1116992771199860790) (lf 11678351504) (lf 11678351504)) (node (lf 53331750412361) (lf 8560036924712169029644) (lf 53331750412361) (lf 53331750412361)) (lf 974899)) (node (node (lf 85232590957989897410068490) (lf 116555749425163) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 119854284357704) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511405016791359471638) (lf 8191291199919214952470) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326223))) (node (node (node (lf 2483200005) (lf 3440973) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 981870487116922908) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 6124994647185017716744) (lf 14295801989) (lf 14295801989)) (node (lf 53332689952801) (lf 8560181054193896308774) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 954862083492184116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 8560181037701221892104) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121032777)) (node (node (lf 99516339626131) (lf 102263641669690) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 7896161328929044070458) (lf 12282388627) (lf 12282388627)) (node (lf 14027423888) (lf 8191291194421656813580) (lf 14027423888) (lf 14027423888)) (lf 13872496543862660726840)) (node (node (lf 15944730714125) (lf 119854284357643) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 981896875395989580) (lf 12685058205) (lf 12685058205)) (node (lf 1777753) (lf 7231889373497756303386) (lf 1777753) (lf 1777753)) (lf 3326235))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 3557072901) (lf 954857684640268332) (lf 3557072901) (lf 3557072901)) (node (lf 1035945575865442438) (lf 7674566185375712411656) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772475619) (lf 999906875724562488) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695903) (lf 85768349646859) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 1053941276368257076) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 7231790286609372577804) (lf 130306155323533) (lf 130306155323533)) (lf 1071986469458690250)) (node (node (lf 10256777044239291965446) (lf 105559559241739) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 846776247694688404) (lf 105560633049152) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569875) (lf 8560027921910960783380) (lf 14698569875) (lf 14698569875)) (lf 991297)) (node (node (lf 121506840682637) (lf 126453166243942) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575607) (lf 1053958868151566420) (lf 12953575607) (lf 12953575607)) (node (lf 14564384981) (lf 6125057710773940551712) (lf 14564384981) (lf 14564384981)) (lf 3162411)))) (node (node (node (node (lf 548875) (lf 3473723) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 810733701276532764) (lf 10805829787) (lf 10805829787)) (node (lf 6644342851) (lf 1053962167089184858) (lf 6644342851) (lf 6644342851)) (node (lf 999920078253867162) (lf 8191102056431446442020) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1155085) (lf 3342687) (lf 1155085) (lf 1155085)) (node (lf 3825524773) (lf 819754094670823476) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874249) (lf 8191102041038283653128) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 7674728344649111994430) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 963869282075574283) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 954863183003811894) (lf 1564847) (lf 1564847)) (node (lf 14027448523) (lf 6125039685380314759180) (lf 14027448523) (lf 14027448523)) (lf 131407411994831)) (node (node (lf 87970997764232) (lf 112159514951756) (lf 87970997764232) (lf 87970997764232)) (node (lf 66524279136309) (lf 954875276826345544) (lf 66524279136309) (lf 66524279136309)) (node (lf 990909030104334484) (lf 747680005273993238) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 10805829789) (lf 85768350007324) (lf 10805829789) (lf 10805829789)) (node (lf 46734143692805) (lf 630578718380752904) (lf 46734143692805) (lf 46734143692805)) (node (lf 12913153249393756454942) (lf 936839987327336486) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 7527046280383705464964) (lf 3309935) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 918833285130944564) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 7231979435594699227144) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407143297191) (lf 8560226109981379395658) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 963870384875814966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 864793389479493690) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 7453250294686092181516) (lf 62128917192781) (lf 62128917192781)) (lf 1666396739890462770)) (node (node (lf 120407060603027) (lf 981902375571374166) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221098) (lf 136347495694408) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610110881991) (lf 720660606532976666) (lf 122610110881991) (lf 122610110881991)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 85769423945756) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 7674521149379438624776) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510223393) (lf 8560226090190170095654) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187979) (lf 3416479) (lf 1187979) (lf 1187979)) (node (lf 8633913991695749628042) (lf 963869283820683316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 8560226073697495678984) (lf 114912724082885) (lf 114912724082885)) (lf 61030076604459)) (node (node (lf 14295474325) (lf 963872580610506763) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 963872582355566650) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 6125012668180596998164) (lf 6107619411) (lf 6107619411)) (lf 1941725)) (node (node (lf 1279039888305635340) (lf 126452897726560) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 112157703012428) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287348809) (lf 7969759136447480545306) (lf 53332287348809) (lf 53332287348809)) (lf 3490077))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 12148121765) (lf 1116987273641525292) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 738665109437841416) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772442787) (lf 936857579513495608) (lf 15772442787) (lf 15772442787))) (node (node (lf 1140957193) (lf 1116978477548142603) (lf 1140957193) (lf 1140957193)) (node (lf 11611185293) (lf 7527109351664846848054) (lf 11611185293) (lf 11611185293)) (node (lf 8117504253868195217548) (lf 7969660049559096819724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1071985919098699946)) (node (node (lf 12282224791) (lf 112159246352456) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930775) (lf 9150503900445091135552) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522516036) (lf 8560036929110215540756) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162371)) (node (node (lf 8117288054694580748428) (lf 128652189499498) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325111) (lf 1035944470044786772) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 7674593220167616217120) (lf 1794139) (lf 1794139)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 819740900531290140) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1117019159478976608) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 855774093315080228) (lf 14832853205) (lf 14832853205))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046897703) (lf 837768493180338228) (lf 7046897703) (lf 7046897703)) (node (lf 58829979623499) (lf 7305676339897124077576) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798886) (lf 8191246189211708604484) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570207763) (lf 98965375418420) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 8634040096878999814198) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 7305631306099873546252) (lf 13893198023) (lf 13893198023)) (lf 16040911055)) (node (node (lf 118757994446984) (lf 1117004865827602443) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120639541) (lf 963886874261880904) (lf 8120639541) (lf 8120639541)) (node (lf 52232775721031) (lf 936831191234314262) (lf 52232775721031) (lf 52232775721031)) (lf 3260685))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 12953329821) (lf 918820093407363100) (lf 12953329821) (lf 12953329821)) (node (lf 11953868503918561476612) (lf 8559919828922833928200) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967070927) (lf 1071947978161717286) (lf 14967070927) (lf 14967070927))) (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 90068884532267569981440010) (lf 98963563282484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 7305793433487435923464) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1071983720075411622)) (node (node (lf 46732801187861) (lf 100062001020939) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 102261024423994) (lf 3557187603) (lf 3557187603)) (node (lf 101553901283135817486237712) (lf 891789696731381772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 15168323762)) (node (node (lf 6862900449933387776138) (lf 117657073090646) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 128650377510984) (lf 12953559227) (lf 12953559227)) (node (lf 122609976631447) (lf 6125057707475405668378) (lf 122609976631447) (lf 122609976631447)) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (node (lf 15235080355) (lf 9150638988642703196188) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 693629113164054536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024067) (lf 936842186350592042) (lf 6913024067) (lf 6913024067))) (node (node (lf 1695889) (lf 112159246352395) (lf 1695889) (lf 1695889)) (node (lf 164929764409380) (lf 981883682330198068) (lf 164929764409380) (lf 164929764409380)) (node (lf 121509793849541) (lf 5534689831825006821388) (lf 121509793849541) (lf 121509793849541)) (lf 1630361895557480490)) (node (node (lf 99516339626117) (lf 102263910432826) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 102262098362426) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430150867) (lf 7305604288900155785236) (lf 14430150867) (lf 14430150867)) (lf 16040845503)) (node (node (lf 103914654638235) (lf 9060614240) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893935505438) (lf 1053954470507790412) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526963769429) (lf 891797393312776218) (lf 66526963769429) (lf 66526963769429)) (lf 3244321))) (node (node (node (lf 4899086345) (lf 3277145) (lf 4899086345) (lf 4899086345)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 7674584199774221926408) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906660549) (lf 936859778536783928) (lf 15906660549) (lf 15906660549))) (node (node (lf 5435957257) (lf 918828887084204043) (lf 5435957257) (lf 5435957257)) (node (lf 103915460010125) (lf 837769593765707830) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 6272568601973985820684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941709)) (node (node (lf 118208171532435) (lf 117656804573256) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 963875879816708160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522401300) (lf 8560145015501272629268) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260675)) (node (node (lf 8117414157133615890572) (lf 136347495825419) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292319) (lf 981902374027870294) (lf 12819292319) (lf 12819292319)) (node (lf 1558297154224209946) (lf 936836688792453152) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375413))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 90117) (lf 90117)) (node (lf 6375612447) (lf 774704904257503260) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421857) (lf 1053959968065929302) (lf 106115691421857) (lf 106115691421857)) (node (lf 121510733439179) (lf 7674737335355692335136) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 221195) (lf 3490139) (lf 221195) (lf 221195)) (node (lf 100617059360931) (lf 94565516967980) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729796874309) (lf 747672308692598792) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906414757) (lf 1044949469739221048) (lf 15906414757) (lf 15906414757))) (node (node (lf 14026940557) (lf 819754097288069172) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 954863182198407222) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 693631312187310092) (lf 7449747535) (lf 7449747535)) (lf 62129856929839)) (node (node (lf 14563860629) (lf 126452897726536) (lf 14563860629) (lf 14563860629)) (node (lf 104465887019174) (lf 1053947873035288640) (lf 104465887019174) (lf 104465887019174)) (node (lf 121510599237829) (lf 7674755343157132083220) (lf 121510599237829) (lf 121510599237829)) (lf 3482023))) (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 837755299040804892) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1117019159479058534) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 8560262117887677497380) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552868493) (lf 3359083) (lf 112711552868493) (lf 112711552868493)) (node (lf 7046897673) (lf 7822284277342989189172) (lf 7046897673) (lf 7046897673)) (node (lf 113813212455107) (lf 891787497708126216) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608643239) (lf 8560226106682844512324) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 12013707411) (lf 1116991671687872523) (lf 12013707411) (lf 12013707411)) (node (lf 12953428113) (lf 1035927976699232310) (lf 12953428113) (lf 12953428113)) (node (lf 16040845519) (lf 747674507715854348) (lf 16040845519) (lf 16040845519)) (lf 1657386792662138960)) (node (node (lf 50031738707987) (lf 116557293027412) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 117655261069384) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 65426780905495) (lf 7305793441184017317910) (lf 65426780905495) (lf 65426780905495)) (lf 3244303))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 963856088607408156) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 7305577260705321746440) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018385) (lf 7674737338654227218470) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385035) (lf 3252619) (lf 385035) (lf 385035)) (node (lf 129205167038635) (lf 918833287546896436) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 7674737322161552801800) (lf 44535388921869) (lf 44535388921869)) (lf 7047274569)) (node (node (lf 10537312403) (lf 1116992771199516683) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 918836585008037946) (lf 12148170899) (lf 12148170899)) (node (lf 114912791199888) (lf 7453376395475658784780) (lf 114912791199888) (lf 114912791199888)) (lf 7986798647)) (node (node (lf 1286173) (lf 119855827910746) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 9150539935839179931724) (lf 12953559213) (lf 12953559213)) (node (lf 972895731106496662) (lf 7674593216869081333786) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 3557072931) (lf 819749696624312364) (lf 3557072931) (lf 3557072931)) (node (lf 963883583311200390) (lf 720650710928326664) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925347) (lf 891820483057057848) (lf 1925347) (lf 1925347))) (node (node (lf 1433735) (lf 85770967253020) (lf 1433735) (lf 1433735)) (node (lf 11611234445) (lf 1116991671688233012) (lf 11611234445) (lf 11611234445)) (node (lf 121510062301381) (lf 6272559594774731063308) (lf 121510062301381) (lf 121510062301381)) (lf 131407411962027)) (node (node (lf 10256632915856606773254) (lf 963875879145439243) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103366241173668) (lf 954868679756546112) (lf 103366241173668) (lf 103366241173668)) (node (lf 14430134467) (lf 7231844334202947633172) (lf 14430134467) (lf 14430134467)) (lf 15973728446)) (node (node (lf 121506572230797) (lf 136348770959456) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405471) (lf 981901273442500692) (lf 106115691405471) (lf 106115691405471)) (node (lf 12691900407449987498056) (lf 1044919782925074458) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3260711)))) (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 4228112407) (lf 7527082315773431414812) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 119854284406874) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 7305658340891777351716) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1269899) (lf 3244383) (lf 1269899) (lf 1269899)) (node (lf 1035927981061849222) (lf 7084369478396991160372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 7453232278088559411208) (lf 57729259970569) (lf 57729259970569)) (node (lf 129757540286628) (lf 1044957166320730168) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1319057) (lf 98960878764043) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 1116992771199664182) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 7674539165976971395084) (lf 6375989319) (lf 6375989319)) (lf 13503521126143666798638)) (node (node (lf 14563942549) (lf 9329049672) (lf 14563942549) (lf 14563942549)) (node (lf 855784546461073558) (lf 9150620994035402981440) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 990910679573217476) (lf 7674566193072293806102) (lf 990910679573217476) (lf 990910679573217476)) (lf 3211529))) (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 10625612834976808796176) (lf 864776897878818844) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 42336097181763) (lf 5903588682303826657288) (lf 42336097181763) (lf 42336097181763)) (node (lf 52232909938767) (lf 882796790993584166) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552966797) (lf 3506539) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 8486367063997741006900) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 999873890375630856) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143526599) (lf 8560226107782356140102) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 918834388602028086) (lf 14161207443) (lf 14161207443)) (node (lf 105564794618000) (lf 1035927977370370102) (lf 105564794618000) (lf 105564794618000)) (node (lf 62128917192783) (lf 765688906225369100) (lf 62128917192783) (lf 62128917192783)) (lf 811091)) (node (node (lf 102815008792731) (lf 116557561593940) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 126450683084872) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110882003) (lf 6051252716781923729434) (lf 122610110882003) (lf 122610110882003)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 6644129827) (lf 981870488190664732) (lf 6644129827) (lf 6644129827)) (node (lf 954875284410613892) (lf 675614714654539784) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6510338081) (lf 8560199068592405823526) (lf 6510338081) (lf 6510338081))) (node (node (lf 647199) (lf 3539321) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 954862084565925940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 8560199052099731406856) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712016103)) (node (node (lf 117108525670547) (lf 102259413696523) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 954865382027067450) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 8560226075896518934540) (lf 1728595) (lf 1728595)) (lf 2040040)) (node (node (lf 18143888187405) (lf 119856096477274) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 981896876469731404) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348821) (lf 7305676349792728727578) (lf 53332287348821) (lf 53332287348821)) (lf 3375389))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 94564443029548) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 8560009900915381501960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 1044942872669356088) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 85771235885084) (lf 1695919) (lf 1695919)) (node (lf 103915460059277) (lf 9150639001836842729524) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 7305577262904345001996) (lf 121509793800333) (lf 121509793800333)) (lf 1071986469458690218)) (node (node (lf 84023517546408279781031942) (lf 105560632983563) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366241058964) (lf 1116998268757803072) (lf 103366241058964) (lf 103366241058964)) (node (lf 8043744303020015894674) (lf 747678905762365460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 925793)) (node (node (lf 103914386137229) (lf 1117019160754192486) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 116555749523540) (lf 12953575599) (lf 12953575599)) (node (lf 16711885015) (lf 8560027928508030550048) (lf 16711885015) (lf 16711885015)) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3506491) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 810733702350274588) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1117012562409291866) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 8560036937906308562980) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 2617548809) (lf 819754095744565300) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745161) (lf 8560036922513145774088) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808365639) (lf 7674737351848366751806) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1543675923) (lf 981883680853491723) (lf 1543675923) (lf 1543675923)) (node (lf 1958063) (lf 954863184077553718) (lf 1958063) (lf 1958063)) (node (lf 14027448519) (lf 6272613637970259607564) (lf 14027448519) (lf 14027448519)) (lf 131407411994799)) (node (node (lf 972865490509791368) (lf 1053954470104891403) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362543159) (lf 981896874993221704) (lf 4362543159) (lf 4362543159)) (node (lf 990910679573102740) (lf 7674593214670058078230) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 85769423749148) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 7231754255613330292744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913153249393488019486) (lf 972868784883171366) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 7527046286980976582794) (lf 3342703) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831894059) (lf 954862082686779444) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768067) (lf 7305766411889671651336) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071984270166999238) (lf 8560262142076933308496) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1220629) (lf 981884780365135883) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 918836583665827898) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 7674611223571009454092) (lf 62128917192777) (lf 62128917192777)) (lf 1859795)) (node (node (lf 120409073885339) (lf 981902372551442443) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 1053968763756265544) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610110881943) (lf 7231844337501482516506) (lf 122610110881943) (lf 122610110881943)) (lf 3326229))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 1116978477548699676) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8559964864919107715080) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738332016672) (lf 8560262118987189125158) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 9150548929844295155764) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 8560262102494514708488) (lf 121510062301387) (lf 121510062301387)) (lf 1630363545429098570)) (node (node (lf 12147925125) (lf 981886979388424203) (lf 12147925125) (lf 12147925125)) (node (lf 31339638464533) (lf 981886980865081402) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151123) (lf 6272586620770541846548) (lf 5839151123) (lf 5839151123)) (lf 1941693)) (node (node (lf 1279038238836817932) (lf 126450683084811) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 1117004865827766348) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769431) (lf 8191120065332397817882) (lf 66526963769431) (lf 66526963769431)) (lf 3522845))) (node (node (node (lf 1630343) (lf 3178841) (lf 1630343) (lf 1630343)) (node (lf 11611185285) (lf 9150503889449974857772) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 7231862342004387381256) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709731) (lf 972886377069330488) (lf 15906709731) (lf 15906709731))) (node (node (lf 2214731789) (lf 1116978478823964700) (lf 2214731789) (lf 2214731789)) (node (lf 15906218149) (lf 7822257256844736544822) (lf 15906218149) (lf 15906218149)) (node (lf 8707800064226900869260) (lf 8191020978444014092300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941739)) (node (node (lf 14429708439) (lf 112159514787912) (lf 14429708439) (lf 14429708439)) (node (lf 31339772698647) (lf 954868680561950784) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522515988) (lf 891794094777892884) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 1117021359777448042) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 1053958868554301524) (lf 12819325103) (lf 12819325103)) (node (lf 52232909840411) (lf 8560036935707285307424) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 819740901605031964) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 128650377511008) (lf 15235326147) (lf 15235326147)) (node (lf 14832853197) (lf 891802890870915108) (lf 14832853197) (lf 14832853197))) (node (node (lf 81000834017453136196747268) (lf 3408231) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7046750217) (lf 837768494254080052) (lf 7046750217) (lf 7046750217)) (node (lf 99739700883462732043010058) (lf 7674611221371986198536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214755541699262988326) (lf 8560181070686570725444) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1812127763) (lf 1053941275965161483) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 963870383332311094) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 7674566187574735667212) (lf 14966972619) (lf 14966972619)) (lf 16040911023)) (node (node (lf 118757994430600) (lf 1117004867103031372) (lf 118757994430600) (lf 118757994430600)) (node (lf 8120705081) (lf 116554675683400) (lf 8120705081) (lf 8120705081)) (node (lf 52232775720983) (lf 999881586957025302) (lf 52232775720983) (lf 52232775720983)) (lf 3293453))) (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (node (lf 106113677893777) (lf 7896161312436369653788) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953868503918762827780) (lf 5682263782215928414216) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967070879) (lf 7674701309857208188966) (lf 14967070879) (lf 14967070879))) (node (node (lf 253969) (lf 3359091) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 1116991671688036404) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 7674728314962298044424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1908841)) (node (node (lf 10182836931262867980292) (lf 100064887046198) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 102262098165818) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298487312) (lf 909804095509299212) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121147495)) (node (node (lf 8043492070650799079562) (lf 1053959969877868630) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107381) (lf 1117021358502264904) (lf 12685107381) (lf 12685107381)) (node (lf 118211661586583) (lf 8560027925209495666714) (lf 118211661586583) (lf 118211661586583)) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (node (lf 12013887651) (lf 1116978477548830748) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 7305604282303086018568) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913024035) (lf 972870983906426922) (lf 6913024035) (lf 6913024035))) (node (node (lf 1302667) (lf 810733698323546123) (lf 1302667) (lf 1302667)) (node (lf 164929764409356) (lf 9150566944242804670516) (lf 164929764409356) (lf 164929764409356)) (node (lf 130305886871749) (lf 5682263784414951669772) (lf 130305886871749) (lf 130305886871749)) (lf 131407546245323)) (node (node (lf 7822230220957683957892) (lf 1116994970222805003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 1116994970223116346) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698586323) (lf 7674539170375017906196) (lf 14698586323) (lf 14698586323)) (lf 1949918)) (node (node (lf 86322065875085) (lf 7516979211) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 1117004865827897420) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426865737) (lf 909811792090693658) (lf 66526426865737) (lf 66526426865737)) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691372583) (lf 963864884700430380) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 8191093033839028895752) (lf 57730333745223) (lf 57730333745223)) (node (lf 15235326117) (lf 972888576092618808) (lf 15235326117) (lf 15235326117))) (node (node (lf 5436088337) (lf 94564442800139) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 9150422830154240180278) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 675616913677795340) (lf 1695823) (lf 1695823)) (lf 1941677)) (node (node (lf 118209782210711) (lf 119852807815179) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 963875880890449984) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530437) (lf 7305793440084505690132) (lf 119311307530437) (lf 119311307530437)) (lf 3285391)) (node (node (lf 1302559) (lf 136348770959472) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 1053959967663194198) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1558295504352788506) (lf 1044923081459957792) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 2080595991) (lf 774704905331245084) (lf 2080595991) (lf 2080595991)) (node (lf 12953575585) (lf 1117010363386036310) (lf 12953575585) (lf 12953575585)) (node (lf 121510733373595) (lf 6272640672762163413028) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 352267) (lf 3539291) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 1116987273641721900) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 7010510420318724866056) (lf 44535120437257) (lf 44535120437257)) (node (lf 129757943185604) (lf 1071971067906097208) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 10805715081) (lf 819754097556504628) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 100062001168438) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 7231817308207136849932) (lf 5302214727) (lf 5302214727)) (lf 62129856897071)) (node (node (lf 10805764233) (lf 128652189450312) (lf 10805764233) (lf 10805764233)) (node (lf 104465887019158) (lf 105560633245760) (lf 104465887019158) (lf 104465887019158)) (node (lf 121510599237781) (lf 7969930269934786052116) (lf 121510599237781) (lf 121510599237781)) (lf 3547567))) (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 837755300114546716) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1117021358502314090) (lf 15235375299) (lf 15235375299)) (node (lf 995415378645057692) (lf 765703199876530214) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 95118293049477) (lf 3391851) (lf 95118293049477) (lf 95118293049477)) (node (lf 1333122668064718884) (lf 7896071253637961613364) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 120410416455883) (lf 909801896486043656) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777095) (lf 8560262135479863541828) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 1116991672963498036) (lf 14161191059) (lf 14161191059)) (node (lf 105564794618000) (lf 1053942375477149750) (lf 105564794618000) (lf 105564794618000)) (node (lf 8781650092566125297862) (lf 7453232280287582666764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974947)) (node (node (lf 85231410240267290920763402) (lf 116557561462868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 1117010363385823304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103367511432038939215151174) (lf 7674728322658879438870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 963856089681149980) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 7674512142180183867400) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018337) (lf 7969885243834116915238) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647179) (lf 3375481) (lf 647179) (lf 647179)) (node (lf 129205167055019) (lf 9150503893848021368884) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 7969885227341442498568) (lf 42336231399437) (lf 42336231399437)) (lf 8121098345)) (node (node (lf 12147925139) (lf 1116992772475125814) (lf 12147925139) (lf 12147925139)) (node (lf 12550856883) (lf 918836586081779770) (lf 12550856883) (lf 12550856883)) (node (lf 114912791199888) (lf 8560199054298754662412) (lf 114912791199888) (lf 114912791199888)) (lf 7986667575)) (node (node (lf 18143888236565) (lf 119853210615819) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 963882476886474828) (lf 12953559197) (lf 12953559197)) (node (lf 999917878962077846) (lf 8560036932408750424090) (lf 999917878962077846) (lf 999917878962077846)) (lf 3244315))) (node (node (node (lf 73735) (lf 3490133) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 837764093523214380) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177349128326) (lf 7231844327605877866504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859779) (lf 909834881834975288) (lf 1859779) (lf 1859779))) (node (node (lf 1695879) (lf 963856091493089308) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 1035926877858742324) (lf 15906218155) (lf 15906218155)) (node (lf 114912724033677) (lf 666609714423037964) (lf 114912724033677) (lf 114912724033677)) (lf 131407411765419)) (node (node (lf 10256777031044682629126) (lf 981890277923356683) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103366241173652) (lf 963875879145504832) (lf 103366241173652) (lf 103366241173652)) (node (lf 14430134419) (lf 7305631310497920057364) (lf 14430134419) (lf 14430134419)) (lf 991345)) (node (node (lf 88521223348365) (lf 126452897808486) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575611) (lf 981901274516242516) (lf 12953575611) (lf 12953575611)) (node (lf 12691900407449987481672) (lf 7674737332057157451802) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3309863)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 7822230220953321111580) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1117012562409160794) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 7453232293481722200100) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1400971) (lf 3277151) (lf 1400971) (lf 1400971)) (node (lf 1035927981531652230) (lf 7896026217641687826484) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333810761) (lf 7674593206973476683784) (lf 57730333810761) (lf 57730333810761)) (node (lf 129757942939812) (lf 1071984262045827128) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 14027071633) (lf 918833285130780683) (lf 14027071633) (lf 14027071633)) (node (lf 1433771) (lf 918834385984782390) (lf 1433771) (lf 1433771)) (node (lf 7449731143) (lf 8781343810401557757964) (lf 7449731143) (lf 7449731143)) (lf 13503516619794991923246)) (node (node (lf 14563844233) (lf 136348770959432) (lf 14563844233) (lf 14563844233)) (node (lf 35737953558581) (lf 1053947873438023744) (lf 35737953558581) (lf 35737953558581)) (node (lf 990910679573217428) (lf 8560009908611962896406) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227913))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 10625756950164884652048) (lf 918820090991411228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412128323) (lf 6051162634893771505672) (lf 46734412128323) (lf 46734412128323)) (node (lf 52232909938719) (lf 891803990382542886) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 6346382602072256233604) (lf 3539307) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 864790092018352180) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439491) (lf 1044909887320424456) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407143526567) (lf 8560262136579375169606) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013756563) (lf 954863185621057590) (lf 12013756563) (lf 12013756563)) (node (lf 12886327440) (lf 1053942375879884854) (lf 12886327440) (lf 12886327440)) (node (lf 53331750395977) (lf 7231889365801174908940) (lf 53331750395977) (lf 53331750395977)) (lf 811059)) (node (node (lf 120407194837147) (lf 1117009263874179083) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 128649974775880) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748167) (lf 6125039693076896153626) (lf 119311441748167) (lf 119311441748167)) (lf 3195157))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 1035913683048071196) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 7231799291609604079624) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 7969930279830390702118) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 8633913991695816810634) (lf 9150539922645040398388) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 7969930263337716285448) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16644907238)) (node (node (lf 10537312389) (lf 918836583665713163) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 954865383100809274) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 5903651739295679725588) (lf 5839167571) (lf 5839167571)) (lf 2040024)) (node (node (lf 10477894764999764770828) (lf 1117012562409111563) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 1035940071327137868) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 7453250302382673575962) (lf 48934106603593) (lf 48934106603593)) (lf 3440925))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 1053936877918814252) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 6125057697579801018376) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 1071964470836232248) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842271574581133446) (lf 85769423388683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739125901) (lf 1116991671688364084) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 7453151215494289850380) (lf 130305886822541) (lf 130305886822541)) (lf 1071986469458493610)) (node (node (lf 12282159251) (lf 1116998268757737483) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 918839883542921280) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7305658332095684329492) (lf 1744981) (lf 1744981)) (lf 925761)) (node (node (lf 121506572181645) (lf 128650377510919) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 1117009263874277460) (lf 12953575583) (lf 12953575583)) (node (lf 16711885013) (lf 747685502832132128) (lf 16711885013) (lf 16711885013)) (lf 3244331)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 9150395794262824747036) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 1053968763756265568) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 8781397866791225835556) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046750245) (lf 9150404814656219037748) (lf 7046750245) (lf 7046750245)) (node (lf 99135754527527676485877828) (lf 8781397851398063046664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029808136231) (lf 7674737355146901635140) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812111379) (lf 98965106982964) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 9150539923744552026166) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 720652909951582220) (lf 14966989007) (lf 14966989007)) (lf 16040943823)) (node (node (lf 118757994446996) (lf 112157702848523) (lf 118757994446996) (lf 118757994446996)) (node (lf 8120639543) (lf 112156629106760) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 8560036930209727168534) (lf 1761367) (lf 1761367)) (lf 3195149))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 12953329823) (lf 1116978477548503068) (lf 12953329823) (lf 12953329823)) (node (lf 11953832472922519257092) (lf 7305541231908302716936) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967070935) (lf 999890383050047526) (lf 14967070935) (lf 14967070935))) (node (node (lf 7527046286980775231620) (lf 3408241) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 963869282075738164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 7674701293364533772296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1071984270166999206)) (node (node (lf 29139004465171) (lf 100062001020935) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959857203) (lf 954865381221662778) (lf 3959857203) (lf 3959857203)) (node (lf 53331750363153) (lf 8781415867995595816972) (lf 53331750363153) (lf 53331750363153)) (lf 1859763)) (node (node (lf 102815008776339) (lf 117656804655190) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844155546) (lf 126451354222664) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 119311441649815) (lf 7305631313796454940698) (lf 119311441649815) (lf 119311441649815)) (lf 3162391))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 1035913683719208988) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 5903651732698609958920) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859683) (lf 8560289140584953397286) (lf 1859683) (lf 1859683))) (node (node (lf 1302673) (lf 85771235328007) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 981883681256456244) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 8560289124092278980616) (lf 130306155323595) (lf 130306155323595)) (lf 1630363545429098538)) (node (node (lf 14295408773) (lf 102263910301754) (lf 14295408773) (lf 14295408773)) (node (lf 1387139475112869924) (lf 1035930175722487866) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6107586627) (lf 693635710233821204) (lf 6107586627) (lf 6107586627)) (lf 1810621)) (node (node (lf 88521223397525) (lf 126453166162016) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148511) (lf 8634112166567665778764) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526426882121) (lf 8781415875692177211418) (lf 66526426882121) (lf 66526426882121)) (lf 3178785))) (node (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 12148056197) (lf 954857685445673004) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 7305649318299359805448) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638225093) (lf 999907975236206648) (lf 15638225093) (lf 15638225093))) (node (node (lf 5435957261) (lf 810742494416699403) (lf 5435957261) (lf 5435957261)) (node (lf 12684992653) (lf 837769592691966006) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898132620) (lf 8559955859918876213260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726093)) (node (node (lf 14429905047) (lf 116553870278663) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 954868681635692608) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544182333624451366932) (lf 936830091722686484) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 136347495825415) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 1117009263874408532) (lf 12819325087) (lf 12819325087)) (node (lf 1558297154224275530) (lf 882793492458700832) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506477)))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 9150404801462079504412) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1117021358502264928) (lf 13624729795) (lf 13624729795)) (node (lf 14832853149) (lf 936838887815708708) (lf 14832853149) (lf 14832853149))) (node (node (lf 95117487743109) (lf 3424615) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825508361) (lf 9150422829054728552500) (lf 3825508361) (lf 3825508361)) (node (lf 99740291179273090748661770) (lf 8560054936911655288840) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563847118569510) (lf 7674755369545411149892) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5570224147) (lf 1053941278180196404) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 9150548930943806783542) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 6125057699778824273932) (lf 16040714443) (lf 16040714443)) (lf 1076488969238724782)) (node (node (lf 1269787) (lf 963886874261880843) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 116555749425224) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 1044917583901818902) (lf 48934106488855) (lf 48934106488855)) (lf 3326221))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 954848889352650780) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289283) (lf 5903624711100845686792) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 8560145025396877279270) (lf 14967038159) (lf 14967038159))) (node (node (lf 385041) (lf 3391859) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 7896125296833490157620) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 7969876220142187741192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129454243913)) (node (node (lf 10182981046450943836164) (lf 1035927978913873974) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 7822338323837052616762) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 936825693676175372) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8121147479)) (node (node (lf 8043618172539944263818) (lf 117656804786262) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 136347495825480) (lf 12685107373) (lf 12685107373)) (node (lf 122609976533143) (lf 6272640667264605274138) (lf 122609976533143) (lf 122609976533143)) (lf 3293463))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 15235113123) (lf 810742497369554988) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 8559982879317617229832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181459491) (lf 1044928579018096682) (lf 7181459491) (lf 7181459491))) (node (node (lf 1433739) (lf 819740903148535836) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 1035926877187604532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 5903624713299868942348) (lf 112713566560397) (lf 112713566560397)) (lf 131407546245291)) (node (node (lf 1237015) (lf 105562176553024) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 1035930176393625658) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295916739) (lf 6051252713483388846100) (lf 14295916739) (lf 14295916739)) (lf 1949886)) (node (node (lf 103914386186389) (lf 9329049696) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732412989545260630046) (lf 963886874932985940) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769417) (lf 936833390257569818) (lf 66526963769417) (lf 66526963769417)) (lf 3326241))) (node (node (node (lf 79174032212100) (lf 3391835) (lf 79174032212100) (lf 79174032212100)) (node (lf 6912598055) (lf 963864885774172204) (lf 6912598055) (lf 6912598055)) (node (lf 48933166964745) (lf 8560027915313891016712) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709701) (lf 1044946171204288568) (lf 15906709701) (lf 15906709701))) (node (node (lf 9731940489) (lf 94565516541963) (lf 9731940489) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 864791190456238134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 6051225687487578062860) (lf 5436465227) (lf 5436465227)) (lf 15906480301)) (node (node (lf 7896026205551422750854) (lf 9060483144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 9150548936441364922432) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 7674728321559367811092) (lf 119311307530389) (lf 119311307530389)) (lf 3293443)) (node (node (lf 2214846491) (lf 6715389547731715719196) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 117655261151318) (lf 1581121) (lf 1581121)) (node (lf 122610379350227) (lf 8560145022098342395936) (lf 122610379350227) (lf 122610379350227)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 12953559201) (lf 1035947767908532314) (lf 12953559201) (lf 12953559201)) (node (lf 122610245066955) (lf 747687701855387684) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 614411) (lf 3162463) (lf 614411) (lf 614411)) (node (lf 819750800901554310) (lf 1053936878321745964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 7231871349203642138632) (lf 57730333745221) (lf 57730333745221)) (node (lf 129757943185572) (lf 1044953867785797688) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1187977) (lf 864790088797028363) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 1053942375476953142) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 7305604284502109274124) (lf 6375989323) (lf 6375989323)) (lf 61030076833839)) (node (node (lf 14563942551) (lf 9060614216) (lf 14563942551) (lf 14563942551)) (node (lf 100617260679318) (lf 1116998268757999680) (lf 100617260679318) (lf 100617260679318)) (node (lf 119311307415701) (lf 8560226080294565445652) (lf 119311307415701) (lf 119311307415701)) (lf 3383707))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 53328528777233) (lf 9150422815860589019164) (lf 53328528777233) (lf 53328528777233)) (node (lf 8338874188302428700867) (lf 5460866824533992112136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 8560054953404329705510) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093893) (lf 3441003) (lf 112710479093893) (lf 112710479093893)) (node (lf 1333122666856742920) (lf 8043645206227906461748) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 120410282221763) (lf 936823494652919816) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 7969930297422576746566) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 864791188308672523) (lf 10403111059) (lf 10403111059)) (node (lf 12886327468) (lf 100063075106870) (lf 12886327468) (lf 12886327468)) (node (lf 1712209) (lf 7674593209172499939340) (lf 1712209) (lf 1712209)) (lf 974931)) (node (node (lf 85232590831888008332066826) (lf 116557293158484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 119853210615880) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038939215151126) (lf 7674737329858134196246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 6644080675) (lf 9150548916650155622428) (lf 6644080675) (lf 6644080675)) (node (lf 13758931077) (lf 8559955857719852957704) (lf 13758931077) (lf 13758931077)) (node (lf 6510338129) (lf 8191246172719034187814) (lf 6510338129) (lf 6510338129))) (node (node (lf 385031) (lf 3408249) (lf 385031) (lf 385031)) (node (lf 129205167022243) (lf 7896161325630509187124) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 8191246156226359771144) (lf 44535388872717) (lf 44535388872717)) (lf 7584161865)) (node (node (lf 14295408787) (lf 864793387331960843) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 9150503897146556252218) (lf 12282388643) (lf 12282388643)) (node (lf 14027440272) (lf 8781559983183671934988) (lf 14027440272) (lf 14027440272)) (lf 2039929)) (node (node (lf 18143888236557) (lf 119856096346202) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 963882477960216652) (lf 12685058221) (lf 12685058221)) (node (lf 999917328870719638) (lf 765696602806763546) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277083))) (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (node (lf 3557138469) (lf 837764095133827116) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575395639430) (lf 7305631303900850290696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859747) (lf 936856480001851448) (lf 1859747) (lf 1859747))) (node (node (lf 1433759) (lf 981870486713761803) (lf 1433759) (lf 1433759)) (node (lf 103915460059301) (lf 9150620987438333214772) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 7010429357724455305228) (lf 121510062301325) (lf 121510062301325)) (lf 129207851638955)) (node (node (lf 10256777044238822162438) (lf 105562176749632) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99517749035156) (lf 105559559307328) (lf 99517749035156) (lf 99517749035156)) (node (lf 14698569923) (lf 7674566191972782178324) (lf 14698569923) (lf 14698569923)) (lf 991329)) (node (node (lf 103914654638221) (lf 126451354222603) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372703) (lf 1035944469373648980) (lf 106115691372703) (lf 106115691372703)) (node (lf 136903762043093) (lf 8560226083593100328986) (lf 136903762043093) (lf 136903762043093)) (lf 3457321)))) (node (node (node (node (lf 286731) (lf 3440955) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 7896017197248293535772) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1035947768579670106) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 7674593222366639472676) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1663115) (lf 3318163) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 8043600170231632674868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 7969741112153366380552) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 7305793463174249873470) (lf 1892455) (lf 1892455))) (node (node (lf 1712273) (lf 954862082686615563) (lf 1712273) (lf 1712273)) (node (lf 1433767) (lf 918834387058524214) (lf 1433767) (lf 1433767)) (node (lf 7449862223) (lf 6051252709085342334988) (lf 7449862223) (lf 7449862223)) (lf 16040943847)) (node (node (lf 14563942537) (lf 981896874993221643) (lf 14563942537) (lf 14563942537)) (node (lf 3825655861) (lf 1116998268758130752) (lf 3825655861) (lf 3825655861)) (node (lf 972894631594852500) (lf 8560027923010472411158) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 10625756967207516225552) (lf 954848888547246108) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412161093) (lf 6124949611188743929864) (lf 46734412161093) (lf 46734412161093)) (node (lf 105784551419033653416149022) (lf 909818389160460326) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32438613270563) (lf 9150449850652492824628) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206509461699) (lf 1071931485487300616) (lf 129206509461699) (lf 129206509461699)) (node (lf 127008828350631) (lf 8191291228506517274698) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 14161240211) (lf 14161240211)) (node (lf 12886311056) (lf 1116992771199991862) (lf 12886311056) (lf 12886311056)) (node (lf 62127843418185) (lf 7305676342096147333132) (lf 62127843418185) (lf 62127843418185)) (lf 679987)) (node (node (lf 102814874558611) (lf 1117009265149542484) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 7516979272) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441748119) (lf 6272613645666841002010) (lf 119311441748119) (lf 119311441748119)) (lf 3227925))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 1053928081825988636) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 7305586267904576503816) (lf 47833655337027) (lf 47833655337027)) (node (lf 6510288929) (lf 8191291208715307974694) (lf 6510288929) (lf 6510288929))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 963869282746941492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 8191291192222633558024) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1925227)) (node (node (lf 12147990677) (lf 954865381221548043) (lf 12147990677) (lf 12147990677)) (node (lf 6863008549520194945170) (lf 963872581281824826) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 6051225691885624573972) (lf 6107603027) (lf 6107603027)) (lf 16712007896)) (node (node (lf 1279039888305635348) (lf 1117012563684425818) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 1053954470105055308) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882133) (lf 7674611231267590848538) (lf 66526426882133) (lf 66526426882133)) (lf 3473693))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 94565516771372) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 6272631650169745866760) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442819) (lf 909835981346619448) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187857) (lf 85771236016156) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 837769591081353270) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132676) (lf 7674512144379207122956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1062978719843958954)) (node (node (lf 14429642899) (lf 1116998270033264704) (lf 14429642899) (lf 14429642899)) (node (lf 34638441930791) (lf 918839884616663104) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 7674593213570546450452) (lf 48933972254741) (lf 48933972254741)) (lf 794689)) (node (node (lf 6936696433977169445004) (lf 128650377510923) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911309487) (lf 8634112170965712289876) (lf 105015911309487) (lf 105015911309487)) (node (lf 136354006221012) (lf 7305658338692754096160) (lf 136354006221012) (lf 136354006221012)) (lf 3309867)))) (node (node (node (node (lf 548899) (lf 3162431) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 819740898920677404) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 126451354222688) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 7674611236765148987428) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825524745) (lf 837768491569725492) (lf 3825524745) (lf 3825524745)) (node (lf 1663051) (lf 7231889363602151653384) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 7969885260326791331908) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3422724115) (lf 98962489376779) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 963870382258569270) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 7231844329804901122060) (lf 16040730831) (lf 16040730831)) (lf 16040943791)) (node (node (lf 118757323341960) (lf 112159515082828) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362543157) (lf 1117004865827602504) (lf 4362543157) (lf 4362543157)) (node (lf 48934106587207) (lf 882787994900561942) (lf 48934106587207) (lf 48934106587207)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 918820092333621276) (lf 10805813393) (lf 10805813393)) (node (lf 11953868501719538221060) (lf 7674476113383164837896) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 122610245099679) (lf 1044926379994841126) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 139275) (lf 3457393) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 98962489540660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 8560145008904202862600) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1044962122311188646)) (node (node (lf 46731190509573) (lf 100064618610742) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187619) (lf 963872580610621498) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 882782497342423052) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1728691)) (node (node (lf 120409073868947) (lf 117654187327499) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 1117019159478976584) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122609976631495) (lf 7674566195271317061658) (lf 122609976631495) (lf 122609976631495)) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3260753) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 1053928082228723740) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 6125012661583527231496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 8781695105466144456742) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433745) (lf 9060286475) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 8486484157588052852788) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082829) (lf 8781695088973470040072) (lf 114912724082829) (lf 114912724082829)) (lf 1630363545428901930)) (node (node (lf 14295670933) (lf 102262098051083) (lf 14295670933) (lf 14295670933)) (node (lf 1387139475112869908) (lf 1053944574500405306) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107586579) (lf 7231817312605183361044) (lf 6107586579) (lf 6107586579)) (lf 15839494332)) (node (node (lf 88521223397517) (lf 128649974775819) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 1035940071998275660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287332425) (lf 882790193923817498) (lf 53332287332425) (lf 53332287332425)) (lf 3211553))) (node (node (node (lf 4899020805) (lf 3227993) (lf 4899020805) (lf 4899020805)) (node (lf 810742502000967812) (lf 954857686519414828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 7453223270889304653832) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638225061) (lf 1044943972181000248) (lf 15638225061) (lf 15638225061))) (node (node (lf 2214731785) (lf 94562832187403) (lf 2214731785) (lf 2214731785)) (node (lf 15906218125) (lf 8486340043499488362550) (lf 15906218125) (lf 15906218125)) (node (lf 8707854107422429315212) (lf 8781316788803793485836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726061)) (node (node (lf 100615985488019) (lf 116557292929096) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 9150539929242110165056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 1044916484390191124) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227907)) (node (node (lf 8117414155484147122316) (lf 136348502524016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 981902372954128470) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224275482) (lf 891800691847659552) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3326271) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 837755297430192156) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 136347495825504) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 1044925280483213348) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046897701) (lf 864790089333997620) (lf 7046897701) (lf 7046897701)) (node (lf 99740291233317385855918090) (lf 855758700152291336) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407277777123) (lf 7969930296323065118788) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10134659219) (lf 98963563118603) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 981884780768084022) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 7674584201973245181964) (lf 14966972615) (lf 14966972615)) (lf 62129856913489)) (node (node (lf 50031738724379) (lf 963886877818667092) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1117009263874179144) (lf 34638576050203) (lf 34638576050203)) (node (lf 47834326425623) (lf 7674701301061115166742) (lf 47834326425623) (lf 47834326425623)) (lf 3162383))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745649808) (lf 954848890426392604) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758931139) (lf 666607515399782408) (lf 13758931139) (lf 13758931139)) (node (lf 14967038111) (lf 7305793449980110340134) (lf 14967038111) (lf 14967038111))) (node (node (lf 647185) (lf 3424627) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 918833286473154612) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 8191237149027105013768) (lf 1679437) (lf 1679437)) (lf 7584161895)) (node (node (lf 10182981059645083369476) (lf 100064618741814) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550840499) (lf 7896125300132025040954) (lf 12550840499) (lf 12550840499)) (node (lf 14027440332) (lf 1044912086343680012) (lf 14027440332) (lf 14027440332)) (lf 8121147447)) (node (node (lf 8043618171440365453450) (lf 1117010363385823243) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 954875277631717452) (lf 12685107357) (lf 12685107357)) (node (lf 999917878962176198) (lf 747682204297248794) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 810742498443296812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 6051252706886319079432) (lf 118211393151171) (lf 118211393151171)) (node (lf 13060772241828601151522) (lf 936853181466918968) (lf 13060772241828601151522) (lf 13060772241828601151522))) (node (node (lf 1695883) (lf 819740903416971292) (lf 1695883) (lf 1695883)) (node (lf 164929764360204) (lf 1053941275965521972) (lf 164929764360204) (lf 164929764360204)) (node (lf 121509793849485) (lf 6051198665889813790732) (lf 121509793849485) (lf 121509793849485)) (lf 130307900137643)) (node (node (lf 47830836371475) (lf 918839882200645643) (lf 47830836371475) (lf 47830836371475)) (node (lf 103915996995733) (lf 1053944574903140410) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916691) (lf 6125039689778361270292) (lf 14295916691) (lf 14295916691)) (lf 1818814)) (node (node (lf 121506572230805) (lf 136348502524000) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405495) (lf 963886876006727764) (lf 106115691405495) (lf 106115691405495)) (node (lf 12691792317210438565960) (lf 972862187813404698) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211559))) (node (node (node (lf 1138699) (lf 3440987) (lf 1138699) (lf 1138699)) (node (lf 6912663591) (lf 1035922479141093420) (lf 6912663591) (lf 6912663591)) (node (lf 57729259986953) (lf 8781388844198808289288) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709669) (lf 972891874627551288) (lf 15906709669) (lf 15906709669))) (node (node (lf 10805715085) (lf 1116987273641295883) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 864791191529979958) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 6125012663782550487052) (lf 5436465223) (lf 5436465223)) (lf 1957999)) (node (node (lf 10805764245) (lf 6443040779) (lf 10805764245) (lf 10805764245)) (node (lf 100617327796375) (lf 981890278326222912) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330785989) (lf 7674737328758622568468) (lf 121510330785989) (lf 121510330785989)) (lf 3318163)) (node (node (lf 2214846487) (lf 6862963500321660567580) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228129) (lf 1117010363385905238) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610379350219) (lf 7305793446681575456800) (lf 122610379350219) (lf 122610379350219)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p35178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4217cc2f90ead40be3328426a05b020c08a81c5034940ae3378036a0531bd43ab502785ba40963ff87f391721fca0f8c6f90ead07be0f8875503dd1ee63f688c30f723f2a811c04d01fa3b827e5c20700d20dd47e5446b80e611aa810c3bd07692076447881c8fc31f844618818908b2084422501f8f261f0646687c082c7044c0b1501d81160874807501b8eda08ba80cc21301d9405e0b681308fd71fac15c4ecb811a3b2a3d2c04d00f9033e3d280cea02b041c809c027004201f2808c10f0a2603b2807c10f201b14540764f9d9f3a02623d8c8af0f61402e0428fa49fd320bc3c44f9980ca021c7cc8fec9fc71a5c7e3c8bd113520ce7e3822e8f47104c7f1479f819e1e8c46188330f3e23343c484791fd23fba804c10f2009401e4188841919e2102802c08d061a03b225cc08f0971400603290009ed7033c7b58164a007033c3cf87a3119a230c3c48833200301ec00484569fff04047fe44bd811e12f27fec071061e03b27fdc4850a6d3fd610380831fe93fe60328fe89fef0ff41ed4ff582360dd47d24ff381b20cb27f8c03b01313fb627e806508263fb27f7c0651fdb11e422c4feb90a214e27f4c00900f51ea63d480ce9fcf01940b24fe582e20e127f1c6d109413f861e7822a9fbf1e3442a48d18f3e033a45ec8d1117a1cc27eec76f04593f6e0328041091601ea7ecc6490a793f5e1fe832c903722bc40d4f75819e3dd41174fd59f061f127bec019019e3df43b947ef911e1fba414c8c3105120e641088389eb33d647d94f9d9f3a033a7e9c24f04ed1e863d080ce9eff0e7c0678f7f03493f4601e806501ee071403d87ad02753f3e03280f1012a01ec7e6c78d0f2d3f2e08d8162856b0e7c15a4fc98aa218a42fb48b780e222da3fdc8d10ff52036468880c9f8f3e0c3ec4fc590b620843ce479b8fde223c3cd4fc382020bc41924fa3811204041788fa28f031e0442d4fc1861e0a1a7dfc2a51f7b1ffc3f3c8b90fcd3eee0bf8408916f0c3c45b487d91a221f27dcc17f07091e9e3d380ce90bf234442f4fb7866a0d5a7dac33507453ece19a83548f5b1eb4467878a9f63145c0764f9b81fa3e6a7d7c2b70fd7033c7be87ea8fd323343f44fad84921a541404fab91861f827d4c7d90f1b230c3c64fa7838a08aa7d2c067019e3dac0b5480b91a6202a3fdc7fb06a91e5646787949f47015c0564fa1919e1faa7cfc1fd038e033c04b8f9d8f3e23343c94f9b811201340564f9990721e0606787810f513e5e3d180ce9f2b230c4194f938826168422e477b80ce1dea7c8c0511dc13e3e08d877a9f1b08347c5c06702c53e260478f878a2203b27c2cf6b019d1dee3bd80ce9f07230c3dc4f6b8f72230c3d1477b8ef61e923dac8cd0f691f1e0678f6b0f111eee45787c68ef71dec3dd81629f0308140b147c3919e1f0a3bac7950eea1f5c115482f919a20ba7bfc7c31efb233c3d04f7b8faa08b27bcc22b1eef033c7bacf6b0fa906f604581bc9ee7035419247e38f7622bc3f14f718f6a23343c44f6f845604ec7b6c7d71deb233c3d647e5811e3bd23bfc77f0fc9229646888a48383022c09381c09ed723343cf4f6980e20c6c45bc24d050d1e0e3c188b69ecf008c01a82769ecb014c76c4f63820e0ca27b0c08b038120260ba834707091e163c288089e8f3d1c4054f5f8bce1d327aec25704b21ce211dc3c50c4608ea7adc175070d3d664638f5791a21fea7aac74108a616927a9c33d06c93d4612980369e9f0efc0a78f4c900b234c4024f4d867e0d927a5c5590bd23d2631081510b193d1e46987f89e8b0cfc7a1c15706c93d062a785729e7f186c3ab4f3d866609fc1bb48bf917e1cc279dc7cd10c32324430487b90f6234c3e54f39825a1ce23c3c78710f617d279bc5f707463cd6441889510253cce469887a9e631cc443f88c9117d3cbe2d28f2d90ba21a646988689e570ecc1da834b05953ca63e687fd91921ff2793c25d06320b2a11dc23b014207d2792c3c50ead3c8e18b82c89e430c541654f1f8c3e1be422184ee8aaf153c2ab84330032209446687708a931bd430d84ab09dd14fe29f80d90a913c762e68f1b8a9a15c278cc01f0066112a78bc251049e0eda78ac3b3076e0234127831705950b9e12782e705913c4e1f283b29e2316f42db81309dbf107476f4f0f811e146420e84bc9e1b3c34666847719893c367828cd108f6330a785c3bd076d3c2628f82210b7a190240bc8cd102d3c1e1e187569e0b123423a8cc89e07170c77640018012001400084ff08ea167422b81651e0320d477fc8af0f753bf623286a18d421ce277dc3bb067e0d8a77cc0df01ca00da129c25104a61ce277bc0730a32118a77ac51b09793bce29180ec9de31ccc2e04eef8a2a3bb610b8640910f23344434eeb81a6038411f4ee98a2a151a773c32d1dcb039c11f4ee380da041c03e4ee180da01f276fc08f0a3212d276bc08f082e3b5a76ec073082a119276dc5130a8d3b66036810900f93b5e268851109693b5628984629da7158c2b2873706c63b4613a826d006d3b3e37e862307961d5a766c6230ead1b7636e8ecb86320b32764c25505913b1e39b821904360e12762c4990bf53b0e09781ba9d833b045f585cf17f93b062e985d917bd3afe2ae855f006d3af63148ebb8aa217d275cc27f07260a9275bc52f0a662f4a75ac4530929) (ReplayFast.packedGroup 6 0x14648974f8583fe3e140b45145867a0f241b2514384360eb418b83faa2830eb4791513f861e0ca289ec2f7065f04040584327865e035c193513b87be0d141d851398c4602ac0fc51378a9a172c2b951358ac21842899c121037144c62ad858a85cf0c64173512f883a1192896c26705b944ae08180b0a253016426e9127882e112a892c7350d15448e30c855b0b19448619f83b6a23f156c2c8511d8886164288dc1750b8d44662ac858ea22f15642c6511587821d5a889c33d06cd4446221868aa21f3d1c7db510d82ea0e12785c2c31e15442e33186e8a213186c255860ea20f1874881510582ea17a42e0510383661842880c667006d43fe3338665006d43f62ad860e93cf0ef43ab49d393ce274a87dc13903a543e640587caa1ef0b0c37550f585860ec2879c3350749279e3b589e6a1e30f943af875d07620c64877c5230e3943b629884caa1d7020c040822903a143a62a785faa1cf022407f80eca1cb0d3c871c01f04ed438630d8614a1bf10542314fc79f8e1a6286ec059015d436e10b810d2019233603385a1119a3c040b550d98086019c07990d502c6435e3da8792a1ab072c04a50d38cd21ba2868c04108e611646a3cfe900f5350e6a386951a85433e02680aea19b086409381b8a1971bf427b50c98c123b0a831c09520c608b2863c12d067e06e2862c1072187014c77050c182fa42f40cd85af0c1d42fe10583751f1542f60be85b3033542ee20a85bd20a91e6e18082490f35417e379905ea17306e40de812f0c1d42de83d8328a16b00ec0e38096a05719c481550b38c421d5a17ac2f50ead42c631180b0a15f108420f87389eff02141818f7ea15b0f241b147eb810a0c0c1cf87ea911b223431950ab85f6112a854c4070ead429e28984649fa30bdc7e850a5913a21fc2fa50a387960bf2850c31102161014192509f8a9e17d284ec6290459426e19e8362a133043c19650978a0220fa84ac76b13f5424e20a85b51da94246037821f01d9423e01d8485098e01ec7e6cfcd012d423637a86eea1171c543ad4f7b8f6a3dea844c01d1dc1421e3318684a10b013c7705083903a0f6a840c313065141fe1cf83d8a03301bc80c507d860a3e5a83dc0eb0a8141e6189875ca0ef088c1fd5075873e081c0d243e387c603b2839c3110446403a838c2231de541be17b8756a0db193429b506b881a115a834c11f02f9419e02f844aa0cb08b404b90638f2a1f5a830c37d0e713bce18f8ef2a0bf198c377505d812a04ec82dc7af0f2d41667ef8536a0af10542d890558a3e118a829c7c1034d414633b87389f3f1e343d78f831f3e01ea827c335074141362638096a0971dbc11550498c9a08b2823c1650fc60a023bcc1651dfe1de2822c4e52087144c2a05041882a112a81fc5a102d540f641f8f7a9fd720fc7f5503b8ade04f2808c51f1db93fee3d887789feb187c3ab4ff18a423b727f7c0ff047d3f9e1fd831f0eb53f6620684589fa313a40584fcf8a4203b20f3c1e7015921c643887308f0f1e1c3fc4fad82061394058479b812a1e6c15b4f9f827a17340b24f9d83ce07a43ab42fb8836106439c42f985f60be27ccc209107d3e4e08685409e1b02047ce455781e63e7a2aac5550aad3bf60398efc9e0b14147cc42b5810a0ad2773c0f91ff5234e2808fd88f47021c3d148d1860e3fd2467c06b1f5923362838f92919304547e848c381023f3a460c6bb1e1922fe0858ee682c707fc0b147a580da1e9203ec07300f922ee0399010917307fc7f348b389fe3fba458c0811fe122be2478f0480f7019403d41a58106069204cc0810131026e040809a856f021415b41a78106069a0d4c083035111660358458812b020404a449d810e127222bc06b08ad1176035845c88b701ac22d428180d20a020b5c06702d50596033816482cf019c0b3416980ce05a224dc0870935127e043849e812f020404b48a98a62132215cc0850571128604384a0913b232445f489591922272436c8c910d91dde461877690ef230c43b47af91861eba41fc8cd11a11dc646687709047233441f481590462052401c82310051fde41187f68fa7208c3e94883912a220a438c89510e1219644a8864909b225442647d1912a1f42451c8b91151227e45c889e909722e4425483d917220f23bec8d30ef9226646988a29123234c44c4821904222ca447c8211121216e410885a905b2084416465f911e197a44bc88f11612236457888c90f322bc43c47db915e1f6a3b9c8cf0ee5209e46788268e632304398477d91761cc232fc8970cbd00663be80188ef31de400c47778eee00623b9c77300311dc63b88018a0730e7c103830307ad3e0608d80671f0140b60fe902c9f8301c47e04f4d87763d327a2c3bb1e893c9e0468f269e4302347904f23811a3c8a173c08d05cd3b560398ed4a06f042476d5035821a3ba225ac08f096902d604480b481630224058428780e20a1a25bc08f096d12ee04784ba851f01c4147428b80e20a2a144c07105110a36038828c85a3023416842c9811a0b22165c08d05950b3604682cc9d93023476442cf811a0b3a36ec08d0db91196039846482fb01bc0be40af811202ba056c089015902ce04480b29d87022c76141bb811606ea0dcc08b037106fe04581be88cf01cc233446980e611a2231c07308c53bde20e8ef6a067014477150318212)) (q (ReplayFast.packedGroup 6 0x310c2368c40a4731dac4c352378a6e1dac29c52358df61d5a915c6cb245648c4299893f04fe2792868c40d21a148ae365922aa467209c2195231926e09fc4e847e18fc21d3289cc3cb227148be30e8756a45b47147db522b925209fc4c151258df609c4786d12506c536a6038806f127b0cf41c347e18bda17ac3a587e10ebe36a4914893d1d01393e37d868c9c7701cc038895d8cc21ada3f0c0e501c2190406987e112ba151c0368ca700e639c40378d9901c6034c031802900360a4c70e832d06520b8417882d307860bcc72c8d3d0eae0c0401d80f10c3617fc300844b1cf237747338505098a08147864d9f80e601b465182931c35257607280d300e2151c71847e181ca034c2a3874b0fc21d744ae893d927a0fa46934d938e8221c47aa4d2781c6034c196495d8eba1d2c039807100da364c7218c8d12ba11cc7208681053a383a4aec07100da3234070806f07260e3c14e895d1212383c1f28405032237c40a791331f46238c6e181c71a4d364e037806d06e60a5c628493d925224c46cf893d00e601b414b8cc28fc31d2c038806f0eb20e246c989291262367c07180d300e601bc0368291052e330c6288cb518f2114c105908105c20cb464d83fd0fc1367e494807300e2390c49ec4530d9624f26c9c0711b260dc41b98e3a9b2701c40378d9306de367a6d4c07100de48a47278e8106e636a2914c0e5244f034c2a3522580e201bc1f48388a0031e3c41a84792001488e399873704bd488616882cb068a487e1de83b2a03f03d410481c90be6413480f9206a43b18740fc521b881a11bc22b5219804600a401780351d7e163a90bc4fd0982126c21992159052210a909cef908c948462908464a41f1aa48cc520d89ba482e20b84b4a413035431a817c9ef308041ff8f78a40f04540e481a6a40b18247b052039eba0a1a766c3bf1d9948062f981a887bb083c18583dca3ff081408d816a8f4f019c10687a6a3fb158c8fdc4250e7147e606980d1082e017401b51f786020a028fac20b02d52776224805b0d15228e0ee91328e4f14743708425096d1c96451888084771cec39e873f0e4e1c943b387650ed247d4455888313ba276460b8b2717fa2e148f683e90c4e18d431f863d0eba302c38d870f0bee17d40768c1b033a12645e8823b14a2067c5ac834507720eca8fac9dd13b2305c5938bfd170a47b41f4863f0c7a1d7437f871b0e1e03b460d86d505560c8c54182b116b244ee1dc913aa3e701c4144802d01d947c643d81d0a3df0ee43ab51c98ab21ce2394c7270e5247228f6c3e90ebd47ae2b0860f225e171a7dfc21522c10b9e331905f05ce1ba24f8c4ab09ed27ae33182bd0dd5275638086570da5250602c80b4923b46dc4aa898b128224743b5893a923b46dc4aa898b128224743b589d4923b255419d91b7131627ac4a080dd005a0a1c1e180df01a2023c044802f005602343a1827f20be1bec8f382fd069e1d2c3408f910cee119439c854b123a1c0432b8fc6923b24744c2838f13d3320c71584731c5925061e1894113d209fc044808d0df6479c17e892104c20e3c7df8fb293d703740168287236e0f0c06f808f011a417c8f3871d13d625044f489fb13e20e5413f91e99c4a38bc3688e3893d7037401682870eca27ac4a289f3124a09fc380838f1c7126361ca827f1c6d262e35d874b131a27ec364898a931b1d9435d874b0d8e26328f3c089011a1bec13882fca3cb17b43a6495592b21dac4aa51e38cd21c3c37851e187820d8a8efc27f1f8d477638e875aa3b7023c045861d0c25476606f80d10a8d46be06f80d1011e022437c91aea3af023c046905ea3ab1cc44328570a3a7219439851d18c4613d26aacd611aaa071c67251b1a36220028e7c33306ad47366ae81c719bd472e24c86d2a387023c0458619238547262b991c786ae47164018866a387156c30a51c181b646d4015817d235642528dfc3c1237b40cc1b551bb8c4e1d7a34fc69f0e7146e64518810a12b42544f151b781ba034419451b58ece1d944ee51b384921dc28d8c8650ae546be2a384f4a35b0f1411c84089a17072c0e28d0aa35717ac3a651a98ac218d430b51a781b6034411f51a5862a09541444fb99ee23e2a203c10b049a3f04187832504ee1014203833d1f720d928d1c30f2331468602c80b0a33f05d42ac858b2023170480885c2a33b202c1d0519b84b6097439c5199849a0a228cbc10f0a89465603482430ee1464e34a845aa323046c7b5518f810e141c41f518d82020b8c058518b84360eb40dc51898216461e10a80eca30b042c8c1c21701d946062908468a2ff0c34170917d849e0b228bdc21522c945e610a8311080a0fea8bbc4c3098233a26a3cd4708ad45d637886f509691eb609d87ad00f545ce290875a884316c4210875b0d5611928b8c03b22df130c04b516d88f2116a8b5c5f3093545a6358828ea2cf081408d81a4a2cb0c441fd516381f213f47b5503b809640ea8b0c08d062e03b28afc6f50dd54566244856f22b201ea8aec12d075618d47b0515b8226046c66d51598f5a04f2274c4e90a89455e0968f60a2ab1dcc3c54f6b80ce3daa7eac205034a3f540b2515380be00da8a8c66b0e711f86181824906ea0a043f083daa29f1a2c37c86fb0169453607580d92027404c144514b8432049c0be51498b62451e28f8468a25f) (q (ReplayFast.packedGroup 6 0x1c464180e101a615b409e81c3047e10142f48389193e0dd44984eeb80da4644451806f1896044c9148ca9194e27942368ca1125a1edc77a924d0fc200a400d844b0ada160c33e8681215231c4024813d03863baa46cc92d0f6e3bd48c8806d13ca48a4653846d1942228c0378c4b0226020400188d9186212fc9284caf897e112a496d19100da27949148ca708da32843f088a300de312c0898071190601cc85f8c9f24ba32ac4968759195e1a544e886750d71498e2728540a32346444f252618d02387292fc06f032d497610685a102c949460698029003602bc22581c324a1496e2688ed724b3448c2255257a4ae12142458eaaa4af3a542488e9aa4ab1bec19552538ada112a928c56d0279493e30d84f4a49b228c099806f00da0642925c54d1b25491e0e59246a49302141248772a48f03cc04b52278c42445a88ec043039204f280fc7af0f893cb6025901e98d3072c8324929808603cc4944c678d0a30ae39985909147039406985471856228c039806d194632842368ca698cb3194634846d18cd31462368c509ce711dc7964c2b81ca489c739848518564472739cc2b114601cc7314c438cc21a12615c4791146310a4e1c62f111e1efa446c88d10691e063c0853a92e3219c401835a914748a4739807300da228c2c38c3f1ae611e46ba48a380da01c44e188a3194e38c423f8c2a914730ec4e1897100da39cc23c8c3f0316318c324806d00de312c2d0820d0a1648ac3ab88a318b2046c0b28d9f8f7e223c31949c380e6367c73849b184761d224b8ce73187601cc014801b0ea2160c22584e30c3613644b89247136235cc7388e6f1bb217cc0c589c30c9237da923c06d0ea200a400d85830896186c4b884d909c6329c61f8ca518b217cc0c589c30c92318a4d8c7510052006c73985830896186c4b884d90c46138c3aa8c3b0c4e01cc037802508f211fc6ba8d991cf23774741815b0b4217cc340836313621cdc2e3524588f6121c65c4e73a45232a60398ca91ce611f423c8e7e9ce739cc2478e70a487490c74b84931d35490e244848b1d5948fe239847f08fa3a9291ec47d08f211fc7594ca980e601b46518ca908ea329a91dccc908de330291cc70f0eb948ae014801b0df2112a700cdf908f237da6ffcdff08f238028c8c0e501a611e423f91910a8e3a0a8c8c47901ca034c03891910d02151c6148e30a32311e4621c0e501a601cc6214c3b987605848aa49e5a322279407280d300e622f4621c54718854646039806d1945455682d89de93cb27946cfc07300e201b46518e2d092239dc3408d9ea23b01cc7385115a22a123c2488eaca22b3a9c2498eaaa0b71d944ec4f3f906a3e5477f8f97001a0592796c471197530ee4968c3b00da03940698547194d391e33086869b6b1ccc2e14d6d8d9a198434545578106155a68cc8410fbd315630f911698931bf47834c439ce230f62398e66987724b403889e508e611fc9148e311cce30ae741868118530a4c70e49e581ca034c03985471ce1228e07080250036077445183bb02b524a60e58928937b26f46da81c91a3126f60e581c51a0d0bd627582f4934f09ec41f49878ab2187c88e49838dfa02ac27c492d8a66058449649798826126a4bbc205232125c6070802503763b347b04949929230f461381c7187525264a48c2b039231524a4c1cb038a30a2496c76713ed24a604b905b027923660368081010e236461884dd194905860b08d26921322f465148d7a2aa01ea3f0c07300da328c23b8cac82c31d342f681610e9515d6020807b086a209c3c5416182c248942ba87e1130e25f429889710df21d342f580e501c603840698071245624a446b8e350c82186c783832891af1be407280e301c2034c038829d071e242488a861b065219041388e108aeb05843f0874d130e25f429889710df217ac07280e100e201b4912922b125232446418641071e186c88a890882c31b2c0b081330e9a1f842f5892d0aea268c29989a68aeb1d342e487e111ae14cc2ba492d8fc2121491e492b8a9a3d522bac9b513a215347aa8f2d0ae9237638786b882c305843a685c90fc2238c36585eb11ba14cc46b89a691bb01cc038806d136a27442298d731ada0a5c62148d793b227944de854d1eaa3cb489b41618e9a01bc03688dd0bd606440b0829711ae238e91c897c91af1f8407280e100e601c4014801b08f212147238e3f0c82112c33e861b2151058646e816124761f8245ec479090a398a0b0c06d00de064411c874d0bd600f43f080f900e601c40318d911c5a38d427f847911ae25dc03d897911c648943c6854d0b4604e4494890902c20f041b28f4d1f2e0cc439a894907a638a41bb8759100e1ae471c88bd0d26260a481c7011c7123763a687e101c201bc03688dd12ee17ac0c8823911c604e44848da907820d941b590c72456039407080d300e201b400d8c9118ae19040e48c2f015e02b430d82f891bb1d343f0807100de01b42f581910472237491d8c8291bb1f84038806f00da489446e922b1891237691e923f0fc20394070807100da489446e86412456324246ec07100da00a400d88dd06e60dc46438c850896100c79f48dd91ba24b449b81390a5a240c49592418c36445291fc7e100e201b433e923d2476321a91ec7e100e601c4036846d191248ee912922a9af711e42428d7a9883) (ReplayFast.packedGroup 6 0x4b5696a876d0ed21dbc60f52d5a5aa1d9c3b28b84a5ab2e3c3b58b86a3f7108c8fd52d3861a0b42968c563006d08c611880eca59f3d1c82752cd8a3a0c64168803509794b2e2ec85db175d4b2610c812703754b1e4638f5710be0d5c962c72f0ae54b0e0868546a5830f943af52bfa3fa12f24b8c9710ae5310e3658c42a52b1d0c94a52bd872e0e3c57f52bb846a10225ccc5d30bba2e62923d2470b9a2b3a95cc037069a23062b28738915f230445752b787ea1d7a95ac87b21f54a169428198a56743cc7a38fb28d2f114c34b52b1827244da956d2ad255f1db43b78ae0a55b2aa4955c76b15594aa623186b8a54f17243a64b8397061dbc3b68c1a97072e0c3b58b8ca54b0e348e752a3888e4a86139868aa53f296c09c8bf4a52b22744535277842203b2935c5ef03253e160338f849e533ca41ad524d92e215e2924cee10321491e2eb85cb1569490e12a831505a148fe090815a974b175c2ec85cb17493f1e2a68fc6a42f084411f52058ed6295a900c5d70bb22aea831c0f320c542f611090bc9eff081c7bf47eb840e1faa8f3c0f924ed279607989e4a00303e4800519f881e485a4c6c6c11319464e07b822ca32317a48cf518984464572466c20d11993c1607c8f04976f149c5db4ef381123bca88ec115223945a603492489ce711fc739510ba47e490a173c75305cd440e104920093e3186c4f850d58a1a464a826c0f52099432618891889fab046c7ea508f821e0ca27e8c04321a93d0e07a908e856b0c0c15a48d381f6234a3d1c5050f45233e18288ce918700ec461484d8c322132793c4fd24d53c4e10e88d89d9304048c84d498086491a4c1c623130527ae37b89ea9a67041c89f4d2f87823d0a696c31d22d1341e0818fd082c7019c0b1407d820e01f2458c0f11161276e1dc8f1292af0cfc94a490d8de6442a47ec21d240923e6351924c91eb0f1c8f3484f829e45123e7c21d21911b663718f268daf0c5476442db8de60b6c47a8083010e020404286d7121a1f3c6988d090df623f436c8811129a255c1d6875e8f9f243447a82db0dae23e425f87510102021437d88fd0db21f3c408894d12ae276c476884f132a3c3c25c84bb1a5e144420b8d331a5a11b44c449db810602040e881d3027204cc4d48d070a22276c32586511a91341e25c84b70ab6105c2c8484f8106020479089c901d6147428c82cb059a00d412e84bb0366213a4ebc7f71a0d272625c84b7006a108c88182ce921b23d416d86d7121a040437d88f9097e1d440418087234202cc058805511fa1b644088881129a255c4eb89c90bf643a42a58591135144b6325822c93af06cc309490d91ea0b6c36b88f9097e020c042912d01b212e425b80230df624344eb80b4a25b23e425f8083010a1bec05980b10042008c25d84b701d60b2c4ebc99511fa255c36c833510220e924cac7530ea2264e0d9895f8c221cdc1db494d81060214879490d81ae03641658035096d1b5e16d89ef05b61b5a47bc523063203b2427cd0d1a0e33fc3fbc6950d72274a36bc8f90df61b5c47e46d9810202143f9912c8daf021c0408085115a27e447b8847109e22643fb86d70db20b7437f86550cae09844e986cb0e9e1a2482b86b291ef021c04084cb13b614b44c448ad8ece276a16dc2db0ed61bcc4eb484d836649d216dc8f905b6021c42689d513a61bec94d894c91570934143484d91f2021c04088ab109a132c29782db0df623da16dc0870102021416d88ad0dad0b6e040808505b6021c04087f5109a1c8426548f98106021c04080850de61bec37c8993132a23e494f86d70db21bfc396875d05b61fc440583a50eda24344af529f81020214456c8ad0fee0b6a4a6c76511fd246e1a28382921b0f944a648f5923e23d4379891a91eb4a7c45687f711ea4a844e948f5a53e229445a8081010a1c0435f872305b623d437e890d0a5e242a950c7652536248a94fc7651246021c4ea929d93a64a6e365874aa5330f943ae529787d21d7294ac3bb07614a4e187828ca007400c00180111a8d079e07f81e6a5230934145528f896a417a946c7350d6d4a2e33186f30d0d45d68ba86eaa5131cdc1c34f719ee201ea943c33f07760eca942d06903354a0e08180b2a503147418c86e50e3947de12491f6a4ff158431a85bea4fb18d489a527b80b6056a88ace7d1d1a1b4472e4bb788f2495a362c6c50d7e2eda460d115118149e6083832ca47b0edc1708f14915f445466888af19a5445691e9114a40b04bc9024ef380da03f47795277891e193429e50cf81fa433a93ac55b0c2149ce10e9132a4e31ce417d926f8cda00da936c4151da949ae20784c1093549a635292109e430954790526789c614fa932c12f0c1a3d82892c3c72249494637a866f09521ba2926c7331eba48ae1878288a3230b8c02c80ac9dd7188c0fc4d9f88da333a654c1d7015d31a60eb81ba9877153c2b849e5808631a2498c85f1e3924b62f8864091b3182c0dd48a39e0211723f0c56b0e7102662d08d9f24b9018e4f288a300da46449148ca708da1f84650806300921a0463840639dd612fc46c806d2322228c0378c4b022648a46548ca713ca11b46508c3b0b4224b43db8ef50f2a49343f080711906038c0698063126248ac3408c7104861dcc2098ca509b213748548c3101ea0264169832a926301b40378c4b0226)))) (q (q (ReplayFast.packedGroup 6 0x153c2a68bf8a7830fc43ae46978e021a5a762c3f326be0ec2392c7251d894efe39c926f8cd649ba9decfc50a6d4eee3b58c12a773208c3c945258e3214922bbd1c50aed4e869d087f88e631d141998730a76f145432053b5a6b61d7a9d9c0a71dd54e6e28f875aa727195c3a18701271309fc34c53638eba4cfe291875ea60318e42528612a55b146c32052a78a3a47ec25e4fcf8e4a1b4a5e2c0731f9d2e3601a856a89930fcc3ae831912ad07de24c84c881c74e4c1df933f01c62e340fb8b8396e626563b68bea83ef0efc99f81f6899f14bc26441f7971a3d3c0fb84cf267a26549d88b83093210bc2a792ad077e2f1495385709f8f18f43ad4bc590c6219c3f9884b100613242978fc6932b2f443b68b6c899f2dfc3b68c0a83ef4c045c6933d01c60efc0d9861d24fa1d5c4ca8b8326c618e47a792ad06661d2c35d86cb0cfa4ec40fb8bc50e9a062c1c784ce978b2f145e841f78c3a06cc1df81f72712008c39b939a899f10bc0f981f5026602441ab87ff1002212c43284cf1e3a14bc5fe53b196ce1db45d74b8da7260efc5c6933f9e5606cc99f538f863a480a5c6cb8d0ede1dac0718b74a4031a1402f8276971b48049c9933d077e2e3499fd1ab267d2e363b7876b171a2dbc9c78b80a4033d3c9c993010ede1dac99e80e3077e06cc30e8f2b24fa2e345b78aff16f64ab419985cb0a9a1d145b4842f271a475424b86570c2a2e2439b86cb24014e3e9c78b68a75f1d142d349958c3a06cc4ca8612a75b03a42a053ab8dfe4e529d4c5230c814e9e28d84b8a74b158c39c53a39dea20c29d0cf330bed4c0e1999302a6bb172c2eb91ab17454c0e1339302a66f14c42968b68a65b14c42968b9ca60b189c9ae52f389323b142fc872b0c4e4bca900d201265a3c54010803508961a22980c3f126093f1e5c28a8304ce4c0416c9337164d2f165df8b0d179a2f14199827f0e86195c3808fc69e570f94795539f8a3612da9cec42f1e394e6e25b86149ff73fec09d53998ee2209421a53978cc21a229c4c3bf27114bfe97f875ca72b189c3ad5393a5aa0f948d653918e92231c7ab9344a71f153c24c938d8bae10bc296857109924e2e4258862a713480478a932d0d1600843a881f6a70f153c2fb41f783e607dc07f80b0a70b008401a844aa70716e439c53818cc21ce29bec43f0d152a2e1ca839b15154de659485d71615480639a866726592f86606854f17d92f765ee8abb15c6175c5664bdd97ba48042ee8ab297bb2adc2ed8ac8974b2c442ed8b0496030e3c5804b9997ba2e945cc8be0a6ef4dc41d84bdd97ba4de49bb4bdd97ba2fb42ea8b9aa6f3173c2ed8ba0a6ef2ec42e68bfe97c32f842e88b9e956314c42998ab0a67f0f94960875d0a46190406d933ea6e712e4986c51b26194d4e3b28ae0a6934df42fa53298cae1c0436a484d861a19e6080832881c7188499480e30ab621340d9863926a61852071d3290892110422183bf0c424de43ab867d0cf21d3c9a487390b0e179c9a8834d26de4dcc77c93771dda038c3ad537f87660ed40469370a6fb189c9604e3b811602341da40e381c638ec38e537b8a463bb29bcc6212652110c0a892d5077e08e40fc810123414dde1df9371006e06bc996537581b219029b9c3bf26de07e40f991a1035e034c01b537186960d3401b536f811602240fb5163810e458a9b6c66704bd3cae1da808d1e554dae07580d906514da61f28408a6bb0f343af4b01872e2c02970d2e109ed4ca6310935d0ab64ca29aec62126ba4ca29b3c30d05954cfe10e933ea6cb154458b535da6ce0efc9ae83e526c94d9e9609365a6664b529b1cb2726c31db457e535d8ab24d72795c3e51e560ed49afc3190eb94d7639b83b3043a4d6e32085230eb94d660758640a6af0ec436c8738a6ab04f47b6822ca6a7110c20b84b6a6a30d2c3338738a66718849994f8f80ce3e3a5d4c5310a5a2ea29a7c5310a5a2ee29a6c6cb0e9d4d2e0a89316a69315ec3a7534787be246a9a2c26706a94d0e35b86b526831484231533f81ce088c795533d8df23b3299dc25304ed4c161a283bf260a0ec2999c5ed26654ce61a283f107654cde1559335868a0fc41d84ea9806e0d2c9384ea18b4a21b443f4ccf9d423aa42398ccea66705442c953318cda1ce2997c10101594c963999324a65b0edc1d9831705954cae310932982a21642993c34523914c9614286b888f71234243847b1d294c8e39a83b087df0d141f783b0a64318642ad931f80be016c2c8531d868a1ce298dc6bb0e954c660f182fca62f08e40fc531583de04cc1ac531385560bf2988c03105954c3e07f80ac9393168467949958ea226544e4930d8a3a1d6a8e3d1c70af14c2e0108fc0a36317342a691b0a2031a34343844722014c261a28386a60f183439c53059e42246a962c7fd10c24b141ac5303871e0d52980c333071a0d5297fc6ff0da5264e30e83bf13254bf62a68572a5f707fc7b552f981d6036419244cd8126133297bc3b9068a0f7c1d952f580ae02ba979c6d325e31bfc3ad52ef84fe10bc71552ed8ffa0e3c8e752eb8a2212da974c3f10ebd4b9e1a29150a5cb173c521491791b6245c8758906a1f343ec87c894ca56b4ad48744f3b9e7644da971c0d909794b8625e851109f14b7e01984bca5bb3cd41d252dba5ae1dac96cc76517d94b5e5f5876717e9) (ReplayFast.packedGroup 6 0x169c7db505ba39e169e8e291368aa7044c2a985a697c71b9425b49df833e3f2208ec11d022615ca4ecc0f7045627467d4807a936b11cc75149a38c423c924bec5610c6a171a4b3ce2d0b4238d23bec3350ef924de2d08d4692630ef487a4915922a4554330807300e22f8a48ad3950dfe2764039807100da274435f905b13be05843139473122a1d344b391ed126e48c43a191ab0bda26d4914897d1346114c6448e430d3a1214498889aa72b416c4ef939502c151d62ff86e8a1ef36a416193229b531bdc87b4915872e0e4c48a8da9126d51ce031897ca8e30c648cd9220a8771ac4553500189fe40025c9c0ab17254c561e49314a78f18749e353018c364c02951c6fd25454b3637292cca2231be48884ef384463bca4f8c6f513e13f460798fd0836318740d851318df650ea79fc619226113ce0338f3e89e313cc3a884f0a8df07fca07546d890a010403d4d47a00211e477f88b9002a00146a34977810625daa35c0511ea14f3619193cca8d30c8c79554678eb60c7c3af471b8e361d72a32c1391f6d518e1e38756a8c30174225545f82fa0d0c1b24ec58eba0c6476283b5025a06eaa2ed4590eba1d7c204945b86264612a2cc3ed07d603b2a2bc5170eb54da61dc9368a8ab0bf419082d0a8a71bac36b86b8a8a3022404784f6a7f3442c65e93f919a5429e89790a709dd513e2e193ff0b81513628385f312f1512e7d688c0a89305b41c354478e6e0e12a22c0fd0161510e33284410d0951060c781f8a87f07bc8a58190a87b1f0c3c54b158a2215020a5d37102952c0e5818b148abf156c2af8f60a6df18840a8936e8297188475f814b006d50ee333826b0d0d50e61a48f60a86f38a41498c9ea86b00dc0d7937ea867158c2134e239c46334c1498e52829309d40a454318d02109a54fc39b07322a7aa17c39715892a861cc8aa0a85b0ac416c542b9c3e34fc16a8e5ca853016c13b54279006232c3a4426984d23ecaa12c4410aba1642a09c14d00c1257e04794128767088c1d941b18362257aa11c30d059950862b08738a83f0c3418986eaa83b0c34164541b85620e829d6c0d527594f76331868727ba506602f86849ee7039c7b9504d808e4132a0bc24f059d480639a82512401505610d8f60a5670ac495950e38062438aa09c417006d2cd659a8b390bb62d2a59ac5d91669208613f8be6903f208440f541182ca003441f540f822605929b2d365163d503618b82d095d72bac530540b8da20adaa04c42309692e96037821f02564b440be4b03974a17745814ae7872e2b9a925c657249505261e48148a80f05d47ad9405870a500e18d8288a803075c0ed819aa7ff147c23253fd8b4225da9fdce0118c54fe62388cc4a7ef05bc0c94b77a73e1852585c1ad0c21052e5bb814b077e06bc098818703e52c0e5818b050bb22c2a0a4ced127a205229facfad0e7105260a48364a7e700f403d53f182264bea9f7c41524254fb620a93d096fb2b4c1cb8b7c954b0e6c1cc8aa495470e641cd8aa2a7d7099c1524b358bba2cd29f4c2671f654f9e1c3812b0e712bae54e82b115d54f9623b849119454f8e85e8190a7c31a1c39a8362a7bf29ac2ec8a68a7bb198c3778fd30d0d4f6e0f08756a7a30d041a180369f5b0d1c9e84a7180b23eb22ebca71150a175c53c53d9844206629ebc5af0e714f560b78190a7a715845c353d1869200da9e4c5150a812a9e18e8288951f2a9c54753b18ae230ec2a68bf696ef188475f803702961632566cacd16ed4de60c681eea3a302ac8e8533782ea0e2298ac14f06d54bbe39b8382962b4de458a4b378bb62cda75ac52f1d6946ee1a78738a00701ac8014acd872e2b328cbc123024a1ce2865c6f70ead2f8e36586b697930d241c14231846e08c25c9c62321952e3e3628bb50d822ef25c3c61d0c1d2c0619a833315e92abe09485c2954f0e5c1cc8b86951f2b8c1cd8aa8951714b49e9495f8ad2184245ac397171d1e6e189832c87c72a2c55740298796198c37b82c30dd600a40d9861d12be1d641da40298cc61bdc16186eb0dde147499e84b50846105c34293d10d761a2c1388261005200d41f1808f092e1bfc1e581c30d9e1c5c38793c90e720a1c077809f0662465c08587570c422a3c45a876b04e209841698aa716024af469e8e311cb2399c023879a960309c45568ae517c62a4a553ceb9257a2e4a45ac331154e4bbc5e48b010e4622d47ab887d23764c525e4cb0d16da0e345e452ef964e2ebc60b8bd117d64af49774b939d724cdc5b78b0f17262f5a99bd3370a5a2c245c98bb49d732b0c2968ab897932c345b68bcd17273ae47de8354960314bc9d84aa795ba2adc5648a91157e4f545704a8f882e2f24547876b154d2b5e2998ba917252a9e5908bcb181e4af45d48b00951f2a3c5538ad915ae2ac45f1c39316012f266038ba718162c7c5f18bc927ab09fc217852f1c814f4e21785d71d3d2c0613f8e30955f2c0454a8393155d4f4616183cb26694f3e3a392d4a37706741d591bb0bf12a2e1cc8a8aa7931c5c07683f527910f8e37b93cf07c61bdc3118f06a79f18748f743e38586198c37b86ef0dd6147404784b500520b0c1e5832307c60ed40d593cd864203b29e5c1e30ead0f8e1f083e2a79306ac1da4da5861a0ca26d1d0810eb931366d28c4d08f2368a9e3c1b30c294f1620a8466a787)) (q (ReplayFast.packedGroup 6 0x1014a5655b59ffa56cead28ce0ab5b56b42ce818f19e14c2e9858ee0862b0c54ad8c0d5065949961b683e7080a0f7c66e926503fe456c7c555af8a0a13fc6768cef011e4032ad6c18519b13c3e3058f0eab5707ec11281ff03fa336466d81270c1651dc7b08eeb877e3baaad4d1a519c5569e3ac8cf6ab4b40ccad1ccdf2b430a44672559fa21e3ed2acec6fb1ad9566e1e5809f03f15666acc8cbd08f23a7aaccc46d08e633326aacd151aa916b62d68738ab2f16dc7ae41dd83ba1d5aacac173032d05ee0bd85c0961718745854d83ab2a360c2628ceeab2b131c2608cecab2742140ca55918a4250ec358803508d5563e2ce8168ab1b008c232558b83ca561aac4c41d1da93fe67fc88b2ab0f01540ad558580ba056aa4ec4c1293942761028eff0f761f6c0b2909d034d560e07c848f0a7a3f7c03d5581a34a468c17e557f9ed613ccabec01508ad55eeabd8e1f1c6e0a4c656557baaf60a6c14a8c70aaf7381c1508c829c2755ec70982a318d955ee14e829f192555e609681b89e6f067c79b4fe182361e5c3c987991f061f043ed8f811fc20692abbc47908da3302a28c4831d4d50b626c85ff2999472e32b91ca9e570ee4795499f933e173c2ec89b8933f267c2e989a4a4af022c047861b0c26022481a86f9249d47362a685cf0ae53f3e37c861f088651422fac4991f9e17d2812c7350d6536ae1e191b69abb1aec23f92569a9f47346a74d0f9a1e36ac0e48d5c9ab34fa4812942c9a23072468849bd937a35621bcc15d06f142260689088992b32043688c94aaeb071c1165573811a022cab85021811a022c810557187720ed2890c08d01160eec890556f8ac2185a880c6f9220155b601a8033069d55ae37c8684aad3051c0b785e9032d30ae30f844318564442ab3c0330ace4384a5f860ea5431bec22492a0aacb0bf4ab1c101015d5586333826b2221557e1d78738867318d43ad4135867204d41ab555d8ece1d94593555ba0460642aacc2e31f35555e3248203045d55563b58ae2aaa72b442998ab4aaa31d9c548554f822608340b2554d830e0e12569c39515a5552e1cc8395152155263058eec9143044c0b347fb8ff6201a3c2c7851141551e07b807aaa8b20bc4394fe99fd251f2aa1c4d702062c52aa0c7951a9154fe43c953d8bbe1d9c2f0553b905e2092a9cc4e521b954de105940eaa6b03e4a36553394a604e45f655318ed62ec2a97c3110eb94e560259394aa5b0cd415883a4aa571bdca94c6690dd5549e8f69507252d549630f9028a7131d0c9c455239c6e36741ba8e609f7b3ef49f5545b87ca4d8c3af945b0eb9224644887f8a8b7516c9b455218e1e1baaa8fcef70d7154761e590b2aa371ae4a8a837b0e71546618d8f69050e3bec12b91e107f5545e2d88ef6aa2b0c6c90155138846181c25e551180aa02d2a87c70f252d54361a08362aa171bec34355098c3e110c2c5544ba89600daa83c52328b55416387875aaa0718fc3af55018a46146c86943b3843a0eca938cfad24e10dde13f833b06ed1a5e35e8696a9ff3e7427686fb234153f6032806700d6313a0fac7510ea607d2a7dc55929f305d42e154f78c321d5aa7ac75b20e61d729aac11303fe4d52a79c40f093a485690a8434a88b0134a2254f185ca0c9a882c559220953be02e858a9e5f3c6c2a68f2ea9d305d40cb4db18dee0b0c1da83b10e6a04b478986ee9a2b53a468a81c91b6153b637c868ca9d718842c854e983963452a73c1cb038a33faa72c31b050d538e10080fb0f514cfe99f871ca9c30c6416854df8a2611a26d9d4590ebd345e30f85929a0b34140e481c51a2d341668281cb1b6535666ac8cea9aa3354467054dd87d21022a6dced529b3008c7704d5f9aae071c6b14d599aca071c6ac4d519aa2071c6af4d159a2a07146814a2f88de15bc51754d780a24cea4c2c6d11309535601f807aa9a73d7414454d182360592a67d19b05914e4628d860b24151cf62ea873d0d920e649c854cd8a36482aa65c5f1037553268cd8f22a98f0c1c41f54c58826141422c54c3807601ea4e8c9d1045d5306095817c87470cec1d154bf843a06e2a5ec05f2977110401b54b9810a020c68054b7806a00cc1a782fa906707fc4198f8a808b071c02280968f3b20b43ce54b587260e3c554504981f64122a59ca1904fe2932a58c6610d961a1aa57c255062a0a1aa56c107061e0cb2a55c519083a11aaa54c8f923461a2a836c47520d9529e20b939ea4531bcc91454a589564382a51c31d0519528609c91cea93f05d40cc549d89fa14e22f3c5e70e9d526e9e88037028a0d92335c66b08c21ada7ddc33d07823d4c1f48fbb0709526639986110c2a10949cf54978eb6525631a94938a3612d2a48c7370b81523e1e0909aa91b017c4af548b8c6a4f4a9c5cf350bed22a62e588a927163c6aa44c5f31b7d3e1e108808b021a3e1aa43c211037152160ed81baa87b00f408a81c501ee069ca1e807aa90708342cd940ea903142c90d547f89fe167490d500d821201b4111900ca8fb14142098456a8f704540fe81a6859b0b34164825d0dd151e63228203232551de0938f12a2b300f48ac547388061d5a81fc20d207d4e56206846f0ade10ca0b1cd4921ae058a93ac109279148c6081851109ae02bc01184b4a453198c37551558c3249d287ac27f0d3920ee42f883a8b4f) (q (ReplayFast.packedGroup 6 0x309c0bb91992bd905deacb8cf5184e01940fd80d501ce1a3c35386a919ee33ac286831519b2087c10c821319ce336c66e830b010603dc86887a119d23e840bb8287295e090467182b505a60ca20bbc0e101b60a14ade837f02ee454c66f4315ab2e33d43538cf70d5233ac2868c272bf20c5467982172be557e661380e7050e0934af655f3abe6337218acceb0b4233dc34781fb06da05a43df88392bf2117403c8011002a1dec185830519ce338c1f38314ab47039c0b888ab051a339466f86a72b4557ee2cc888d290157e62d0845aabe7309caf995ec9f0b07ec185850d1f0a1684679821d19b6456cafbc0830ef53e162798f85010a57d60088ce308ba1a3c8d255f3ab2e33d461380f701ce483c8cc8ceb0d1e1a9c67b850d21a257663408ce8ab2f563c613551385c20ca24e4c8c108c5057e1b68286804f09546718085049a337c66c959706361684679822304821a3c4e480272a2633b40af95d7821e33baa89c0d904aa095c336803526623c1630391752a25009e66f8cd90b4233cc120802d004e008407685150a3633bc676815f1dc2309a0afc41300d600fc7f68f051062057c3b949c9849a337c01680272bae1ac4aec89c919d5575e2ca80352be2575c675559784aa338c1268cdf0b2a00d40168027060a33dcacb907119e6168467586b12be314842355597860a33dcaec9596aba3087c0be558f8546339280ac10700a33b8467a80512b1d34ce1c09083202a34cc6775015a18a33a4672908319ba0e0467383ff2bbe0db480a86a92ba211b46755015861e405414455d18d1e1aa43538ceb19ee13fc206830b08b2574441a55efa34657b6ade8cdeabd7042c80c555781f2555aaf3c4fd081e1272451c31b0212420c66e81ff21123d94770900d19d20084679840d0512168434788a2ab5f579c673908319ba07fc14f8291211233d467090c50636041c9858ee119d256bc1b68021081a0a24347926519de403467985a11147228c0b4526591f20dec39c90c519d2103418d95af21063374381846d19da116441a8eff24ca52b2af3d08319ba07fc03583712bce33bc27f829119c20a7c67a90c5020e0c3c7708ce90042103423682890d1e1a9c22c8cf7106a20e41858eff29c657a60068f8aabcf56b4af2c29119c1574640d83daab5b420c1e68d33861e426469983c30811568e14f8cf4a107420c67a810519ca0a7cae8558f99be0a7c67254d9ab463382841c10529b233acad695e519ee339c189908119ca063c1968cf107fa579c670830706de061466c820b2b1e420c3de55e787861a9c37d9580a9b30414ad18ce129b25722af2d5ad19ee041418f84050659568e08295a2a08f082c0338375001e3e5c7d28fab00260a02007c00d001e411aaf1c2ff061e0c446708ce704920dd48ffc2810fc647faaf0ccf701d6035c281854719dd577e0ff82012bbb33641c08ce6abb3036406a80d701a25764aedd5b9184d576635382a119e9575e2d095d58eb233caad3c10f19de13f427f85010a0633b46758cf319ee10742de9340ab2f041c613810f19de035c1498ce12b4e565c14455a7820e309c1498ce101ae569c67595d50511569e0858cdd020e309c0ff808500ca043c67780ef08f2351c2d094d519e61e243c6883f2b960c14ad38ce6abab00d406c8464ab2f13f427f850119da33ac67995972955574e3578738aba33e4466f55cf8212568e7c895a2ab9b0144ad1541190aa21447c19410ab433e447708cdf00465724ad08ce0ab931aa48a68464ab7301b408380ec87af020c061800319b60f5c4ec839d260f070c0dc463384061924319522181de034ca6a807b052e337c01c8ce1049a257a8bbc07502160644adf8175021e33bc07780d92072437c6758fed08f20a8c41c8cf50f225354adc5039821e33bc0858cdd01de036406a8ce922ee51b424287890f22208c42d8f270a6e17c4324864119e51ab61c08ce719ca0c741bf95bf02da05c4037836d011e147407680ef2b9233c40c38cdd2072338c12a86e525024a9c91086ad260d40e61ff8201010a0c0c0678f791036070c81c83d719b60e740dc55cb810a0c0c7cb55c980ea1724085819aab7f3394adf8c2709f605d40b895c519d6570428585050a1a33cc6768cf72b861904670860706fe0c7439c86e12b8f1ab499f55c588c642bc1bf829719c156fe0c495beab870a5c67250098602402467155c18a161434ad38cf2ab7f0614ae095bf19dd57060ba84ff09fa33ac77b8cecab7f56fc084819aab7f066c0ba817100de13eca6d8ceb0a0a14346768cf7011e0c4c07655bd853a33928a9c2fb22a51c0eadd8702ab731a0466f470381f6104c27e806d020e43148bb95b919e61c0c10081ff03fa339c66c8cdb0312022c678907120da33dc42a8f9528fa11642ca869522960e046704703ab7233cc862917719d2041c07d8225082601ac27e80872b7a11644188f95108221547cb849d293a0bfc3818329065a33dc1e18759081156f6083868f1f223b846728cdf00420a449158ce0ab7343148bb80fb09fa192429b88551f2a56e2addc46d218a33a2adcd47d0b42166466c95b7831233c24e4d071139156be28595af19e556b60c28cd92b5a14348628ce9031e33c490d8835106e3bfc3bf8ce52b6e3384184869506e60a040098166ab6f0414adb836d261556de0b4820b19ce) (ReplayFast.packedGroup 6 0x309c7c2926519dd34b68688f8b19d23bfc76b86810f1e33bc66f847929a9272614780c7220633b469689c919ed34b601980311a5a1ac4370834928e1272617f80c700620a1c8818ced0a320a3c1828ce30dce00cc1a489c8a8e32304af85103818e125c0189103287633da881c28f0dfe243249bc031050d0a3e06382ff00620a1c063828f19ee0c14671924306160fc4673428f818e0bfc0888031126e145c29085230a3a33bc6758cf319da440c147836d247a51c466c85a1207e3c04a3e54718062031c17f9103051e049c095838119ce51c4aab523d88f256ec61351038e3224de06382ff005600c402895b9184e0a24371c6a7074f563c67a40c785fe00cc00f80250056014467083070602339c67180c72b72309c3719371075a0e9c49b923d20130a4c66f493799c20c1c673830919ee5754670830119c60c2467b86e519da1b3c1838ce70dc60eb466d839d0056031c01290c919ba402467780cd0192044401986490be6440c3e48845111e128431784130b2a4d0467546e399c2014401582ff018e56e4613830719ce00948648cdd01da4024677830119c60c2467b80cd017a00cc01882d11e461b8c19183fb069223043ac95cf0e1e33cc09595f119b224dc67540c799c20c2467b851d19da148467584130a4633cc012900919de0c04671830719ce033406480c701860bfc08880310e2a0b2c16882e1073a0eb466f8cdb048617cc88187c50f921ddc447803f0c62309c32495f6a0130c2467b80510a2e4022ae7c6e30e714cc6321848f17594c961a39325266147fe18485a10d2a47faad4c5030a1a14246778ceb19da023c45d5591862603b4196852323d9555e1818ce2a823082c033829f282253643c4878d105e1ed40b48f8b0b2a003400a940b19ee564467584ff1166572c34795a8a9b30a7ca368ce905f601ec23c8491091e33ac67a8cf111f21aa42d68466a823082c033829f00060024002803f1f16337c3df8f83234620e434788b319d61ac467b940b8a060c2c7cb515b8216206c1944f859f0a043c77080232062337c98595c91a6633ac66c95af19c93ec61898fb0a0b3572c6714ff9a106309c7f6d5c319c11e7e286806b060a02143cf820f0406339c66e8f7706221fae085832c8f3f143418280851fda1e7c34a87ea8f3f0214182850d00d60a7c3cf4fed80d60a7c3d48839107e1e2423c868f1ff13dde1fe829f080a33741018f772aad20de187832909fe146c1ed8ced1fda20dc44b881b19c60c14368870c90370b84af64819860a502a1edc68f20b2309c1ed87ebabde33821edc68f09fe0a7c03580510d2a33dc29183130e3a1d643678ce707b640140768ce3011609243f58cda87b70c1c0378cd904160dd469383fd07b6206440d8f832bd2033a82cc05121063374844870319da146c7fe95b919c20c4c34a8cf69f0b573c67044f389e6115a14ac29500463b8a14ac51f210633749ff84630b2a16c42de8cf119b20a5467086b10d5233dc67a898b22b63e1482c8cee9f0b140c7c2515b80a20bfcadc505999ea262c02881091ff93e160ff8067053e193438f848d282214f214ac51f08c616f466c85b70b2a4ffc34780512b9e33bc7c2829f052a33d43528efd19ee0c244bb904719b645746734f85ab9e33bc2818cf724d20a5467a4f718eb2339a14ac2952066337a468c77f23ed22ae11783ff19c90146672805119c222ac82c8c2691573dc44558cef053e2344675805119c203a42478485092233c46748cf51dba437c82b868f0d4a16542da8cf319ee33647c28309208e25dc673821b19b53f5e9348cf49ee322ac6778f7109fa33b42808cf311a233ac7eb951719e13f5e0288ce1115633bc7b8850119e6088c673822119b20dd410b8cdd043a456c14f864d1fae20ca7b8cf7129b14166819829119bd3f5e06a80e71fad3dc64558cef053e014467090590106000c0068cdb0432086c66c8ce71ee242fa82cc05119c2416414d8cf4ab5b1db44695059ab5a33744558cef053e2344675805119c203a4aec8cf70d4a3b7467495fb060e0c046738ce304464a04679946d1b06192482c55fb81d2234467595d919ee1a9476e8ce9115633bc14f805119c201a40fd8f970f1a51b2aecc8ab19de0a7c0288ce100d207ec1848f970f1a0a4ca3695d919bd57e62da8cd8ab5b22ac677829f00a233840fd821304220854ad68cd8853f03e407d829eabef420c66e48d191a23364af9c21f04421d7aad1c46d20d523464558cef09fe014467081fb11a2337407d95a30b4233cc111821d2b5b339c66d915b060e0dd4afb55a3915633bc4688cdd09fe03ec6a394d9984e0144ad948d1915633bc27f805119c253641088217042a309c66d8cf319ce03e42d088d09f0b142c7c28ceaa0270dcc6724f858a1e141c67b8ced083a49a2455c0e901aa151a451d19b05a10a7e66e9083184d05de354828880a307ec06a80e700a23364110821319e633740bb88a3051a22ac66f818919ca33c4ad1829f0c8a33dc67a850f21861aa467495fb19d5228e028817119b10146451805102ed228e0738287004203547708176862b08743af4051862a1a3c06a80510d4e1aa467b8ceb0a1a03548618ce906da420c66e8f8519de228cad68ce69f0b143420680fb08da3e1422c8ce7106a086c1118eff22b640fc679431581aa039c809417781ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c67b95a921a20a7c07b8cef19ba101484c415f861e33940bb8cf5202a0a8c61340c9861e0a1c84c836d1fed031e101918e804b043c7d8400f984e003c0388fec801f003c0288313201d003e003802d003a00bc047898b19da33d42828ceb0d4a484a003c033000e33ac14a8cdb025a04bc00784fb0a1a142c2828cf719e633b430591030979003e0b58cf7001e33cc012802b018e541c66e40c782ce05ac67b81b7001e33cc0af86a301923364063811125f505ae0078cf302ce057c351829519b6001c67580c919b2031c08880250056014480e8cef02d633740ff8d47184e56e428d8ced010e3daa0b5c167001e33cc35180c919b20e9c670815f018e001c6758695208e339c20287ea82cf1a8c1d38ce1000e33ac0648cd9018e059c3598cf70d2a411c1888ce682cf03ac35183a719c2003c679800719d6032466c811101760a7c677816706260c340b58cf719c61ef434a88d08d671a8c1d38ce1019233640638111063e0c646738ce304160dd480546a3874e33840078cf3000e33ac02885950d660a7c0af8cef01d6059c189830d0c8233dc671869523ee346435146b3819233641d38ce10d6607fca3846b3819233641d38ce12026032466c80c702221acc3d18cf7036e1dea3d1c0c919b2031c088877b000e33ac1d38ce10d2a1bfc0078cf3052a336c0198085010e274c6718ced0a36182c25e86e70d711ace1d38ce1001e33cc14a8cdb000e33ac01980eb0d6602140438ce319da0c6430584bd19ee1b9c3fb46b381921acc66c43a7861e0e9a351c29519b6001c67585f10c161e8c67643a7874e309c14a8cdb025e00cc00f8025005600c4143828927ea1a8c80a43a7852a336c097812d00621ce414486a3074d11ae28d954882bf0094015805101de0a7c076851519dd003e018800f19c211ac18d815f001e3384235831b01923364106800719d6168414a8cdb025e04b406381110f523e94042808719c633b41d692430dce1ce23d4c031119a1a3c144446b99ce001c675811101923364235903f0f7e20e47c1800f19c208342d08067018e1ea47d295cb2be91ea614a8cdb025e0c3ca69868f119911ae007846b19c1003e3f1800719d61ea467b86950fbe032466c820d0b42031c08888cd001e3e923f1c0c9202633623efc00719d6032466c8111061a0c446718ce706ea1f8c81f47a981923364106800719d616840638111062634b47b581b7852a336c0198031010a021c6718ced0a3a1b9416881b709790a563ef8cf71dfa33840648cd9040a020c0038ceb018e0444012802b00a20c4c69687a901da043c67784ff27fa1dec14a8cf28f531f7c67b80c919b20814041800719d6019c06384fb0a3a148c28b87a919da33cc67788390826168491e84568fbf3c44075800719d63bf4670869501923364102811100a20c341888ce319ce0924af1839f06ea47fc2ca88cf19e61f7c3e1892d03513c460038ceb1dfa338434a80c919b23c4480988cc9e23032466c8efd19c2404c0038f1119d523360038ceb01923364088802500560144077829f01da33bc28a851119e623346764efd806248ac0038ceb00623dc418d8fa1050e0db4ae08efc9f431a3c0038ceb019233640888025005600c402880ef053e03b467785150a223f046798ced06da23327b8c0c900623f041a483849e23143477ec0c919b2020c10286b38222031c3bd40078192336400386b308d6001a359d01319c10a561ba8f7082cf032466c802500560144839810f19ce3ff41ba8ce0800f001c28f8cf30192336427d820d0a2633bc14f8111018e146467680870ef5001e0038cef004a00ac0288efd021e22ec7d895e0800f00cc232868f08c6031c14f8f1119e616c46788295184e059c24787bd1dfe1acc3bf878f19c201ec00382809e230a7c01984650d1e118c2b28595019233640638111041a14047d28083001e336c670812d2ba51ace01880511dfa0c3c359416781923364088859502cd3bf60648cd9022200cc77e830f06220c346708ce719c6118c23285950d1e47d43f1c7e323ed3bf60648cd9018e044401980250056014407688bb2b7203bc0858cef184e33740ff8f8b0ef63bfc04180030f1e336c03d812d025e124477e8cf48d6756a467b86b1051111ae187803102bd0326064846b062633da235d4f10192049c66d8083025604a4063830f19c23e8423595a5184e0a6c67a86b30d4233aa359cce100d214343d080f71ff23372235cfa10fbe03241878ce10622339c1868ce308d633ac35988ce88d70324093831102521bfc075803308d63c443b14fa1824e336c064831119ce0c34671839f061e338412494f101d6031c08880331f421f0c15c81a90d9e1b442f884bd19d953c606480eb024e336c012802b03fa081c66e90c919cd487e370921ea8e3337484195c3184d4996028829b2bb5487e25e84b70c361842881c6e10e7134b6012802b00a203bc14f80ed0a2e33ba064c0c91393338449bcce505220a5c66f9033184d1ace1b78ce4851f0b4490f82ca819305b449b40c7819233dc147870f018e0bfc018828881930a3c06382ff00621bfc185830519ce338c06482870512434c37b94f107be0b22064c0c705fe00c4143828f060a338c373830b19ce1bfc4e48ceb018e033406480bd05fe0444018836d06920e0439c8cd90ad20a2434786b31a5a) (ReplayFast.packedGroup 6 0x8747b0477b868a50e2386d17509791c0e229869c8dc756642428cc48d67043c77446b18ab25422356c5e9222d1a4609c922d0af1152637d868a88b71bfc91443db8dee0b0c37743d7895642321c0c0ad01ae040c2a482ca86ff040c056437b877e42ca18fc6fd23a10a8639a838285030c7c8c342559e4a0c920afc10100ae02c47d186231e4a3f0a066c121290903266c481c719f50146189832a804f135c895802325d5004e07d9096801f0f047a940078dea434a002c3ad231645047b0861d2b35000e3818c271fda000c3818c27000a339c1858cf70f463392002c003019a1c0c6138005000e57b2001c003001e33ac06480d901ae0344028810f2b5233bc67b84fd002633b4670841d24ca3f5a009c00f19d61c0c613850319ee1ac4af7400f8e0613fc286850b19de33dc0078cf2800f032412680d301a21c0c613800706f6004a001c0c901a603443818c27000e000c49b8ce1000a0dec672829d19be0934009c38102be33a2002c37f19b2032407780d70e06309c143828d1ed2337c1508cf5021e042c3548cef19ba33ac0138d4680070dfc66c80c901de03643818c2700ca339c105810f19de000c670837505360a4c67a800519bd000e0018ce70e06309c45b8cdf007e03241bf8cd9021e33bc10580ef00ca3f04a57825719c6572c3c694d88007339c0098ce10502000c6748007010a338c12a808719da0324069948d19be1c0cade8c2680070a04006800306da0dfc66c820b019203bc3818c27021e33bc2428fb900f50a0614095d701910e061269152850303240778703184e01941bf8cd904163e5c7c1836d000e01440858cdd1f0250446728cdb068a4c1c7bc401386da0dfc66c8ce70416032407780d90e06309c03282930536337c67a810f19de00161c0883f1f2e1dec3c48fab000a004ca36807b050233a423c868f1dba33aa1c0c0c9021e33bc1bf8cd901de1c0c613800d1f161a0477f8ce90f1e51b21bfc3d702ea0dfc1c08ce086ff03240858cdd07ae0f6c67585bd19e6080c0878cef0a0216d4678864d0e06309c247837f01de0194582897f134d0f6e1bf882f0192042c66e810f19de0f5c2ca80ef0e06309c003847909fe4354a3e845b19ee33b4347928119c60c0480182030dc50e061bf882f0192043c67783d70b2a035c3818c272bde1a3c90185bb19d6569c8b6437f87ae24dc670837f19e216bc7ae8fc10192043c677810b19ba0f5c1bf8cf10b6633cc324893719c21f5407783812bbe22ac673437f81921c0c613893719c21e240878cef01de034c0688007091e1acca368cdf19d222dc126837f22a50f5e003805102fa1c0c61383d719ce0e047f643d78192042c66e810f19de0f6c675800700a205f4adf80ef0e06309c032820107ae33841498cdf0d5a1a3c34a869119ee33d43408ce9207251b4676878d25024162356c0c901de1c0c613829319be434414d8ce90d0233d21ebc0c90216337410083db19d61c0c613810f19de11e4003805102fa56fc1b680ef00ca57bc672868f07fe43448bb8ce919da488435687890f1a33dc40b83d728150f6e003805119ca05f406480d90e06571461341b7897e410a064c703184e1fdc67a80c9126e338435495ee819306dc0648546836f032402881b719c602341ed41b785561c346768ceb0e06309c677847901921fdc67a8051126e338447c81b71ffa1bc44c28cf68f3f0c34196479b861a544a386c0c900a2023c1edcffd1391032667580eb07b60324196429f8a361d6a064c9c90f361d543a887f7053e13ec07580e501be33d43818c2700a256043538cf70f3e33bc807851119e633b43f787a9050a1e9c66e915b080a338c67383050da21c3440f80c88fdf52bc45b82fc8f4f1c0c61380f721a2499c674479f8f361c0c613883719e61e7c40d8ce28f3703ac19443db81d60ca43818c2707b60bccaf643db81d63c1c196429f919a33841ed879b19ee1a54675829f1db633ba14fc3db119a33843818c27053e0c3419282e120110a7e14f83db0f3633dc4668ce10d2a33ac347912f19da142404383090e06309c67182490da2234467484151dba119c9ff80eb25f233cc92a82d30dda206499887ef19e21e9cafc48d18da2149c2848041090a360ca7943db87b64204a97832887b723346708321178a33bc3818c2700ca234467584ff07b633cc1498cdf05c2338c04283011eee1d7a468c68f00a2234428f92f10a4233da468c07311a203b25e2c68f00a205dc67b869519d6144c45d88d1805e1192466c68f0e0657bc613488d86262f123fbc7032b2d1f8e770914d2b191c0e80a810720663b846728cdf00461c0c67595c92bc91c0e38195af19b11c0e3818f8519dd1c0e466908319ba001c02887e3040608040fe8cf319ce336c2de8ceb0e0633b428d95ab0c1612d47b083ab23f91f8e028810721121fdc3f18cf30a3656d23fbd08319ba33b438187f719d51f8e3f1807d083a5724ae68ce08fc714048628ce90fc623342ca8ceb08da10344468456919b001c028817d1a6656ca3fbc1072b411f8e8418cdd0c9a56da3efc4ff08da3f623d4c20d041e57723d1c2a3053a33d466f86a723451b8e85e8cf28d6700fcaa3810b19b91a8e331868a874f04340b54295882a49a20dbc31d0d4e47ca0bbc10f02d7145c2a3416780da497a0afc30f02be33ac144868f00a2)) (q (ReplayFast.packedGroup 6 0x4304a4684ad1cce03b423982ff20053f2e089813b0f561ed485f88b71c611eb66ba8ca7007a01bc03187ac82bf05041e4836506863d340af842b83de07e430e941482bf0f241b5810102bd0506215814082bf015c178831101621be40af47ad994e0d440e181410f5a03dc6fc40e1aaf2484c070861b094e4f42215c10507923e441b54141994e10ac6ba803d07920d941a1836b04a245140e1835100de4704858914b03ae061c2ca8d3d1cfe51a48c187890f1620bc77a81411cce523402f807328da39e2215cd75194e00f41e4836b228a070c7a683511b32044c2158239027637743d587b50f8246cc7188fcb287f45ec72f51b39ed252bc72f90751cb110ae6ba8351007a070c089813b0f621e3c3d787970f5601941e4836506d645147a6808b03ae34f404080f12306025ca388e6722fe22dc2158e59236638c2858d1451e9a47040378d751bba0454041803d00ca0f241b2834306d609440e1835102761eac85880ef01e234f402b82f1227e45fc01b8e311cb2102c8d950b19aea0d4401e81c31bba045409d87b10f1e45148e0807507920d941a1836b00f651aca348e7f28e2399c2398e710b6a05f40c3943f01aa07cc02b90b0a8e3017c0398e710d0211fc7415469891251a402f8e668f5b329c6ba8d9902261eb2a36d47d1ce1487690e81c0a8d70f1c138836aa8d311f42448e7100e6399a803c10f0a8d39764bc900728f920ee8f683e91cb91b4e2a8819f0da512562e68f1d10761252a2acd330d7150f62e885510c52364a12fc2c10ce2097aa1cc6cd251550d62e48194a82315642f4858aa38b47147a05387843a06f20e7c80f102621843e888831e82073c3229386a5a30f0c8d592d49e8f4a947a392d0a7fb2dcc3b58b74a7db1db45ac4b818eda2b82515c76b170128a6514876b14554f9ea138fb6a727105492f8464a717156435685e922ee47f420a858aa6631c3c8695329820a3e42985c0330046056a983d3ff1b694bee9c583a2a5e33b7ca0485c2a5d73c64ac2522da45a3d02968c3cf07454ade39a8fa8a55b1d543a9868b0d46526231bc561242e08fc31b8610a5032d345128139153549f62b0863524fa43342e04307860e0c0c7125271a38a0d62933c5610c6a49f43af8739043655e28f5d1eb0b66433489a52658e6e228a92fc63d22e549463b3876517f948f609495d0a443360c30a5213825a06fa8ffc76b17b547f60a38155006d420e0fe9082a3eb07f4a1e4cf5808233d28f9c4772aed129e25395669b630ef46d8404581e601128e8c5eb29d125e62828978a3731304af3518f89fe568a426c2e31099461e083930a80a3043c0284fff81123ffa8c1c0f1298545de2f494faa2db1664a40516b838a51ea87ec61921f933860f28ce099c7075467150878de6421a8adc0812971070610c81c0a2a7040ca9c4ec587e63b128a6c06d28d53e7e0898f9ea2830efca1a512b86924f9a881c3c328a943d61f5935ea1ab18ec95b50b38a263e4a4e1c9c3281d425e77b926d09e9422607f90dc995303fc65447a78c161e9a7a8c05b1ea1420e0799574a0ef13748948f4b219d416610294d0a08f0bc40af503f8d6a119281cc4010ead407630587e49d2b18c444387d48dc71b8cacc847d08ea11bc65d46e38dc63a54244848119853a5674a848f19711b8e3718e96921324247384cdd8e6a337218dc31b05194026361900895d31cdc960860913b52b7e56f876b15d140561dc946886ef1d0c1bb50138fe60b7a807c28504bd402e2298f2ea0131d1422990f49ffb19848884ff98dfa279a753c3f70eb91b8e3718ea6839f04e40e74ff781da3fb631c908a8cdb19a433682d09fcf04a41a74fd98c3e162a7d7c0851f5d3f5e871927a9f871afc9c94fb9858e097a7d8c3e524713eae19a83589f530e141c3831b29a53e96712839f1c513e8653787258ed629aa369c4990e4a1b4a7c2d445032122ae1f488aa9ef339743af4ecd8dea3b327bbc3e51cba4b02351c6f30d4523e63ae86eb079a23e27b8c5612211113622685c29edb011c219879d012d33167598e7f0532393263eccc518f9351e27f8d4693e307fc11643818cc60f5c37c86a313e2093c02b82e907013c961e084089e231a9ca514efd8e321d6a72ec4092a0e1d72039c07327d9360e0dc81bf043a183a699d0af08c534b618d907690ef00c401a9101270902fe2ef887310ee20bc3ec8457019602fc1164d198a1619142cc84572a8a177a67dcfe70ebd33de418878b08ae02fc03d41418ade0502317c5070c8a18ba67ac48928f23ea4aa34cf3a0923db481d4cf1822a45623dcc50722d50ad612487b9056933be10a823f01ae0fea676c2b1265133ae09292d08f0b0ddc3c293888dab1b548dc83a099d31bdc7834ce7a1fe09c42a44ce5824206ea671c121042206ea670c0ff19bf01540574cdda15e119a5d4d3d10e712b5e56b8ba91795336eaa98ace99b31bbc17e851d24193316abd82991c2531f6abd8e13052e0a4463e4c27806a0b24167831924a12f161d688fc939331ac3248cd4934f0f1c9e88368930b0f041b549378ab2445ca7d858b02aa051c230927091f30aac1d048d1879607ca466ce611cba0e7c6f148ab87820cf4a478f5308120e0c02d8406906f3c841c5481f8a22135c25c481b811e146c8c147f7877210223d4c75508111e9e10e92ac8f47) (q (ReplayFast.packedGroup 6 0x51a63b69468a9d319bc9d254d99a4e36a2a68d3310cd2547aa61c3e9235947ae8f5927ca9771aac2e354b9a9722e8a85cd0b90c2552e63b58ba0a9470f347da51d38cae474aa29c66928a552161e28623205152061f493b528f7039c06a8328a8e31dac582546da6be51ae5b494698ede2eba9afc76b26bd5146a988bbca8970f0441d543f80c653d2996d32d173550be5dc876b175920ee031883a834306840d18f7ca8131d945dd538f812207ba9afc76d16cd2e360188b8ca1175024858908a8d5f1abc79bcf3717794cbe3b58ba6a6471dac5d553178eca28ca4eec3bd21950f6e161932307b5164622489dd0b2102d605a894100aa1642983c0b51282015c3515225a83e0404195502b877e48ba708c6750e71362e39c8d2780c640aa22dc2ab08b527de31a85c091af010407b88d69327018c4c99107057e159a49fc43d1fb11e7e085879e922b11cc72046978cae1a5a0b0c40d0865039613886fb27c1034e39b85c280e30a7414b8e1080df318c6558649194d018e0318d2701ca034c038806f122a1d9c3b5854713ee058491286270c96191c49f875f080a362c1b98df09c0711cc70148e381260b7a031c06311c50d7619f835ca23f186488f52f989fe115a95cc5f1034d49de37d951ca4ab02ec03d521d840608b2909c37106de36520d2c1a51c7947de33488dc9eef43349a3914a9e8b0ee41f28e3b1eed3cde3b38bae976f154479b49b5976e33444da8eaa9a5f059c2f48d2f0782055c7a989851e8a47dc7b4923d042b40cc10a8190a3ef45ec1e08f78a04b389c14b8c9c8d6f1cd439b86b7271e40928bdc8f5236d059e1e081571ea626140b3917b01a247047c88196a2f7055c4c28d2f0e6e163c02f834322f652ea8f9c6e90dde0c64a6751bd862e49925dbcbb723e633228d9d1b3166614c459d51b38a5a14cc5a251878ed62d827c2d14b1f0945ee1a08d2ea2df0cec19a8a90a2d3469448d4c678df2110c30f8c66a28b18842c9513fa6a24ae26b3c667049a1a1a6a7c4c3116133f667e8d4e9a37346c0e481c71acd346e00181c51a3543063a8931724a9343e045927699fb343c0e581c519f942fe37491028fc734fc0e58dfa80db1f8c819806d272d3abe60f92cb17d5140e281850f0a123aba036c06d230d3fee7fd91170ea2391a7fdc44b0df2391a036c05300da3b82357c7652a6101b620a805300da034406c8fad08ca118c14286af1ff511c623894509d5b3a94756846d1d651f7e3a68b9889e7131c023846d081a1f7ca9d8434802355fc00884f29a1302040438d089f1f020c7c750b18c0e146ca04505d8b8636d439b8ffaa0073afc2c84ffba74a512a7f7c31d050d10de2b7804b086d3f760e18f129f971d945a24fab8e72159e2b48567006d057e021815e9f3322d45764b71a85e2dc27acc043039245ba778d09901d6401a760d27b2b0a1a2a6d0c4eb21b936365718fab16b52f8e7608c1f180a172c5fa4a018dee19c416086ea93ff14745f147e3ab921aa401a87e301ae0a224fecef10d6923de04688f6927b020c7cc48cf84360eacabc47ef960a2c8c2298b16895b3d643a4435d87ca0ee41d842b5a60e3bc2137c5db0bb229aa0f3c203041a36320d2c3731b4105062b085c0803735d41a88f4d0282006c8668ddd022a079c1e383c1034a444c2568d3d0086072409d87ab0f5e1f043ec826f062242841928df901de07f47ee8f6e84df072408a8e5f20ea39649af917c834b079c1e081411e9a006c8668ddd1aea06940e281c91bf234f41098fee834b079c1e083c71aea05047a6801b219a377408a835104de0d9c2568d3d008604ec3d587c1056a039c0fd821f22fa069472f839f1cb10ad68bf8e5920ea459472f426f83ce0f041e38d7502823d3400d90cd1bba04541a8835d06823874024813b0f561f04a0e8e5920ea397c10f916483cf35d40a08f4d003643346ee8115010601bc1a88f5306d60d948e0825106863e8c8bf88b71a7a3964718804303920924034826f03ce46f465382b5081600dc02f8e67081a39c43d6817d0b6a456473f47ad843e084c2048f72856b04540418ffa83cf03cc0f3426f808601bc169826f27a2102c3bb8797012a3f440f3c0f1194e06146fc415f822a072482e401b856a02240af81411e9a3e8c1b59113078e0f040f3801b22f61dfe3ae95070ebd0ad60af81411e9a35d469e82b51c3a0dac1b39113078e0f041a18341290e37740e4941d1cb20b544fe89ff14020f3ca1f42b582be05047a6877f078e0d941a194871bba3d4c1698d9905e60b843f78e591c62085415a8e5e8eff35d469e804302be366408981411e9a0d448bf810b227e396471882151cbe0dd485f87b70f7a3bd48b4877f0276102c8fb81c90d1e377410890c706ca0f0497c83250626119474288cf1ce1085610a8405062224f41fd44ad8282015c997415f9aea36646fc835102be556c69e415f83fe044c02181cb01e604ec7b787af0fb23f720a0cf4d06a235d40e183c9228a05041b58365068612b46cc815f1a7a10ac0218fcb1cbd057e811815e895b057c1e481411e9a408c0d6d21d03dd057e1e4836506860dac12881411bf245140e18f4d06a235d4653803d02be397c10087ad1f96366485891c1038218740fc805702024f4404481e3038242f4740819b229616d4738850b0b2a37e465380f7035a) (ReplayFast.packedGroup 6 0x5dca1f537d984a1dac60e4f1f8a5e125621784949d5f10bc229849498574b2c7578b9c967f43fc7d691c880c7018c6154103967e18a45a140639f9e110c30f86f9284a4b8402b80632ac202b406c8103097a3c7a5bbc55b16ee105c30a49f79f9e30ac888814702aa43fa1b4c3c706d1269e06880dd065923d62b089f68d2f023404482fc86d323d4138836902a6051434b843f27a20d8a1b4c2710dfa0da44d3873526f9269e13888f506d2269c39a92a28793431c1e4527d8c3649f25d2cba50b89586e1389314ac331bec91756178cc23eaab0ac73506860d04345843f088e00dab09d4e1237a1d72af1cfcf2ac210f2aa2c443223d440690f8ed12201518e37d9462a9db1be46b694ec96ef156c5bb9154a9ff038c5a553dfa5a21d5a9eec66123914e4e6b6868ca6ef4b4c17e4f6988824f424abcf69295e255a972c63f2a89497e04f80eca3b703ec9aa4421a4be10820dac02b03690ad633082b49327476c4c94f5981ea3d6291ed393278921de01688768c6714043194f058a363c12212c733084928ee07d8a3a9a8f03dc6a35101a43e44021edc3bd07b5129e30d84a6a43f1994af14d09810634228dec3a9237942761be923c99b3336437547858e861e12002c21b000941b608d909c9fc3081c7f04ec581ce3b127cfc03d1f3d18be101862e8027080c0094f0588463c12212c425243d339e07f94fe947713fc83645d78de64f72137c26f0bad1a5e47a8ce68bb338ec9bb41598e821a5a0a4c14902b109be9ef826f0bba29d22e9d2e50bb2174c51d56118df21a1ab06c7352c1a4f42b07c71928b93abe3a38eaeac1b118435c560b8a8e13c2b04c75d0c7a516233cc3110cf10cbe178832ea6ff06649bf95d0955f2abc39c5607964e176458956058eca580aacdc7652b35473609c91ccac071d9c57056018a2a515a9e1d3c30ae1539e1999002a6ff066c08f81989b5b0ccc57c4d51843e1d7a072c3c701c906d61de8033003e4ddc9bf82bb036a03b2688cd5129ce34446d655ff919e086c1e4d13306c905661e490ad06d605649e855fd82a64f42afdc16f0569400e09c91c69e9317247a44f858dfa3fd2739c21d2005357631083c51e96054411c81f91f0a07ca65ccd5d1ce632e42418cc2a7cb4f94653847f1ce157e68fe86acabef0ac40498d30abeb1be492055f18aca3b42af7c3cd1ef157b6a5b844aabd30cd493855e7831610229acc0e726b157961e59234abc710fcab54fe587f23f92af0c10119bd4d0e095838492bb19844ae84152685577e1e1883aabbb43fc9d255d78882575aaedc4432ad51b263b287670d922eba5c3cb87219957662b3860ea0f7305c2ec8bf08d8b035c83d46c18d921d1c36286c11769575e33084492b513abe2ee8eaeabab469455386eaaba705c41c44b499692174c5a555cda32e065a972d2e5147957264c586bb0d1a1a1c22490feab8b1cd4ae1d2010d0d4ca60cb93290329570633391fc8d6317a435842b58cca0ad2adfc0d901d208fa9a5c3c5269556f6a2394d2ab770b3437655b7a442048430a55b58eaa4882ab7d3d3219a55baad9c05903f120de1a283df25ee44ec9648836ab5f156c39c55aba9de00daad4cebf27e9569e1fb80ec8b274b4417e4445882a4d0221ec61f088a16342c5843d23f9111630f855d1d7e47f42228592ab4b007c052842aa9df53bc2c655a3844603b2ad0d1ed0a464a5aacdc76714a155d6aba8fb68fef0f7c3fb544986925122accc6270b49565e1308fb28dab0f3436a52718a9a04e49388572a1ef0ef487b45638ac64efa996d32d17214c4e13093128aef153c2bb8fb6ab23154497d558f89661ba2ac6c7110e2603b2ac0c2b125b955fe8cd82cea5bb12642a8819f25ba17ea8f8d1f10bf555ee31a875eaaef009494b5575833e4e82ab3d33f0eb9555e2ac93bea3d718d48f54ee581ae3b92aa9d1a50ddd55260d593ccaa8b18f40765539880a1dfaa98d5311a6f54e426184c11a6d54e673284c71a7554c669e8e79098a399aa93d1b728b1547e31e8efca6f71d7c9bd875caa274dc439c550985fa5156080832ca6b755b469952878e661cdca2a4ff787ca4d6c960435d87ca55cc19f835d250e47849b48f4d05c2093c1868235047a338c7fb82caa0071f3c0dd834d26ad018e031900291ef018c47b4d0f80c6343a82ec06320b95176031945c9f57018c7d5456780c6159a7a2c0631e8944fe031913e9a5f018c697538b80c64e2a7a8c0631ea11dfe031877ea3fb018c8fe4ff780c63fdaa2dc06328b53de60318f78926f018c49b49a780c6269a673c06319cd206e031881a90ef018c43b4ceb80c633aa937c06324dd4efe03193be9753018c5d44f8980c63e22a46c063291900960318024aa0f018cac8428180c60a029fac06327e943fe03190fea9f7018ca934db380c636caa5ec06329794dde0319376a79b018c9e6545980c651627c3c0631f0d526e031949aa9eb018ca83514180c64502118c0630461052e031814a92bf018c4af414980c605229e8c06327a13eb60318faca6e3018c9b8537f80c64dfa754c0631d51440603191009f7f018c7df500580c640128c2c063230945860319160a193018c86450e780c6439a86dc06321b541c60319070a0e7018c8394ed180c63b42769c0631da503b603180ec806f018c01b4ebf80c63afaa78c8a51135)))) (q (q (ReplayFast.packedGroup 6 0x4de09b83c118de40cc09bc6d1026e1d1c2038ba307820dac0a991e10e6a1e146084ba387820dac0a991e106822e8a368c407026e0f0484d874718e5101e09b86c90e8e09c413a86d118fe31d45cc8cd31d0e101c5ec4c818a7e47648804c7f826e1d1c63f823d0d9a09c4202871b065131fe3688c7584e231fa5ecc2971ca51b4609b87470bdd04de1e086d106d6478439a8bd9026e054c072868927c246dc03986f91dc60f048db836b18ea062c29f88af28a11b4681986d098ff0f047dd84f298ef144c8034c758782426c2f7937f1ef131ce2f78c3da6fe10225ecc3c117b230f4637c36b009e3b8a61ed03317b130b6544876b15092f661e086d121362f641b58153026e1b348f083411df619847e08c2d0cfa30bc11e90a91b42440c8db908100e61ae2617c3c106d6054c8f083411df6426c94284f301aa0da40579102985b56748db953909e52f6609b85ee974753b41b4843f236e526a3d6d0af1df234ca368c13704e20f047dd91b72a7217bc279c1990f5a4a12166c4f30da104de16681370e952d7e136948c8da32d7c14c8bd88a530a8c14b8e4908f23942279c2a3052e409472b86d11c950b361e09033174504de1e0852921363bec365891d13de0f043a6836b2bce04dc8f091bd23c2233c1e0909b1df624741a0828b06861cd41b5874d02a6062ca4d8311059a0ca4080810f117a31dc7d08c3d185a31bc8fc84f2985b0a4464082d5185d13ce63a8c7f185a31b463c8c730d2a13ca61ecc3d23f20a7414b8de91a3a383c7048db9038e3d0a63bcc871916105c5ec829118df31dc63f86d118dd322e61a829118ea31e42368c72990f302420b8c3c986b30d46464c3d853a0a5c70a8e050da2383261bc2971c1d14a63658528986b321c2368c8898670d9484e819097df037cb07875b0a3e546a294c271001e3c940858da2801f1d341e0826d04ea09c4188832901a2526c01980d5211e10147d1867f0cee1a0400744239f4609d433f826d04e219dc34083c118663c941888329211e034406a80d929362fbc019800f801e05f43ab819106c214a439c8625084613c2619c2711823042c2028da298130a5c48ac915090a11e471f4915922a390a600c03d0076000a5fecc33186e11b461a4befa00e11a43714bd9992a322a4daccb913692f3e24284731b4d2eae02e805f06d52e8e3a6818d06d52d7e6658c9d0da2335a58cd10b247526ee08790b692134f944dd42af92120abc61e8ca6950f110c29f49ed8df23fd24ddccad1d0611e473b49038e6a109a45ed14723021d6a3c2d5630782449437d8271059a4e1477d94e105f90b361e091250df609c41b48323246a112c20b8da1270a3bec85f4137826e17bc5cc83c106ba1acc73f82cd1762294c4f18b5b183e3adc7bc95ff1bbe57d40cf8c0c859b1dac16646b3ac02401a166c35d0bde2e641e08bbd14b627ec5b08f792bfe377c0cf8c13059a57d473f86738a5a2f6a166c53f200e1be41b480eb0a22145c1668e7b1d121b4472d41378e9a3eec09b452984da19dc7d542af917a11b465041378e961aec1ae929b026e0abc5188a4d143228f45218a511446195c3808741067615342298fe2855f27b41ae85c90c4e1dac50d8a33148a29545128a3f0676492a09bd29b13da17241ae874b0d764a6c09b82af078224747bc89ef079a0fac1f695ff2a321acc33980d90202190429495f5120614bc5d58b050f0a2ce2481cbcd161a09fc48142af964e305c5fe8baf16b22fac3a2833b0cae114c2a68d9327563f8a09bc74b06ba0f043b589ed229224747bc83eb07da57fc4dd81370d6619cc09980d90202190429495f523660abc5d18b9d16122ed489b854d0e8a0cec8e949bb878226ea157c651055d27b6a3389ed0eb526ee0c5823d06ca0dac40d89ba8f0b195c38087848ce719cc19449ef87823de41f589ed8e3a0364339908093771cdc39a834328623b42339c35d0782449491a86fb04e20da49c28da1220514a600d8529031637e2294cddd038e34f209bc3c1026e3c92157c18b031a318c3598e011bf2415c2428df4855b0c4c38e41a19ef2059e3ac951a826f3d341b595ff1f463552064c0c90bda059a064c74b0e9a1b2c00780c9285d003e1e0948f001e0cf413681832bce500c1c340c98192481452740c98d9646ac1e080c91e9a0d941b5891d0e6e1cd41a1868104ea19fc13892911da21d5ca0b840b0ce6006c4dd8c1b13de27b45968c2117e62a1c5af8535269e14a413f8bd91ad6389492080e1026e0abc1568c11034236fa4ddc91d0a6614bc60a8b2516ae2f3c13f924101c236fc0cf8c088ce714fca6f84d3084d032636591ab0782054c0c5818d0306579c1888b190cfe19f433986f90df647848a7853f065246dc39b88cf27a20364234842727f6242424b80c917de26ec6014bef88a6167c60a8bef271a2f5258cc6cb252606348d58c01165a300c610827f08a62c646418e2d090a4f147154c018782579c18886cb252646ac4dd8b190a6614bc60a8b25179e114c13f83691c5a0ca406c846896330f04af3818b06221b2c949818d02a646ac58c91e11df63c341a0891d293610fc29f8e1d194e0a4c7184b198d960d84340867704da09c47d187390652423c69e80d101aa03647338ca71bf2071c7d58ec308d211cc6f249bba52626ec58c8bfb180214cc13f8e31284b) (ReplayFast.packedGroup 6 0x9c40a941a18112023c06880df2c15054e455801a80e71b34ab5401b8342006c1e08c7722f6054c1b583651f460d0c03984f1083a3b420a9c01b034231dc8bd8375225e054c7d184f1082a1194138936a82a744bc00783c123c20d0403981532936117c80384f1020251721bac1a1001e0f0423083752bfa47821bac3611da605143d641a1a2f60684366801b07820dd41b2834322010dd68bd81a10d9a006c0a2910084eb4dac803426d8d9a31f20d0c00f00360f045d181a106ca016c13683748343006c5d1800f07821cd41a1833f0d6e0d841b482750d023b4407094330946401c39a86b70d021cdc25f83fd116e3e8c5d5908101de08f40d084230906566c51a448398fe3552211c2af118230246328bfd184203946a482030ee90dd61b08ceb028a4efa00dcfbb001e46ac00d42cd9b32397c1ba8e30842b31e414e8c3682cf321c2e3401b801e0f0400d86cd2526059c1b58f4d06ca24748bf873506860854897807304e2417c9b582ad08461b3429f84830b621d6a10ad17f1f464a4c36682711da24dac10a8b5f20be0ab41668423971e2f645d98bbb131a2c1a166c6cd0a7e2424366853f084614a41668cd11996332461c8cd71926130c34a8bd4842b4dac366908728661a1425c875123d5059e00d800f02ce0d8402d814504e246dc87f848c82cf1b34647401b8782059c1b58365116e1cd400d86b50d6e0c4c2908215032e066c8e095ea842b3d341e0836b001e16d42d882150ebd006e1e0836b06ca003c1a183411f4622dc347853f0b2a0ff41a8868104ea09c48db960d29361a94840840b01aa03bc11e90c7032242f462d801b18fe28d41ca8a1698ff252414b8d10803714fc00d8d55262e2e5a62dc2af118230246328c2101ca2ff4101822b1882010c3ec8f6f1f2a045422e8c5a82cf003c330816700b60d841368271236e158a0b3c00f23c234bc0a9816708c251849e89125236d059e00791e10e6e31fc33086b91916059a63ccc79052232320b3d1e10e6e19841e081670811323e8f08c7d06823f02645c18b02fe170a0b3c75902ce321e0c185be975749bc35c4073975601ca640c6cd210d31fe187920298a304547b74bb198a22522246c739274a57c2241cbb10906124c243848d19752c669fc910b248a2c62627cc7f189e11cc2428e9298ff3a4465884791d1d2fbe3348562918326f44a484731a0a000c5f781c71aad158e4608563006d31d68979211121931be6bd8d7d08e635fa620c50b0a02330a610cc4118892fbe6b184731ac9059e0b385c69763120c5d88489090233425d8ccc1091e3a8a007c00f237e2fba007c14f001d120e6108bb1090612146694bb1999a122c7594b97977a2e5c2988bb097df003c11c814f17dd003e697800e98a333f41498d10989f32cc2368cb4989b1dac5974c3d9dee46044864c35a95e3c449144c1186520fac2044bb99772320a5e7c373189a2f3c6288c4e930b187c27b48dd9d0639ac2638d3e8de31a8c4af905e801f101c00740c99d16335414b8e54801f003c064928b0192003c8f086f10de60d044c2815306861a8c4af93310d991bc6007898502a647841a083430e6e3beca4780c907821d34af395ff0de2247437986a3006e1d5c4af843f121a18943ac86168de3003c4c283c10e9a579c18891e10e960d0439a8efb0192237477b86a50dd21bc437b82c891bb003c4c283c10e9a579c8f08341291e539439a88dd01912ee671684791c6124561488c90884714a414c8bb886bb3bdc352890c801f0d7400740e5997e367c663400f801e1d2c21185ef01920f0411a8915028a0394136908716be417c486831986320b22211cc110782108a608c00f182130ce37586ed011e349a007c00f0192042c8bf8271210248a2007d17f0192003c3668c2f8e1e48a2007cf250d96003a610cea51d3e124465e4bef878230cc2044bd9859a44525dccc8908ee32324f7ce1b08f2387248acf5317b11eb639c86651ea11e160798f7485ab381c69182d51c491b463688c8d08ea3222368c47d091e390a344cc8f1c8a11e472644078782101a064c0c9078231bc81980c889e7245461a41378eca1d9c60d40c981920f043c289ef026e523c8f0898509e61cd41a08153236e08f43688c2100e61a22368d1b723c21cd439b83c10d9a3de45f7945c826f27bc3c280c9026e0f043688fbb09e608d45ec836100b605141368c810f5a50245dc47ad8f5a22ba368c0c913de1e141e086cd04da09d433b867f0d023eec2798235047a02b45ec83610d6622dc3ab91b70da12f66a2f819693df03243a64785819209c48f083411df6449437d8785215230ba211cfbb1879032609b8423291e47844c2834102a603245ec91b700e630844f7942e98431adc601c28b18f927be2f780c90846523c5ec91b70852172409b86cb13de1d6c3138c7f0ed62cb46018bf318ea308263fcbe917f62c9460a8c758e8a402a5ecc42323c20d0439a8efb17b10326211813718ea50bc2f78c7f084626140c591e10e6e523c09b80c91e4a0c44a8a8329021e1b2c45e8c09191531fe21191e10e6a152263ad1e10682523c7e08c7c98e714a46494423884630463a585ee88471a042f7874b026e50bc2f7867f1886108a5ecc5490df61e147834a7d9e3629f23c2d10300b213acab146d19f5618942788ef7254e1ae2203d03318dd)) (q (ReplayFast.packedGroup 6 0xafcad444b1868e403a1c5c34507be44ec97b88371e4250847bb838a88f7063423d43e782ea065ca7c805327dd0f0631a91ec859340e41c14235a51633ec11986a3046a198c22091d708923eb48e4835d2b521c3c99242358466530c119928b0e8e333416486f30d460f0c862866323ae4bac19190dd05fa08d431290a906f3066c2f78175032108d619192eb0e8e1b341bc82350bde05d42b0933703221aa435390a928ea446a11ac747046a1b321bcc3e706f2458211ad41f0336065c11a95eb06f3563425886e885934a2c3a386a306f23d1416443798de60de41d2c3c5245d0de635193850cc64a2c37982330e8e33ec1d28379283a54821d2cf190cc60b241a292f70e723b1c0dd4379868a0f7c97b891b0e721a9c30686e886c74e0c1c242c98cc61bcc366938506c61c44389920b05921bba119c233199a0de41cc955086f30e54119d55d0bba08cc1bc8f4b0ba90de611985dd1b3e1b2493b8da71bbd08ce3b28c2b0eca177411993cf192a1bec6cf8e010d921cfc3a488c5100a231c42f8333074a3c1c1e084290a921ccc39a86670cc2440c48e81e303da35ec190813106f2559a1e0c7470ece4b6c61d8c0a874b0f2c1d284290a921cd433090f0874b1b2439f8749118e229443e885f074a0f941e08bf317ca12649a4872b25fd0f061f2902127864b04a81863d27990e9650b8bca846734743a385dd192a3804014928b046622dc36642338d92380466685dd192a1bec1e586630d46336401491d71b3e0c8c3b2873f0e92231c42f880d057a0aac2148e03074a413c0ce83cd27ce04cc7028233193a03b437484af0781381617181ee9c072d4c61d8b4c9c0332542ee8db9879658626bdc6fb0cce43fc0529102992b1d946cf86c9192a30ac6d34cd782721ca496387488bbb17743a392db0eca177466686c92c064b2c6bd45dd999a0f5c2ee4379879a0de2451c3e525a517769e785dd07861beca7b87650ece1d1c8da823b27263c1c22084490b0615fcab290f5114617548cd803702de0ad480885c32a161ce489f8cd724c9228e87a94af0e8e1bec9c98ccd15c21b243a488c7101a36e436790c5011a1bec9c9844908823c1c2c1857f1c4619d4a8988a29b730aac60d928b05861b345ac904f079a48e25e8d3f7006d177666683d7199a36e43b287672aba566c2ee8a8317a237fe98182670126379680987fe8bbb1d942ee4db99b72377e3b38765150536e66cf86c92aba369e39f94272605367e3b38ccd26a535f61dc8d7d1e55364e2978ab1156d35fe1e192349afb0f94960875d0c6a39ca6bdd55d072226c4463959b1eae0e443a394a125b5177657085dd1571359631a942125820d3a6b1c635258117563b3876524a217545d74d5f846a08f466343d78ece552a160c4ab07ae0b0401b85671e7243826abc21d01d922de3798663116d35460cd8197042605f2693d0c3020a065268ec765185534165f88bdf08a62e7267dc74728710e9687983a506762a4a675d1a50506542266bc6a51dbe243266ad56519be035c1684cd386220cb2666c74717f9332ea1b8e18938708344e14363a452243416480eb24150c361e3827106c5096612c90ff01ba0a22147d40d061a0a3a664c0e707f2559a663d1d71939330e06a9374998344bc90886ec997f1ccca5d8762974b17a488c45bf974a16fa65ec76517a132e630d81f0996b15349c64cb3a06211c2658c43f29d9327638b871501d90cbe02b832e99331dac5894c958ece2a0a45bc70f116e4cc476f86b89923466c9694c8fa36a425238dc3eb0e35323619d91de99170e948748c87855631e624b905e935f1bdc38789af266131de37b870f266254143ae851b07da19024d7c9af1e0d31963b28b5898472754a788fc2983330643b58c2298b70a2c948950c986f4eec6064c27a30e2d6a031d54500c52ff600792d497b30e54aae4a478de60a2c61a8d66948343fc7d545cb94a629042e58a4697ab12ac1734bcf94b61dac5294bc3a3fe2f4a5ddc02101592eaea33871c974711b464c448d891a00da5cbc5330a5e28da5c7c6ef0dd21c5c8be4a7994f22f0c0498a4096bf34146af800296931bac376866f09690c560de821b06292d0631d8b0a8207040c5a044af895e2cde38a86e8942f30ec5e047e185f61f821e0c4b5299a0f02246c567091914a66938529006d2706619808d1a4e563c01b49af8bfe1d6a4cfc64123b9263680b838507f206f2481c37f09dd22de38795051a5a1d722e7cb490b9e2cda427c63511ea354467d473b8e761cfc3b28b2a8f5b31946ff84851c050ede054806087630ec410d83b68eeb44bc7f886e88ec34f6494246f588923da235bd5bf2585108e63184231be91ad639b89028a53309c0a7447ba88a5102238c47108f614a475184751d3511c675684711d3e11dc74b4529890211bc75544a3855e2f3c279448d8966109a18cc6f5211a0c64374445f9d6e2e5a211c4731bed101e0198619096648821e0c7150ec10dd638a8fc686cb267c4d789e30b9627020a7c4a92119006e3b58c0c801f101c007884f0035003e00d961b00363d3c00791ab029d054e2998b0e829f006c11c91b70036052401180330782054c880814f262a064419781ac82a746dc00d814900460f04007815306d60d9445b867f0d9a58340c88313208e06b20a9c14f0037003c8d5801b291e) (q (ReplayFast.packedGroup 6 0x1aa45fa86fb18ce1d343a583b70bba4a8c3458c7b2616129c0a784a920660642254cee52b7e3bb4144875b070e12a438e414f8bba129c18a930b0df61a2c45e8171030e06249da83f7029e3fcc4cf44af872e28220a7c4a7276a102c25f84af029e458417480ef0d6a2306514876f072e284235ac949118215d45af44a9987a12a435a40e581ca333a63dcfad18f50ede6338665071619dc0b6818903060edc01b4c67887e395c2238c7a97eb1bec5fa91e50d9a319ca2180371f5a05b47d445638cc24a8c7d6856298ff1bec34682731c0529465188b9714a131be37d802104e6111c0548c6e98f700dc0b69405289131be351910298cf1bec1398449272503960728479090a3a6260ec6fb0cce09ac3454bf58e664a8475f4be184a6388a5bbc61b18910b0633192a3058115ee33a857a96d74d0c39c4aa7885e3ad2354d5df05cd0a160ba86f929da391c2238e571eb60a14354905c953f099c93848b58df2198c35184ab171d0e1654f8abb072e2daa173c38505ce1d9c1cc8ab685cf0e141739450870b0e1445a8be107322b8245ac7670709202660e86672bb50e165f082e7183e0e141738be115d90e165f0880905ce0e141e088b4870b2f8440482e7151222d4602826710760fa47a28e3f181a17443a98b6114b60cd49388bf50ab62f541c28e0f272627dc5bb84492bae55e412c8faa926f186449b480997c20b9c5768be105ce22d441d929707d252043a986a7a66e20248868aa70e6a1a9cae14c1da43e47f46334c0d878a20ea5f0c76517c12fb64fb823297c30b9c60e876b151e2b8c5428bed04ce2f84a618f450782294c5ad8bff173257a25f0cae304ce2fb46068be1298647b47a28a530c4e2d6c09c819f2742363260ec2e70ed62a3c5718a8504ce31bc2ad94c31e8a2f545ad838513ee3074abf845f0a7e0ac470b4c6fa3da52041bc85b122ed2f562ad8bd4926f24dc8c84bd5a6424cea5d0c70f23ee457ca8291e308c2525251bd35f1c910b9e17383268b1b156c79f94ef08823eb42c6440799ba4f14342424d849a57521efc0312baa44aa1c2c55b0c321bcc33195af080e16447d642e7a5360e14130874d0b921d2c8d591e507be3d9c871947b0d02119c63794c310764a5cad094812aee06e493d91a320660ab47d18bd505ce125c63f8c7b174228dc5288a3d181210bc2978cba98f71dac5228a3f146632d451c4c6f8e9a061c94b83e918de2a9c1c44385870a20ea630c915042a19240384c5f99fa0a4468841f18c4607c248acc5f05220a74630407198f601c448a4385a52e5684156874d23565204a3d91ed07d24a5c1dc83c50ea61c5c6af8c9d0cc637a4abb8183219a06240808e5f1c1e0e141448bb11cb628e45288a330a5a085272dc3e90ea647b43a686631cbe4a5c38b8de90312060c6af876b1cb5397e97786072aa5396e1dc83c507d24a5c38b8de9219a383c1c28289176228dc518852f0429395e21f84471f5915ee224857b08824fd2729c19d29452d9eaaa8aec96cb2adc1cb8b66956b2ad41cb8b6496c72acc1cb8b629c9b2e141cb8ae09c972b241cb8b729c932ae41cb8b68974328c45d08ab7167257a45cd4e458d4e4a5a6f4d5bd071131ee0388c7a98df0d1caa64c5f9bd20a5c62f4adb833e2b6a1c2d4a52212433410e9579070930866378c209c2b568470a4e3f8c7647b23fbc76d15510f7e1a283df2a9a1fda1bfc05706fd2ef677b909709ed19ce2f592d488bf117c60f86731779388e8cd9564930b0d141f889309207187c48189849c3317a41bc4e158c8247b21bcc175252e0fa41bc4e0f868e3d7459f4e0d87325812704c2851eb538160ba9593293d349e8118f91021213e239fcd27032d0e6e1cd873e931b00dc75f898c9c07512401b498d869205b40a3898c83eb022c046808903ea0bf21fcc3f92ba5246e1f8891a9c0303cc8324de1829a00da6efd2df1ec1366e75f8d8a9b13366c6c4820d1bc1366e10282091b3536c631c8efc9b5b450416385d89b4f00cc0dd4cbd8ece32f26bdc3351b5932561a58c948e231c449bb4ceb8be23b7a66cc5591921335697292c0826f04dc9be4c958ce23ee2203c55b080d096e12d961296ef18645bb40e1867e0382257c66f095d30ae3998f04884b1474212414f8cde053a49fc55d127d235e03288d697e71d4c8604b719e922e6249bc5e9126d2cfe1f48382955b1984afd4aab87965692550c2051f1d1cae3958b70839f04e40e740e1811603822edc5db19ad285e6d8875e87b70b0c1ed957121ee1474aa448c5aada47ea45bc3bf266922964af95d8906f330c47b477d814a504a3b4cceb24551d260a695b28e7f0e64555472b87362a822c6c7392b821632388c05519a917761de83f122d24cd22e1c54d0ef912c63b483991559096639a8383071605b412c423384664f3a1c5c733256d0de64049337288e50ec2e142358892110459f42338466530c11a42c98c424d2a11ac23504661c4433083790df60f0c19183210a92437417e808d05924e14168929723da541c1a283b285931bec1e182fd011a19842a492a1088217747d691032486466c2bf82c886f31c44330823504661d1c1c59423096246dc1bc95d727261d4c41d43798e2208cc38d8661199a1d1c8db832929f6041c41d83790ea61c4e8cb8ec08e2308d411986ef87d24a5c189933e8bbb) (ReplayFast.packedGroup 6 0x35240c68d6a96331224249847d1c5638dc14a8e2c91b3070c0e38dbf02422362584c7591c512b9e0c18d9095a70eb47124acd8b66364255ccc831c622ee42428edd1c552ad66b38fee954b15847a84aa3a70a3072495c5cd12552a5694f8aec951f4dc49324a8d998e1c72545d4650ff23ccc40590e9190e43ca537d30304ce3792520c713000528de1558c790bf528ce07b903c94531e348c14a178076010c6234a1387322a32507c38f15a528363059492941703cc896499fa772025a4c6c5152b4504c6399873502612626042907c834b548c90981a492931d1c658823283e30f140f84937921a2b7a46bd46d001e235c55b876b1181235e460838f00c251c2460c3a31e6d11569678fb687470e8c59d94691e8a2da21d1c3a3126e2c221d1cbaf11822ae41c791ab29720e8c1e683cf16d247948d68b9d146604e42d343a38e961b2c4608ab9176a46ac45e94b906da4a4c13f838f066a0e744c48377100e3d5c406885f27d23ecc7db83a1074629bc1308263022a0aac37d946916d247943a683c31c5238b45ce85c905fa45e422a854d0ae2408c6f688d7190523065d7800f118124de49b80e5157124de8d594b923ca2e745d780610b4e04e451994c328d523063b78b68916b00a450b48af8d7e09fc7de930291571bdca9594af29a122a6b0882329123099c6ac47ad88f2174a3cfc1131f19174e600807a87c701841f145cb8ba6172a3bec299054632123b4cc9f1c520a6c730473f84a23f9a395c06b010e14147cb46bd8d96542a177cf1105dd1ad602f805926ed1aa66528cab0be631621edc3e507b6285a346cecd09562e4c45a46738556417a2b1cbfd15290a4e14990c5194512c677b94df278a13ba257d35b08c512a67e18891239d12362db825288e3035c06a83fa884f1a948c0440789fa130477343ff9e96315486e40e1a47e3bec070913323c23dca1d5c3ab22ad0fe607490de87cf208c793439b8f6a20bc2d0850b2afa49721c5c04100f654d407b8df0870b2e3412940e781ce56c2180d165062256c2177c75d1a5a1d6a173c0eb1fe50b068fd84b4813b252404e84791379096662c8ddd08f23762124cd39186211e469e41719c5a142c71a406182e2269c030417182e24a6c647806082e301840a7d1d701be037438e929682074a6c5fe406180c2039607288ab064d03961e38271213501861fc91ab0d524b5494d86a905ce0184898810301ca319c0a782c10df6101c1c28453151e0e14395852d05de14fc35e8eaa820744c437d839b0d1a1a14a01827304b103963a580618d9a1d340b886a905ce01841e582d31b72040c60e940328920f9c1c5831124f20b84178832d2132177406c8469198603bc06a94490856060c4cf94fd0d9e28dc07284f30f5a080c6048c410492325c5d18c9a849309241808fae87171bec345838b21fe06243be43e7846e334a081c2e700c236e42f685c902e20f3435486fb079610a433a86810ed24314a2483e706220cb484c809f19863b3c17e87e105560cc41a2842b0266040c6308b648207245410a80710c92392c72685790a5e21748ce810287cf1bec1e58ce70f3e0bf20b8c2e700c20f9c6dc83ff071205c49da43ff983a48aa1f3c6a905ce018434086fb07961da41c481711b724ed21dbcc1d076d0bae2968eae85832a945be406180c20d1c17391310d520b041758e090d990bae9688347226209ac33386fb0d961da41c393d70e990b06173806104d61aa437d82c129624b52160c2e700c244c43668c1d058247949c242c185ce018401a8c1d068e199c01886fb2ac217747f287390fc206e430d930105821d5c142860705d6401c92742eb868e09ac05182eb01da0a0c9b6428597561d6a030c0610cc21aa417383e702ea109c9a68a8f050a14fc1ff893722ee4a84993846113190ffe395838507fe4bac39f4285a69a05d4142843d26524c2c2b1442787ce1aa433943ff95162a8c56643e780c20f9c9a683f98d524b521f3c3e700c24a6c2f743e78d52479496a439b8df61a143328c7e829f0e6c5738b8a80c31aa417386fb17ea01840ba940707160d2476092d5280e0d141a4873702ea4b448e885eb20460f9c99483b680c30b9c3548bf50df6018454783850d9a2e642f78407029e0a24177853307fe0fe47b28cc487ff22bc58c8c670a7d0fe6659939285df12c47cc414f81ae03ac2a38471218622ba030c2e70d522fd437d814f0a7e17743a688bd0b9248ac1fc9449037212a403090230312063c0c6838b070e4a243458331229a109c130849705de2d945b18ab51c920ffc9388ab101390bbe1778a29072e28345088a13141e282c21788a885df2d7c4de846d013b346c35a8db680c30b9c3548bf5029e12a491594490bba0fe40dc874b117a14fc03082730cee49ec04e819105de0ffc24192f505f2035c3128a41091a0df4ab343ff895e28a2177c19104e651243d6956305de120c91a8a290c4a0ffc520837d189d027635488be80c30b9c3548bf5029e12a491594490e9a1bec345838b21fe0a840c1806107ee027419644a9a45651242ee83f903721d343a592eb0d0212a4811818f18be230235acd1b1a16356a254d2eb289217741fc81b909521ad4504c8bf03211ad6975874d030e120c02c9562895314fc5148215072e28445588a12894f13042ba43b78df61a8c9bb414f85ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190c2ef817f10e618cc6f6444d82c238cc3ce8e31089a165c326817f1bd911362c6855902c211325c5d05919c636fa2cbc58d0b2a0584719879d1c6211d42b685df030221e48008c828b1b0584719879d1c6211d409994b90b3216742cb8e351b22055c0a8817f044241a46f6864d13022adc5188b8b0c3216325c5cba7123655d459c4b7d8c9a190c6f68e350a3e3bb258acdbf02fe41646c8416182c212fc2f48b1482c31e7471885871c562cec2b685e9031a320c02095350f16209c0b084331c5a103c5b44b3b890a06346414b158b0e38ac3ce8e310ada2cec716818d1dee320c7178485008254d4260840f16292cee2c38e2b0f3a38c42b6805508da10340a8818d19be320c69180412a6a131c58ad2330f15274602a8b148f3b1e7429f48879dc2320a3cec79d127e38cc2218e2b1fb23cfc2ac8886917311f4447cfe923051e7625f85871c560634641856d00aa062c6f6879d11173b6c4f448879daa38b423794b90b3a16646c88e3504424eda3cec0f7008201ec3c4878b0f6a209c0b084331c5a102c00a851308c616542da88b91b211c36854805909da44f21d7c3130a3a40621a0c1871b2105a62638f6c81fb42b477d81b880ab2e2c0b48e35021637b4101810f1c62192428080fd01de0d0429b88570fb608b41d78d6b021637b402a80d50386071c6274341821e38c426383411c550ebe0878e3102d238d40858ded0c92140407e80ef0086072c4438e2b06824ef404b434180aa043c71880d9097e130c9058e2e81ff1e7421a40558be21c341d78dbf00aa348c0e38b9c80ab05a444587370be20ebc308861b0eaa1d448aa86171b7e1c340e180d101fe37b40e28d6b02460154a88958706c20cfc9e8834109661c421d7cb8b11161c340e188cf1c5204b406a81b9075e38940b48e35041e043c718850101de041c64180651746572a386c70d1739221e26393bd20991c360b48e350406043c718864901de08b40b48e350406043c71886490a023a521d4c8870c6108de44787dd045905a607e810f1c6208dc0b48e2b020e320c1c5878b0f2a0ea48268b8a87532e2c0b48e2b01fa043c11b810719060e2c3c488230e1a37b44458e3101aa071c1d48dbf1c5e04b40dd88d98be23c9a386c1c302d238ac0878e31020e320c7a18b8a82d305a45be433d840207fc714909d1b2105a611b807502d20cf40cc43a9839623621bed1f51b7d0cf611b8ded00ea0cf20b4c075046e37b40b4819b067b415c7168101176905a6445816901aa04a40be833d213a38a411b8ded01a201740c18fad1c660df40e184412b090df6100810f1c6241243ec8ba3171508de06880d901ae46120b4c88b021e38c42ca81691c56041c64195350f121e3c3c8882f0f6a208c3ed885b231e38b42d885bd1c66364438690591c5236fca9b820b025a35ac11b8ded19c617c43058f271c5d08de3269193080e070c7898e2e82d316540878e3102d2032c27f84fd1c5a38bc82b85bd1c66364408380d901ae03445fa8c83021e38c432682370f121e3c3da87db117241648c981111fba36fa11bcc8301fa460c5c541698b2a222c0878e3102d20df471985b10b6638b46c8810719062cec8008ded1dfe41646df8237119d0df608385c902d2165444580fd021e38c406a8c83075237b432689d11b220df409485bd217a38b402e90010fb621e42f185df0e8e15b45d581fd1b7e48241d54baba092070c5fe815a93a3043c71885c9075237b432680ef03fe1c343df8f8310b61f6480d91e68e1b16544459059231236fa1d4c595111603f406c80d501ae439c69191830f1220bc3da83a91b2241648ae8dbe87531654445873501fa043c71880d906fa16f4716823d046e4be4a3e8cef0eb2102c71783a924fe1c320b4c0d901ae03445fa8e2916fa08040808d230102165444580fd021e38c4077806500762cec719864d13a2551c3c4878f0f6a20fc3ed830707a2420c8c981691b7e070c6c883af21992cee2d88baf1c59274632689d09117222c5c54ab989fa38ba445c0d101b2222c06b8bf5020e320c01d8bab1c66222c07e810f1c621934aa3878b0f1e1e443ca87db10b6420c6df8b3b1c562ae425f84c318012ae607e810f1c6203bc06a8d49012e14dc6b584fd15712cee0838c83175638cc01d80fd2a8e1e4442d878b0f2a043c718864d11160354263904d080e352459d48d991b235aa627cce51b7d2eae08380d101b2222c06b8bab1c5a04045da8bf5a30a37b25dacd231906043c71884ff01fa03bc5d187d910aa2ed47158bf50a6e420c25f84c3181336fc600d3911c5d2fd608786511c612ed627f84c7246d2ebe2ca85b31a8e36425d5c88b01b216c4699488b821e38c471a888b0c922e72445ce350202348c4458b9d821637b2445cb7d0406043c718850101fa03bc06c8ba310aa222c29b84bf0986131c7178e2b173a482a5d1c0fd145100260049546973b17c43184b8b8202348a5b4cef71c5d03f60878e3101fa38cc2478b7c967735ac55cc8d91c5d041671b82950eb503f60878e3101fa38dc2488b7c81fb2da40878e3101b22e2c14a84270d4a16542d88ab9225e38d407e81051a6e348c6f68b3b0f2618ce443863297172e2c3ad4b9383963deca374b8b821e38c45b490571c5612145bec10719052da6087810717712d963d08b6383fe2d7e0c48d909677) (ReplayFast.packedGroup 6 0x44c92e452b8be6481a281c5990b422d7c71944db897e130c22580591a45127e4c580550a7a1c7c4468e38891b00246b58221042e08746c88ded1b7e07144f8444d831e320a203d2f504650fe6a9a8fdf080d010602095468747146ca49920d097e348c07a853684df430c6414255aa2e38d2123cf651905079625f84dd157214da01dc0f1230600ec3c78e350fb648720eece311906123c5dc85b51c65075610287b50f8220fc7c0916705fe0f4c1b6839d07f638a20e6d18301e23f320b0c2ff01d9052641787b508ae00540b2403b81f600ec8c1878b0f1e1e543ed809722e2420c25f8c08823703ec42a878d230653546918fa31c0d03f686b9058808b147c3d3821d1c5e23643204009808a0524022818d02c2002407e811a801300247158055097e337c69184c7024a38c208dc045023617ac0c68c8301ee0024715929b0aea22f42068e2c83534f2425f843482c301140c68c83001238ac0e181611c6206a47a18d2283532cec0e181eb03b607b46df808303fa23040c680fb00aa320c03280412a6a27643c4878f07fa1f6c116852b107e0bfc837832a82c3011402a818d190603dc0d48dbf02c207343c488231dd214fc2a395431c6a144c7178e2d097e51320e6c0091c5601140c68c83008203f403d4161801238ac022818d190601040e18160835300247158045031a320c02081c303b605866918125012e1e5c3c680fd2305049602a84bf098a4eb43628f891c5d046e022818d0d5e03f602280091c56015459d89e901c33b6c7184045801238ac7198b9d190612243a686ae801301140b080090fbe38ca022c055008a3ba4022805528ae151a022c0e1097e0584004818b1bda060c6c881ff031a320c07e8e2d1c622ee46a385a11c6a38b471884ff01ee17bc1d1874b0d021b2c70394d50f121e2c3c6882f10461e5408d8e2f22521e9c69180451b7d046e209872b298a127417f87050d9e43bc71c40e1831a320c0b08009031637b407b81831b2217bc2e480fd1c5a01ac02e84290266518420584171c5e021c282853f1c622ee46a385a10b46167c996857910ba3ccc3a586811c0e42ac01f94d506621e243c591d5105e208c12388b30ee6195c08d85f70941002607e8e2d0b2a00240c68c8301c2062c0c18ded1b22351c29f8e3081c300242ca80fd1c5a058464181251c6217ac0708149831637b2070cc8309ca348c2688e2f111e11fc71b85050826038422e868f0d99038664180f1007612fc02e88310f2a22c404b82d30386071c34080e11b7d0496004859501fa38b40928ded1a8e2b9a092c18b0013165409280fd1c5a058402a8e330292320c23e81a9097e075477f81dd1c6213fc00480f91bda07347ca883910aa1e4429b91830c86348c71a81e52b16085c007823e839b049407e8e2d00ba058402a947d1c5e136c4af8667039a2c52004c4ff08fa28ec42a8f950f1a002422b41dd89ca134469188b91c5d06a607e8e2d08fa058402a9461082e38bc45c947d1a4620d467090dd03b61f6c6f681c31b7e51e40fe8e3520924f24718414980ba0154770412581fa049408f814903520ad455741d58f1e11f480091831c62139469141a9823e36440908dbf0292165482c87b70f2a058478c84bf01fa38b40c5818d1bda320c07b8d471c62139485a8d228293058408f8d9101fa38b402e81491c6617bc8cb86750e95052602a859d297211f444340fd80ba058420a844b097e03f46df814903aa00c4088811f1b2206a433091968353081420a912f08ce11949ff8ff118ea38bc2ca80eb09f638d482c85f30f6e1f0c42081a9093e0e7416891e883ab017420a844b2b0a003c1b483268293058402e84150896188c8d7814302c2017420a844b006e43fc0ea86f90c463b3c0ee84150292381c719805504aa03ac76e934d04de099c5ee41dd882a0154340825501d60c4c81f41d582c2017420a844b1d9e070c07e8dbf0df2415c0c68183031638d46c48c831b2237b407b906d03aa1a0412885ad12ba4f120eac79901ee01943118083097e01547038877008a0a546918e3909ca44a412a850305fe033a07ec16100ba105422586f90242075471980fd03ba056a07ec08b21fe10549e88ed10b5a0fe407e41d580aa058402e841508961be4045812121fe07342e481d5089a3b048668ed11df511360b0805d082a112c37c81dd8c4607720ead0c30331073609081d5242e003c7604161826615b43ce8e3102c238cc2268e2d0b1a36442cb8b9d190603e45c58415091a055c0a88199156e28c411285810bbe21cc43c87b50f1e41648c194d51e5207322c0c5950b36118c28f8e34891b11347168b8b082a16242c0879d1c622e7464180f902c238cc2c68d910b2e19343218ded1c6a147c9ff84630b2a2e8c6df90591dfe1e3c8c194d51a46381c044848d2bf12e8e02e808b03aa0484754927297172e74641879d1c620584719844d1c5a16346c885970ada38ac79f95350f121ed45b4864d16fa37b42ca8b8a96d354d43c8885b0f1e21e42ef84070b2a2da25cec0552109165e02a8481091e38ac641805d1dc116360b08e330f3a38c42c6848f0302320a2c6c1611c661e74718844d1c5a18cc71a864302a206042cb8c830b1a3bda319d0bb1e7e3c222cbce2f1c6a43f45d392c9291116360b08e330f3a38c4247844d1c5a15b42ca85bd1c6a)) (q (ReplayFast.packedGroup 6 0x36443c78879011e019402a920b0be2448c0ee80ed05fe24f46df8127270a14c4a468e2d046616642f141dd801235ac109821906fa37b2088ce331906015428885410a2200246b5803d00aa12fc26b84d309a213546918e2b091201ec0e687890386072c0e488170f6a37b46df94831a1e485c6c882ff07fa51cc8668e29073a083c1ec405f801235ac01e85110a2638bc716847d0b3200ee7f4807a802b167c0048d6b0076044c6c880150ada0b4c02f8bb903ba10549b5846280bf167c2b682d319060054328805f001235ac01d81151b7e022c0898d910016044471880f5008601540e69183097e130c3c68e2f082e257c506824f1c6a389428089671bda0ebc8508e391c52083c4c446518b3e0b542b6cc83001235ac01d81131b2204546df80151c6202444618bb9091e077420a8e3308c6452c0c3936b05ce4d1c7bb8105879606b201dc0151c6200246b58043007638cc082841702d2167c64181cd2306230c25f878b1dea04f42b6906705ab0b4c04880551b4a0b52298c4bf11820e8c77b853100be165411985e28b3f14d400a43a3882e496476f4337830a37b20b4c47501fa38b2082c03b002a00246b580431c6238cc71784c3020a14d46414105891e073201dc0151c6200246b5804302d2320c01d8e2f098607345dc849120ae041201dc1691906005471880f5001235ac021809100223bdc7168bb90f5a07343c487b5007637b42cf83371c6a49741a04337801203d404880111dee38b43d6879110b613fc20b808f07461e9c557403b9c620054328803a82d3172400a84291c6203d40048d6b00a6063c6f681891b22011471684ff02d238bc20b865d00220cda32ec1ff008627949aa84bf24a50cde0478e3101ea192471a851b0f4e36fc19b85a38a5a167e29888c0866f019c0048d6b0086015404b85571fc20bfcad18e2882d313fc03380f5008602042618413012e24a43cb87930f5e3e0c3bb8823027651bc19b849d0b3e168c32e91d4808b00540c78ded031236440ff8e31001235ac82b89771c6a3bdc3248e2f0986279200ace3101ea38ac7a1904d19061e643ed8015090238cc0c781891bda364432889f0802b38c4715904d0f26208c7a18c83098e00246b580430122005471981691c5a25dc77b94b91c5e13c40c78f27172a28b431481ef008a38d20b4d04d0f2e20a4263840d0869005682687970f5e03d42b7903b002a05a255cc08f001235ac0219183039a12fc76f8a0d155f17c41038dbe941706146c8497781ea00246b580430b6216d471a8d9108ae044c3db87951dea413404b813d1c5612fc2b68053208117160c78dec8a6b01548614457801235ac2ca85b52a9e36420a4c45700aa00240a444578bd244a2008c4170b2a00246b5801101fa545c2da8e351b220834a0787b71dfe1e543c791831906014c0c78ded0bd232bc6a44011802238c4137c4d113a100461378c830bd20042137c0f504de38b427f80091ad6010c2ca807b0f1220bc22b80150a6a36442d98e3512ce17146f64967801235ac0e58649007517162ca8e2d04de03d40048d6b008601ec27f8789105e115c00a83410a6b400477f80091ad601546a3953724ba37b47148e350622206a0a4c4dd21ba489c8944011a252348c07a826f082e38b427f8595001235ac029844b097e05247198011030a37b46a48fc5147500462ca8e2d011e002402a8d910b8a36d40ca851b10360bfc0088977041636fc714860b203a3efc1409174829300246b5818f031237b46c88d4903fe05243c9426f882e149c2ca8e2d001235ac23a8bb91c66014c83b818f0bd2112c6918ded031212fc6a48d910f2e3e0ca3740fd80aa03f44b3826e81fb015471a8535218603f229ac4170a323bdc02a8a0b1dbe17c430285350a8238c229ac595001235ac02a85270a022abc6c889c30a6a192429689d91bda348c0eb90dc955f00242da81dd222e014c2254a0b9dee165428c8055097e134426e8e311a4603d428089d91b22430c0ee49d9810200246b58055022608347b5940f05fe1edc68787951a9237b207ecc8312ce3bdc2ca80091ad600f46df89d9097e134426e8e3103ba348c07a8d91039203f404b49d9a25e105c77b80551dbe455489a904308961d44718805f296208cc22f496780aa545c719848f1c6213449e4495d8b7a3bda103c0091ad6072408a87890f82081c0d348d9801235ac6df81c9190638ac7a18e310a223e4a103c209040e38d4714851b219122ce9648eeb038122c60048d6b039603cc6c881ff116212fc6a489e50f321f6c82548b19b22221c446c05520864f244b3488783fe00246b581cb00aa51bc3db8f830f2a1f646a484bf2792282c71a47df801235ac26b879d1a461e5c3cc8795010203cc7c187db110e36fc3ef81892b1236442ca946e910f03cc0048d6b039607f482590828fbf00246b587df043a182c9db85950b6621dea378d908fbf38b403580091ad6015471a81710406140c3d0940f05fe364410c8f888b2f00246b581c5022a38cc2cb903b190616b4715479d801235ac25f84d70e3f352469145f780aa3e2428880091ad61f14816900506223e922d6c41700a6496a2cbc0091ad607f48248e310b0203dca3c8cf11c6a38ac85d8ed71c5a17c423e91f48b1b17c476b4581844a0024a1a4099822602622bcd16d274640ea2bacd910a7b) (q (ReplayFast.packedGroup 6 0x6140e28dec815300246b5811510ea21cc77a87b52076520c0e280a88177026469180b3009a01f471a8e33001235ac02a8e2d0b3202ec05784bf09ae13747188e2b231e54ec9ca40bb80fa38d47198e2d0b3202cc0048d6b002e36fc08a80991a46070c2bc8e2b029216b47188169297102ce03e8e350132348c24b8055022238c428884d70a8901f60048d6b0132348c71980b3097e135c26e8e311c5601f464195350f16209c9ca8e2d12ba065a03ec0b30132348c26e8e2b09ae38c425f8e33001235ac03e8e2d272a2094414882f10aa51fc51d80a9866e364203ec0b30132348c05d80a900f902ee04c8d230166137471584d71c62138425f8055017602b40e182b91f3a37b205dc0091ad638cc2b7804b0902013464195350f16209c21d40b38a3600246b580171b7e045404c8d231c6601541038e2b01fa02cc05894450386008c641903b19e212d43d580bb0be2414a07ec0091ad6081c715804b0a36005c6df8115010602646918e3300aa0b4c07e8023009a015c25a939f1906381c2f886cf00ca12248fa8ded10360bfc15e8e25048a0adc3f6878d0eee54d42068e310b3e38b207ec2071c56146c0048d6b002e36fc08a80991a4638cc02a80af038640ec3d587c1057237b40f481b1097217c40d380bb040a456407e42b9801235ac71980171b7e045481d87af03fa33cc71885f704421602103c0991a4601548d0942d294e43740d8c3cb219503f66c880b9830a320a00bc0991a46023c02a80b91c6a146c305821d01da005c0e18f13037a007c019812d015a4074498907113d5005e07e8e311c66026469180b91c6a146c305920d1c5612040048d6b0ade012c10e8055011e03b40d88d91022640ec3d587b30fd220bc416947f1c5a3b7c78784bf0866005c103938703ae37b432691da840f1b3c17f839d058a0ae471241b1817238d404c8d2328ee500404c8d23017238d4a3b81d71bda078430581c1024e146c9068e2b043a015404780ed01fa38c4719804d036212fc2708207203a0b146d690711865081e24080091ad615bc025840b083a10cc716882910aa28ea0d8c0991a46013405c8e350c160704093851b043a023c02a9445097202fe64e94d8817303f471880991a4638cc24b80091ad6190c08880b90362075c6f68203017e03ec11687d90fba3e0c42d94831b22086409382071c5613740b488d3075e023c02a80ed086e12da103c0fb0c86080c11687dd10b61f643d787d5011e125c0048d6b00aa120481d88d3001600341d78161002506c605c80991a46125c07e8e31022238cc32180091ad6433c26e8e2b1a2e15bc51e40b98132348c24b80fd1c62044471986430a0200246b581c3219e12fc26e8e2b009615bc24080b90a6e2154414843a817303f47188e330132348c0e184970222433c26e8e2b090200246b5804b097e3e6c3218501033a02e405b80fb1bda06141718fa31b223894703859b048a270c2aa91f08223320c07c811081fb0264691849700aa144426b80fd1c6a081c30281b10386433c05792831906044401180f7096e37b437b90a9242d06c6103860d00aa026469180fd1c6a135c71981b11616084486791531bda320c67a8e2a8363081c30280550132348c26b85111f1206c40579283003e008c0dc89dd096d06c610380550132348c07e8e3509ae1444719808f092e075c0d88ded017e12dc21b8c8301ee044221bc04d288a00dc1898a00817f19140048d6b0816105c20e8e2b1c5a15bc2378599017d081e02a80991a4603f471a84d70a2238cc0048d6b2462483476f84b503ae38ac716840b1bda15bc2378d1881fb135c047860b043a283440f8033004619bc7b080b1193a36a204cce33001235ac02a8091013237b40e5856d002a38d428880fd1b7e182c10e8ed71f1238ac2b782071b22044c49484bf25e21e9a103c60b11661b1207ec0991bda15b471a80091ad6072c00a8e33022a07f42c082210bee1ebc81d85971c561f5c76b87c325710266719808f001235ac04c8c8301e203f4716847d230610dc6df81c919e2081c00a858d1c5510de04c8c831c6603f4716847d23061e3c43c84970bc638d40048d6b0c1610dc76b8eef1c5616542b7953c886f125c04c85e31c6a182c07e82170a3600540e18ec328ee3c0a07ec4970132178c71a8c831c66002407e8dbf0c163c240cb40fd883a03c40048d6b039233c455c80fd1c55026604c8651013200246b58015038607246df8211030a050677b84371e2605040dd4437a25e3bdc0478031003e04bc09685c117de3c3a04cc009086e38ac2d68098886f38b471981851b2211bc716840d001235ac2ce87212436032ca0787b7104e10da390c56f2a7e20d232ed4831e0245b204cce2d1c6600246b58e31002a070c0e48dbf030a364432e8e350c86026232ec60b0a361f3c781409989fe083404c456d892e178c0048d6b008638cc02a80f30406072c3229065002a08b425f85ad0fb238ac7ca916d0ada38b2328c0550a32151a2f1cc8301e204422cfc05509ae15b628c85408a6303dc0798c8309ab408c691437d81e21132088ce331c5e00246b58c83007a0444718848f0c86140403d95830f1220bc1d7837d1c5615bc8b68b691c590ebe717851d0e4238e21bece33022238c43218c83091e14040048d6b007a01ec3c8885b0a6e12fc3c487b52906) (ReplayFast.packedGroup 6 0x2660048d6b1c6a032c641803d01ee01ec3c8885b0f121f043da878d0152004471780451c5a141403580871c6202ec69180590132364408981ff1f1620fc088821d044636fc71483d32059026671a80a90176348c02c80891c620264a5c80451c5a00447178505082600246b580cb190600f407b807b0f1220bc22c87410f22216c3c6806b0b92021c02a8221022207f419e82011b7e38a409390711c720bec349803704821dc408b811910e2154a088c089002238bc2828413105e1164035808700aa20fc17f80ed0a4638e44c487051c4a044429c40cb8a6a02a205dc0091ad6072c00a40a98a6202a2059d023190502a60598515002238bc0228e2d0a0a104c71580a90fae1edc3c580091ad6012c035808700aa01ec6418b630f420bfc0c48d9102263e2c05d808901da263410e8e291b7e0f447d340bb816600246b58e2b0096004471780451c5a104c054878b00f6320c0c488b11a4502ce0088e2f008a38b428284131c5602a4429878b016611640358225010e38c41c580fb098252746418b650d1e00246b5804b002238bc17f87051c72148c38e86cf29e502ce0088e2f008a38b420988310153209c0048d6b009600447178055015206a471840a9904e130421a4099808a38b40088e2f001235ac2ca85b328fa05a46c84045844a452494d80990b62147c231841f00460154004801720ae17bc88f94eb1e1219040578191043a348c6aa804481330154004801720ae004427880990c363c24aad40998df213ba00bc51f0a8d004600b801101660952008c0a91a4602646f680091ad6072c00a80111c56012c00b89d1097e1f7c64189e9039902ce04c8ded0152348c0048d6b03960054288801700aa3bdc22b87b70f2a1e742a040a9813237b40a48e35040602ec26b8e310292138426f80111c5604940e180a901661e24a9a8c8327be3e6a054c0cb015105260658e2d2a2e005a092c0991bda03ec71a81250c9208b208dc0651b22062464140cb813237b405d84d71c6212fc0048d6b002238ac08d8dbf010607f40e28171040e032c0a4808f00aa0bfc07682231c520c2c1838e390dca0b8c5dd82ca840f00246b580991bda046c6df81c503fa020c06581490176135c71884df097e0044715808f00aa260c0f983bf02e20bfc07682231c520c2c1838e39036b1b94765417188da13fc03580fb1fd61dac81e411b8176138426f93db0292015404780cb043a03b43058f13270e007c05683f30369032e05d84d71c620044715846d09fe02646f680fb097e38d409282030c9208b429b81c310aa046c7ca80cb1905052605d84d71c620044715846d09fe02646f680fb097e00246b5851b094a38d409282030c9208b429b81c3038a21446df839b2592364205dc0991bda004471580091ad601544e88e3101f602ec07484fb0a3638d409282030c9208b40e181c5219e02bc6df8c83003e54d40dd87890be20ea205dc9d11c6202646f680111c56005c0048d6b029202ec2ca85b10b6638b46c884ff08da41ac0b4cf0128dd02ee05480bb1906511486781c3009a274471884ff00d6052404c8ded01f600246b587a71b7e234408a861d0c82088c7148f7f231a389205dc9d11c6213fc0088e2b081a01ac05d81490c4e02646f680fb001235ac02584972a6a43443c4882f0f82463c3a087a71b7e020c08a81fd038a23240d3902d0ee23aec2a883350cb63cc20a4c0991bda274471880fb002238ac71a82030c920494116822f0386433c6418485023656b2092c7d5016602a40088e2b0fb21e34a9a8c831f2a38d4065c503231d02ee0088e2b08da02a204cc0991a4602ec28884d71f2502ee71880bb0152005c0658340822312fc8c640cb89fe005c05d80fd002238ac0658c832a6a1e243da878d01f2019402a925d1c6a1e9c40d8dbf05fe020c1028f9681fb00246b581130681032e0c7801681770044715801701661e24a9a844c816716540088e2b002e20bc3da918f1c5a16c422b8e348133005c0c780990b2a024404080111c56005c0048d6b00aa320c07880b3039236fc05d8519083a16c42da8d0f1c6a364417f84570226083477f8f6b0f1e143c7ed8e3924d238da05dcc830b2a00447158017001235ac71689e90ba61e2441787b520d6032c0b8940f159902ce64180f1001235ac0088e2b0096005405989e9024a0732059c015013200246b580111c56012c00b90b30b6212fc71a809721ae115a04cc011002e063c04c8ef713d102660048017002235ac04c8dbf0392063c6418e2b0096073425f88d88133020400b80091ad6061c6c8811308d638d410680991f0e0bfc77b8e2d02e216841be8f6a8133005c0c38d9108d638d40048d6b022600447158e31013202a677b8e2c813311b427f807da4ba16843df883920d5004600b80091ad601f469180111dee38b41378e31002a03d40e581c91bda36fc0c78c831772174c3c481871b220e6c2358e3480fb016402a84dd015e468420b92770895005e00480991a4602cc02680bb002e38ac26e83a2802f02a40e180bb083a146405980171b7e01f471a8209001235ac08a80991a4638cc81d87ab0f6a1f04a4181a71b2217c425a84d71c6233cc19b40a98132348c059804d00fa38d400b8dbf1c6600246b58055015e135c26e8d171c6238ac24086430ade02a42ef85e50b2a166c3a38d910b96)))) (q (q (ReplayFast.packedGroup 6 0x3e0c4148433012b27a40c4850310ed014607b80b28083001c0088e2f008a38ac00585070406021c0048d6b1c6615bc0208c8300a236fc05e85f1012a4b248a2811108de40dc7164111801638cc3228b9a817b38cc0888873001235ac0088e2f0016011471580511b7e141c2b78645081e015404a81170c5e177c444846f108202f208bc2190c4e00442ca8599229638b42898ed508d2107c8a892e7170e1dea088c0111c5e0114715800b0a0e103c02a882f104645b405ec49b036e38b2028c115038a17cc81d901f22d5001e02a80510b2a001c641805f29b638b202fc5030015001e03a80510b2a0114715801100aa017c24589e91c6e144c23486a50a8638e40038d3306160c1471491bd1c49017e022807500a2165417f80091c56002c1128055017a38b42898ed5005e03b402f8190817b00246b5804b017a01ec3c482ff002238bc283805521a20e6c3478d9100be044428b8a8c822338e438288c080bf0044717821929120772028c0bd001235ac0228e2b0096004471780511b22017c6418111022e38b44f4803a822f0bfc02a85130b6a3b5423494b9005e122c8488e371c521a941858e3882230894004819a80bf01446c882ff008a38ac0058627002200246b5805f022a36fc0458219022222ec0e090cd1c5a4f4ca5c846f0131017e02f8e25060a05dc71c405f80a2364417f80451c56002c0048d6b011a05dc71c830b1c52087c45d8e2d00be15e404cc1891c65017e0048d6b0386072caac8d2280a300246b5946f00a2320c44384d480a33bfc3c780bd001235ac0228e2b0096015403a888b00f501161128009008a3d940c84045808a3d9464180511b7e022c10c805f1c6602642f892c903824cf429f41118116015417f80ed0a2e38e4185830515a638a202fc0f700ca0044717800b0a0e080c04380550c8a017c0b08a3281333d9464180511b7e03dc03280111c5e002c2838203044a021c8498e2d01321e844208979019712fc29f4099824e0864045800900aa0bfc07685171c720c2c1828e291c4a42641d6918b078a21340d64051990603dc0048d6b00ca01140088e2f0016141c10180870be645ac3dd87c1019e1f5417f822b07fa4262022c0091ad6070c0e591531a45002e1128e35008a0044717800b0a0a38b427e8e310a1238e40288e33001235ac04c8e2b0ade02542de8ed5084e1d3c90c8e370d922e7a04ac009044a0652028ce330012026471584871c6e109c2de81948017011471a8225001601440658e3080a3044471c80451c66002c58c8c8300a23d947154051822238e40228e3300162c646418e3508de121c7168e372046109c69185950b7a221c6c8400b822238e404a8e29040201147198e35002238bc04380091ad601540058c83007a03dcaa381490f161e3c18387950fb623dc028848d043a348c3268dbf05c638c40e28cf114e238aa005c1111c72025471480451c6a0894004805502d2002c08b8307024a23da005c0451c6638d411280111c5e00246b58067001601ac6c88e2d02e238c404c8e2b0ade130408c417180d638b40338d910b7a38cc0048d6b21763b5471592190ade25d20b4ce35008a089400480fb01e638c46918089004a04961108194822f044471c80951c5208040088e2f010e01543d0883f0f2a1f5402887a51a45014610080091ad6072c05d8fd104560b4c1fe8050822302547148201002238bc04380091ad60c2c0888e2b022e348c02180f301760494123814980ca0522092c0091ad6045c69181cb01e6044471580951c520c2c10080451c6638d40088e2f010e0494641806508fa3e5c7168f9f21763642092c1171a4602ec0048d6b01e6044471580951c520c2c10080451c6a08940088e2f010e065485d8e2d00d61e843ca903105aa3f4208bc1111c56011471a822500aa045c065812482931f1caa34117822238ac04a8e29061601147198e35044a002402a80991c5a01ac08b81259c621454931411784020044717808700aa03ec32694e3207a216c0e181e521b9044604a8e29061608040228e33002238bc04380091ad615bc0208c830222002c08b84d482330044717840f001235ac0258433104a20ac41187b1093604f42f881c3038a4b246df4117898a24a2088c0111c5e021c0228e33012a38a4100830b0082320c0048d6b2046348c07984c52a821e82020c065091203dc3e38040812b01141128009033600246b580451c660254715856f1c6a00447178055022238e477990711a46022c2628929022a36fa088c0091ad60254715804b1c6a088c02a81110a2a45847128225002238bc1829073011602246df81ef1aaa348c46a84c50aad025608882471c6a088c02a81110a2a458471280451c6600447178087001235ac07b809508fa2c647168e3924da42ec182859527e2364204ac0f7001235ac01e8e350222551c3c58795022e348c0e5809505a60c448474117811241ca088c0451c6638d40088e2f001235ac02a8e31017603ec3268d23011241c471c8111190600f41fc848f2a8e38ac3c4879100b21fa442d81e50162463419782d31c4a381c1228818822302ec26a40cb9c66002424084751c5638b404cd0bb0329011671a80450132032c05d84d51771032e71a80a980aa3ba204cce35001235ac02a80a90196320c01e80f700f61e2c3ca80990a2a150425f84e50e3d) (ReplayFast.packedGroup 6 0x37b40088e2f1c5a104c2828055002a460c28a8eef0f123efc2f88759104647a4250400b800e37b40c280019c5a001c6f68d91001600042ce818f1c6500060058d911c5a000471a80071bda00246b5818f1c6619748628e2a800338b40088e2f1b22000400987b7108225e42f887bd103a1f0c0038ded00aa085c02088f71c4a011404a87591c5201246df81bb270e007c01983b90bb1012618183fd040a41fa022c1c3009201146df4049800e37b404594f4808b001c6f6821700aa23dc71280091ad6044c83a8b08808338b40088e2f082614146c880010082117400987b71082127436787bd103a3bd43ca800b001235ac089806b000e37b404380551c7247a43838f911c0e01243b9824100fa36fc1028099012a070c09d8fd504ca0e7404d82cf008a348a04cc8a307fa38a41ec839d25a502560038ded042e015411f407d80d600447178087001235ac089841300921dcc12080071bda085c2828841093a1b3c4bc85f100aa017c714820b00fa08fc0048d6b00923bd43ca80071bda070c0eb813b1a46099404d407d87fa0f641ce82390379017e1d6940c802700447178e2d1b2200042098505001600246b5811300d6001c6f6808700aa228492e90592a6e0db471a8dbf1c523e447038049002612744218777048a38942029142808b0bb47ce401380aa022c83880110d9e004a020c0091ad6044c0088e2f0826141402a8831106a210477f849d24ba4164a9b86cf1c6a36fc714808b20e2004e8f48bc5075a3242005cd911c5a004471780091ad6320c01e80130082002ca3e4041802600246b58c83007a00046c88113002238bc71684130a0a01ac0038ded010e2ee41d38e39015238d4106925d0ef21edc3df8241108220e424e845d0d9e47a43838f6b01e2348c17193668027004c64180011b2238b40038ded0b2a168471a8041206a2ee2020c0071bda085c0048d6b007a00447178e2d082614140208e3101f201ec3c48791105e208c42d94c512f212740228538808338b40038ded002238bc77780410be213944bc8d231452210a009c0091ad6320c01e80011b22044c0088e2f1c5a104c28280071bda38ac4f4807d002638d42ca80511c623bbc2f8921512f101460038ded042e004471785052a6a03e43c4879121a2208c42d91b91e4e5274022c7010be24ea471c404180aa4f22009c04b20d6002e41a88391dfe1e4492a940e8003364400080cb1c61000625f80091ad6044c0088e2f1c5a104c03580071bda021c02a84c30982348c71580592112468465481c303d236fc102800b01f2320c0c782e305e238cc7128e070b3a00041228778801708140048d6b022638b40038ded002238bc00587b71f061f0c39581a705fe17cc71a821721ce148c71c830505c63892005c2050a4e00246b58113002238bc716850500d6001c6f68087281e49742ce8e351c66085c0c78c83177200f403d870d03aa1e22003c0091ad601540058203000e38c405d80fb0c92348c0208e2b002612fc86e81c3045a1f647c180451c5a017c2ba4045800e38c405d8d23008238ac02a8013097e437402c80b107960044717841509b6188491a4013800e02ec691801300ca02ca009c00b000e38c432480fb002238bc2838203010e011400987810faa406a022c0070176348c0208e2b00b2022400586270012015417f80451b22014402f80bd012a38e202fc0071c6238b402f8bb908ea026202fc0111c5e104c3c68f95000e38c407d80091ad64be402f93f3190502f620a8ff1052a14849a086ab01da16d42dd8ba90e7205ec0bc8ffb26e209441a74051800e02ec69180411c560164044800b1c62192407d82030c4e00440048d6b00aa1f6411681c3038a02b46d08dbf05c60bc409392c9114a488c3074045800e002c718864901f6080c02880951c7201147c187d9203501160048d6b0226010471580450015025617f80070176348c0208e2b00b2015418583051c5238948c682e309da13ac81c832a80a300246b58113008238ac00380bb1a46002c718864901f600447178507040614ec42a885910ae3e0c44b87db28de497411685951c5a070c86f93c51d9214843478e3923d21c22022d46f24ba16542228e2c8083001c05d8d23001638c432480111c5e0fe405940078082001c0228e2b0016080c0088e2f001235ac05e80511a4603cc2628d4901ee1e5c3c986291f06031ca37811a80a3010400380450016080c0088e2f001235ac0288e2d0a621cac08b8f83012901460888041000e0044717800b0a0e080c0438055023216d422b8d911dfe019c02880ce822f001c0048d6b008a38ac025800b0406004471785310e563e543c68160817b044405e8041000e004471780451c56103c0048d6b0096002c2838203024a348c0a48e2d0a621cac08b8f950f1a210424d842f02c301eca3e805f190505260088e2f0a0e015408c84570f6e21040db849a824b103c2628d492772126a08cced5083e008c019851309d2410c273875703c2360c4f380ac822f001c0088e2f0016141c101808700d614c43d04111817a01040088e2f008a38ac207800b001235ac6df85f322d61f143e48f83108a1ee425f842f23ea320c0c48d91111a416207bc4c513c902f60208007002238bc0228e2b081e00246b5804b0016141c101808700aa14fc2a384bf0a2638b403585311f2e)) (q (ReplayFast.packedGroup 6 0x26940078ac9066a4d1413387ff0fce1fcc94b83e9181a543c41d82a9054a0b7c38b8a3d0ea601d413c80911bd20a845e490cd030e3b04241403b80764c6c96d403b9622005c5f5803b15920e3c9818267115e1ffc5f387e70fe619a49f582d904f20aac8fb8ba11dee478a00bd2db17d226545b989a5002e01847a28b4b289622445644017962200ec5648be917d626545b982d3071e4c0c1338a6f115e22443ff809117ce2d2ca7f80170fe64b0438d83b907ca3cac51e821d0eba1f3c47193b526ae480c5df86cb0c024a3437c8bbc807726540078b72802f26545b982d3169653fc6be40158b725302009c32928b241e2008c7531821002e1f1898b011e4f3c73e89cf13e612644cd400995c60e3c5944007ac121d6a000c00b1906000402a80131c56001c24280e0800f005c71a8015002638ac0058c830002015400384571dfe1e3ca9a80e0800f004c7158001002238bc02a8007097e13048218e30800f005400480131ad638ac719856f0016065c0b79595002238bc00b8e350a0e103c641803d000e37b42198825105a208c3c8849b0f72460c2f88dbf18d2348a00bc0150016000400485bd0b62065a00ac0171c62005402a8546802f004471780131c56103c0058c8301f212142534015802638ac0058c830002004471785130a3e38c471a84852a6a0fe4a5c87890c520f9a009c001082a004c2ca846326824e6c0004013801235ac0058c8300ca00040038ded002238bc043805500260a5471c8509002e38c407c803b002a415c2da8e351b22115c089820d0f6e3e0c8b1940b13121e5417f8e291c4a101419282d305c6353c6914015808200ec00b8e31002238bc0008013052a38e428484150016320c719848f008a38d43218b95002a3d2c26d4045801600ec00080090089010601d800b1906005c71880f9002238bc0008013052a38e428480091ad600f425f80411c66123c03d879110b614dc3218e35008b16f40cb40418016320c71880f9002238bc28480091ad6019400080071bda021c02a90570b6a38d46c88457022608347c191632816262417f8e291c4a10147df8325063e56fa01dc0171c62000400982951c7210540058c83000e37b40088e2f08c652e428f848f1c6a38cc07e81871b2208348b1830b05ce1014714401780aa3b6c00040138016320c00080071bda004471780091ad6015471b80131c62144c936803b1b22411469180f10082124c7198017216638d425f8507041a115c4ec87b71b7e1f0c2954041801235ac0898e371316002c64191830f121ed40b29537041a38a48398e348077000471b898b000e37b410990bb007600943b1403b8002144c71b898b000e43246f640139c6e00246b5800b190600f400080071bda004471784fd01f2124403d94b90f22216c0098d91042642ec2da849f1c6a190c71940138016320c71b8491001235ac01e80f900f61e243da800102ba503c1068e3520ae065a005c535001235ac71580111c5e002c71884c1002638cc2b7848100762e4481184f0807738ac0088e2f001638c40098e33090200246b5804b0ade467c2f884c10002446468b8b7d1729004e00385c48017001c6f6818f1eca001c6f68a0b1c6638ac02a8f911c0e13540048d6b0ade0044717840f0096131421c80091ad6044c033856f002238bc207804b010e209441587710f62098c09f4001800e37b40008185000e37b40008e2d1906002c23e81871c65002e0048d6b007a00ec00981c3001600447178e2d082601ac0038ded010e223c67b8d231dea075c6df81150ee604ec1318f9d1c0e015c683403b8076001c6f68001030a2ee201dc0071bda38c4000803b01f202e201dc0111c5e002c716947d10721e440038ded000200246b593f30171004e00580011c5a001c6f680111c5e00246b580131c6206146418bb9007a03e401d40138016001c6f68001002238bc7168413001235ac02a81851906061c01e8e33117211f4691947d19ee454c41a88271c5621e49ca856f097e101c2f0400b800e37b400082131c5a004400480550b2a002c0098e330b3238d411f80411c62145477791230e9a0d942e59459008a05b448d883b25de56d2022c0071bda084c00880091ad60154a60817d2296007c6df90e1039202bc69140419c5a004c7198001000e37b40058185190611f40048d6b007a0154109823f0b3238d42ca80111c5e014407c8e2b00f61e2c3ca804102fa452c00f8dbf1eb2348c8448da118924c3a020ce2d002638cc00080071bda002c0c28c8308fa00246b5803d01f201ec3c4878b0f2a208c2cc8e350b2a01447158055042608fc0b680411a4642246d0805909da3c1c9874041800e37b400082131c5a004471780091ad63d642618dbf299625e200ac0071bda004471780091ad600f407c83f900f638ac3c8885b0a6e12fc26190891a45004e0038ded030e0002005c0071bda00040c3800b1906070c2ca8e2d001238cc23e85991c6a011400f8d5100264bbc0204013803a001c6f68e2d002600546918e3100b2014471540459c5a38cc2cc8e350016320c2ca8e2d1c6611f40038ded0002084c02094c1000204ac0048d6b007a070c0038ded002238bc716841300d6021c97780131a4602240eb80151b7e38c408a80f900a201ec715878908321dc41208036808338cc3a68b70802b0fdc86d4013800e) (q (ReplayFast.packedGroup 6 0x1d2c17789571df5096693c830120f1095613f8b0c84a352fc467875e84931dac02b424787961d4498c4245811210f4867424180c2284c58e423f81b2037c38a8006845f0184743422d805a007413b421fa61a12da10ccc5b0001084e1e189ec841b1dac00b420b8cea465a104c6f92c29081e1c788ae840b3c4455a4201811a2a3a0faccbd178507a603092bc821b04349e441e58cc21af20eecfcf1011075e1e581f483ab58145764015844200520e6c21b075506a67399386834f02043c241978272153c0cf9575260a567a0bdc7690efa32dc14b8e3c82e317b4891415d8bb6005a02bcae1032e02bc48c817115be1bdc0bd881100ae2b7433495df1f621c3c056916f11f1015e05781971232577c3b28ae3032e2a440b88adf015e46ac567827f0e861a3c523817b10de218c1e18ab7187a114c0d38b77290a549456a8a11002e1544923892b0b5215cc313815d02661d6c02b83151abe556c4de41a7957e14fc6c98e4282f705ec0cb817115be02bc1e181a72a4a005ca428a1116ee2b54674889f0dee2464aef8a910cc64a6c02b8c6f15ba291c0568315156e1afc3a1827f033e45bc6e2806710c206a413086811b8207346e18ed909a6315c37484730dfe1a720e6c6bf0fce121415341a98cc61bdc35184290eea138c86286d11875069e057819702e22b7c02b929b15ba198c55f884b0dee246455b8d930a7e069c60689a31b722a445238017154609fc2178e41099e1dd478c8497069e0c8c862803d0e721f846d986d10b561a220d3cabf1b262adc057819702e22b7c94d8add0d7e198c674878310961bdc0d38619002e10bc26784970dd21bfc39141a7815e065c67491e50c4905c60578171032e2464aef417182e205ee3b28ae282e31d2c0bd80af034e2a8c55f80171522065c365817115ba0a2c55b8d930a7e226c611827f085e217c24c8e411e3a2b5478c86751aca2b3a0d3c0af02f6005c0cb8b7715aa153c5488ab70d8e4a6c56e86570e021d0c6468f45015905ee0cb80af0df60f0c0bd8ff5157d05ee05786fb032e0f0ca7b8ad5156e14bc24c81a7085207dc0bd8849112a179c0b8ca910d9605c20d3c0af0df62a446218c2315b905ee05786fb032e0f0ca7b8ad5159e154424c81f7108e3ccc44c927726924bcc508819f015902be0bd8663015e065e3fb8ae0815f2adc0bd80af0d464a2c379819726a62b8c48c81a7186a4694aea874d20be0d1c7ae91ed0af60fa430383631719069e0bd80af03521bcc0cb86a30eea2b749a98ae3034e000414e91ab159e114c8628c88834f05ec05781a90de6065c351877526a62b8c56e8291034e0a4a057cae1032e2b7435f817b26a62b8c7b386f318ea093413a9033039a09fc5488061015e1d2a0e6c00109e61a0463941a788a6069a0d4c19702f609d40e680610de61a8c3ba90c50351073613a819702f64a4c0e690c50d4507360cb8add02f61bcc34587750352018410a8a9104fe382c23c8c6c835327bc63841a7a3562b3a0bdc17b032f4d4c94d8ae282f72e04554817b14ba2b8456f8add0cae1afc0cb80ad19da229c44a93890dde2a420cbcb8115522464a2d417b95c22b7c9a98ae30e024a6c56e417980c2552a01dc70f253200ea0b8cfc315b905b603094b515fa0e5c5484161985a1dac59480fd071e22bc0b08c1882d355b4a744161a5aa052461380fd02c230b45fe8009112200ec09b4161a5aa052461680fd184e1dac0b08b2e82cb1ff498141618ed6056401d8c2482b30e3c44841538f9e557a0a4cf4525a904fe3b580ac827701841c78b2e82371bec17e40ad815a018457a81191532003c1c98b30823302b4030838f15e902b608d81190276005c59c93ed1662003c54c91ab015a2d3c09985cd0a9a25c208ccb5902322a6409f826104ce299c767823316b61db40a44119801e046205cc00f1de20c9c073941f28aa49e43f583c7079202e209fca23027e2d6c9f6814982222cc209fc13b002e2cd466686c919ae2a6209dcc6523ca2d6a095c34f02ae1bd42c7411b82362d62092c27f0d1e0e3c523800082371d945ad4119a7da2cc2088c74d23562d3c2e485ed0e962ce400780170d764a6c0888b5510c620f444f80ad16b205645ab86f30cc6465c7609485154e2d0a088c5c9002e15342b98133015b02b40078a9925362d540888af50636045e1c7827f000104461f480ada3562d3c3a68b390bda005c0078a9925362d5422980ad00c246b45118139117a35ca056c00f15322bd41c780ad16a903f65fe8b6681f7444411940f9897e08ca078c51f22e50386b008544819f1d7c84e87388197506434340bd97fa0f8a05dc6650d1502e69fd8249038e0962059cf671fa64a3a058c19f151502be34082ae815b09fc02240a98e960f8a04cc93f2b550256030856280fb14b40a9407b84fe2a4a033c87f101e322a01dc70f0e3600eca82405787ca22d202ac4290d1a0e02028d2e1015a4b8c481404b8cae2b92024c31d071100ee3798c2f28a6540436b94cf0b6e4a1a00cc04b08221dcc00c93990cbe1edc229879f0b51004e9b58012802f2e0c00b803a808352bc000403b97060104588838f1622012401d86cb0e9600ea024c821008b4a4c0004017934a005caef8a748083003c564403d8dee2cda01dd2d917d5005e96d803b132a2dcc3a586bb0e9a005c7a28b4b00c2) (ReplayFast.packedGroup 6 0x2ae1e58015055202fc00a81b301560f2c0418087010a076c310951d21960bb49b98dcc83b7020c04381db138a02b400b805721d23cd44a641db857a076c3b7896483b7020c04381db21d10af63b7896083b7076c3b7890683b7221440a894d03a31dbc4a340bf8366027c05280ab079601fc0418087010a02fc0e8937305c637320e8c09f014a0f2c86a902b13260bb431c83b507e603b205fcf0b05860d341da83f5017d06ce0ed81e307961d5c17c836b05b5002e03f8083010e02040d982bd059e273400589ad21d221fc44287fd10c21f4c0e8895b0772005441d8923128643ec478930311fe0bac1918321026644dc66a89be85d706cc15e82cf0472021c04189cd001626b487488811096020489c82ea83a3021c04181b3057a0b3c4e6800b135a43a44428815129a0054491400b83660af416789cd0106021c0408d2f12460b6c4d188f1001607443e58f33101617e44a686272582256a005c2bd03660b3c4e68d2f05b6268c0418087010a0bbc2fd8ebd0bf2152c4df86270c8a17a400592c10ebe0c54a648dd085df06cc15e82cf1a5e0b6c491808701022204442884b102a25344ad83b91fea0bae4cc90ed13f10b3e00782ce85ab443c4a642cf8e9a01fc0418081235617b41678913136625ec4d0945b12a62534407881310c21f449ce90fb131e07c447342cf8e9a17b48d5807f058a221440a82cf129a516c16a42cf858a21fc436891112160b3c48742d5858a21fc436894f12a2252c167c62912564a72162c083010e43a475e899c857b06cc4f089c5235626dc2a8807f0106021c00785fb00ae221440a894d28b602b215bc2db29ed06ce0418081002a0af416289230366256c4a688111026212c3e882b711e243ec0e982db135a04cc88f82cf0c323c1c47f42cf8852021c266844313310b2e00a82a8836700541dc83e515d2358c4df82cb11e206cc9e3910716820ed43ae88f70dca4052165c9230106020416d94f7135a04e479d90fa858b0b1400a876b123d0b1600a82db074a0b143b588ec858b479404180810596074c16287cc859704e43b589a8858b2184041808103a61f2c405894d23563d144a5894f0206254215ec015010602044f08057056e23a415e88fb07860b6ca7b8017235604e487d89b712fe1f344308102857b005402b82b711d21d342e4826723ca0ae60418081002e04e487d92c50f990ade00a83c505530b6c91742a78baa17241bc42a5802a015a122c76b143508d603086cb0cfe4a4c29f821482eb092454940b98172015a0b4cf5f25aa002e00591d7028f0c8c003412b802a05a2005cf5f0015026660b827f164d002e7a5800b25aa4b4496083e50c7e18f471d93cc80174b442ac86fb001600847c28be080170a940ba85e9109e336404c80890df64b442ac843d02562e940058234825702242f4843d048a0054a5b8059211247f45e840998df600540ba85590b26094c8198099174a19ec8e49569069d02660a385e90ab2094c04c800b8ab205d40a3801504a60d3c39c8155025619dc00542a5802a05d42ac8c910df60a942c98253054e05540a3834f02564e0448e42a7a066156412985e9002a2e9433d91c9069e1cfc015953903250a962f492d11f0a0c8caf083ff174904ae2f48559006e04acaee42a18bb2369c1da429595b62a72138d3c1192108d6138871082eb08d48e481750bd20ad2138c0211c4508d68d5823484c70d540ea42358e6a08d437d86852542098c8bb85e90d9a11847d680d11c0908d61388349046a0de44d340998ab2187c7e7809884e34b442c1923484c70d1c1318271052a098ca8e8ee52b7e4614882429584c6577a138c7512715098e9688e1926de469a12cc35500ad094631a956f12f908fe04780892a620abc4b94007847e36cc003871725c9089613e8f7c843301a4a63407b80f62b92104cb1b0ed62c5a0a2c3c328f5040e2e692fc80a3187c49f806308861be40aa8f3f00a103a61e191b5107503961de933907e24cd4974821d106e1d7205ccfb7015900565fe874d001e00540c682592066444a00ac0e5020608945fe874b04e202e41a1814503220d9c00a9050817309c414a800f017203ac074930d26c618e429181bb07f624341dd833f1df60c3478a40b997fa1d342f5929b117a003c131829504a21d2c10486810cfa19d477d83011de20c9c3ae83c706d20ab410c82a1172e1dac29780b916da0e4c58642a1801e4d7a138c2a104e23bea150c75f001e0c02081c103052b4c54138c00f04e20c9a081c00f02064d7c1284103820608260079125064d040e862820917fa0a54007810300c2098c3a58ef10d020a82104c00f117d040e5fe800f02060a5445f8208852b1d2c3a6829520ae1d6a104c103001e3bc486293fa82072ff43a6800f0bd6040c45e82a51bea108c6fb818d08da37e429f903123b208241b342a5831e1adc157425181ca003c1938bfd0e9a2304007874b0d7617ac8f28251170a2dd45bd836925362dbc1758b8884a30f1c5fe874d001e098c46085eb23ca0da494d830d04e21beca318aa3224a14fc78c88bd0e6e1cd419f931506d6189438890c500ba257c1288617138208643ac82a5072601f459342a5918202e46658a1b079e2892150c91527f50a76189952e84b30964264927884c7098c5fe426f8ed62c6a10cc215043209966148ca684c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8499f4083802a49cc7eb808304165612041c75309f24ab2040c75300c21ccc2b494c11d82064203fc4090786041c6d1401380c200548f2855b0c320f8c8d6957b08121d4c1e1875f0026162c8628760802700548f283e3238601fc06b801280ff00548f283e30c72470c31d88d704ea4da42ad8061240656e403f819102fa00c400f812921c6585c136407f8c32156c00a85872b6e3bdc4da8bd51ad9017e9608ff707720eca02cc5151aad01361e1811a804f06f40dd801f054100365628a1501262982001c003115a1d94001400b84ce409a001c0030016003400a804c801b4794006400b8016000c006896900be1f34430801523ca241c8d589612562258a001c02700061dbc47d40278eda009c00a8267123d009e00a80590102021416b87f50fa2009a02cc00d00be47943a685c90ede0ae2014c6291d7a15443a084530ba23a82001c00d23ca005401480030016020c043808100fe244c48388db00ae01642a7822923e101fe02f800d0052002c0538061235601fc05b813901420b544a940a780be00a400580ab016e02840538965071a24ca05bc9a1002e2584162887b21d502ae8d5800c814f020c04090fb01421f3449987fd29410286041808701024ad203fd1ab01c90136001800b01060204470890721f62582014c02900160054957890680530134005808301020d4402f807f0052251c1de82b712c243ec09c92ed0f9900a63b7800d00fe017c0058083010225a405088010fa243ec00b802903a502861c692a5294200a400b407f809a000c03f80ad12720ef499c933507e20d144c292e90c12054c15d82712b8e0e0a03fc04d001607441a882db00160ef44f3807f0ede249a03fd3390c024ba202fc00311d2000c005876f11c10136001804d00be1dbc474405f809a003402f807f0106005402b802905aa3d1c030893880ff017c0418081002a015c87c801680bf1dbc0264059802a243a026c00d0006002c041808111c20054483894d10261f4487d81d312c200a60998170804f000c0058916801b002c00640038016000c006c96d0ede2782001c00b001a017c02c8003009a028400680290ede020c04388fb1272015c16d837b004e005a02cc76f13890136001802901c6029c02683ad00b21b943ae405980c2021c0408d3b0006013405082db077e4f2a026c0610106021c6ed80610106020468180b700060d148fd805900be00a407180a70dce4c742b582c700fe00dc055804d23a102de00183bf035e4ce202cc0290006038c05382c7068a01fc02c814b0066366a02cc0b700b24cca05bc0030c42029c030802901c60efc04380811a761b7c3ab40ab8006017c03080ab0106021c0408ddb1a7606ac06640ab8052000c07180a7058e01fc1a291fb0dce465c6f040a7916e000a050cf4f0005017e00a800305b640aa013d0e902ca21fa006c9690ed625aa001c029038602dc06280c100fe020c042801500be4c34001800d0ebe1d6c21281b522b6374c0508471118a0a046d780a7004e12f46e785f10c9208dc31840a7a2b61b6c91240a180c2020c0428dc6801b000c02f930d0052020c04280ab001a1d7405380bf0141029e8ad86db0dc24892050c015118a456c03f80a70c764e7c050831301d9029e953956d0fc90036001802900be02ac8ad930d002a01fc111800d014e18d49b992bf0fca0284ad3956c814f000c014805f0156456c006875904464c3400a807f0c821874053949901420c4407640a79856020c0428739014e02fe0308dc6814f02140418dd52ada34b46de92a913a652ac34a8dca801b017c014800301561d6404280831baa005400680a705b61baa053c083010a19a433889d32956372c34a94031b790036055915b261a00540e1800d018201fc04180850c6a48346e482db1f3a1bac5a48daf0ce2188c81480a709ae14a40f58dcf0262354c67985b31ba102ae986808301021b5ca1186e70dca1d7411194c922c242c430380a10c8233fc68685b713ad000e02f80290006508c372875b0eba2f14a64400380be02fc98681c3016e03140618081010a02ac30587a7043a23f40e087a322ae377c16085950e7233e409086cf0c4640a4370800303b234d4689946f0f7a3e0c44b87d90e161dac4f840ab8ebe519c10d82bd07f5017e00a802900be02ac0978029002a020c04380851b9a508c18b81b305b656ea0d9c087010602146e68029025e3c8c12e942300be1b74912412f8052017c0418087010a1d740978dcd28461b7436c9224825f00a402f80bf802a02ae0f081e30551017e0438081010a34c4684942300be1d7c3ae88fd0dba1b648f9405f8102021c0428d311a12450c0308d3a8053021c0408085015602fc014805f036634c4684875f0eb6519ca0a81cd006204bcae782d083674c3402f80bf015606cc8ad8ecf0ebe073416041b380be00a405f92cd0eb5017e01480bf0156020c040808500be08741118d091a024b343ae405f817e00a4055808301023b3c02f851b274e524c320803302561e8c0308d0280bf34247b0915711fa00c439c805f0c823d7c00a81da80bf020404380851a6203ac291851f0cda06cc4e94029a67a02ac04080870052021469882bf0586342402f81ab057602fc9da95670bd64d32014c0bf00524dca15ec081010a018469542a985b61d5a0d9cd430512349205fc3cb0595) (ReplayFast.packedGroup 6 0xcd49388c9881d709841488353042a06346b7401986a20062042c0a707da0c8c042402d84ce238a00cc38f00590026004874d00320e3c07f40298ece03e200cce0d00121d340164009810600248d586bb0b9203ac46b8019071e015c01481118ed62b42014c38f253600a4086c76b15c900a63a286290aa209fc22980291eaa125c437889f20121a6c37f8657126d006600480830bda1aec2e4806102ea000c46b929b23560ff40758061021a005c3f78b1726ca2c8c49d89350e82004c94988bd07da0f941e6811116020454313862b0c5a1d6c37f8fe30cb6196432b8b25193a357c077811b0b520484033886127623d049ce811d003104860d18aa1106609f46f7411b80061d04435886f10da217c44f806727621c0c0d18431044904563a0892b1e5e21ac217880d161a3ed40f8819f14310436030826f253601842a8862900260f941e6876b16562be46bd8f55005250f443584970cae20345968673209d03fe02b802b8ece03f2004c061005617ac706800901fe0e3c62640ff805617ac70680fc8057383408680ff0e9600ac0758061012a029c1f283cd15f60cd42f781dd022a2edc50e410d81fe03ac3a5802b0aa217bc0ee80a701d60e541c783cd07ca2a74086811580c249dc6ae410da5f60a5450a40f980c203e207fc0eb0e9600ac31480f780c203dc07cc179165103de1c7805681d703ac1c7801501eb015c3b58ad881d70184072cb210ed62c7a06ec91d2a7103063b6809a804b0094a1f409b9396005456c806d013601848f291ab0e962f946058bf925361aec607845301820c9c2ee8b530b4e04e45258ecf17962b5c24a40c1a356577ca40409b802a2b64590929b0082303a036d32f118101663b388c71eae0302027c76701810106949811680731dac5bf4023918a12d200ec1070006408c69f8ee12186013c7358d7701363a2c00e8e770a1603943cb87d900463a1c0c4818f1b3a079c6fd87e3022616840798fd104563dac16983fd05fe0c92011c40d0ade11bc32e8d191b3a06146fd401d81363a2c770804f0072007c8618f912046008c02081c3003901067358d771d0e15bc69f8041030a3674a4187b710823bd488e8de3042206ec0a085f11cfa13142078507093501067358d771d0e15bc69f8dfb0fc6080c32289e520c603dc25f80f905a639f476f874f223e29e2011c09b1d163b840278d77218639ac0118021204634fc0c4818f1b3a079c6fd87e300b2118c77b8ed5008239f47418f2d1bc50166079859528de2e4c3db86490f2a3a0c0db8d48803b000c04d8e8b1dc2013c6bb90c31cd63e4470f8039004600748118d3f00b21194231806d0b2a0004034824301ba3a1c0c4818f1b3a079c6fd811328de1de43db87951dea3524216813c81bb34fc74585c901ba37ec0ca82030c8a05cc8319005285503761188185062627f204dcee121863e4401180eb1f22408c8618ee1003a007c011804f01ea026c98a8d771cd6387c06e8e8301fe3a1c0c7927503de188c9d9933d043a1d4c7b0860b09ed03fe2e4856f08de451455982671c9e29a207acd771cd634fc0e187e30392063c0c282171bc63a1c6ce81b903763c4c2f8911f0c0239f426280f51cee11bc2ce8e5c81eb085c0c7874f030a147c82a93ff01da18dc036930907c20694581409b9dc2430c7c88023013603ae73b939727fd026e770804f1aee430c7358039003e007401090231a7e103406e8e83013637ec07980eb1bc608740dd8f130be239f428284c5133e126a075c003204634fc7708021003a430c735804f1aee0374741809b1bf603cc2068f911c3e00e408a80eb1d0e062493a8d9d097e058c04b836d0f263f848ca8e6129ca0002075c5c90ade11bc3a7892901f228d204dc18f021a3a1c21e8a2e80b33b840278d77218639ac81181c300b2378c0f78115031e061474391451b3a40ec3d587b520b216543a78b9880b3070c0758ee1009e35dc8618e6b0072007401090231a7e010473b80dd1d0601642888e8b1cfa131407287971a92026c6fd82d304720c92072cf951f0645b474381890a7a367206ed0c31cd610347708039204634fc263904d08da03fa020c00309f603ac7358d3f0a32148428f85131cfa3a347458e8311ba103c07a904d0f26205c411849d0d9e445416883ad073a398410783dd04320db402040cd83fe080c0fe8d951caa37148a58635038103161f686f70646475ca2c8c9d053e1bb2061ca1d140e081c52d40c180ae2c0412c40bf8de624342ff8756816f35ec13140af8ece02ba055c6cd2a15029e00a80610026029c03fc0151c19004e00a807f26c61d7c3a680130bd619040a292ba814f00243b580868143018457d838f1539021e09d81d48107020c1ca838f01f9020e030955d005b018462680088057283c12040138102004cabd953900c200ac01780db01be05f4231808101a2007477080dd00c200b414380df005e00ac0418013002a08e40ad854711ae495c22584a31842237c4828139125d021638d8db101d9020e009801523ca470ca9c83e28027004c040c01500ff05b4030807f0ed607a4549407f802a05b41c783932555004e00980612af601fc3ae80810e9617bc3b0875e810301fc20483c300c236acabd91ad0f524da40098015062605dc84080d5020202043af80830322452c0be86150062007c0948fab0d3e)) (q (ReplayFast.packedGroup 6 0x2844638f5700c2032411982611f663f2a064cd9f00c202844638f57046609847d980a910be1d945a68b51273a2302062c0a91b3e0284463885f1eae1b2403080c5046609847d985cf019a0d5439780c919ae15c42178a1e819b2cf466b8a20818b02a43a38b99018903263b38016818b1d1c06280a925b5031637c8661017a09843458447085225246cf80a1118e217c364806119ae19842b88f1b0a9623949fa40bd8152367c03080a1118e3d5c7d9835106b61d9494040a99b3e198407d80a1118e3d5c13080611f661d9c08c40a784e64a8c11940a1a79e1b2403082a7136102763b380ac804f0ee49608f2b07ca358c0718ec50c7e06ec9888026812b358c93e40858ea219843458755001e43140508085012a1d743ad9297013a16242c1857f032218cca8d409d8e263c649f140958ea21d5433086870142021411983150e1e1a940bb80a70c4a46dc3a887550cc2028434590c52962003c22485890afe110404e93f50129029e38786610ea21a2c3438755007a4ddc34f857f27090286202810b0efe1d7434b9080810b003c330875122221c4c34584d92662138c22394b10eaa10241f683e9218a066c0c885ef0b5e05bc8e093bf2a3e4f3418a8755236e17bca8f8f792a4e08f42f78015218a02140ad81910b6a0274acd8095812a281a04ec09d11ae355204aca15144e29640ac8a1c810b048c9ea403d807a021404a403d8df60f0c34b8f070e6a152400a87370e9a577c7a285831ef20fb405084eb09b20bf49e6803d1921028678c9385069d025639a80aa810b1bec1e1869710761cd437d8549010a02547a2825a812b1bec39a85490e6e1c6c90180950e320f0c86281e50d2e3c1c026953906464f346d08db325ca0884a8e81ed24d502561e186970e6a1d7435c875b07da147c9e640859e0e4cc4387950f115626bc1ba84d92415000e001903c80fb000c7be4071800620fa02ad2611ccd012e8d980ac80872ac475c402b815a1d9c613402990163ccc0cf8a3721e5006613392b2802704e48e283588013004c00a80a70012018418d8057253600aa004c019072a004c00491e501f9002600c8013072a00248d580fc8013004c00a80570ed600a404080a707ca004c00a805700320f3403081d515962b4454d800926ba0cec46b8fed095e47dc572804310c6217444f880b2012116c1d04043a73a3c6c02a8ac28053020405383e50086004c00a8019079a00a456f807103aa2b2c5688a5f153615343a2833b2836203c365804b113901c600a80130491010e0388081014e010c2028081014e36e403e832300c201345bb956319be433c00f95d1032101f60408323014e0f941f6801900260054014839500c201f404293cd0c7209ac13985670052020400c8013002a1a0433b8061072a029c1f2807d07da22f40128f9111ae033c251407d924a1b2c48e407185c201c404080a707ca431460e86a3281901c60468013002a015c04080a7080a0c8c48a83ed28b2010c31c80710c92009410a4043810200540044029803200a414c829106de010c03e8095206605ea04ac02905320a4400c836f008601f41b9827f052e0e540308311064e51ec9b591b721420ca4adc80ef0202043c6298c39012a047c0c190690e9a3064335800f154a002204ac029052e0a6463580190726004c6238a170396025462e81fd18a102560148299052e3344635801906e6314c13d8069072601848a58127217a066c06489c90b6a080c62081a680fb31f471083111ec5010e00c802906e60dbc1488299072a004c169804318fa38846c78311030a060408392791bd60f0c1b581890e9a01f48118d691a420bf40e58bf3142901f66b48deb109a348407981cb02be28546dd8075875a06b2021c043002a00640148373052e0a6403a903318a501d63a5807500c2101417882f30032004c014827f052e0a641ca8c19206630e4635807d074a002203ec925142a071c0e58c5d188e233c8a5812700b6555c0ad40758032004c1e1802906de0a641ca81a502f606140c0818905e21ea46fe8d790e9a35040fc80bc8053029c01482a300ea010c2028df31c2600641ca83930026018400a874b07ca033449280a122fe389c03e8aeb21c6198c2eb90870de6032c81c92011b161364301908a80fb0f948bf8e27002a07541f684051be6019417893cd018a34a427d8adf056601f2014c029008700540544029802a00a464980190726004c8118d29012a1d340c4818f031a36546f98d7103fe044c07981cb00863dba05ec1cb1429025600981d500320e54492800911ae00a464980a707da0f941f580570a66394429f81091f12403430d81f1217101f63b581a6805300641ca80130e9600540ea86c71575004e1cc80128033018403e80190e8e004c00a8a92803302f400c8095001e00a203ec07d01d6003c3b580f880330e6400c40eba5aa01f63a3801300c21dac02b800f26c1004e0308397071e00640098aff0ed62bf2009c38f00c246ac10491e506a200248d5801307ca1d2c94d88d70d761d342e4838f00c201f45808b27002e1fbc78f8b0d03e22ddc50c8a9f14c501f61a8800923ca018494d92930e96235c35d874d00260e3c07583c503e218746dc83a500fa11ec11a40eb871e018412283e511ae03ac2008cb881d717241c780610a7e01f407580ff15e62bdc7578af081ff) (q (ReplayFast.packedGroup 6 0x40e02d8b2881ff016c5a340fb80b62d8207cc05b165d02ee37c843f017503d62ad801a815f4c7c05740f39ee2006a074d11f003503961d2801a81c7183c00d40dd885e0102067c3bd07de5422065ce691cca17cc6eb40c594be04e453b40c18dc60102017c02f270a1ad205fcb7b0ed62de2028d5e300a102f61ae8c3c8167186c00d40ab8e72094c9e89371069e1cfcae6409b8de608140554039801239dc14d8ca28037002401c801b01c900e601c801b25364a4c000827f180e1dac607401b8136006c05989c7181902ce05980388137026c5158b7e8137030401cc05b186d007629780408037007400d809b1825006e3b6801b007100769e7801b8036007461b401b802a03d400d80611e8a02f460591ab017e2fe45a985a70272292a05ec0412356006c7a28061017e1dac52480ad17ee04e48d894648037031405e801b0eca031605e801d182502f604d876b017902fe8f2820d17c902f68f291ab0082005402b8a49163e005c5fb83330272040c05bc867100600241ab40b38ed6026a055d4af2a5102a60848ee8814f04240b540a188f2010204ac47f008102461b893ae810b408c27c406d831a063c8118d5480831abc460804125364c8a020c68f11821dac00a805700da0104582406d8d5e51b4460876b1302005402b874d11ae1a3c0368f452bbe4a5c8f683e9181a02b45358a3104ce22449f48bad0ffe198c38b87f307be37a416f94bf030e060c0488d5480ff1a3c0204073829e577a036d46d0df601cc03686af00fe1bcc4608b0714da081c94d8bb280ff01cc00786f315bd01ce4608073001e1d446bf824911ae22443924073918201b400787530ea248d437c80731e8a2bbc54b8a65166637fc50f40738ea61d4491a86cf01c604fa036c6fb0ea60fa407c405f8086015a02dc01d279d016684f8ebb17bd01267a2929b0e9a061c02c83e9252e01246f44059a5360372027ce450e95008e6af9297121a1d743ad930d07ca100c05f8022805f0054af6401d805e016c00e83c3019e40cc017c04f003a00bc202805f04d609cc02c85c90baa01b48e0819880db0c8c1f683eb279a4b9407885be80b301b4027805f00b6098402c406d809e2f6202fc01d00b6025411981f1062a017c37d87472725017e11981f1003a0c8c6bf80951b420134042803d00be33ec333828e80b31b2402c4023802a008a017c02f003a35fc04a937b0f5100be00e832306421d743af936300fe016c1e186fb2a064b9447b808b005e0224047898b12aa1a5c466900724d21a04278823e80bf1d1c055405b80b600741f2957307b60f0c04a92c11fee017c9ac8cc3043a1cd41da80a704021e6c4a4405b87ca55cc00e950326c64f32027c0e9003b005402d801d009e0fa494b86f90d4d013e02d81f1003a1ac400a86c901fd00762ea804f00b607c400a86c900e627dc00e810f015222a200ec661003a016c0f8807313ee013c00a86c90baa043a00ec01d012a01b2039c261009e1b24079804f003a016c0f88095017a01b66648e14809f007402d81f1012a0ee41f292c11e5606a43ae401d8e8e005401d801d00c2028494b88c70e2e50e47ab8261233203ec59f401d8076016c0f880950e8e005400e83b907ca4b043ae81a913b61be436695c4803b007401d8cfa803b00ec39d80151c1a00743af83cd0166005401d86c104c2581400a8765016e35ec40187fb119626c483d80cd2c0d007602d8073012a02cc1c280150cc600ec36086f904a6152c5c7849704c21d1c31385b700fe013c03686cd2ad6134400e40b38cc600ec02d87470139013e3c3804e80e7016c01d86630e8e01cc04ec6cd2bb501ce3318095018a198c02d86f9013a00ec5c787470aca5234039409d8cc60054872873880b7016c059823304c2041c5ec80ca80b702cc119801504c2041c02d83d70139016e00a90e3045a17242ea855904a6016ca5e858e820f08cc059826100c20a9c04e40c5802a438c06240cb9a3a0272062c385018a46ea059c233020e038c01d86630de61d1c1f29363012a005405986cd0195041e11983e50eba4b04ab983b9012a1d1c0d489db1e563c5c1a686f3007647bc31294bd190102de3a380b681f70cc43b2826281f346dc7bc401d803a242204ac74701f202542f780950782358c19c957b07da041c07d861b03e247ac330926681f703ec1194107a91646a412895790842508207dc015118a147425b872713fe1bcc387942119821cfc4be4095802a03ec1e08d63067223d431a956f012a08cc393873f284102560f88094816f02dcb0240fb820e03ec1d2810a821f1d9c9a9801702f204648b78cd7140628c439e8a42821703e435d85d5002a01fc4d888c70216566a079c0150baa03ca085c85f0e8e494496d91cd2c09041e07c874717321b2411780fb074a03e400a80ffaaba1d9c3b296052b360e440ae88c0813b1b2400a823b013903ee36485d50df208cc33f822f17b23a1a054c74701521b3207ccbed0c3235fc990855b015d03ce1eb8059802a01644d840ef802e1dbc9fe40eb8e82170a067d0c520460eda066c0091e79016e02d80ae8193157481740af802a4cea04ec0af095a0272062cf6721c615aa054c0a91e8a4f3a054c74701522e6406486f90cc2367c03080a1118e3d5c04e8fb304c21a2c21480c51d9e02a442f82670eca29f453b40c99b3e) (ReplayFast.packedGroup 6 0x15c0928102805b4b54152813d0216198c379803b02ba00b407280b1017a03d40d5859127ea0322058c10b02320454049805b018500b696a82a5005600b4091800d25b602c408a94c302c100b696a82a5007605740858119005615440168115298603261038102805b042c01487f10059030e00a86630de64c1c520402b829200aa05ec00d288606dc05e80c8818302cc62440ab8422032c0f586a88137084435480a11cea37642f98e6e812b026c04a8203194d026e1068cac811b022c65080a11cc5022e10281eb1945020e0d49380804f1bf405984f480270984009400d9ebe009c4c3853f029e020c2f486ad174a1d440d58449088200349458687011a04dc0e98aad1d6243fc24c814a801b05a404d808b004e2e9422486ad03561d543a88f4b01063d7c4c3814f0a7e083c2ac89411a960c9c00790e32b8a09dc0069381044605740df80c30392379a04dc027174a3d7c2ac898b02d2026c0f3815d27ba1bd4a6b409b9316009c5d2867b088211242f4820f0ab202aa045c0271ebe17a40418987029e14fc6c3808b2066023601386ad0ea217a40418687155a5722045cc451b0a078c6c34083804e1ab401380830d022e92041c0831ebe009c4c381f48107022c0418f5f004e2ff44c3808d03aa026c0b4810e8137053c29f809304ce347a046cf5f041e05a40b0408b9ebe18840b14083804e2e940138621130e05a44a0402782d2030401394110d0619ec34081572b8a4722013c9f71ebe4b5404185e9056a47240418f5f0bd25244069855901825044220944f02aa003c7a5816902da1c6c4a0803b19d604dc100802701fe058c24c81592bee00aa041cf4b0106047c060820f02aa5044220808b23ae00dc04d8c948117020c0aa89f7023e03047af81370212199c87f808b011904260608083282211040aa810901164dc48e441099ebe04dc060808302aa27dc08f855926a20236a0884411ebe083c2ac95f912be02340a0814b027e073424c812f02121bec9689564825f05144c580890126351469d867d071a47bc097408393ee3d2c0b3815502e64f741af820f2382047c3a990ff0d164b440bf8f5f219a54445438083029e03840b18ddd038e37e20b9cf5f041e059c3a991c1023e43fc366868682cf083c8e0811f042a112487f91c90ab208542218449041e470408f8441006e3d2c0b386fb17c1059e2ac81730c7a03c40b34173842a083c8e080c10892110408f8173030200dc12b817f044a08ac20483268457035c10783fb207219f463e42259ebe083c8e0945d25a90856a0880c1844a188408f85850b12187c0d58f5f030214fc0b980c1299633ac2de8009042908962c285890ea23d7c15a868b0d0a05a411286cd041e15649ee919704a60d841a742258eaa18840d587510b12161415a868b044608940079428844b3d7c96a422380620d2c78b824f0762532a110d0e31ff908667338ca703fa39c2107d1e50bd20de496a411baa5a04da033c06725a903860a7853f1a79019e0338f4501f5019e0878267020e046c0cc87ff0fe6212c01d815d00ce044c04982dd0556417c24b85a30995019e0cc87f9100a1ffc3f987fd066a1bcc13383c5041e1d5c96b81af00ce530c07c81a5073e0b6202cc6fb020e3b3c07d81d5066a046c09b813b1afe268c19181af25ae153c24c94c3047203e4070821902ba1c6c10f862725ca01640938be310fe218406e8f1a843f1d6c38c8db284331a3c32b874304fe4a4c852864b0c8e37c20c9c657252a275208ed363046205240d787550d4610a42bb8133023a06b48628190823b18849b182310ebe027c10b92e52be617bc08e41218d4610a4099909f1876125c2e4890d198e57cc08ed0c5032503fe090811d034e03fa0a2d121028902ee7b380ba842f022492f42158a7e053c108c2111cf104063b5812680231d5c08082f70021084674085f31bb9083e4d192d4841b028474140e3838202cc18c81cd01c600c4a5f401b835205b400d4041889e0102104c451008108162368040840711dc02041fd88e601020f5c485008101de03b804080f301e402041e9892201020f3c6c300810796299804083c7124c02041e18ba201020eec5f10c49076e2f8856a83b317c425c41d38be212ea0dec5f1037906fe2f881be8037184400d41d18c26006a0e6c6150035072e30b801a838312ac00d41bb8c0e006a0dbc4b3003506d631c801a836717f400d41af8c3a006a0d5c619003506a62b0801a819b1d0c0664073a53601ca00cc0090031069e0048890834b00241bb409b8136291a064c4410191068e004934483370024134419980124fa20cac0090951061e0048292830b0bdc17a417b86922daa0bcc9af18ed05de0208009055d05d6157804082e30054462821e82df1d6c3af86ff0da905b631a801a82d7114c0204165901a3d5c7d99313209d016e02d953282c7016c5e7400d80b60032061c05b0185021e02d808682c3016c0b040fd80b603f20afc05b1529057602d8c1882b3016c616415380b64a7a0a7c05b08bd052e02d899a828b016c492414180b6251209fc05b11e504f602d89e28277016c4fd413180b627d2097c05b12dd049e02d8c048247016c5ff412180b629ca08ec05b1589046e02d8bda8233016c5e9411580b6294a089c05b14b5043e02d8a888217016c542410980b62402083c05b183d)))) (q (q (ReplayFast.packedGroup 6 0x106c20c90612ba1007e00391ab00ce07c402d853f078a0c8c0eb8409001e003400f807502863d1402682e51e0e03940ef802b270a410422591272206243483894b700c2026a015c007078a016c17280e500ce07c429f832303ae1024188800d0e9a00240ba874b00b2109c77b802b21a64992026c04d00b501d60fc81ef032201d41234067800e0f1402d832308121d340c690231dc201440fc8aab075a091a02dc3c508120c447b183c5081219e402d806383e2018c006801f08963d1400794b680c70f14a6e405b800e4a6c003936b03e226ec8d5846902ed01660ba8059225e02aa00fc01f078a10240a68f45085501668a4898d02e9014681193788087001c007805700a2010494d80430a7e002402d806300b20374560816b117a39c2031c0510082003c0068ac701ba2af202dc00f00ae010408880072536014429f800f00ae010c00480411cce4f14738816b02190146016805100b3003400782491595014637c8059000e01043a6800f00ae22f42e4852703ca336c4908ae50e8205ac004805123da20ec31387551e5e10a4042808a80a3002402840598082003c02b88bd0ed62b444908ae502d60024a128e7080a34a4c03d8000808346ac003403b987e02846b94039812a328c04a8e7703d239c2017c74b000d00b694d8006805742bc0ed86a080534334a4381908037002400080391de20252006d1e5000d002e3a68007a5aa001c006801b001600a430f8c4903e208847fe806301763f3c7a8857d00a100a600580070c3e312401d801b800e002c37c809d0c3e110c1098733015e4e4a006cd2f000f03f40158007001a0d4407b400da5b6001c1ce804106a2002c0b1805b0172065c3fc88010166202c432800d024615345cc857280330f0c37e86972799001e3b592d51e8a010408980fb020e002c96b813b25aa2ff40ea8007078603040cf81cf2bde3ed2003c0fb17fa075419a804102be044c083800b25ae043c00381370562006489b81270036067c0e7952c803702cc0b6801b035205bc3af88cf0caa1ce200cc007026e4b5c00580fb0082044c5fe810f03aa0cd442e8867101621a40148803283602cca3283cd001a01843af812717c603e4313854d0121001e00592d701f601040898bfd25aa057c37c810f03aa198c01d871302ba001c42e8029003202cc0938be3096200ba003cbfd0082057c08980fb020e002c96b813b25aa44dc0938019005a001c0cf8f41047a193c6a64041801607c496a40299016153c0cf8029023500f60ed81c08067070427a402f8bde05ac6c0402da19a06fc0de80330aca04b410d863f0b8e1ce43b18cbf242100360b6800d0035008e05986f90cc6070435180e309ee0ba482f401982da03ca005c02d0ed6002a006ce530ebd002e96a802b073a0054011803d00b24b5401e802d001a00ac00a81d525ae00bc02082390b4e04cc0118137021e0ac400c800b033a4e3a020c015010d00f6017800d25ae00ac00a81d5007a00b2011c02f001a4b5c016801503aa00ac011803d82a6021c2d34023802a021c0168015001a00bc01592d503aa019c0d892d7004604ec2d38133007a0f343ae875f26c61c5c9e6811d043a0bc40f7403d805e003496b801503aa4b541e2813b005a00ac41d80f90b2a019c0d881af0c5205e40ae80230b4e1bdc0d288071eae217c43e81651f66027c1308120805f4b54017803d0276049c0a3803d002a021c017803d25aa04ec1e1883b01f20c8c01792d50056005401e81d5001a4b5c6bf81270276010408981dd28ca05b43fc875f043e20141e680cd02b9010601e802f25aa00ac1ce801500b100f63b5802c805f00bc07e400b80160662017c02b005a1dac0ac8067034e04da006c02d001a040496a803d078a18844d1823902a20b2401780e90e9244f2017c03d0c424b544d1802d00560e74af2862102a20f1411c81f3033a3f24440884b28f6157c0a7932b0de610a401781f4807b00b401580fd066a00f402081f50ed6058c0ac958100ce04da020c0fd007a4b541e18551005a18a40158335029e07843b58163027604c44ef819f176e20ec43f8885110621f407c87fd10da205444987450e620f541e9809121e6194c2d2824b026a089c0cd8041041201f201ed2d5035635fc01e81f502c6024c0ac403d81ea06ac05a802d0ed6005404380e0805f07dc09b402d820e4b540588d7f0056005402b8335005a04dc08c802f02ba1c0432b803d002e020c09180bd0932153c2fa81930c4e47b408140bd8df6005402b813701ca05b402d91ed032a040a041cd7f0e02195c01e80170df6005402b83350a9a1d04075889d0ff2229c8e580f701ca519408a403d801a49dc0d581230da60452017c11925aa02c46bf86fb0056005402b8335078600b409b866101ee00bc006927703564a840918115093215440cf92dd0bf60aac43f95650ffa565a017c0b125aa04f408c86fb078600b400b883b007a00ac1ce853f029e03742f78b99005e3a7a01ec0b125aa0f0c09e802b073a005402b8d7f0232005c41d80f70df600b409b951f0a7e053c06e803d00b606bc24c81d9005e3a7201ec335073a00542bb91c702da06a404185c90b821cfc01e40b1805a04dc015801500ae069c085402d802a03dc96a802d0dee00ac1ce80b10e1e543c99881790256525a058c02d23ae0f0c41d815d002a) (ReplayFast.packedGroup 6 0x5ca5988bd1ae60814a7387ee809300b40998009002a0084000803d0026079402b8017027252ca01ec04900b60642010c28d0516035c01e80212491016e05380a90eb5009614e802480b300d401881db036606ec27a4033816600ca02aca510b46079451c401b81b2035406b82172145000e001801a809f000c504404d8006269a024c0030d6d011e00194548087000c173404180061faa01fc00301cd00f60018ee48057000c93c4029800652b2003c5eb000d009e00180be804b000c196402380062bfa00fc003064d004e00180810026007c0788e70803f007c00980d91f22329c130809503fa0152009c007003e002c2f5802d08d239c400982190d02025200fc0070006002c2f5929b05ce11a4738801304ca025400f80008027000c19382d32046004c69e401f800e000c00585eb25360b9c2348e7100d6007c1568e850a1a0c9c37d80e71c3a17b4a56830f234a52a49498fff194e1faca8482891cb2033c69e803f1bf20f2c0189385060a06e425f85571bb9007e0018007064e1bec94d800b0bd617b433186a3283e43141328001234a0a24a69905f006200d401e93848027000c0058189031a063c93c94ad1b3235d46fc8311059a4362008c5ed000d003e00180ee801b286c08b8a5480070024003929b000e00440098023003e00347a280030086003c8d588bd004a04cc09c80c51a0a099c7388e1b21c640c41bf80291a7207246ec4025800e46ac45e874b0022004c3a68025031a09d40ba867d00550096008801304ea35d200cc0210062056a008c0070a4e004c011801f002200347a2874b0086168c00c8009004a29dc5a68335235600b445e8d050df2099c0d18e1b0ff21a047998175004e02cc6934027800e00344ef91ab17bd009600380230086007c3a586bb1e8a1d342e481390e520094396872f06620cd46bd8573252e2cfc43186ff04f2013c44f869916b900960038043003e04e400980030e9a1724007900306ae10a440088651e8202cc94d80bb0df2429c27c8f9b02e9006600480070086007c011800d178204e47a28b450022169c8d58bc68027004400985a30081004e00380250046007c0068f4500861d342e480470112023c06d80df1356265c4ac802700320cd40094047804a0f0c01180432bbe3de41f6804701822c3c9e6807f261a03c40da852517ad011e00383c31ef20f34024802300863d14aef8d7b008e1d342e480b71e8101260238023003e00347a28043169a2f04060819f0012567a023c0070786008c021801f002200347a28003001e4a0409c91ab13562f7c5e095df1ef2030458983cd033e18a4ac84041800e010402483c3001a008c021801f027226ac7bc83ed2bbe2c4c0128f4500064f34004807f261a03c46fc8bf10a4a07140da81bd1bb9010600380250786007c7a280030e9a010420483ed001235d46fc818d226637740e38d3d011257840c293cd01e20862020c007004a1d340c580091ae9009629f8c4909c606841e18f7907da0092015c00725361d2c001800f001a1d346ba8713031a46ac33a8cdd02e9007e004800700221d2c0068f450006010c3a685c9003e16540118a25147e0cd42a6929b117a29543a0816b0056281413381a31c361fe4340867f0cee21a40758e630b4a195c06e862914ae28e40e08b8e8057001c011800300864a6c52a88ef2bbe01fc50d401f8022000c020801e80471dac008401f8ed62912008c0070006007c00891ab148500460038003003e010c004929b149a00444758595187a05ac0118e1b0d46099c0c38a030002577c9494023800e000c0068f45015a002400f8043002e4a6c526816b0e82153400886630de60cd43a685c904c209341aa80010ff252cc434959923d9007e003800d002e010c09c874d0b9200247a280ad28ca200443285730a961a442148003032e004406e801f25361a8c03986f30cc6008c1268b0d022e2f3200fc007001a005c02181390e9a17240048f45015a519440088650ae6152c3fc880b0d2210a4001819700220cd43a5800f0d461bcc331802329ae3d9c29f88f924d205d2008c00700220f0c0018009003e23ac94d80731ef20c6ca598000803f001c00883c3001a3d140568043002e1d342e48139032e51940608801009221942048573079a0fa4191854b0a9a567c0b8819d039606d40b689b928b90046003800d1e8a02b40218003002e1d342e4929b0022280c5418a8114fe04e40048657032a48b4a328a630ff247b4075816d14f500460038003001a3d14056804325360cd400b874d0b9200445278c1b182a04e4103800904ce2c94916927123da05b45fd40119e8a02b40d38042800708e40f8853f0012001c1e280112066000c653807700f201940f8832f1a7a37e42048311038646ac00f81751cce3bdc01795311cf2483c2138097081e00047428793061214244118071018e126c0fd8e810a3e24b200fc1f100220cbc031400383e200441978063000e46ac1e281f100220cbc81984090622070c3a6802f0006060c7a281ac8007001c0ba8ef70e9a483c213800100064a6c8a4400380d254c400f807903d637d47328d971cda39a428481ff06121924001401f98c632846188c4b00de011c0ff8e008023001c03381f100b614fc1e2832303ae1024188800d2356007c052801103da0644848802b01e205da015cf190896)) (q (ReplayFast.packedGroup 4 0xdc12f801e800700b4017800d0cea003c0058001009a15ec33e80111d4e1d6ca1280470006395c223843f070e1ce49eb8059006d000e0269425002600bc00080111d4e0104023801f001a4314012802d1992246c33a800f001615ec33e8681270a4b4c2c9801b00aa06e40018bb0802300b402182ac801b0004030800d0112023c06880df0342151c0099531132207944cb400d8016001c006802d11790036006800100c250940ba400d801606240068000801f00c4000912b280605ea006c02900560c441c44009800201848668d1500a90006000802d001100060008189001500260058007000200fc02186b302fa53042348129001200e47088174800300b400080090a7e004c006804480030004767801e801b003400781e504aa2f32007cbd704fe2c3a006c5a3003a0262000c00b002200b400b800f002a002c00380090032000403d8099004206340c7800d02723584114802720b6008a010c0190016001c0278003801200549858467000600f41058020807b002400a958500431acc0ba4019802a0a2c00c8020802f002c0038015009200b401e818d2616119c00b80578d66004a00bc009005a002c2e4801503ca022c0468057002e4934ac282610062082c601403d80120124016800b000e172400a8021007a000400981e500ae) (q (ReplayFast.packedGroup 3 0x4e141418f5d068e00d433a800f0cfa001c7f281db0166015c293801f1d9e00247fc81b900090026059803309ea01649868284800b02cc26e80a303a206d40764003802214fc009800112360034016923d00c2002c002829d003e011c0208003030600ec0828008800700bc008853f002600343408005053a0104000891b0096005402f800b009a15ec9c28003005a19d40078061071206441e6813300ba115415586f0800b004429f8013001600340178001009a15ec9c28003005a19d4007868100c2430c0c4818d031e014c1c486f1000a014403680548023000c000800d005e01340168675001e1a0472b8447087e) (ReplayFast.packedGroup 0 0x1600340178001009a15ec01680032456)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35178 : (runProg 6 (evenMask 217) (s35178,get4 s35178 0) p35178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h88 h92 h100 h112 h114 h120 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u50 := (R u114 Z2560 114)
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
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z713 7),Z4924,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u88 Z1634 88),Z5807,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2325,Z7463,Z2325,Z2325⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3738,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z5294 u112 112),Z943,Z943⟩,⟨Z1829,Z6806,Z1829,Z1829⟩,⟨(R u114 Z2602 114),(R Z7760 u92 92),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4248,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u7 Z1141 7),Z5441,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z6920,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2826⟩,⟨⟨(R u76 Z574 76),(R (R Z4488 u100 100) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1384,(R Z5629 u120 120),Z1384,Z1384⟩,⟨Z2171,Z7154,Z2171,Z2171⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),Z4968,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5863 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),Z7537,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z288,Z3792,Z288,Z288⟩,⟨(R u20 Z986 20),Z5341,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,(R Z6840 u92 92),Z1897,Z1897⟩,⟨Z2642,Z7809,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z418 65),(R Z4304 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u88 Z1210 88),(R Z5485 u120 120),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u71 Z2022 71),Z6957,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 Z2886 64)⟩,⟨⟨Z615,Z4559,Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5673 u100 100) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2207,Z7263,Z2207,Z2207⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z5019,Z811,Z811⟩,⟨(R u114 Z1746 114),Z6740,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2449 u112 112),Z7607,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u7 Z308 7),Z3840,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1056,Z5368,Z1056,Z1056⟩,⟨Z1925,Z6861,Z1925,Z1925⟩,(R u20 Z2675 20)⟩,⟨⟨(R Z466 u12 12),(R Z4360 u120 120),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u121 Z1270 121),Z5534,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7007,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u57 Z3032 57)⟩,⟨⟨Z651,Z4616,Z651,Z651⟩,⟨(R u126 Z1539 126),(R Z5714 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2238 u123 123),Z7324,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3441⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨Z864,Z5206,Z864,Z864⟩,⟨Z1805,Z6780,Z1805,Z1805⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7739 u92 92),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4071,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 Z1103 88),(R (R Z5400 u112 112) u120 120),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1960,Z6888,Z1960,Z1960⟩,Z2757⟩,⟨⟨Z512,Z4431,Z512,Z512⟩,⟨Z1322,(R Z5584 u120 120),Z1322,Z1322⟩,⟨(R u121 Z2121 121),(R Z7072 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z686,(R Z4667 u112 112),Z686,Z686⟩,⟨Z1581,Z5759,Z1581,Z1581⟩,⟨(R Z2266 u12 12),(R Z7359 u92 92),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R Z4940 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z5819 u112 112),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2334,Z7493,Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3752,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z966 u84 84),(R Z5310 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,Z6811,Z1833,Z1833⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7765 u92 92),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4266 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R (R Z5451 u100 100) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6926,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2846 u63 63)⟩,⟨⟨(R u76 Z581 76),(R (R Z4503 u100 100) u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5644 u120 120),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2180,(R Z7178 u92 92),Z2180,Z2180⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,(R Z4984 u112 112),Z774,Z774⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨Z2402,(R Z7588 u92 92),Z2402,Z2402⟩⟩,⟨⟨Z292,Z3806,Z292,Z292⟩,⟨(R (R u20 Z996 20) u24 24),(R Z5345 u112 112),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1903,(R Z6844 u92 92),Z1903,Z1903⟩,⟨Z2649,Z7824,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),(R Z4322 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z5492 u112 112),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2035,Z6969,Z2035,Z2035⟩,(R u57 Z2941 57)⟩,⟨⟨Z625,(R Z4579 u120 120),Z625,Z625⟩,⟨Z1484,(R (R Z5684 u100 100) u120 120),Z1484,Z1484⟩,⟨Z2213,Z7284,Z2213,Z2213⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R Z5029 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1758 114),Z6751,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2463,Z7616,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z3861,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,(R Z5375 u112 112),Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),Z6867,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u20 Z2686 20)⟩,⟨⟨Z472,(R Z4374 u100 100),Z472,Z472⟩,⟨(R u121 Z1277 121),Z5542,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7028,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R Z3095 u58 58)⟩,⟨⟨Z657,(R Z4639 u120 120),Z657,Z657⟩,⟨(R u126 Z1545 126),(R Z5725 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2242,Z7335,Z2242,Z2242⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z878 20),(R Z5248 u100 100),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1816 u100 100),Z6788,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2544 121),(R Z7745 u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4095 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,(R Z5412 u120 120),Z1108,Z1108⟩,⟨Z1966,Z6893,Z1966,Z1966⟩,(R Z2766 u125 125)⟩,⟨⟨(R Z518 u12 12),(R Z4443 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1339 u122 122),(R (R Z5595 u100 100) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2128 121),Z7093,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z693,(R Z4700 u120 120),Z693,Z693⟩,⟨(R u127 Z1586 127),(R Z5770 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u76 Z2272 76),Z7398,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z4945 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1669 1),(R Z5832 u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2344 u125 125),Z7498,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z247,Z3757,Z247,Z247⟩,⟨(R u20 Z972 20),(R Z5320 u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1837,Z6815,Z1837,Z1837⟩,⟨Z2623,Z7771,Z2623,Z2623⟩⟩,⟨⟨Z387,Z4279,Z387,Z387⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5466 u112 112),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u71 Z2007 71),Z6933,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2863⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4528 u112 112),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1398,(R Z5653 u100 100),Z1398,Z1398⟩,⟨(R Z2187 u122 122),(R Z7217 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z785 76),(R (R Z4995 u100 100) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1727,(R Z6721 u92 92),Z1727,Z1727⟩,⟨(R Z2425 u63 63),(R Z7592 u92 92),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z296,Z3824,Z296,Z296⟩,⟨Z1032,(R Z5352 u100 100),Z1032,Z1032⟩,⟨Z1911,Z6848,Z1911,Z1911⟩,⟨Z2658,Z7835,Z2658,Z2658⟩⟩,⟨⟨Z436,Z4334,Z436,Z436⟩,⟨Z1235,(R Z5514 u112 112),Z1235,Z1235⟩,⟨Z2044,Z6976,Z2044,Z2044⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z632,Z4590,Z632,Z632⟩,⟨(R Z1495 u125 125),(R (R Z5691 u100 100) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2220,(R Z7297 u92 92),Z2220,Z2220⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R (R Z5039 u112 112) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z6759,Z1770,Z1770⟩,⟨(R u64 Z2474 64),Z7625,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3875,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1075,(R Z5387 u120 120),Z1075,Z1075⟩,⟨Z1951,Z6876,Z1951,Z1951⟩,Z2735⟩,⟨⟨(R u76 Z479 76),Z4387,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1288,(R Z5556 u120 120),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z7055,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4654 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1558,(R (R Z5735 u112 112) u120 120),Z1558,Z1558⟩,⟨Z2247,Z7339,Z2247,Z2247⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 Z908 114),(R Z5256 u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1821,(R Z6796 u92 92),Z1821,Z1821⟩,⟨(R u121 Z2551 121),(R Z7749 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4115,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 Z1114 88),Z5420,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z1972,Z6897,Z1972,Z1972⟩,(R Z2771 u125 125)⟩,⟨⟨(R u76 Z525 76),(R Z4470 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1347,Z5606,Z1347,Z1347⟩,⟨(R (R Z2157 u46 46) u58 58),Z7105,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3317⟩,⟨⟨Z700,(R Z4712 u120 120),Z700,Z700⟩,⟨(R u127 Z1592 127),(R Z5780 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2295,Z7418,Z2295,Z2295⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R Z4959 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5845 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),(R Z7522 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z270,Z3784,Z270,Z270⟩,⟨(R u20 Z979 20),(R Z5333 u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1879,Z6822,Z1879,Z1879⟩,⟨Z2635,Z7800,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z396 1),(R Z4288 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),Z5477,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6939,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2868 127)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4547,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u20 Z1409 20),(R Z5663 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2194,(R Z7252 u92 92),Z2194,Z2194⟩,Z3376⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u76 Z796 76),(R Z5009 u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1737 u50 50),Z6729,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u127 Z2441 127),(R Z7596 u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z303 7),Z3830,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1049,(R (R Z5360 u100 100) u120 120),Z1049,Z1049⟩,⟨Z1921,Z6856,Z1921,Z1921⟩,(R Z2665 u123 123)⟩,⟨⟨Z459,(R Z4343 u112 112),Z459,Z459⟩,⟨(R u57 Z1245 57),(R (R Z5525 u100 100) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2053,(R Z6994 u92 92),Z2053,Z2053⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z646,(R Z4596 u112 112),Z646,Z646⟩,⟨(R u126 Z1530 126),(R (R Z5702 u100 100) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2228,Z7307,Z2228,Z2228⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),Z5052,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z6769 u92 92),Z1788,Z1788⟩,⟨(R u57 Z2521 57),(R Z7647 u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3931,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5394 u120 120),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1955,Z6884,Z1955,Z1955⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z483,(R Z4412 u120 120),Z483,Z483⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5569 u112 112) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z7061,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 Z3257 127)⟩,⟨⟨Z681,(R (R Z4662 u112 112) u120 120),Z681,Z681⟩,⟨(R Z1577 u63 63),(R Z5747 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2254,(R Z7355 u92 92),Z2254,Z2254⟩,Z3471⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3729,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨Z1825,Z6801,Z1825,Z1825⟩,⟨(R u114 Z2592 114),(R Z7754 u92 92),(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u7 Z341 7),Z4211,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1119,(R Z5428 u120 120),Z1119,Z1119⟩,⟨Z1976,Z6905,Z1976,Z1976⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨Z532,(R Z4478 u100 100),Z532,Z532⟩,⟨Z1364,(R Z5618 u112 112),Z1364,Z1364⟩,⟨(R (R Z2162 u46 46) u58 58),Z7143,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3323⟩,⟨⟨Z704,(R Z4723 u120 120),Z704,Z704⟩,⟨(R u127 Z1598 127),(R Z5793 u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7448 u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),(R Z4930 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1635,(R Z5811 u120 120),Z1635,Z1635⟩,⟨Z2326,Z7469,Z2326,Z2326⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3739,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,(R (R Z5295 u112 112) u120 120),Z954,Z954⟩,⟨Z1830,(R Z6808 u92 92),Z1830,Z1830⟩,⟨(R u114 Z2605 114),(R Z7761 u92 92),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z364 71),Z4254,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5444 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z6922 u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2829⟩,⟨⟨(R u76 Z576 76),(R Z4494 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5634 u112 112),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2173,Z7158,Z2173,Z2173⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R Z4972 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5866 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),Z7562,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z289,Z3801,Z289,Z289⟩,⟨(R u20 Z990 20),Z5342,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1898,(R Z6841 u92 92),Z1898,Z1898⟩,⟨Z2643,Z7810,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z421 65),Z4307,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u88 Z1222 88),(R Z5489 u112 112),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u71 Z2023 71),(R Z6961 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2901 u24 24) u54 54)⟩,⟨⟨Z618,(R Z4562 u112 112),Z618,Z618⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5677 u100 100) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2209,Z7265,Z2209,Z2209⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R Z5022 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1755 114),Z6741,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2459,Z7613,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z309 7),Z3854,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1058,(R Z5370 u120 120),Z1058,Z1058⟩,⟨Z1928,Z6864,Z1928,Z1928⟩,(R u20 Z2676 20)⟩,⟨⟨(R u76 Z467 76),Z4363,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1271 121),(R Z5535 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7016,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u57 Z3033 57)⟩,⟨⟨Z652,(R Z4622 u112 112),Z652,Z652⟩,⟨(R u126 Z1541 126),Z5715,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2239 u123 123),Z7327,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R u20 Z866 20),(R Z5215 u112 112),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1813 u100 100),(R Z6783 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7741 u92 92),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4074 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u88 Z1105 88),(R Z5401 u112 112),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1961,Z6889,Z1961,Z1961⟩,Z2758⟩,⟨⟨(R Z514 u12 12),Z4435,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5588 u100 100),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u121 Z2123 121),Z7074,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z687,(R Z4668 u112 112),Z687,Z687⟩,⟨Z1582,(R Z5761 u112 112),Z1582,Z1582⟩,⟨(R Z2267 u12 12),(R Z7360 u92 92),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z722 7),Z4941,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5820 u112 112) u120 120),Z1659,Z1659⟩,⟨Z2336,Z7494,Z2336,Z2336⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3753,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z967 u84 84),Z5314,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1834,Z6812,Z1834,Z1834⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7766 u92 92),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4267 u100 100),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u7 Z1149 7),(R Z5452 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6927,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u76 Z585 76),(R (R Z4504 u100 100) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1393 u123 123),Z5645,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2183 u122 122),Z7197,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z779 u12 12),(R Z4988 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1713,Z6716,Z1713,Z1713⟩,⟨Z2412,(R Z7589 u92 92),Z2412,Z2412⟩⟩,⟨⟨Z293,Z3808,Z293,Z293⟩,⟨Z1023,Z5347,Z1023,Z1023⟩,⟨Z1905,(R Z6845 u92 92),Z1905,Z1905⟩,⟨Z2651,Z7825,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z428 65),Z4326,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u88 Z1232 88) u120 120),(R Z5500 u120 120),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨Z2038,(R Z6972 u92 92),Z2038,Z2038⟩,(R u57 Z2945 57)⟩,⟨⟨Z628,(R Z4580 u120 120),Z628,Z628⟩,⟨Z1485,(R (R Z5688 u100 100) u112 112),Z1485,Z1485⟩,⟨Z2216,Z7293,Z2216,Z2216⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z830 1),(R Z5033 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1760 u100 100),(R Z6754 u92 92),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u64 Z2464 64),Z7621,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,(R Z5379 u120 120),Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),Z6872,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u114 Z2694 114)⟩,⟨⟨Z473,(R Z4375 u100 100),Z473,Z473⟩,⟨(R u121 Z1279 121),(R Z5544 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z7029,Z2083,Z2083⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z663,(R Z4640 u120 120),Z663,Z663⟩,⟨(R u126 Z1546 126),(R Z5729 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2243,Z7336,Z2243,Z2243⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z897 114),(R (R Z5251 u100 100) u112 112),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1817,Z6791,Z1817,Z1817⟩,⟨(R u121 Z2547 121),(R Z7746 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4096 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1110,Z5413,Z1110,Z1110⟩,⟨Z1968,Z6894,Z1968,Z1968⟩,(R Z2767 u125 125)⟩,⟨⟨Z519,(R Z4459 u120 120),Z519,Z519⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5596 u100 100),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2131,(R Z7097 u92 92),Z2131,Z2131⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z695,Z4704,Z695,Z695⟩,⟨(R u127 Z1588 127),(R (R Z5771 u112 112) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u76 Z2278 76),Z7409,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R Z4949 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5835 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),Z7499,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z267,Z3759,Z267,Z267⟩,⟨(R u20 Z973 20),(R Z5324 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1838,Z6816,Z1838,Z1838⟩,⟨Z2625,Z7777,Z2625,Z2625⟩⟩,⟨⟨(R u1 Z389 1),Z4283,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5470 u120 120),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u71 Z2010 71),Z6934,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2864⟩,⟨⟨(R u76 Z594 76),Z4539,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u20 Z1399 20),(R Z5655 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2188 u122 122),Z7222,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,(R (R Z4999 u100 100) u120 120),Z787,Z787⟩,⟨Z1734,Z6723,Z1734,Z1734⟩,⟨(R Z2426 u63 63),(R Z7593 u92 92),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z297,Z3825,Z297,Z297⟩,⟨Z1038,(R Z5353 u100 100),Z1038,Z1038⟩,⟨Z1914,Z6849,Z1914,Z1914⟩,⟨(R Z2660 u123 123),Z7844,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z440,Z4339,Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z5521 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2047,Z6977,Z2047,Z2047⟩,(R u121 Z2961 121)⟩,⟨⟨Z635,Z4591,Z635,Z635⟩,⟨(R Z1496 u125 125),(R Z5698 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2222,Z7299,Z2222,Z2222⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),(R Z5040 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z6762,Z1773,Z1773⟩,⟨(R Z2476 u46 46),Z7628,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,Z5388,Z1076,Z1076⟩,⟨Z1952,Z6879,Z1952,Z1952⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u76 Z480 76),Z4391,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1302,(R Z5563 u120 120),Z1302,Z1302⟩,⟨(R u57 Z2099 57),Z7056,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4655 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,(R Z5736 u112 112),Z1564,Z1564⟩,⟨Z2248,Z7340,Z2248,Z2248⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3725,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z909 114),Z5266,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1822,Z6798,Z1822,Z1822⟩,⟨(R u114 Z2587 114),(R Z7750 u92 92),(R u114 Z2587 114),(R u114 Z2587 114)⟩⟩,⟨⟨(R u7 Z336 7),Z4116,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 Z1115 88),Z5421,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z1973,Z6898,Z1973,Z1973⟩,(R u126 (R u114 Z2803 114) 126)⟩,⟨⟨(R u76 Z526 76),(R Z4472 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1349,(R Z5610 u112 112),Z1349,Z1349⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7130 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3319⟩,⟨⟨Z701,Z4716,Z701,Z701⟩,⟨(R u127 Z1594 127),(R Z5783 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2310,Z7421,Z2310,Z2310⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z4963 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R (R Z5847 u112 112) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2382 126),(R Z7524 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z272,Z3786,Z272,Z272⟩,⟨(R u20 Z980 20),(R Z5337 u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1893,Z6824,Z1893,Z1893⟩,⟨Z2637,Z7801,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z398 1),Z4299,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5478 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6941,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z2869 127)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4548,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u20 Z1412 20),(R (R Z5665 u100 100) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2196,(R Z7254 u92 92),Z2196,Z2196⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z798,Z5012,Z798,Z798⟩,⟨(R Z1738 u50 50),Z6732,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u127 Z2443 127),Z7600,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R Z5361 u100 100),Z1051,Z1051⟩,⟨Z1922,Z6858,Z1922,Z1922⟩,Z2666⟩,⟨⟨(R Z461 u12 12),(R Z4344 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5529 u100 100) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2054,(R Z6995 u92 92),Z2054,Z2054⟩,(R u57 Z3020 57)⟩,⟨⟨Z647,Z4608,Z647,Z647⟩,⟨(R u126 Z1533 126),(R Z5703 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2230,Z7318,Z2230,Z2230⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R Z5054 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z6772,Z1790,Z1790⟩,⟨(R u57 Z2522 57),(R Z7648 u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4059,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5395,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1956,Z6885,Z1956,Z1956⟩,Z2748⟩,⟨⟨Z491,Z4415,Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5570 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z7063,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z683,(R (R Z4663 u112 112) u120 120),Z683,Z683⟩,⟨(R Z1578 u63 63),(R Z5750 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2256,(R Z7356 u92 92),Z2256,Z2256⟩,Z3472⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3733,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z922 20),(R Z5278 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1826,Z6803,Z1826,Z1826⟩,⟨(R u114 Z2596 114),(R Z7755 u92 92),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4227 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,Z5429,Z1121,Z1121⟩,⟨Z1977,(R Z6907 u92 92),Z1977,Z1977⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨Z538,(R Z4483 u100 100),Z538,Z538⟩,⟨Z1378,(R Z5622 u120 120),Z1378,Z1378⟩,⟨Z2164,Z7145,Z2164,Z2164⟩,Z3324⟩,⟨⟨Z705,(R Z4724 u120 120),Z705,Z705⟩,⟨Z1600,(R Z5798 u112 112),Z1600,Z1600⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7451 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R Z4934 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u88 Z1640 88),(R Z5814 u120 120),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2330,Z7489,Z2330,Z2330⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3741,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z5296 u112 112),Z958,Z958⟩,⟨Z1831,Z6809,Z1831,Z1831⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7762 u92 92),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z4256,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R Z5447 u100 100) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6924,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2832⟩,⟨⟨(R u76 Z577 76),(R Z4500 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5635 u112 112) u120 120),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2175,Z7163,Z2175,Z2175⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,(R Z4976 u120 120),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5869 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2396 u112 112),(R Z7568 u92 92),(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z290,Z3803,Z290,Z290⟩,⟨(R (R u20 Z992 20) u24 24),Z5343,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1899,(R Z6842 u92 92),Z1899,Z1899⟩,⟨Z2645,Z7813,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z4308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5490 u112 112),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2024,Z6965,Z2024,Z2024⟩,(R u57 Z2939 57)⟩,⟨⟨Z620,(R Z4564 u112 112),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5678 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2210,Z7267,Z2210,Z2210⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z5026 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z6743,Z1756,Z1756⟩,⟨Z2461,Z7614,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z310 7),Z3858,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1064,Z5371,Z1064,Z1064⟩,⟨Z1931,Z6865,Z1931,Z1931⟩,(R u20 Z2684 20)⟩,⟨⟨(R u76 Z469 76),Z4364,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1274 121),(R Z5539 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7025,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u57 Z3034 57)⟩,⟨⟨Z653,(R Z4623 u112 112),Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5718 u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2240 u123 123),Z7330,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,(R Z5223 u100 100),Z869,Z869⟩,⟨(R Z1814 u100 100),Z6785,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7742 u92 92),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4088,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u88 Z1106 88),(R Z5409 u120 120),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z1963,(R Z6891 u92 92),Z1963,Z1963⟩,Z2761⟩,⟨⟨(R Z515 u12 12),Z4439,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5589 u100 100),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u121 Z2125 121),Z7075,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z689,(R Z4698 u120 120),Z689,Z689⟩,⟨(R u127 Z1583 127),(R Z5765 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2268 u12 12),Z7378,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4942,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5821 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,Z7495,Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z968 u84 84),Z5318,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1835,Z6813,Z1835,Z1835⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7768 u92 92),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z4271,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5457 u112 112),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u7 Z1996 7),Z6931,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u76 Z587 76),(R Z4508 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1395,(R Z5647 u120 120),Z1395,Z1395⟩,⟨(R Z2185 u122 122),Z7200,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z780 u12 12),(R Z4991 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1717,Z6717,Z1717,Z1717⟩,⟨Z2414,(R Z7590 u92 92),Z2414,Z2414⟩⟩,⟨⟨Z294,Z3809,Z294,Z294⟩,⟨Z1025,(R Z5349 u120 120),Z1025,Z1025⟩,⟨Z1908,(R Z6846 u92 92),Z1908,Z1908⟩,⟨Z2652,Z7828,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z430 65),Z4330,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5503 u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2041,Z6974,Z2041,Z2041⟩,(R u57 Z2946 57)⟩,⟨⟨Z629,Z4583,Z629,Z629⟩,⟨Z1487,(R (R Z5689 u100 100) u112 112),Z1487,Z1487⟩,⟨Z2217,Z7294,Z2217,Z2217⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),(R Z5037 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6756,Z1765,Z1765⟩,⟨Z2472,Z7623,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1073,Z5380,Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),Z6874,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨⟨(R u76 Z477 76),Z4379,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R Z5548 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z7053,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z673 u30 30),Z4643,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1553,(R Z5733 u112 112),Z1553,Z1553⟩,⟨Z2244,Z7337,Z2244,Z2244⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z899 114),(R Z5254 u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1819,Z6793,Z1819,Z1819⟩,⟨(R u121 Z2548 121),(R Z7747 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4111 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1112,(R Z5415 u120 120),Z1112,Z1112⟩,⟨Z1969,Z6895,Z1969,Z1969⟩,(R Z2769 u125 125)⟩,⟨⟨(R u76 Z522 76),Z4463,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R Z5601 u112 112),Z1341,Z1341⟩,⟨Z2136,Z7100,Z2136,Z2136⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z696,(R Z4709 u120 120),Z696,Z696⟩,⟨(R u127 Z1589 127),(R Z5772 u112 112),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u76 Z2284 76),(R Z7413 u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z4950,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R Z5843 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),Z7500,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z268,Z3763,Z268,Z268⟩,⟨(R u20 Z974 20),Z5325,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1839,Z6817,Z1839,Z1839⟩,⟨Z2632,Z7798,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z392 1),(R Z4286 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),Z5471,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z6936 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z2865 127)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4543 u120 120),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u20 Z1403 20),(R (R Z5656 u100 100) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2189,Z7225,Z2189,Z2189⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z790 76),(R Z5000 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1735 u50 50),Z6724,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u127 Z2439 127),(R Z7594 u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z298,Z3827,Z298,Z298⟩,⟨Z1044,(R Z5354 u100 100),Z1044,Z1044⟩,⟨Z1919,Z6851,Z1919,Z1919⟩,(R Z2661 u123 123)⟩,⟨⟨Z446,(R Z4341 u112 112),Z446,Z446⟩,⟨(R u57 Z1242 57),(R Z5522 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2048,Z6981,Z2048,Z2048⟩,(R u121 Z2962 121)⟩,⟨⟨Z637,(R Z4594 u112 112),Z637,Z637⟩,⟨(R Z1497 u125 125),(R (R Z5699 u100 100) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2224,Z7300,Z2224,Z2224⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R Z5048 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z6764,Z1779,Z1779⟩,⟨Z2507,Z7630,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z320 71),Z3898,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R Z5390 u112 112),Z1082,Z1082⟩,⟨Z1953,Z6881,Z1953,Z1953⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u76 Z481 76),(R Z4396 u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5567 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),(R Z7058 u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3209 126)⟩,⟨⟨Z679,(R Z4656 u112 112),Z679,Z679⟩,⟨Z1565,Z5743,Z1565,Z1565⟩,⟨Z2250,Z7342,Z2250,Z2250⟩,Z3469⟩⟩,⟨⟨⟨Z141,Z3726,Z141,Z141⟩,⟨(R u114 Z910 114),(R Z5270 u112 112),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1823,Z6799,Z1823,Z1823⟩,⟨(R u114 Z2589 114),(R Z7751 u92 92),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u7 Z338 7),Z4191,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 Z1116 88),(R Z5424 u112 112),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z1974,Z6899,Z1974,Z1974⟩,(R u126 Z2806 126)⟩,⟨⟨(R u76 Z529 76),(R Z4473 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1358,(R Z5614 u120 120),Z1358,Z1358⟩,⟨(R Z2160 u58 58),(R Z7132 u92 92),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3320⟩,⟨⟨Z702,(R Z4721 u120 120),Z702,Z702⟩,⟨(R u127 Z1595 127),(R Z5786 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7445 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),Z4964,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5848 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2384 126),(R Z7526 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z285,Z3787,Z285,Z285⟩,⟨(R u20 Z984 20),Z5338,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1894,Z6827,Z1894,Z1894⟩,⟨Z2638,Z7803,Z2638,Z2638⟩⟩,⟨⟨(R u1 Z402 1),Z4300,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),Z5479,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z6946,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2874 u120 120)⟩,⟨⟨Z599,Z4555,Z599,Z599⟩,⟨Z1447,(R (R Z5669 u100 100) u120 120),Z1447,Z1447⟩,⟨Z2198,(R Z7255 u92 92),Z2198,Z2198⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z801 76),(R Z5014 u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1743,Z6733,Z1743,Z1743⟩,⟨(R u127 Z2444 127),Z7603,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3835,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,Z5364,Z1053,Z1053⟩,⟨Z1923,Z6859,Z1923,Z1923⟩,Z2672⟩,⟨⟨(R Z462 u12 12),Z4350,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1265 121),Z5532,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2055,(R Z6996 u92 92),Z2055,Z2055⟩,(R u57 Z3021 57)⟩,⟨⟨Z649,(R Z4610 u120 120),Z649,Z649⟩,⟨(R u126 Z1535 126),(R (R Z5705 u100 100) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2233,Z7320,Z2233,Z2233⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),(R Z5201 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z6777,Z1791,Z1791⟩,⟨(R u57 Z2525 57),(R Z7650 u92 92),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4062,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5398 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,Z6886,Z1957,Z1957⟩,Z2749⟩,⟨⟨Z493,(R Z4422 u100 100),Z493,Z493⟩,⟨Z1319,(R Z5578 u120 120),Z1319,Z1319⟩,⟨(R u121 Z2117 121),Z7068,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z684,(R (R Z4664 u112 112) u120 120),Z684,Z684⟩,⟨(R Z1579 u63 63),(R Z5754 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2259,(R Z7357 u92 92),Z2259,Z2259⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3735,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z924 20),(R Z5282 u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1827,Z6804,Z1827,Z1827⟩,⟨(R u114 Z2598 114),(R Z7757 u92 92),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4243 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1127,(R Z5436 u112 112),Z1127,Z1127⟩,⟨(R u7 Z1981 7),Z6918,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2818 126)⟩,⟨⟨Z545,(R (R Z4486 u100 100) u112 112),Z545,Z545⟩,⟨Z1379,Z5623,Z1379,Z1379⟩,⟨Z2166,Z7147,Z2166,Z2166⟩,Z3325⟩,⟨⟨(R u7 Z707 7),Z4922,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R (R Z5799 u112 112) u120 120),Z1606,Z1606⟩,⟨Z2322,Z7459,Z2322,Z2322⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u88 Z1646 88),(R Z5818 u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2332,(R Z7491 u92 92),Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3750,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u84 84),(R Z5307 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1832,Z6810,Z1832,Z1832⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7764 u92 92),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4263,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u7 Z1146 7),(R Z5450 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z6925,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2838⟩,⟨⟨(R u76 Z579 76),(R (R Z4502 u100 100) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5636 u112 112),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2177,Z7165,Z2177,Z2177⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z773,Z4977,Z773,Z773⟩,⟨Z1706,Z6713,Z1706,Z1706⟩,⟨Z2401,Z7576,Z2401,Z2401⟩⟩,⟨⟨Z291,Z3805,Z291,Z291⟩,⟨(R (R u20 Z993 20) u24 24),Z5344,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1902,(R Z6843 u92 92),Z1902,Z1902⟩,⟨Z2646,Z7823,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z4319,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z5491 u112 112) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2030,Z6966,Z2030,Z2030⟩,(R u57 Z2940 57)⟩,⟨⟨Z621,(R Z4578 u120 120),Z621,Z621⟩,⟨Z1475,(R (R Z5680 u100 100) u112 112),Z1475,Z1475⟩,⟨Z2212,Z7273,Z2212,Z2212⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z821 1),Z5027,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u114 Z1757 114),Z6746,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u64 Z2462 64),Z7615,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z312 7),Z3859,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1067,Z5373,Z1067,Z1067⟩,⟨Z1937,Z6866,Z1937,Z1937⟩,(R u20 Z2685 20)⟩,⟨⟨(R u76 Z470 76),Z4371,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),Z5540,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7026,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3071⟩,⟨⟨Z654,(R Z4624 u112 112),Z654,Z654⟩,⟨(R u126 Z1544 126),(R Z5722 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2241 u123 123),(R Z7333 u92 92),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z875 20),(R Z5228 u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1815 u100 100),Z6786,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7743 u92 92),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4091,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1107,Z5410,Z1107,Z1107⟩,⟨Z1965,Z6892,Z1965,Z1965⟩,Z2764⟩,⟨⟨(R Z517 u12 12),(R Z4442 u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5591 u100 100) u112 112),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u121 Z2126 121),Z7077,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z692,(R Z4699 u120 120),Z692,Z692⟩,⟨Z1585,(R Z5769 u112 112),Z1585,Z1585⟩,⟨Z2271,Z7390,Z2271,Z2271⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4943,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5829 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),Z7496,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,Z5319,Z969,Z969⟩,⟨Z1836,Z6814,Z1836,Z1836⟩,⟨Z2613,Z7769,Z2613,Z2613⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4275,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5461 u120 120),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u7 Z1997 7),Z6932,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u76 Z590 76),Z4523,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u20 Z1396 20),(R Z5650 u120 120),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2186 u122 122),Z7213,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z783 u12 12),(R Z4992 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1723,Z6718,Z1723,Z1723⟩,⟨Z2423,(R Z7591 u92 92),Z2423,Z2423⟩⟩,⟨⟨Z295,Z3823,Z295,Z295⟩,⟨Z1028,Z5350,Z1028,Z1028⟩,⟨Z1909,(R Z6847 u92 92),Z1909,Z1909⟩,⟨Z2655,Z7834,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z431 65),Z4332,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R Z5506 u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2042,Z6975,Z2042,Z2042⟩,(R u57 Z2947 57)⟩,⟨⟨Z631,Z4584,Z631,Z631⟩,⟨Z1490,(R (R (R Z5690 u100 100) u112 112) u120 120),Z1490,Z1490⟩,⟨Z2219,Z7295,Z2219,Z2219⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R Z5038 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z6757,Z1767,Z1767⟩,⟨(R u64 Z2473 64),Z7624,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1074,(R Z5383 u112 112),Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),Z6875,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2719⟩,⟨⟨(R u76 Z478 76),Z4383,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1282,(R Z5552 u112 112),Z1282,Z1282⟩,⟨(R u57 Z2089 57),Z7054,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4644,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R Z5734 u112 112),Z1554,Z1554⟩,⟨Z2245,Z7338,Z2245,Z2245⟩,Z3455⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3721,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R (R Z5255 u100 100) u120 120),Z907,Z907⟩,⟨Z1820,Z6794,Z1820,Z1820⟩,⟨(R u121 Z2550 121),(R Z7748 u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z334,(R Z4112 u120 120),Z334,Z334⟩,⟨(R u88 Z1113 88),(R Z5419 u100 100),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z1971,Z6896,Z1971,Z1971⟩,(R Z2770 u125 125)⟩,⟨⟨(R u76 Z523 76),Z4464,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1346,(R Z5605 u120 120),Z1346,Z1346⟩,⟨Z2151,Z7102,Z2151,Z2151⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z699,(R Z4711 u120 120),Z699,Z699⟩,⟨Z1590,Z5779,Z1590,Z1590⟩,⟨(R (R Z2289 u100 100) u112 112),Z7416,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),(R Z4954 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R (R Z5844 u112 112) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),Z7507,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z269,Z3773,Z269,Z269⟩,⟨(R u20 Z978 20),(R Z5328 u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1871,Z6821,Z1871,Z1871⟩,⟨Z2634,Z7799,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z395 1),(R Z4287 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1169 71),(R Z5474 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z6938,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z2866 127)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4544 u120 120),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u20 Z1405 20),(R Z5661 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2191,(R Z7249 u92 92),Z2191,Z2191⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z795 76),(R Z5005 u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1736 u50 50),Z6726,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2440,(R Z7595 u92 92),Z2440,Z2440⟩⟩,⟨⟨(R u7 Z302 7),Z3829,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,(R (R Z5356 u100 100) u112 112),Z1046,Z1046⟩,⟨Z1920,Z6854,Z1920,Z1920⟩,(R Z2663 u123 123)⟩,⟨⟨Z458,(R Z4342 u112 112),Z458,Z458⟩,⟨(R u57 Z1244 57),(R Z5523 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,(R Z6993 u92 92),Z2052,Z2052⟩,(R u121 Z2963 121)⟩,⟨⟨Z644,(R Z4595 u112 112),Z644,Z644⟩,⟨(R Z1498 u125 125),(R Z5700 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2226,Z7302,Z2226,Z2226⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),(R Z5051 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6766,Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z7632,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3927 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5392,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1954,Z6883,Z1954,Z1954⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u76 Z482 76),(R Z4411 u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5568 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2102 57),Z7060,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z680,(R Z4659 u112 112),Z680,Z680⟩,⟨Z1574,(R Z5744 u120 120),Z1574,Z1574⟩,⟨Z2253,(R Z7354 u92 92),Z2253,Z2253⟩,Z3470⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3727,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z911 u84 84),(R Z5274 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1824,Z6800,Z1824,Z1824⟩,⟨(R u114 Z2590 114),(R Z7752 u92 92),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4207 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 Z1118 88),Z5426,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1975,Z6900,Z1975,Z1975⟩,(R u126 Z2807 126)⟩,⟨⟨Z531,(R Z4474 u100 100),Z531,Z531⟩,⟨Z1363,Z5615,Z1363,Z1363⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7135 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3321⟩,⟨⟨Z703,(R Z4722 u120 120),Z703,Z703⟩,⟨(R u127 Z1597 127),(R Z5789 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7446 u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3612,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R Z4967 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R (R Z5850 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),(R Z7529 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z287,Z3789,Z287,Z287⟩,⟨(R u20 Z985 20),(R Z5340 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1895,(R Z6839 u92 92),Z1895,Z1895⟩,⟨Z2640,Z7808,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z415 65),(R Z4303 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5481 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z6954,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2884⟩,⟨⟨Z609,Z4556,Z609,Z609⟩,⟨Z1461,(R Z5670 u100 100),Z1461,Z1461⟩,⟨Z2204,Z7260,Z2204,Z2204⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z808 u112 112),(R Z5018 u120 120),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u114 Z1744 114),(R Z6738 u92 92),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u127 Z2446 127),Z7605,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3837,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,(R Z5366 u112 112),Z1054,Z1054⟩,⟨Z1924,Z6860,Z1924,Z1924⟩,(R u20 Z2673 20)⟩,⟨⟨(R Z464 u12 12),(R Z4358 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1268 121),Z5533,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6999 u92 92),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u57 Z3022 57)⟩,⟨⟨Z650,Z4615,Z650,Z650⟩,⟨(R u126 Z1536 126),(R Z5710 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2236 u123 123),(R Z7322 u92 92),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z859,(R Z5205 u120 120),Z859,Z859⟩,⟨Z1802,Z6779,Z1802,Z1802⟩,⟨(R Z2530 u50 50),(R Z7736 u92 92),(R Z2530 u50 50),(R Z2530 u50 50)⟩⟩,⟨⟨(R u71 Z326 71),Z4064,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5399 u112 112),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1959,Z6887,Z1959,Z1959⟩,Z2755⟩,⟨⟨Z506,Z4427,Z506,Z506⟩,⟨Z1320,(R Z5581 u120 120),Z1320,Z1320⟩,⟨(R u121 Z2119 121),Z7069,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z685,(R Z4666 u112 112),Z685,Z685⟩,⟨Z1580,(R Z5758 u120 120),Z1580,Z1580⟩,⟨(R Z2264 u12 12),(R Z7358 u92 92),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3500⟩⟩,⟨⟨⟨Z194,Z3737,Z194,Z194⟩,⟨(R u20 Z926 20),(R Z5293 u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1828,Z6805,Z1828,Z1828⟩,⟨(R u114 Z2599 114),(R Z7759 u92 92),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z362 71),Z4247,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5440 u120 120),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6919,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2825⟩,⟨⟨(R u76 Z573 76),(R (R Z4487 u100 100) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1381,(R Z5625 u112 112),Z1381,Z1381⟩,⟨Z2167,Z7153,Z2167,Z2167⟩,Z3326⟩,⟨⟨(R u7 Z710 7),Z4923,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1612,(R Z5800 u112 112),Z1612,Z1612⟩,⟨Z2323,Z7461,Z2323,Z2323⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35178 ok35178)
