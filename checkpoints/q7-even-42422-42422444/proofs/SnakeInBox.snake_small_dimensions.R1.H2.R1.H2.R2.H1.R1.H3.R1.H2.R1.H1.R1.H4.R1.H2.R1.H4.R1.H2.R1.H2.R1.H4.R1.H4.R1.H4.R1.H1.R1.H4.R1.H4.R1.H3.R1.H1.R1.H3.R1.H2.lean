import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s38500 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 6124994653782087483412) (lf 90117)) (node (lf 10773132750418740527108) (lf 819740902544556060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878448541828) (lf 1116994970625966138) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 1103483074916057126) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 221195) (lf 85771236130844) (lf 7231979442191768993812) (lf 221195)) (node (lf 8633913991695749628042) (lf 8043618180232095678508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758931085) (lf 9150611997831264501844) (lf 13758931085) (lf 13758931085)) (node (lf 2023603) (lf 1130531063375659082) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 102259413696523) (lf 855768595756744730) (lf 14161207443)) (node (lf 103916265447589) (lf 954862082686779444) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 1103483072902791176) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 909801896485847048) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 1117012563415990362) (lf 828753594659766310) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 8265060179407863906358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 137998776008726) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408183) (lf 8559955859918876213260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138823) (lf 3482023) (lf 6789095454835348815892) (lf 1138823)) (node (lf 10847144907794593103878) (lf 8043735265026314502172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044291) (lf 1117012562409111624) (lf 127008023044291) (lf 127008023044291)) (node (lf 1925227) (lf 1130512369530224682) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 1053936879865249836) (lf 8560289130689348747284) (lf 112711552868493)) (node (lf 103365704188044) (lf 9150503889449974857772) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714443) (lf 1035945570495938646) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 8559919828922833928200) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087519248530) (lf 117656804573256) (lf 7231952423892539605018) (lf 954862087519248530)) (node (lf 105015777091751) (lf 8265096207105371308084) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644833494) (lf 1130484879725854732) (lf 16644833494) (lf 16644833494)) (node (lf 3277079) (lf 8191102041038283653128) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186389) (lf 1053967666459263076) (lf 891806189405732906) (lf 103914386186389)) (node (lf 34638576148511) (lf 9150566945342316298294) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772459235) (lf 1130496975293464602) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 7010456379322219577356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1044916484389994516) (lf 1409392645)) (node (lf 12416491657) (lf 9150593952646429409308) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 134706147213360) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 963869282075574283) (lf 1044917583901622294) (lf 1433745)) (node (lf 16040452263) (lf 8486511174787770613804) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 9150612004428334268512) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264484920) (lf 5682272789415183171592) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 7896026205551422750854) (lf 1035940071326973963) (lf 891813885987192864) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 981883683269722164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 1130514566540247052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211553) (lf 8191183105831576469512) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 128651317035019) (lf 891813885987192880) (lf 4228112411)) (node (lf 12752224440) (lf 963872580610621498) (lf 12752224440) (lf 12752224440)) (node (lf 128108474425541) (lf 16844718112) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490125) (lf 6789149493632830849036) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 954848891969896476) (lf 6789167512429386874900) (lf 73735)) (node (lf 58827831894059) (lf 8412526040109193527340) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 1026932873683042380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1949928) (lf 1103490773510832196) (lf 1949928) (lf 1949928))) (node (node (lf 2214731785) (lf 954863182198259723) (lf 8191183113528157863958) (lf 2214731785)) (node (lf 12148170915) (lf 7896026217641687826484) (lf 12148170915) (lf 12148170915)) (node (lf 14295916693) (lf 1117021358905032810) (lf 14295916693) (lf 14295916693)) (node (lf 69826438225983) (lf 6272586614173472079880) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 1008923973335646294) (lf 7453232293481722200100) (lf 50031738724379)) (node (lf 2039993) (lf 7896044233139708969014) (lf 2039993) (lf 2039993)) (node (lf 69825498701911) (lf 1103486372243030036) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 8560199052099731406856) (lf 3440941) (lf 3440941))) (node (node (lf 53328528777233) (lf 7822230220953321111580) (lf 8781541992974418231352) (lf 53328528777233)) (node (lf 15235375299) (lf 963872583295090746) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 134701180649508) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 8781478918390379118604) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548871) (lf 3342697) (lf 7010438369321756573716) (lf 548871)) (node (lf 125905692565667) (lf 9150422815860589019164) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 112158642372680) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760200) (lf 1130511269750145062) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1269899) (lf 837764098019508268) (lf 8560145015501272629268) (lf 1269899)) (node (lf 24741897609229) (lf 918828887084433452) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 9150639019429028773972) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 1130534363252768862) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 963872584167505978) (lf 1044919782924877850) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1035926877187407924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1130511267736879112) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 6272631650169745866760) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 1026943869403299936) (lf 7305739406784581795878) (lf 8043618172539877081226)) (node (lf 1548475) (lf 918834387998048310) (lf 1548475) (lf 1548475)) (node (lf 1004422578034032798) (lf 1130511268676403222) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391803) (lf 6051207673089068548108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3506547) (lf 7453178241490100633620) (lf 1204363)) (node (lf 15503515811) (lf 9150539909450900865052) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575395639430) (lf 1117015860944044104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545428901930) (lf 1130531061228175402) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7526974222789667537028) (lf 1116987273641295883) (lf 7453178242589612261398) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 954857687458938924) (lf 4228259887) (lf 4228259887)) (node (lf 15101190349) (lf 9150593986731289870426) (lf 15101190349) (lf 15101190349)) (node (lf 7986798679) (lf 6051198663690790535176) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 123154362794056) (lf 7453340374375221149722) (lf 1237015)) (node (lf 135802102669463) (lf 9150539922645040398388) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 6789167505832317108232) (lf 3490073) (lf 3490073))) (node (node (lf 846763051944411276) (lf 125352782102539) (lf 7453313361573549899818) (lf 846763051944411276)) (node (lf 11732696719070832541726) (lf 8634085132875273601078) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15504007363) (lf 1130511268944838682) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 8559982881516640485388) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 774704907143184412) (lf 6789140490831622602772) (lf 4630814725)) (node (lf 101166211170440) (lf 1026906485403975708) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979639883) (lf 8486466156383682871372) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 1130525564609478712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 1026919677798285323) (lf 8191093041535610290198) (lf 1695883)) (node (lf 167129056133164) (lf 9150611975841031946284) (lf 167129056133164) (lf 167129056133164)) (node (lf 14698602707) (lf 1035951068054077536) (lf 14698602707) (lf 14698602707)) (node (lf 2056427) (lf 6272568599774962565128) (lf 2056427) (lf 2056427))) (node (node (lf 2214780937) (lf 963886874261880843) (lf 909831583300042784) (lf 2214780937)) (node (lf 66524279136309) (lf 9150593965840568942644) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 1130534357749841932) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 7453340364479616499720) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 136348771008632) (lf 909831583300042800) (lf 6375858207)) (node (lf 1597507) (lf 1116994970222919738) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 138001997414432) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3424597) (lf 7010528436916257636364) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 963856091493089308) (lf 8560054943508725055508) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 810742499382820908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 1053954471447314508) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1130525565414785092) (lf 811091) (lf 811091))) (node (node (lf 1187981) (lf 981884783653765174) (lf 7305793441184017317910) (lf 1187981)) (node (lf 12282388627) (lf 8633895980591412068404) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 1103464381204840456) (lf 14295802005) (lf 14295802005)) (node (lf 991329) (lf 7305604282303086018568) (lf 991329) (lf 991329))) (node (node (lf 85232590831888008332066826) (lf 1035945568885194763) (lf 7453250307880231714852) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 837769594705231926) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451407) (lf 1103503964429336596) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 5682263784414951669772) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 8412526031313100505116) (lf 7453376422963449479230) (lf 2885984291)) (node (lf 55530505183301) (lf 8412724206189379584058) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 1130511269615927332) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 8560145011103226118156) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 8191029990041315360788) (lf 548883)) (node (lf 12148056197) (lf 981870486714122268) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 116556688949320) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257893) (lf 1130514568285077542) (lf 15638257893) (lf 15638257893))) (node (node (lf 42334217805837) (lf 963864887317676076) (lf 8560172037099036901396) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 1035922479140896812) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 9150566962934502342742) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 630578716770140168) (lf 2040053) (lf 2040053))) (node (node (lf 5704687637) (lf 1008908580441292858) (lf 7453223280784909303834) (lf 5704687637)) (node (lf 34638441930791) (lf 7896125296833490157620) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 1130514566271811592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 8191093033839028895752) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 1053965465221333003) (lf 8781478932684030279718) (lf 15944730714125)) (node (lf 1548469) (lf 8486457137089800208438) (lf 1548469) (lf 1548469)) (node (lf 15101321437) (lf 1130514567211335702) (lf 15101321437) (lf 15101321437)) (node (lf 3522875) (lf 7231799293808627335180) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3408249) (lf 765693303332274196) (lf 1597587)) (node (lf 127005875298467) (lf 9150548916650155622428) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 1117018059967332424) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 134703328297008) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 94567329153068) (lf 765694402843901974) (lf 253969)) (node (lf 7449468971) (lf 8634040091381441675308) (lf 7449468971) (lf 7449468971)) (node (lf 15101173905) (lf 8634112174264247173210) (lf 15101173905) (lf 15101173905)) (node (lf 16712130775) (lf 6789068426640514777096) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 128652189450312) (lf 828753594659684384) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 8486466143189543338036) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 1130496974353940492) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 8560054936911655288840) (lf 3293467) (lf 3293467))) (node (node (lf 8117414155484147122316) (lf 1117019160485757030) (lf 8560145027595900534826) (lf 8117414155484147122316)) (node (lf 12819325111) (lf 9150611981338590085174) (lf 12819325111) (lf 12819325111)) (node (lf 8634112179769926238370) (lf 1130525562596212762) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195211) (lf 882782497342226444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 819740903148535836) (lf 747678905225494548) (lf 13221568645)) (node (lf 127555698213000) (lf 9150638988642703196188) (lf 127555698213000) (lf 127555698213000)) (node (lf 99740291233317385788735498) (lf 9150566957436944203852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 1103489673596534846) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433759) (lf 1116991671687872523) (lf 6789167513528898502678) (lf 1433759)) (node (lf 1466419) (lf 1035922480751755308) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 2056381) (lf 7231799291609604079624) (lf 2056381) (lf 2056381))) (node (node (lf 3825475605) (lf 1035944469373550603) (lf 1044942872669356064) (lf 3825475605)) (node (lf 12416639157) (lf 1026919679543509044) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 134700106776596) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 7453367386077380771848) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 8264916049926136627228) (lf 1044946171204288560) (lf 12819095703)) (node (lf 13356277955) (lf 9150503897146556252218) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 138003608223776) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 882782497342357516) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 1008892087766876188) (lf 909808493555744788) (lf 1122313)) (node (lf 129205167038635) (lf 7896026213243641315372) (lf 129205167038635) (lf 129205167038635)) (node (lf 182524098199564) (lf 9150566961834990714964) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023669) (lf 1130534361507938372) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 1026920779927552054) (lf 8191246163922941165590) (lf 1812111379)) (node (lf 1482805) (lf 7822257255745224917044) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 137997836353544) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 738665108095631368) (lf 3219847) (lf 3219847))) (node (node (lf 102815008792731) (lf 117656200593419) (lf 1044925280483147812) (lf 102815008792731)) (node (lf 103916399648939) (lf 1008906378532159542) (lf 103916399648939) (lf 103916399648939)) (node (lf 105785658228184424395685918) (lf 1130534358286712852) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309873) (lf 6272559594774731063308) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 810733703289798684) (lf 8781560015069509140550) (lf 12013838499)) (node (lf 125907840311491) (lf 1008908579568877626) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1130514568150859812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440993) (lf 8560181039900245147660) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 6051225691885624573972) (lf 1138821)) (node (lf 8412526040113556504708) (lf 85770363273244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1053959967663112264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 138000118186026) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017453136398098442) (lf 981879286095626284) (lf 8560181044298291658772) (lf 81000834017453136398098442)) (node (lf 103915460010125) (lf 7896125292435443646508) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 9150611998930776129622) (lf 1827023) (lf 1827023)) (node (lf 2023543) (lf 6789032397843495747592) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 1116994971498381370) (lf 765696602269892634) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 9150503893848021368884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950549) (lf 1130531058946473992) (lf 16711950549) (lf 16711950549)) (node (lf 3260687) (lf 7010510420318724866056) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635340) (lf 123154363039840) (lf 8191264187117543702566) (lf 1279039888305635340)) (node (lf 12685058205) (lf 8265105215404137693238) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 6051225687487578062860) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 3539321) (lf 882786895388737556) (lf 872488965)) (node (lf 15637733541) (lf 981870489130188828) (lf 15637733541) (lf 15637733541)) (node (lf 1477220814650114056) (lf 126452293746760) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1126030764498763946) (lf 134703730999344) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 81605370723245044590002182) (lf 918833285130780683) (lf 882787994900365334) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8634058105779951190060) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1053962168028708954) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7453151213295266594824) (lf 16577650871) (lf 16577650871))) (node (node (lf 819742003734659206) (lf 954875276826345483) (lf 909820588183601184) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 8265123228703135580212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1130511268005314572) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 1044909887320358920) (lf 3473693) (lf 3473693))) (node (node (lf 2214846487) (lf 126453166358630) (lf 8191264189316566958122) (lf 2214846487)) (node (lf 12819292319) (lf 1035927978309894198) (lf 12819292319) (lf 12819292319)) (node (lf 1603338648727339076) (lf 137999715434528) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342667) (lf 7305649320498383061004) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 837755301926486044) (lf 8191102047635353419796) (lf 11074183301)) (node (lf 32438747504683) (lf 810742495758942252) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 9150593979034708475980) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 1103492972131467326) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 98965375664180) (lf 909809593067372566) (lf 1187857)) (node (lf 3557187603) (lf 6863008549512073887796) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 1117018060370149476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 137455329837244) (lf 8559964864919107715080) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1261038683465875464) (lf 116556688949259) (lf 999910174259494944) (lf 1261038683465875464)) (node (lf 16711622839) (lf 9150639001836842729524) (lf 16711622839) (lf 16711622839)) (node (lf 8265136760400524181660) (lf 1103475377126588436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195179) (lf 8191246156226359771144) (lf 3195179) (lf 3195179))) (node (node (lf 2214846493) (lf 6715425576528734748700) (lf 8560172056890246201400) (lf 2214846493)) (node (lf 13624729795) (lf 8043744288718243676218) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 138004682096672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 7231952416195958210572) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9731907717) (lf 1116978477548142599) (lf 7453313349478921994260) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 9150404810258172526636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738507) (lf 8634085149367948017748) (lf 14832738507) (lf 14832738507)) (node (lf 2007219) (lf 1103509465343000646) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1116992772475125814) (lf 747682203089240090) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 8633913994989921583156) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134423) (lf 1130494775062216712) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 828737101985218568) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 1026940568519524363) (lf 7453340379872779288612) (lf 120409073885339)) (node (lf 105015911276699) (lf 1116992771199664182) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195679) (lf 1130493676490096662) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 7231790286609372577804) (lf 3473717) (lf 3473717))) (node (node (lf 15235113123) (lf 8264961085922410414108) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 9150620990736868098106) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266164902) (lf 1130534359360454692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 8781695091172493295628) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 6272568606372032331796) (lf 155653)) (node (lf 11611185315) (lf 837755297430192156) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276495052932) (lf 1008918473160097864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 1130504672680280102) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 352267) (lf 810742494416699403) (lf 7305766418486741418004) (lf 352267)) (node (lf 1417261) (lf 8486340038001930223660) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 1026937271729553492) (lf 14832738445) (lf 14832738445)) (node (lf 2056419) (lf 1103512764146368586) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 954865381221548043) (lf 882790193923620890) (lf 12013756563)) (node (lf 103916265447573) (lf 963869282075738164) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577650839) (lf 1130504670667014152) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 999873890375434248) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 1117012562409111563) (lf 909818389160394790) (lf 8043492070650799079562)) (node (lf 9224227824150619963546) (lf 8412634131997808754742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926708973726) (lf 1130504671606538262) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424567) (lf 8781316788803793485836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3359091) (lf 7010456383720266088468) (lf 1204359)) (node (lf 10847144912193109417990) (lf 8265096193911231774748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023109831) (lf 119855223881800) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076604459) (lf 1103492970789290026) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 1053936880133685292) (lf 693636808134836246) (lf 95118293049477)) (node (lf 1433647) (lf 918828890439909420) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 9150639020528540401750) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087049461892) (lf 119855827861576) (lf 7305739400187512029210) (lf 954862087049461892)) (node (lf 105015777091735) (lf 8412670159695316156468) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644833492) (lf 1103464381473275916) (lf 16644833492) (lf 16644833492)) (node (lf 3326231) (lf 8560036922513145774088) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 1117018060974129252) (lf 909820588183650346) (lf 103914386186381)) (node (lf 69823216705591) (lf 981884782781349942) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 137999044444186) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7231817308207136849932) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1071938082556870676) (lf 2483134469)) (node (lf 15637880997) (lf 1008892086894460956) (lf 15637880997) (lf 15637880997)) (node (lf 50033081294923) (lf 8486457149184428113996) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324327) (lf 138004682096688) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 981883683873701940) (lf 6272631657866327261206) (lf 1695889)) (node (lf 16040583343) (lf 8634085127377715462188) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1026943868799320160) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 675614713043927048) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214780949) (lf 1117004865827602443) (lf 909828284765110304) (lf 2214780949)) (node (lf 9076653868811560468630) (lf 8412724202890844700724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1103503963892465676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 8560117987306438590472) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 128652189614186) (lf 909828284765110320) (lf 6375596059)) (node (lf 1556668) (lf 1008908577555415098) (lf 1556668) (lf 1556668)) (node (lf 125909316706469) (lf 138001460477984) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539277) (lf 7453232280287582666764) (lf 3539277) (lf 3539277)))) (node (node (node (lf 188423) (lf 954848888546885643) (lf 7231889370199221420052) (lf 188423)) (node (lf 58827831861283) (lf 8486313016404165951532) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478226456714) (lf 9150621000632472748108) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974947) (lf 1130512371275055172) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 954863185889493046) (lf 8560117995003019984918) (lf 3288473609)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1130480481410842632) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884494345342271550) (lf 6789095448238279049224) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 50031738740763) (lf 1008923970718318603) (lf 8191102056431446442020) (lf 50031738740763)) (node (lf 1531963) (lf 8264979114614571089974) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 1130507970007253012) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457325) (lf 8781559980984648679432) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884652048) (lf 7896017197248293535772) (lf 8191264197013148352568) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 8265123232001670463546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 137999715532836) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 7231979437793722482700) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 7231799298206673846292) (lf 286731)) (node (lf 12148121765) (lf 837755301054070812) (lf 12148121765) (lf 12148121765)) (node (lf 56629748359235) (lf 1026937269984591944) (lf 56629748359235) (lf 56629748359235)) (node (lf 1621361843598295112) (lf 1103490771497566246) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1400971) (lf 954857688062918700) (lf 7305793440084505690132) (lf 1400971)) (node (lf 26941055082509) (lf 954857684640268332) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1053958869493825620) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 5460866824533992112136) (lf 1859763) (lf 1859763))) (node (node (lf 3556941843) (lf 981886982408585274) (lf 6272631660065350516762) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 1053941275965325364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 1103490769484300296) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 738665108900970504) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1026943867054456843) (lf 7453313359374526644262) (lf 1286173)) (node (lf 12685107381) (lf 7896161326730020814902) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 1103490770423824406) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 6272568601973985820684) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3539315) (lf 8191048004439824875540) (lf 1335435)) (node (lf 12282355879) (lf 954848891365916700) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575865442438) (lf 123153758814280) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630361895557480490) (lf 1130534359763107882) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 8191048005539336503318) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 8043744281021662281772) (lf 7449485359) (lf 7449485359)) (node (lf 1695949) (lf 1008926171754922074) (lf 1695949) (lf 1695949)) (node (lf 7986798647) (lf 6124985639985762959368) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 125351037042699) (lf 7453376403172240179226) (lf 3691175955)) (node (lf 105015642841255) (lf 954862085505450036) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 1103473177566429196) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 7010528434717234380808) (lf 3162395) (lf 3162395))) (node (node (lf 990878240020267148) (lf 125353654730852) (lf 8560118005998136262698) (lf 990878240020267148)) (node (lf 11732696719070832476190) (lf 9150593966940080570422) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007331) (lf 1130512368456482842) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 765688905285763084) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 810733703893778460) (lf 7305649324896429572116) (lf 9463472261)) (node (lf 127555698213028) (lf 8634112140179386712092) (lf 127555698213028) (lf 127555698213028)) (node (lf 99739700883462732043010058) (lf 9150548943038434689100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538449985582) (lf 1103509464403476536) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302663) (lf 1026919680415924276) (lf 6789149499130388987926) (lf 1302663)) (node (lf 1369121227842879504) (lf 1026915281496997932) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 9150639026026098540640) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 675614714117668872) (lf 2056411) (lf 2056411))) (node (node (lf 3825475607) (lf 981901276059746388) (lf 1044939574134423584) (lf 3825475607)) (node (lf 8120639543) (lf 1008905281033994292) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 1103464382010146836) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 8191210127429340741640) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 774704902646890524) (lf 1044939574134423600) (lf 10671579287)) (node (lf 4765294659) (lf 102263037689914) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 134703730999328) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 7305676342096147333132) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1237127) (lf 981870486713761803) (lf 828743699055116308) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 819749695013699628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1117004866230616140) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1103509465208782916) (lf 811059) (lf 811059))) (node (node (lf 1187977) (lf 1008906381149601846) (lf 8191237156723686408214) (lf 1187977)) (node (lf 12550824099) (lf 9150404814656219037748) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 1130485978969063432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 211114689232992) (lf 7453178234893030866952) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 85232590957989897477251082) (lf 1117010364392734806) (lf 8560054952304818077732) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 918834384642572342) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364418639) (lf 1103509461987557396) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 666609712812425228) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 8486313007608072929308) (lf 8191264200311683235902) (lf 2886000675)) (node (lf 55531042054213) (lf 8486511182484352008250) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 1103490771363348516) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 8559964871516177481748) (lf 548899)) (node (lf 15369412773) (lf 1008892084880998428) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 981902372551442504) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016103) (lf 1130525563401519142) (lf 16712016103) (lf 16712016103))) (node (node (lf 80999653353768227677749252) (lf 963864884028997643) (lf 8781532965983954173972) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1116987273641525292) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 981902374967394390) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 6051162634893771505672) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 1035930178205564986) (lf 6789149501329412243482) (lf 46732801187861)) (node (lf 34638441930775) (lf 8265060178308352278580) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101255893) (lf 1103503963624030216) (lf 15101255893) (lf 15101255893)) (node (lf 3162383) (lf 6272640657369000624136) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 1117015861950873696) (lf 7453340380972290916390) (lf 18143888187405)) (node (lf 1548461) (lf 8634031089679745056822) (lf 1548461) (lf 1548461)) (node (lf 1843423) (lf 1103503964563554326) (lf 1843423) (lf 1843423)) (node (lf 3211583) (lf 7305586270103599759372) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597603) (lf 3449251) (lf 81367081943060) (lf 1597603)) (node (lf 8486322024707295297670) (lf 963856090620674076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 125352782102600) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 138001863180336) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 819754091852234763) (lf 82466593570838) (lf 647185)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 1679505) (lf 9150621008329054142554) (lf 1679505) (lf 1679505)) (node (lf 16712130743) (lf 7010429355525432049672) (lf 16712130743) (lf 16712130743))) (node (node (lf 118208171532435) (lf 136348502523976) (lf 909818389160312864) (lf 118208171532435)) (node (lf 135802505322663) (lf 8634040095779488186420) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 137998104920076) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 828737101985349640) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651824268) (lf 1117019159478976523) (lf 7453367404769078444074) (lf 990895282651824268)) (node (lf 12819325103) (lf 1026920779055136822) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 1130531060154433562) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 891789696731185164) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 819740897712504843) (lf 6789149498030877360148) (lf 10000375941)) (node (lf 127555698196616) (lf 1053928083168247836) (lf 127555698196616) (lf 127555698196616)) (node (lf 120410416455883) (lf 981896877409255500) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 1130511271360757822) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 1116991672963498036) (lf 7305676347593705472022) (lf 1695903)) (node (lf 3691421747) (lf 9150638997438796218412) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1035953267077333092) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 7305586267904576503816) (lf 2007261) (lf 2007261))) (node (node (lf 3825377289) (lf 1117009264881107028) (lf 909835981346619424) (lf 3825377289)) (node (lf 136901614297269) (lf 8634112153373526245428) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832804045) (lf 137998641659924) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 8191237149027105013768) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 8486276978811053899804) (lf 7305766438277950718008) (lf 14966579351)) (node (lf 13624713411) (lf 918836587021303866) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 134705744511008) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408215) (lf 891789696731316236) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4899020805) (lf 1026906486276390940) (lf 1044916484390125588) (lf 4899020805)) (node (lf 102816082649251) (lf 8412535047308448284716) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495237412451287052) (lf 981901275455766612) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 1130514570432561222) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 1035927979182309430) (lf 8560181045397803286550) (lf 1812127763)) (node (lf 31339638464533) (lf 7896044232040197341236) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 1103472077786349576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 747672307484590088) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 117657073336406) (lf 7231952429390097743908) (lf 120407194837147)) (node (lf 103916399648923) (lf 1026920777310076982) (lf 103916399648923) (lf 103916399648923)) (node (lf 105785658223678075989245982) (lf 1130488178931875862) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375413) (lf 666609713886167052) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 819740898920677404) (lf 8560289158177139441734) (lf 15235063971)) (node (lf 125908377182403) (lf 8486529196882861523002) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 1103503965503078436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 8781541968785162420236) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 6125012668180596998164) (lf 1204357)) (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1117010363385823304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908965) (lf 1130504672948715562) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743109) (lf 1008900883859898412) (lf 8191264177221939052564) (lf 95117487743109)) (node (lf 103365704237220) (lf 8265060173910305767468) (lf 103365704237220) (lf 103365704237220)) (node (lf 1958095) (lf 1026938371241181270) (lf 1958095) (lf 1958095)) (node (lf 8523817079) (lf 7305541231908302716936) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136348821) (lf 102263037575179) (lf 6789167515727921758234) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 918833288486420532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983060) (lf 1103512759717183496) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293455) (lf 7231871349203642138632) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 123153758814219) (lf 8560199068592405823526) (lf 1279038238836817932)) (node (lf 12684992669) (lf 8634040096878999814198) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 137999044313114) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 6125012663782550487052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 891794094777696276) (lf 1409359877)) (node (lf 12416508041) (lf 8412724189696705167388) (lf 12416508041) (lf 12416508041)) (node (lf 12101532526851584983048) (lf 1117021358502264904) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1126030764498567338) (lf 138002265882672) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1187979) (lf 954862086109429812) (lf 891795194289324054) (lf 1187979)) (node (lf 12819226795) (lf 9150566939844758159404) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1117012562812010586) (lf 5839167571) (lf 5839167571)) (node (lf 1117028512710705334) (lf 8191020976244990836744) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963857191810515078) (lf 963882476215304203) (lf 1044928579017981984) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 8486484157588052852788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1103490769752735756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 7231952413996934955016) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 1117021359509012586) (lf 8560199070791429079082) (lf 4228128799)) (node (lf 860289795624386718) (lf 9150639002936354357302) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603338648727339044) (lf 134701314785312) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375437) (lf 7453223273088327909388) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 85766739034123) (lf 8560036929110215540756) (lf 13221666949)) (node (lf 32438613270563) (lf 7527082324569524437036) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314800843) (lf 1008918475173527628) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 1130514569895690302) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1140957193) (lf 837769595577647158) (lf 7231952421693516349462) (lf 1140957193)) (node (lf 3959873587) (lf 819754093060210740) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 9150639029324633423974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523735135) (lf 8781325793804024987656) (lf 8523735135) (lf 8523735135))) (node (node (lf 1261038684136980488) (lf 981902375571374166) (lf 1044946171204288544) (lf 1261038684136980488)) (node (lf 1515701) (lf 1053941277307781172) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 134700106907668) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 8560181037701221892104) (lf 3244331) (lf 3244331))) (node (node (lf 53328528793629) (lf 6862999529118679597084) (lf 8781532985775163473976) (lf 53328528793629)) (node (lf 14161600707) (lf 8265105217603160948794) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 1103473179177041956) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391835) (lf 7305739392490930634764) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79174032212100) (lf 1116978477548142603) (lf 8191183112428646236180) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 819749698637578284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 9150593983432754987092) (lf 13758980237) (lf 13758980237)) (node (lf 2056439) (lf 1130531063107223622) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 100064618856502) (lf 765696601867157530) (lf 14161191059)) (node (lf 1387137825643986964) (lf 9150422829054728552500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038151) (lf 1130496974085505032) (lf 14967038151) (lf 14967038151)) (node (lf 3350935) (lf 855758700152094728) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 1026940571136852058) (lf 6789167522324991524902) (lf 120407194820755)) (node (lf 105015911211163) (lf 100064014434358) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099727) (lf 1130494776001740822) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506485) (lf 7305577262904345001996) (lf 3506485) (lf 3506485))) (node (node (lf 8338730055520019054755) (lf 8412535038512355262492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 1035930177333149754) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 1130496976098770982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 5682272796012252938260) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 675621311187435540) (lf 286725)) (node (lf 12148056227) (lf 8264979100320919928860) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 1035940071326974024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 1103486373450989606) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 614411) (lf 810742500255236140) (lf 7453340371076686266388) (lf 614411)) (node (lf 26941055131685) (lf 9150422824656682041388) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 9150621005030519259220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 1130534361910591562) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 954865384912748602) (lf 891797393312579610) (lf 14161240211)) (node (lf 101716973625493) (lf 1008905279020531764) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 1130507969201946632) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 1044909887320227848) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 1117012563684425818) (lf 7010591501604692099110) (lf 8043618172539944263818)) (node (lf 9224218816401005428890) (lf 8486421108292781178934) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708908190) (lf 1130507970141470742) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506487) (lf 5682272791614206427148) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335431) (lf 3391859) (lf 7231817312605183361044) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8412670146501176623132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 1026943867054456904) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098570) (lf 1130514568553513002) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 1116987273641295879) (lf 6051225692985136201750) (lf 112711552966797)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1053959969005453398) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 5682263782215928414216) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 119852807815179) (lf 7453313352777456877594) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 8486457135990288580660) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 8781397851398063046664) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 1117018059967332363) (lf 1044928579018031146) (lf 103914386137229)) (node (lf 69823216705583) (lf 8412724203990356328502) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1130504671874973722) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7305604284502109274124) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3178881) (lf 6272631656766815633428) (lf 4630618117)) (node (lf 15637717129) (lf 8486529180390187106332) (lf 15637717129) (lf 15637717129)) (node (lf 58829040083011) (lf 9150539935839179931724) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076833871) (lf 1130507972423172152) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 981883680853491723) (lf 738672805482364950) (lf 1302667)) (node (lf 1071961176664260774) (lf 9150593961442522431532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916739) (lf 8634112177562782056544) (lf 14295916739) (lf 14295916739)) (node (lf 16712016057) (lf 6051207670890045292552) (lf 16712016057) (lf 16712016057))) (node (node (lf 1543675913) (lf 1117004867103031372) (lf 999900278654697504) (lf 1543675913)) (node (lf 1515577) (lf 8486511179185817124916) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 1130525561656688652) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 8781478916191355863048) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 136348502573176) (lf 1044936275599491120) (lf 4228112407)) (node (lf 1556664) (lf 1026922976333332538) (lf 1556664) (lf 1556664)) (node (lf 128108474179749) (lf 134703328296992) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375445) (lf 8560036924712169029644) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 954848892238331932) (lf 7305676346494193844244) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8633886968994110799916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 1035940072937799756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974931) (lf 1130514570298343492) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 7453340372176197894166) (lf 3288604689)) (node (lf 12550856883) (lf 8412535051706494795828) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 1103463281693196296) (lf 14832804037) (lf 14832804037)) (node (lf 1040505) (lf 7010456377123196321800) (lf 1040505) (lf 1040505))) (node (node (lf 50031738707987) (lf 1008923973604081750) (lf 6789167521225479897124) (lf 50031738707987)) (node (lf 34638576050203) (lf 8486340043499488362550) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 1103489670777962516) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506477) (lf 8560289124092278980616) (lf 3506477) (lf 3506477))) (node (node (lf 1335331) (lf 8043591149838238384156) (lf 8560199078488010473528) (lf 1335331)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1130507971080994852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162463) (lf 7453340366678639755276) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 7305586274501646270484) (lf 548875)) (node (lf 11611185285) (lf 954848888547246108) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 1035944469373550664) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257893) (lf 1130512369261789222) (lf 15638257893) (lf 15638257893))) (node (node (lf 1663115) (lf 954857688331354156) (lf 7453367392674450538516) (lf 1663115)) (node (lf 1351106279510458404) (lf 963864884029227052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 1117009264277127252) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 5534653800828964536328) (lf 1728691) (lf 1728691))) (node (node (lf 3557007381) (lf 981886979388424203) (lf 738675004505620506) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 1116991671688036404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 1130512367248523272) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 6789140484234552836104) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 1035951068658057312) (lf 8191183122324250886182) (lf 18143888236565)) (node (lf 12685107373) (lf 8043735279319965663286) (lf 12685107373) (lf 12685107373)) (node (lf 6510338081) (lf 1130512368188047382) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 675616913140924428) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3252619) (lf 8559982885914686996500) (lf 1597579)) (node (lf 15503581351) (lf 8043744272225569259548) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 1035953265466703944) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355938164155175485482) (lf 138001057775664) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980976582794) (lf 94566456066055) (lf 738672804677025814) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 8412679162496524402732) (lf 3154468903) (lf 3154468903)) (node (lf 1843407) (lf 9150612001129799385178) (lf 1843407) (lf 1843407)) (node (lf 7986667575) (lf 6272559592575707807752) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691241495) (lf 126450682888203) (lf 8191264180520473935898) (lf 3691241495)) (node (lf 105015642841239) (lf 8043744285419708792884) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 1130494775330652172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 7453250292487068925960) (lf 3195163) (lf 3195163))) (node (node (lf 990895282651873428) (lf 1053968763756265479) (lf 8781478934883053535274) (lf 990895282651873428)) (node (lf 11732696719070564040734) (lf 1008906380545622070) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442819) (lf 1103492969715548186) (lf 15772442819) (lf 15772442819)) (node (lf 3490121) (lf 828739301008474124) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000343173) (lf 810733698323546123) (lf 8560027921910960783380) (lf 10000343173)) (node (lf 127554490237064) (lf 9150620974244193681436) (lf 127554490237064) (lf 127554490237064)) (node (lf 99740291179273090748661770) (lf 963882478899740748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538181550126) (lf 1130531062167699512) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433735) (lf 1035926879402246196) (lf 7453232285785140805654) (lf 1433735)) (node (lf 1369121227842879504) (lf 8634112148975479734316) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 1053965466563592288) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 6789077433839769534472) (lf 2056379) (lf 2056379))) (node (node (lf 3825393673) (lf 981901273039798283) (lf 891820483057057824) (lf 3825393673)) (node (lf 8120639541) (lf 8486529193584326639668) (lf 8120639541) (lf 8120639541)) (node (lf 15101305045) (lf 1130485979774369812) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 8781505937789120135176) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 7895981168451274506268) (lf 909835981346619440) (lf 12819095707)) (node (lf 5033730115) (lf 8265060181606887161914) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867796758692) (lf 138002265882656) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490133) (lf 7453250294686092181516) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 981870490002604060) (lf 882786895388868628) (lf 1368199)) (node (lf 102816082665643) (lf 7527091331768779194412) (lf 102816082665643) (lf 102816082665643)) (node (lf 182524098199620) (lf 9150548947436481200212) (lf 182524098199620) (lf 182524098199620)) (node (lf 679987) (lf 1130531062973005892) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1008906378532012043) (lf 8560172038198548529174) (lf 1204243)) (node (lf 12550824083) (lf 819754096684089396) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1130488177992351752) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 8191047997842755108872) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 1117010364661170262) (lf 891802890870849572) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 963870381587365942) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 1130531059751780372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 6051198665889813790732) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 8633886960198017777692) (lf 7453376426261984362564) (lf 11208532131)) (node (lf 55531042086981) (lf 8634085135074296856634) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1130512369127571492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 8191237151226128269324) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 8781325800401094754324) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1026906483658915868) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 1026938369496236104) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908967) (lf 1130531060959739942) (lf 1908967) (lf 1908967))) (node (node (lf 81000833945388945089052676) (lf 963864887586111532) (lf 7453376399873705295892) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 94566456295468) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 9150593984532266614870) (lf 1695947) (lf 1695947)) (node (lf 2007253) (lf 6272523563778688778248) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 1053944576715079738) (lf 7453232287984164061210) (lf 117108525670547)) (node (lf 31339772698647) (lf 8412634130898297126964) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711868629) (lf 1130525561388253192) (lf 16711868629) (lf 16711868629)) (node (lf 3211535) (lf 747672308155727880) (lf 3211535) (lf 3211535))) (node (node (lf 10477894764999764770828) (lf 1117015860944044043) (lf 8191210143922015158310) (lf 10477894764999764770828)) (node (lf 1548445) (lf 9150539923744552026166) (lf 1548445) (lf 1548445)) (node (lf 1843421) (lf 1130525562327777302) (lf 1843421) (lf 1843421)) (node (lf 3244351) (lf 7453160222693544607756) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 828743699054985236) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 8486484144393913319452) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 1053968763756265544) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 134703462531120) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 837768496066019380) (lf 828744798566613014) (lf 385055)) (node (lf 7449468967) (lf 963864886713696300) (lf 7449468967) (lf 7449468967)) (node (lf 1843345) (lf 1035947769519194202) (lf 1843345) (lf 1843345)) (node (lf 16577781975) (lf 7231790284410349322248) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 136348770959432) (lf 999890383049900064) (lf 118209782145171)) (node (lf 135802505322647) (lf 9150548929844295155764) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510733373595) (lf 1103486371706159116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391773) (lf 882780298319101960) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 7453376411968333201450) (lf 1302559)) (node (lf 12819325087) (lf 8634112154473037873206) (lf 12819325087) (lf 12819325087)) (node (lf 57731139264581) (lf 1130534358689366042) (lf 57731139264581) (lf 57731139264581)) (node (lf 3260747) (lf 909804095509102604) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 819740903416971292) (lf 7231871355800711905300) (lf 11074117765)) (node (lf 1400875) (lf 1116978477951549468) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8412724216084984234060) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943791) (lf 1103490773108179006) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 98965107228724) (lf 7453250300183650320406) (lf 1695919)) (node (lf 3959857203) (lf 1053936879261270060) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 9150639028225121796196) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007229) (lf 7453160220494521352200) (lf 2007229) (lf 2007229))) (node (node (lf 3825475593) (lf 1117009263874179083) (lf 999907975236206624) (lf 3825475593)) (node (lf 1515703) (lf 9150620987438333214772) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 1103472078591655956) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247))) (node (node (lf 14966841503) (lf 9150359765465805717532) (lf 7453340390867895566392) (lf 14966841503)) (node (lf 14161584323) (lf 9150539925943575281722) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 138004279394336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 909804095509233676) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4899086345) (lf 1035913685262712860) (lf 7231952420594004721684) (lf 4899086345)) (node (lf 129205167055019) (lf 8486322023603420708908) (lf 129205167055019) (lf 129205167055019)) (node (lf 182524098150412) (lf 8412724220483030745172) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007267) (lf 1103503967784779846) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1053942377691824182) (lf 8191264178321450680342) (lf 10134659219)) (node (lf 1387139475112869924) (lf 8264979113515059462196) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12618104422856248672278) (lf 1130493675550572552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3252619) (lf 765686706262507528) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 1008926169741606923) (lf 7305739405685070168100) (lf 102814874558611)) (node (lf 103916399583387) (lf 1035927976699035702) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195735) (lf 134700240994326) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391797) (lf 6789068428839538032652) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 7822239228152575868956) (lf 8560289160376162697290) (lf 11476983971)) (node (lf 125908377247941) (lf 9150611983537613340730) (lf 125908377247941) (lf 125908377247941)) (node (lf 8781695141208057757862) (lf 1130525563267301412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 8191264172823892541452) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 6272586620770541846548) (lf 1335429)) (node (lf 56628540137507) (lf 9150503880653881835548) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 117656200593480) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016101) (lf 1130507971483648042) (lf 16712016101) (lf 16712016101))) (node (node (lf 95118293082253) (lf 1026915282100977708) (lf 8560199058696801173524) (lf 95118293082253)) (node (lf 95119165653132) (lf 8412634126500250615852) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893198023) (lf 8634112172065223917654) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 810733704834072708) (lf 102263910547514) (lf 7453250302382673575962) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 7896161325630509187124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15034138836) (lf 1130534357481406472) (lf 15034138836) (lf 15034138836)) (node (lf 3326223) (lf 7305658325498614562824) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305586188) (lf 123154631475296) (lf 8781559997477323096102) (lf 1279039888305586188)) (node (lf 1564735) (lf 9150548930943806783542) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1130493676758532122) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 909808493555613716) (lf 2483101701)) (node (lf 15637880999) (lf 8486511165991677591580) (lf 15637880999) (lf 15637880999)) (node (lf 1477237857281687560) (lf 128651317035080) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1126029114627145898) (lf 138003608223792) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1187975) (lf 954862082686615563) (lf 909809593067241494) (lf 1187975)) (node (lf 16040452267) (lf 981879285223211052) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 8559955857719852957704) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 981896874993221643) (lf 111055640854560) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 8634058110177997701172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 1130512367516958732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 7305739390291907379208) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 1117021358502264843) (lf 8781559999676346351658) (lf 6375612447)) (node (lf 12819341497) (lf 1053942376819408950) (lf 12819341497) (lf 12819341497)) (node (lf 1603336999258325028) (lf 137999849668640) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440973) (lf 8560027917512914272268) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221798021) (lf 85771235688476) (lf 8781397857995132813332) (lf 13221798021)) (node (lf 58827831877675) (lf 7896017206044386557996) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 8486529206778466173004) (lf 129207314768067) (lf 129207314768067)) (node (lf 1076488969238724782) (lf 1130525565012131902) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731789) (lf 100060390408203) (lf 7305739397988488773654) (lf 2214731789)) (node (lf 12282405043) (lf 7527091336166825705524) (lf 12282405043) (lf 12282405043)) (node (lf 186922681532436) (lf 1053968765098475622) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523735103) (lf 693629111553441800) (lf 8523735103) (lf 8523735103))) (node (node (lf 1261038684136964104) (lf 981902372551442443) (lf 1044957166320730144) (lf 1261038684136964104)) (node (lf 16711622837) (lf 1116991672091082804) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 137998641790996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 8781541966586139164680) (lf 3260715) (lf 3260715))) (node (node (lf 2214830097) (lf 810733699665920028) (lf 7453376419664914595896) (lf 2214830097)) (node (lf 15235342531) (lf 8486466146488078221370) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1130494776941264932) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 7453313345080875483148) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 1116978478823964700) (lf 8560117993903508357140) (lf 1138699)) (node (lf 8633913991695816810634) (lf 837764093523214380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 1008922873220038740) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1130534361642156102) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 100064014286859) (lf 84665616826394) (lf 10403111059)) (node (lf 1387139475112755220) (lf 837768495193604148) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16577716439) (lf 134699301601288) (lf 16577716439) (lf 16577716439)) (node (lf 3416479) (lf 882780298318970888) (lf 3416479) (lf 3416479))) (node (node (lf 120409073901723) (lf 1053962166686400523) (lf 7010528451209908797478) (lf 120409073901723)) (node (lf 102816351084699) (lf 7822338321638029361206) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245099679) (lf 1130496975025029142) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522869) (lf 7453151215494289850380) (lf 3522869) (lf 3522869))) (node (node (lf 1351717) (lf 8486322014807327686684) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 9150639005135377612858) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908841) (lf 134701314867238) (lf 1908841) (lf 1908841)) (node (lf 3506533) (lf 675621310113693716) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 6789077440436839301140) (lf 548869)) (node (lf 15369281699) (lf 8486340029205837201436) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276964839556) (lf 1117004865827602504) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1621361843598311524) (lf 1130507971215212582) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1155211) (lf 819749699509993516) (lf 8191210134026410508308) (lf 1155211)) (node (lf 26941055131661) (lf 837764097147093036) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1035944470984310868) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1130531064717836382) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 963872580610506763) (lf 909811792090497050) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1026919677798449204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1103489669972656136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 1071931485487104008) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 119856096591962) (lf 7231952430489609371686) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 9150503894947532996662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926440472734) (lf 1103489670912180246) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359035) (lf 675616912067182604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3424627) (lf 7305604288900155785236) (lf 1597575)) (node (lf 12282290339) (lf 8486457122796149047324) (lf 12282290339) (lf 12282290339)) (node (lf 1035941177349128326) (lf 1035951066443415624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 1130525563669954602) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 1116987274648551468) (lf 6272586621870053474326) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 1117010363788755030) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 666607513789169672) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519248516) (lf 119856096297032) (lf 8191183115727181119514) (lf 954862087519248516)) (node (lf 101717107859607) (lf 8634031088580233429044) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 137998104789004) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424537) (lf 765686706665242632) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 1117018061242564708) (lf 7305739408983605051434) (lf 121506572181645)) (node (lf 11732412989545260630046) (lf 8486511180285328752694) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 1130507970409906202) (lf 15772475619) (lf 15772475619)) (node (lf 3293511) (lf 7453178237092054122508) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 774704900767711243) (lf 738671705970737172) (lf 4630683653)) (node (lf 15637880969) (lf 9150611967044938924060) (lf 15637880969) (lf 15637880969)) (node (lf 58829979623499) (lf 954875279644983372) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1130514569493037112) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 1008905281637974068) (lf 6789140491931134230550) (lf 1433739)) (node (lf 1369121227842879504) (lf 1008900882987483180) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 9150621011627589025888) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933496) (lf 6124994647185017716744) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825393685) (lf 112159515197516) (lf 1044936275599491104) (lf 3825393685)) (node (lf 3825655861) (lf 8634085131775761973300) (lf 3825655861) (lf 3825655861)) (node (lf 14832853205) (lf 1103512759985618956) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 7305766411889671651336) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 136347898544139) (lf 1071957873766367280) (lf 6375596055)) (node (lf 1540280) (lf 1035930175722291258) (lf 1540280) (lf 1540280)) (node (lf 1099005867797004484) (lf 134703462531104) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3391829) (lf 6789167508031340363788) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 963856087935844363) (lf 7453250299084138692628) (lf 581639)) (node (lf 90068884478223274941366282) (lf 9150395803058917769260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 9150639015030982262860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 1103503967650562116) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 981884780365135883) (lf 8191210135125922136086) (lf 9731940489)) (node (lf 12282388643) (lf 8486322028001467220020) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 1130484879457419272) (lf 14832803989) (lf 14832803989)) (node (lf 1040481) (lf 7231817306008113594376) (lf 1040481) (lf 1040481))) (node (node (lf 85231410240267290920763402) (lf 1035945571099918422) (lf 7305676355290286866468) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 9150422830154240180278) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 1103490770289606676) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 5534689831825006821388) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 8264952078723155656732) (lf 8781650079365475319864) (lf 2617548835)) (node (lf 46734412161093) (lf 981886981804605498) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 1103489671851704356) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 8191210129628363997196) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7453160227091591118868) (lf 286739)) (node (lf 15369347237) (lf 963856087936204828) (lf 15369347237) (lf 15369347237)) (node (lf 56630151028807) (lf 1117009263874179144) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835916005) (lf 1103492970520854566) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 963864884028997639) (lf 8191237155624174780436) (lf 1155085)) (node (lf 1351104630041640972) (lf 1026915279751938092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 8486484176279750525014) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 5682227753418909384712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704491029) (lf 981886982677020730) (lf 6789140494130157486106) (lf 5704491029)) (node (lf 1499191) (lf 98964502806580) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1103492968507588616) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 7453223270889304653832) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 1035951066443415563) (lf 8560118003799113007142) (lf 18143888236557)) (node (lf 12685107357) (lf 8265096208204882935862) (lf 12685107357) (lf 12685107357)) (node (lf 193520556818464) (lf 1103492969447112726) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506491) (lf 6789077436038792790028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3375481) (lf 747678904554356756) (lf 1335443)) (node (lf 15503646887) (lf 8265105201110486532124) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 1053967664244621384) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962059) (lf 138001460478000) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 94566456066059) (lf 747680004065984534) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 8486466138791496826924) (lf 4228243499) (lf 4228243499)) (node (lf 1843405) (lf 1026940570264436826) (lf 1843405) (lf 1843405)) (node (lf 16712130791) (lf 666607514862911496) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 126453166161992) (lf 909817289648668704) (lf 5838921751)) (node (lf 100617327796375) (lf 8265105214304626065460) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 1103475376589717516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 8191120055436793167880) (lf 3277083) (lf 3277083))) (node (node (lf 990895282651873420) (lf 1053968765970890854) (lf 7453340383171314171946) (lf 990895282651873420)) (node (lf 96114251522628260181950494) (lf 8486529194683838267446) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 1130514567479771162) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 855760899175350284) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074084997) (lf 810733704162213916) (lf 6272640663966070390804) (lf 11074084997)) (node (lf 1044936279761125512) (lf 1035913684658733084) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 99740291233317385855918090) (lf 8486484170782192386124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361574202983892762670) (lf 1130534360702631992) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695879) (lf 1116991672695062580) (lf 765694403246637078) (lf 1695879)) (node (lf 167129056133136) (lf 9150620983040286703660) (lf 167129056133136) (lf 167129056133136)) (node (lf 14698569923) (lf 1117015861346893920) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 7010438362724686807048) (lf 2056413) (lf 2056413))) (node (node (lf 2214764553) (lf 1035944471588290644) (lf 999906875724562464) (lf 2214764553)) (node (lf 12416639157) (lf 9150611980239078457396) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 1130488178797658132) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 7305793433487435923464) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 8043555121041219354652) (lf 999910174259494960) (lf 14966579355)) (node (lf 5033746499) (lf 8486421110491804434490) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 134705073340448) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 8560054939110678544396) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1630343) (lf 1008892084880637963) (lf 891794094777827348) (lf 1630343)) (node (lf 102815948431523) (lf 7822239236948668891180) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 963886876946251860) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1666396739890462770) (lf 1103512763743715396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 1008906381418037302) (lf 7453376400973216923670) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 837768491569725492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641470487) (lf 134699301470216) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 8559982879317617229832) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 117656804900950) (lf 909817289648767012) (lf 87421711769747)) (node (lf 105016045559979) (lf 981884780365283382) (lf 105016045559979) (lf 105016045559979)) (node (lf 105785658228184424664121374) (lf 1103512760522489876) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260721) (lf 6124985642184786214924) (lf 3260721) (lf 3260721))) (node (node (lf 11476967587) (lf 9150395794262824747036) (lf 8560199086184591867974) (lf 11476967587)) (node (lf 117111747289283) (lf 9150593969139103825978) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 1103492970386636836) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 7453376395475658784780) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 693635708623208468) (lf 1106053)) (node (lf 125905692565637) (lf 1116978477548503068) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 1035945568885194824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016103) (lf 1130534359494672422) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017446539126980612) (lf 981879282806915079) (lf 8191246162823429537812) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 7822338316140471222316) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695943) (lf 1008923972731666518) (lf 1695943) (lf 1695943)) (node (lf 2007221) (lf 630578717843881992) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 1116994970222805003) (lf 8191102050933888303130) (lf 117110136283283)) (node (lf 34638307581975) (lf 8633995059783214399540) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950551) (lf 1103509461182251016) (lf 16711950551) (lf 16711950551)) (node (lf 3244303) (lf 6789149491433807593480) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635348) (lf 1117015862219309152) (lf 7453376409769309945894) (lf 1279039888305635348)) (node (lf 12685058221) (lf 954863185017077814) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 1103509462121775126) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 693631310576697356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 3506553) (lf 855765297221861396) (lf 1089541)) (node (lf 11208532105) (lf 9150566931048665137180) (lf 11208532105) (lf 11208532105)) (node (lf 1477237857281687620) (lf 1117019159478976584) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1126030764498763978) (lf 138001997414448) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 647215) (lf 98960878764043) (lf 855766396733489174) (lf 647215)) (node (lf 7449600047) (lf 8486484153190006341676) (lf 7449600047) (lf 7449600047)) (node (lf 123159128408208) (lf 9150639022727563657306) (lf 123159128408208) (lf 123159128408208)) (node (lf 16577781943) (lf 7305577260705321746440) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 9060728904) (lf 828755793682972704) (lf 118209782210711)) (node (lf 135801968320663) (lf 963869284760207412) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1130507969470382092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 909801896485978120) (lf 3440925) (lf 3440925))) (node (node (lf 2214846491) (lf 126452293746699) (lf 8560181056392919564330) (lf 2214846491)) (node (lf 12819292335) (lf 9150620988537844842550) (lf 12819292335) (lf 12819292335)) (node (lf 57731139018789) (lf 134701180551200) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293515) (lf 1044912086343483404) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 837755296490422283) (lf 7453232284685629177876) (lf 13221601413)) (node (lf 25841543503907) (lf 6715425585324827770924) (lf 25841543503907) (lf 25841543503907)) (node (lf 129206375243971) (lf 8634085144969901506636) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911055) (lf 1130512370872401982) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 98964502642699) (lf 828744798566744086) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 1116987274044571692) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647124) (lf 1053967665586847844) (lf 186922681647124) (lf 186922681647124)) (node (lf 1810621) (lf 8191029983444245594120) (lf 1810621) (lf 1810621))) (node (node (lf 1261038684136980500) (lf 1117009265149542484) (lf 1044943972181000224) (lf 1261038684136980500)) (node (lf 16711622839) (lf 1035926878798266420) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1103473178103300116) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 7453376393276635529224) (lf 3162411) (lf 3162411))) (node (node (lf 999903581552459926) (lf 774704906270769180) (lf 8191210153817619808312) (lf 999903581552459926)) (node (lf 15235326147) (lf 954865384040333370) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 134706147213344) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 1044912086343614476) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 1053928084040663068) (lf 7305739396888977145876) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 8633895976193365557292) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980293) (lf 8486511196778003169364) (lf 13758980293) (lf 13758980293)) (node (lf 2007251) (lf 1130525565549002822) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1116992771199516683) (lf 738675003700281370) (lf 10403094675)) (node (lf 1387139475112869908) (lf 8486340042399976734772) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12618104419007622332438) (lf 1103473177297993736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3285391) (lf 74770012176392) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603027) (lf 1008926172627337306) (lf 8560118002699601379364) (lf 120407060603027)) (node (lf 105015911276715) (lf 1053942375476953142) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 137998775877654) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 7010429357724455305228) (lf 3424565) (lf 3424565))) (node (node (lf 12013887651) (lf 7896026204447548293148) (lf 8781695125257353756746) (lf 12013887651)) (node (lf 117111747289221) (lf 1026922978078392378) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076843046387410583718) (lf 1103512761596231716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 8560199054298754662412) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 693635709696950292) (lf 1597573)) (node (lf 10846928735012479320070) (lf 918820094346887196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 1035947767908483144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040041) (lf 1130511270018580522) (lf 2040041) (lf 2040041))) (node (node (lf 112710479126669) (lf 1035922481624170540) (lf 8781559987581718446100) (lf 112710479126669)) (node (lf 103365704237196) (lf 8486421102795223040044) (lf 103365704237196) (lf 103365704237196)) (node (lf 14966972619) (lf 9150621006130030886998) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 8190984947447971807240) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 112159514787912) (lf 909811792090628122) (lf 954848892909928580)) (node (lf 101717107957911) (lf 8043735278220454035508) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644751572) (lf 1103463281961631756) (lf 16644751572) (lf 16644751572)) (node (lf 3227927) (lf 7453232278088559411208) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 1035953267681312868) (lf 828755793683021866) (lf 86322065875085)) (node (lf 34638576148527) (lf 963870384271835190) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 1130494776270176282) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 6789095450437302304780) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 999880487445200916) (lf 4630585349)) (node (lf 15637733513) (lf 8634085118581622439964) (lf 15637733513) (lf 15637733513)) (node (lf 1477237857281671176) (lf 136347898544200) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9224444022773874507946) (lf 138004279394352) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1302673) (lf 954862086377865268) (lf 999881586956828694) (lf 1302673)) (node (lf 12819226791) (lf 8412724198492798189612) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 8634103170363527299168) (lf 6107619411) (lf 6107619411)) (node (lf 8121032761) (lf 8781316786604770230280) (lf 8121032761) (lf 8121032761))) (node (node (lf 963870386419851398) (lf 1026932874555457612) (lf 882806686598234144) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 9150566944242804670516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 1103492968776024076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178785) (lf 7453313342881852227592) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 1117021359777448042) (lf 882806686598234160) (lf 2080595991)) (node (lf 12752224440) (lf 1116992771602710582) (lf 12752224440) (lf 12752224440)) (node (lf 1603338648727093284) (lf 138000118136864) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457357) (lf 6272640659568023879692) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 918820090991050763) (lf 765693303735009300) (lf 1105927)) (node (lf 32438747488291) (lf 8264952087519248678956) (lf 32438747488291) (lf 32438747488291)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958121) (lf 1130534361105285182) (lf 1958121) (lf 1958121))) (node (node (lf 3288473613) (lf 918834388870463542) (lf 7453313350578433622038) (lf 3288473613)) (node (lf 12550840499) (lf 7822239241346715402292) (lf 12550840499) (lf 12550840499)) (node (lf 14295916741) (lf 1117019159881777254) (lf 14295916741) (lf 14295916741)) (node (lf 8523604031) (lf 6125012661583527231496) (lf 8523604031) (lf 8523604031))) (node (node (lf 1269787) (lf 981902375839809622) (lf 6789149506826970382372) (lf 1269787)) (node (lf 16711622837) (lf 837769591081353270) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1103483073708097556) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 8191264170624869285896) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 7527082315773431414812) (lf 8560181064089500958776) (lf 6509830173)) (node (lf 14161633475) (lf 9150548933142830039098) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1130496975964553252) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 8560117989505461846028) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106507) (lf 85770362912779) (lf 8781478922788425629716) (lf 106507)) (node (lf 8633913990596238000266) (lf 7896044227642150830124) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832738501) (lf 8486529211176512684116) (lf 14832738501) (lf 14832738501)) (node (lf 2023635) (lf 1130525565817438282) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 100064887291958) (lf 828746997589868570) (lf 12013723795)) (node (lf 99517816152213) (lf 918833285130944564) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038103) (lf 137997836484616) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 891787497707929608) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 1117012562409111559) (lf 7453250308979743342630) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 7896125297933001785398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973774) (lf 134700241125398) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3359031) (lf 8191020978444014092300) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 9150404801462079504412) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 1053944575842664506) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 137999849750566) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 6051207677487115059220) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p38500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2e4168716a5930b34963c6f90ee14b169618db1038e35ca961c1bf03863652960c00708314afe11c8660a57b02040418da0a57713c409852b981ca02e438986ed0ed24ade15582cea55b207439752a38da20f1c11e86609bd337a467a84311bd9273e36686c9256d225e36886cd0d92225c9568087139e4a8c15f829b256f07d414052a3939e37e470b81e700ca225c14186d10d9a4a8c05880b5036a390c14d82bb256a0eea951ce43139e385c9568087112e0a0c36886cd0d920a6c15d8281005e2a046da8081254634740728dd8a5471b3415d86c9255a021c14080252546121c94580d703aa3a2268ec2a700ca4a524e7c9cf036a4ab444b82951c56020c72182a503aa3a2494581d11b32018c6ec80e501721c4c3768d1c915b22b43a54d1d85064ae24e7cdd9139e4adc68e49cfa53e0afc70b80cd139e4ab444b8e43052a38ac0f5806501ca0a9414192b4a5731da416352b784824a7295ac30f24670b1c919821ea56720ec3a552b18d9a4aaa956d299112d4a9e41e872ca5331b4436686c9053e0a8404582bb25314a8e44b86d10d9a1b2405d80c101d20a7c150929983de0a02949c83b0f3d35c605c8ab98e5a1bde41e8714801305a4396872f0de21bdc38a87b5017200242254aab8e5e20743da49cd81724a4c39f4897912e4a720c2c0890309225e44b8069019a34745558dd8912f390c9488e2b112e0a146fc89cd1bb2090468e8aab957207445554ab98d9a0eec1918aab82923662540c1cd2501273644b92911c56034472182851bf227346ec89cf048234724e7c14f029235c46cc80f5027127369488e2b112e390c1428df9064636641208d1d02923762456c83b0e05225e45688970d96226494c86c90d0a19ec05f81d503a207347448d991b6a03cc4e78e852476273244bc6d10d9a225c95549cd9cfa14442788aaa912f4a4471586cb0d9a22b454086c91572098444c88972532020c95348ada5324a4471580830d9a1b244e688ad11622a1c56a826125464ab4953c0c101aa4a9a957c84310454a8e36586c90d0a19ec0ea81d1039a3a246cc8db50a523a1491d92a31cf94ab69488e2b139a4a4471586cd150e1b2456a8261115a4a640418e43253e07547448dd92516039494a529f8d9a4a7a955c3bb06aa0f1a951c51109e22ad2948c6cd0d92393e04592a2939b393c4e6929901064aac06080c701aa0a8c15f8e171c86019494852ab8d9a0eec191929ca55311ec2314e4f9b32018c4e692991c9e030406380d505460aec7218e2b01064a42727cd99139a1b341dd83552552393a913c08d244d4aa60a58dd8a54f390c948d2911bb14a3e37c8752939b1b4436786cb0d921a1433d80bf018a034c0ea81d1039a3a246da8dd90ace14a49478e852476118c28889cd08f606ba406c83f10194a963a980b90df21c6a94bc6cd0d964a5a951c2bb04f94a860449296a5331b340da9299253f0eec1aa929d8da20f1a94dc1eb043d4a660da86cd0d96031c06a92991d12162494d8db5031203f46cc81b91bb14a6e0df84ff1b314a6636686cb038e070c6cc8db5252f03f40c45295858e02e43b4929390761c4a948c6cd0d96039416387690ede1bb437b87130e8a02e49458e890b0a162c0f1818b251e06146da49cf9b6a3764947928b01021b4436786cb0a52273c0b481af035a1cbc02980ab0dee11a43da844b079a1204738528f831606340c78d711a924a3602980a6a5171b2c364848f091639f491d8e84a5131b34943c0bf01820eea942c4e902454a0e1099238a5031b34365927f81120622939d2730f0d027e1ca809ea4fb05840cb527b85ee49e64188775907e1dd293bc69724ed13ce354841109e549de16e8308a4eb07cc01a477f90861dfa939c8430ee549c625e84d6a4df152436c526d825e0c6a413c8270cdd1f6639b87c990661f22399c7d910861cca37ec12f0a5e1f6c37e87d309e91ca6348861f0d8d1c063808728a4d714bc1b492698fc21fcc3c752678f8a499642187d88dff1f5429686ff0fb9498e3e287d190861f42930c6cd07020e0c175827aa4bf0bdc92ec77b0e021f3426b525b871249661b083c6a4af0bdc92ac7370eef20cc3bb525387120f0a928c02f006216c204fc557013d493e0fc82bd04f5027e04f81aea49b1ab4925c12f09e9482e3418675241549261ca86d8a48f0aec13c5245857209ea921c4bb09a9490600d803107fd48fe1c0922f011607bc15d827a8a0b07bc1498278820f142c2828106a47b0bfc07c811ca43f0f6490f523b811a12741ec8466a4731a5c1ad8391060d48de07a811ca46b0b2c919c74b246320ec3b443858d9a0e341c2522f8d9a0e12916c3930db11e9603784270d6a1092390c7a5103a1c82915c0c9019e00d20f9c1f103e61a3a914c06f093a1092913c49f08cd4896358857ea447129c06b47e590761f92910c6c90d9a2ffa90fc08d093a117a2c8c5910db1487668885291a29485e04683d3242d160e24b806f07a2109a2bfc58301a615fa90dc069092e109a90cc06901d601ea90bc477092a117a90ac4970849484e34286772423155c907c39b0db14836342867724170e54904c5570db1481e15e827ca40b07d413c4629888e18a23fbc83f0fed480e2a786d8a403111c2994841908621028ffc4c5098e00d28fec1f5057208ca8fdc55d097e14b28fcc411086d) (ReplayFast.packedGroup 6 0x1d5c164c6ed0ed20b22957c66f255e1fd2984c89725f2188c36586c9260f14a497fc6db19714be60e892e1257a076c44b88a305564a8c36586c91bf6368403285d71c4248ec44f92e51c4a389c24692f583864bbe05c871325d31bb4960c769059d191e02a80a683b70744970889711460aac95186cb0d92076c91d889f0c8e4b046fd8e271b42389424986f1810a4b9403281d1113e389c0e186f125294b960728dbe8de3074444f8e270a52070c042806525c20a0c37880b901b2038c06f8cfb1a624b2e97c92fa8de30a0c04280650d9a1c5438b86f10dea1cb43d8874f04460884187800f00264a241dd81690896031c0c58469012202b469852c183a21b343648cb181160aec13e828125de0eec101832304961b4412383c6978f099c3a68ab7907a1d62323c8972546228c0ed81d10c8d274e04181d1113e1b24365923b25c236bc7088e7f0386124c4e94a4b809601ea4d6d2cb0e9d191e44f92e10556191c24686230c92206437a874f135a384c51ac065255526b636586c90cc218544d68cb1255614a46cf464781061b24365923b0556384403292ab0e9e1bd438b8646913f128c97446478d921b2c91d92e11b5e0aac24b92e91cfe124c0e1889f0171076e44b88a325461b34341867b0bf628d40ed80870c8e0a0c14286610c3e03a494f8a4b0c4609747398df1178e015412280ab1a2212042188e6494971b2455b4647946a191c0ed92a325ce19ec34185fb112e228c94f86d104aa0a6c15586c90cc2187c1228a4b0c462ade66e86e519b5292e7088d112556038c91a464783b628d404192a30cf61a0c2fd81d125c2228c44b86cd0d961b2455b8a83159a2b443118647253e38446d7816313a7347444fc0e51b99076e51a808325464b9c33d86830bf60744970889711460aac36886cf0d9a1b2c94c81af25824b9414380df156e2a0c52589d301aa058444f8d9f1b362b040ed8d1ca5cb020c6968d251a4e4aac07281b72549227e36686cb0d92227c55b8a83159a274c31184af02c2118c6d752c18d961b24243849309224b0473b808d08c612bc2c24a4b85561b343658ab725ca2a0a51ad2a325ce19ec34185fb03a24b8444b88a305561b2c97f92ef1bf6388467d849101c64bd4698803925ee10c470f92171c4a34c46d092bd0da21b3c36586c9035e36fc0c793051496111c51a5305836e063c981c0b9012a4c06389883b0e154bd698092ff25464bbc67d8e21010e4bd42188e1f01d2120402b80aaa6034bfc95192ef19f638840e892e10da21b3c94c829b041e021c97a80550862387c0748481080e02a427481aca5df1b34364808b057609f49779298a5ff074436886cd25fe0aec1dd8323078d4bfe95192e703a24b8444b88a305561b446fd80eb25f21984122829b1bbe079c110874b0dda1da497d8d3125fb037c14582caa5f7021c02580a6a5f301ac03d86d10d9e012c02681b0a5ef00e437c807704421c0c00986ed0f3e106294fc495253d4b0624684911ce51bee3d480b90df61c7237cc74b0ea61bb437c87030f4e4b0297ad2a325de021c973889711460aac6fd8e2119f6124407180e925ea035494f8e25079e10643cf87a70dda1be4381875300ee001411052f583a24b846d092bd00d61b341dd80d7061e12641118e270e9e070c979c6f525e31c5c05c52ef810e074436686c9057609f41dd829506460922976c0b90e261c5c37686f50e061e8c960d2c100ed4bae41687a2a5cb074497086cd07760c3c16787690dda1c4c3a580b904464b92973c06500ce3832972c1631b3d4b7e0f28280a55707ac11052a98a0210aa94fc0870d961b2495448a391464a7c67f80e11b814a7e94e9297848e19826f1c3cf09e2107a451c8a3010e225c97192a31bfe0ad403286cd0d92378c06881b503a207346c08da3010202e438b86f50e9e4b9418a8e2d25be38fc2e9822103ca07ac1408e189bc7228c04392a31bfe225c97692ab1c324a7c06680d5252e378c973529783d64b8c15a80650d961b249708da3252e08842e785d71c6e48ec9758e3b0172188c38a86f10f624ba471e852908a20f2421352e98d964ba294bd2e3056a01943a786f50e2e4a5c05c52ab8da21b3415d92aaa5db1b3436480810106368c70c9281057600bc14052e79b024b8c15a80650d9a02e438b86f50e9e4b941878315077638b415d8e1903d608842e98e3f25bf091c96f52e580ca1b34364821f2536079470c82bb0501378e04392969147225c97192a31bfe0ad403286cd253234cc948807f1c32228c9728de325ce02e41dd80c7252f37040db81b91b464a5c6c052eb8d964b846d181c31c7a4ba628585889bc707ac03f82b500ca1b4436586c90e2a1c5c37886f50eb21d3c11085d30bae38fc71b923b1c76188c13382891bc6090c1e352e5a5ca34ca451d2a31bfe4a649488e1903d634cc44b92e3056a0194187821f0e9e1bd438b88a325cf01fc0da92e6914737fc94c92911c3207ac15a8065061e087c3a786f50e2e34cc03f92e311464b9e05c92e581ba3702971c6cb0d9212342488e3b247638da451c8a325c2368c0db8dc0a5c3022494b48a38d0e19ec1aa833e913f1b2445888a30c86227a96fcdc119fe4b760a48d80a5b703b40798a811b414b666d5923b1b5d4b5e04992d5858e4b4e38692d1907a1daa967c08d259b125406b471f8e3e)) (q (ReplayFast.packedGroup 6 0x36ba983d21d19d94bee55d85671565347668e929ca5f31a0c33d86c925ef197430a85f6a5cb126c06b52db854a0a9c6fd52bb894e16126f4c0631c4e388496d81c72575347694886c91a3a076c16192cb252e034c0da81cd03aa197495e861525ca08ec2f68e1525ee35f46758d771b2a0a940308de925294bde70a806325ee36fc6e88dc9054a123c94a52f780c64b9c15292951bd2052468a52e7829233ea6f4c48f091634346f48e72a5cb1b2c341867b0d9235ec6fd8dbd1c2617dc03182a501ca48ec94a848b1c212066247848b10314b2e36681d106460eea946c0e725f5383607b8a809a9f02fc062928c9a4b38346a78d21031a34926a7c193031e353a706cd531b3606446934d1da59601a470681db05864a4494b8d1d017e037c0728a4b1a4d4b2e70681db2522385468ec2c3054e086c03286830cf61b2494b80d303aa197430a81cd0bee4af42048d1d252a377c2458e26a52f1b343224df180d607446f84d1d85860a9c03286c91a3a121c32e85cf246a4aaa706c1db05861b340da86449be30c8c09c481785aa205a6f6c0b90dee1d626f4c6cb0d9248ec0a48d8c9bbf1b2c3648e25247638826dcc08b05761b34364827d0506347269cc6cb0d92118c69e846900720252694c0652536088c2eb8e2093a720b43a748a3905a1c1240cce112476383238fc06301721c7c09841db93a64a7497281da902f0bd493983688ddb210c3c341db83b61982322c3550775076e6ef81db0d961b24123864524761bb46c84645848e377c44b88a3055619146f88ded1a7212442eb8cf51bda0194365929f242e34a46f492f68c8b225c45181db1bbe206432286ed9a22192e0a48dcc8c8b225c45181db1bbe206495188170d961b2404686ed0bae125469e846700fe0a2c01886451502192a376c8a31a72079c0328897055608843768d0d0292372269cc0e301be4a7c67146ed912e12443a586ed0e16023445186cb0d9234e494f8495242e338c2318d0900fe0a2c0228db89a731d2c376870b007a1be4218808d0d961b2494f8495242e34e4231807f051636e623480969033019415586cb1b2235e46758d8d03ce038c24885d704421be421892171b111bd63a786f51032192240bcddf03b61b3436586c9102e36e46c88d7d011a4b2a6dcc8171bbe076c45192a3112e1b3436586c90d0619ec6dc808d247617ec94b8dfb25970aec1408033253a119c1aa92a981a60eea94bc6c90d9648ec343867b25520cfc94b82bb1c42386c2eb831517694aa636486cb2476023403182ab06aa4a5c06a82bb08ce38846df8031079212442eb80e503722a045da812f083e1e8c95e92f2a52f1b24365923b011a1b34342867b0776034c0ea84670a2200cc1408e211c4e175c2788c9c9b731b343648e251c22022c15d827d05020a0c017929d1b9a2a041aa80e5037236bc1dd808103aa34742498e7e902f4a7440b86609a7b1b2c364808d2476118c23d8d3c902f076c9518db91af6205c6de4db99146091c70a82430106377c0ed889705561b2c36492cb050a35e46f88db9247606e46f684912551385607280e319e1377e451929d252e225c6ef86231c2a4a744e9848d010a228c15592a903724b2c1428db98cc2090c6dc52cb83d63772954c06505564bba6efce15253a274c0328897091a021445182ab25524a449658dbf037202e438b86f50e9e052467d8247048238a46ef85d303ce0882972c2430cc14b2e94892e4a553385494e89d300ca225c246808511460aac368828325520a6c1208cfb01c64a540dc8dbea5534a6404382831c2a4a744e98897091a021445186cd0d920aec140802f15024aa468e929781ca038c94b8cf0a55306e40df8d9a9c2b4a744e98897091a02140ed88a30d9a1b2470a8d7d01160aec13e8281050600bc6bb8a8101ca35cc0db8d1c9c2b0214155862303d61984123824319d635e407182851bbb099c658c75925a20b2a4e9d29d254636f495181db1af6198440bc247029233e20edd2a30d9a1b240e88cb103b5096e70885d71ce5076e0e892e1112e228c15592a30d961b2495e92f904b6076c708808d102e4a7c24a92171a5a118c7048287008a11a416592d3012d227e41e870c902f037c94f8d2c83b7225c95181d125c2076c12d864b25f24af445182ab0d961b2403285d3102e48ec44f89d31d0239fc1428493038637c41228d1101c64bba40bc8970bae07ac45182ab1ce6205c9858645912e175c45186cd0d961914321929f253234f455e8a8701be058c68e4817912e175c4518287253e34f23abc30f2535192e36586c91b3e36bc2eb923b1b55096e0e892e103b6173c951889704b6367c2eb8dab059301ac24b92a884b7225c97c81d103b6228c95192cb25c24af431186cb0d924c1c31186cb0d92384c44f92e71c1a174470a825b262232e212dc623091a0aac12d82c90e261d5c133826903d2058c6ee80b9048a038c67c425b8c46123415586cd0d920a146ee824519f2038c16787690dda205c98a864b04b61b9430f8bfca597225c97c8623091a074497092bd03b6228c155806503d6175c984930d25964c3c97493158e261d5c05c816304d54c4e3728bfca61f1b2c3649312a5970a0c97080d901ca038c06f92cb261d4c4e65c86612623187c3728cb6a5974b2c678530f9a7a227c6a2530d83d6188c155930b84ce) (q (ReplayFast.packedGroup 6 0x1b2c3648d271c7e10cc6bc841907920f3c9a54d7981a6034436485cf0ba24da2693c719103a1e5c9a9841d1b4635cc0da85df1c8637046938e3d03a64b72693d33f1c3229f61578d88939710cc70b441d883a0aa406986c901a235e46b985df0cba17b42e789cb26a64cfc95e81b50da21b346cd8dbf1baa37241b284331c2e12246e6929f053e349c1438a7c9c2f0184976441d9af235cc06980d10d9219742f685cf0bbe272c9a9933f257a06d403093711b7e370c6ea8dc91ba20a940e88433091e35dc05c84f1083935e69518d729a7b0a1416349cb9ae64a8c4e58d3d1c2e0a146bc4df58e2602e26bccd7302aa35e40e98df5046a3922945c705105a1db41674d83a53e396a6bcc14902aa35e411a8d829c2f35cc4e5933f00e2389c0e992e71af934f66b980d301a21b2432e85ed13964d4c99f92bd036a01843688d3d053e4a7c70b8e271c4238940ea848925fe4a5270bcd730da24cfc69e829f253e272c15293571ae6034c06886c90cba17b49a9933f257a06d40308e771cfe122494a4d3d8da234741e149cb9ae64cfc9a980d301a21b4436786cb0d924b64249848b091e385c9458ddf0cba177c2f68e731cf64a7c90b8d3d035e0a7c731818f050e10d44e552d9a6a635cc99f92bd036a018496c9323a5de4bfe9b182a91c394b666b99353267e4af40da806125b235cc0e8933f029235f296cc2a525dd385e36586c90916123c96c4dbd8d961b24245848f1cb648ec72b4d999b320ad415b8e069b33385c1598e5e9ae735cc6c6c1d1264136263708365075535ce9ab8dbd26a606d406880c500c21b243668d731af63654040932326a236246be828100664bfc6cc82b526e6034c06585cf0bae109c6c652ff9b7a4d4c6b993571b2a034c36480d11af64d449918081036a018432e85cf25fe4a941538d80a54b4a941104d899b7a4d5c6ca93511af64c8c9a98d73010206d406980d100c21b241568d891b3219742e7937384421d4c3f5871b01724bfe0718d809b1336f46bd82ad26ae36549a893531ae61b2c3648d891b2214a431192fe9b134c8c06980c500c21b2c364923b08ce36341e483d30bae362421884190f4e1fac3a98220a6af0754990532381a2031436486cd03ca07ac1408d7c9b7b4c8c6de52dfa6ae02e26decdbd0292370a6ecc2a701a60344364865d0b9e4ba41104dbd829236f46ec82a71b81376606980d1018a018436486cd1b82038c9b98dd90cba173c167876d105a1d3c11092ab25bd4dce32081daa6e307546e14825907e2094337536f83de0a8298ed31d0ea536f60a48dbca6db0a9c167536b86ca0e9a9b4c65d1c854d9e1538da2a6cb0aa470c535b80e24d6a9b1c2af054a38ba9b0c5ed0cb9206636586c910314d7e15b8e2aa6bb038c16745df81a6034436485df0cb94d6e0708e151b814b7e96f8dbea6b3124c94549ad935a088a9abc71926ab20743cb5353839a4c829a8c6cb0d92122c2478d912476363237bc01501721bdc377534f8fd61d7a9a6c06b03a613fc09d534b88ce38ea3ccc1c101021e629a4c0f51be1107638e841d0f531e6c3d44799874e059c3cc93478fd61cc293cd27915d14c0698080b8a68b1c5405c4ab986ca02e455c8166a68702240768186a68338641b28e2ea67f022c6a9533d86ca099299dc6e918554ce625f855d0a5d4cce0418264a633195c341867b26314cc694080f703654c6624b85f09aa71b2436693188f1320fc3c4475d903a1d726a6d28101ee4b846a98d4d029e35da995c093263f1d7c98ec7eb0e214c6e3728b5aa63307d415c8280a6274c7c67049cd939a078a988c6e7168d1f6e41f87daa5631c6c05c47c7907e1f1a6f2c2d505ed369e16a8368978f0af433049cf978e4a6a3c3d3210f0e4ac46d189cf03b61b441e38d9f054e019498686cb0d924a5c06981b503aa366c97c8db101ca48ec6d7808509164a524e7cd1d2532021c98686d1139e4a7411a829a9ac720b43a7929a8f0f1e1c6b1931d0d921b349108361262536760f58d8584d61d6441e876b059d358e1419291261a4ac46d0929d25964c646cd93311ae51e1e94e8787261a0a0c9489297259607346cd8d7326663682574c2d505e91e1e9918e2f1ac64c8c6d382831c8a387498d878710861dcc1428ae905aa0bd41a2931c9ac74c8c14186d1061e367499a8e451c3a358c70383bf046a4c446f24d63861e4cd41418e451c3a4b846c283151ac64c461428e2e9c8b022436486cd2655358e722808905061b243668de5048234147178d631a6e0a1c70e81ef04fd358e9708d85262205146b153378dca2d6299ac6cd261a4cb60e683ba9b3b0b6c187932326361e2c41987830f0e210c3b982830d9a369c948930d077636840e88d731b363674353932d062a3694999d31926630524676532d8da24cbc18c4d9d8da236740fe932d265f0d141e3532d8d92369417a835b16b54cae13f827d005e0344940531ba6464c6a994d29b25d34ba43a55327886a00fc03b532586aa0efa991c39d26431b441e1531f8dd2333298ec6d1077d4c6e1b482db05aa2ba298cc2411b3b368c1428d9ca62f012c073931580d201ea970c1cb25c14c4604486cb0d9a03dc0cf818695d31b2494e835506b62ba2987c08f03654c3616181daa563073436881db05864ac2985c2db07460da26a9c149028a354a984cda10c46) (ReplayFast.packedGroup 6 0x387c70c803f0862038c6e4425b82ca023436586c9043a0354233803305460334366825b04fe1e5c5f0d29f1a651e5e14180210cf61b2436581652476023423383d30062118c9ac81c30102107403086cd0d0a02e438987191076207438187971a4e1b8494f8d2d075e0c3c2578bf10aba2f8409c85109a5b020403080b90e2620ec38586c9011a1b2c231846902c2026469c8d2d0bae1dc2693c0611cfa280c738425b804238ac12d80db1a6108760b2802126b2070c04080610d9629f410e933f1b9a35cc05c92171a4e387a53ec08d083a1b2436680d901b634c4140802525990876010839d1b321b243658165011a4d640e1808100c21b3405c871310761c2c10e825b07570a04019849508cd099601c809684b71b8401093590102070c1ce8d9900c202e438d87eb103e37346fd85d70c99087604680810d961b243668e2b04fa0a04141803303de11946fc846908f600f404b8d4882cb14a41328e630a52059471282650546008474293590386020403083650dc238ec07180b90e3220743cb83aa82cb099415180210a523a149ac81c30102018415d8e5b1c761b8407180b90e3220743cb83ab00424d6404081c304ca0a8c03085291c76038c05c8715107a1bbc0638d531c223a1415d8e5b0dc2035406681650ee2173c12d85831cca00fc215842709da0f2400a821d0a021c7c724477181721c6c3f5881f0c99099601085291d0a099471282b126b2070c04080610ee239cc05c4771804214a474282651c4a0ac420e86cd0e2e20b43a787711cb60eec1878a7d254638423b8c719103a1e5c3b84265804214a474293590386020473982651b0939ce0718e3a9cc74c3472d4d8580c21b24366808b1aa60a0470880250066079415a92a50b9e109c12d4a7d80c24a6a3b8ce85038629f2132c0cf019200842948e8526b2070c040841d00c21b243668d530502384401781e5056a02e438b882d0e9e087c18781390776392418b8e5a8043020420e80610d961b2401087711b0a023491d84a125da119c73b8e2707a639a401f8431253e351406d8d3705460b0471e8e13050e07ac132807711461d6a69bc08d09421b2c3648d369b0b1dc4010808100c239fc73182a305820b0c15e8e3d1c26397471380e303d607047398e771cf611246c24e7b80c202e495287130b9e20ec2c187030cbe39a49938e869ce7122495285d50cbe3a1a731c49b0ee239fc0108081083a01c4366865f1c7a177c7438e271cc607049618e5d25960eec736c33104a1398e15280e30d9219742e78061139639dc6bc8e1303d64aac952874f089220b43ad826a9397038c24489ca8ee31dc406a80c70a52070c01080810d961b24739923b08c611dc32f84af25ce39b473184351cf539b621984311cd94a2e030848f25e64a2a699c0e301b634ca945c0610f461d3c20c8431255638226efc529038602040308d311bbe387c06d8039091e4bfa739c2c10546018471d8e1101c6196432f8e81261239cc2c18e65007e10d49458076a613038c24785d513954bfe2188dc8a5ef10c470b47718a52070c040841d00c21b2424d865d0b9e177c6de8e251c76038c15282cf0eda1dc441687eb0e9e1c6c95580b91c22123c6bc8e729b7b1b2c3648dbca5cf1b345e5855f178536f60468d3788ce009c38645df8d921b340458281004a177a386c6cb0d9202349a584628bbf1b4436486cd011609f414080d703de4bda12fc4ed0275008612f80211b2a05246e8402182c2058c04080610042177c15182c3057a34dc70e8dbd1c5e036c01c82872602024a2efc49b083a1b2c36485df011a118c23384b3004e035a325c2851a39177e294825f0c963922010c5290d961b24366836525ce00940108027019a033c14085de84bf01ac12f870d26123972386c41d0da21b2436683651c4e022c15e827d050207bc24d92fe84bf01ac973825f2612375212fc06b25ce14a40b2816102c6020420e80610d961b24204848f26a2126c9ab8d371cb6036c01c808d08c6119c23483c9012a1c3c386882d107a1bcc38a801504be02e29abc49b0d0619ec36486cd0586197c1dd865d066217da9a8c06b083a1b2c364849b25c6389470e808d08c60b0c9a5c4b301ad4c2616192cb25394b9e294841d0da21b24366836525ce373404582bd04fa0a040f792ed1ce6125c97fc0d725ef03a415052ed8d9a022c36482bd050200cc36584a108cd4b9e1b2848f081214a404080610d961b2424d92e31c4a36fc698808d08c6038401c846926ca4c12971c49b0d0619ec364808b1aa60af497b52dd9af238da96cc0e31c79360e94f8d449a6f397469b85291b0534c67138d310a524a7c712441da6b6107238ec71d017139266ca85291b21375636586c91cae397491d85291cb537366ef85291c4d372605c871310761c0c03b4dc188d2118a6cdc787261236d26c4c62308a135ce157935e9a4f1c4c41d870300c2280e01f843100ed177e2338e24883b10742ef8e2f03a24b746e045df9ae64cfc20e8e1926a6368c06980d10da21b3c36683651a4e4b8c72185df1af238fc71b8433091238ec94f8dc1035e34cc0c78a029a4f35cc99f841d1c324d4c6d1836501a6034436586c90d9a349c71b923b1c7635e472186230dba2ffa6bcc6c926c1349e9a98d73267e4af420e8e19055e06d403080b90e2e20b43d180d3018a)))) (q (q (ReplayFast.packedGroup 6 0x1d7439740b1856601940e080b126d51d4e9a387528eaf1e6c3dc472b90761caa3a5d29b04ba48d2391c07f01be0a2c02180928e37018c0328d7a8e33185433047179bda09aa386c08b240d1bc61238db28c9b014490c45df850a4a522b9c2bd0cb9119e14580df252908860328220883b01946ec42c58e3202e20c4c18b02cd02d698080968163358c3ca4021a6421c3420e86cb0d921b34010808d016a06240188467093e02c205ac64d00431c5c01040b1a5c20b140588149038e3742058cd77037a3652010c2c5016202d49908021083a018436486cd1b3e368c2b9808b25220aec14082830776079495a457380420b1405880b52642107436685df0ae63682162c41d058a1c6c37892a28e371c5c162864da64200846cf8da3054e19340ed42c5a6420b14386c41d0d9a0afc1dd832125390b169ad841d0d961b24366870d05461c6c04492e1031200bc1408d5305891c6e01093671b3d1c363868717883a3532386c0211b4636bc6cf870d090e122c53e8db08e1b00846d780852642107403086cd017236e438b85df1b4220b4161874f0eae0eea378c06d09420b04386464d8d921b2c91d8021083a018425092ed1a4e00c41e992811b52368c6d58d9f1b4200fc21880e300ee1c0c41d874b2556175432f8db28bbf00846cd42c59afa05246df425fa5261c0a010d35b0041096e95387a080434c840ed93210042121c20e86c90d9a0b0c1dd865d061e096c69b822f016e121c53e825f058a2064709425f9c76122c71e425b8586121c20e81651a6e38942458a7d1c4d059624381648043097c0ed825f083a1b2436682c30776126c32e822f0042096c15285df093602040308a7d25ea384a2efc02104b60a9420e825f0d9a15ce16183bb061e0b16030932884b7107412f86cd05860eec18780610936197c69b825b1c520b146bc83311a5238842198722858b008420e825f0586126c12d865f0d9219742e78d371c4a1b341dd830f0102057c03086830cf637ec53e85f725b626b437892c484bf0b1499f825f010201849918020858b0b1412f808100c236642b942c584be020403082c526c615ce05c871310761da41678020858b126c20e82c502ca3872162c25f1216008212fc1c1036e370a10ec243077d0086010821d03b5096e15d85de843b0084040841d00c21b24366849b0586177c1dd865d1c320c3c2e7821d25ba37fc53e82ad1c7a070c4d6421d883a0b0c24d86c90cba1b341dd865f0d0619ec20493570bee3604190814d1c59008604080611c5e070412d8e43056e02e438c871b103a1fac3f4881f043a38dc24b806f1c5e390c15b81c100421e5c71e85730dc213b432685cf0855087671781c10102018412d8e43056e02e438a883d0f62008420e86cb04be4cfc70c8be7058a087212fc7a3093229f212dce2f0382126c12d933f05824b7470c825f0cbe10cc71f425b893638bc0e080210102107403086cb0d9a096c05c8715107a1cb46ae8e3702ca1e5c9a08d391c79357671781c10042020420492e31c324d0412f816d02d610c407680f1031638cc6ae805b09d2047a3cbc41d0d961e5a485c2a91ae51e8e204867b0d0617ec3658e2f1bfe390c71e86e10bae32d212fc08100c24d8c05c8717105a1e8c38a883d0e5a0954010841d0d961b349a0890b02da03b400880f3082e097c6c04d738102018497747238812389c7128d7d079e37a427887230f52105a5f3ce2f17ce390a6a9d2db055a37fa5f3c6cb0d9a0d943708be6843b00840408e891c4e087473f8d49879e36224d6c9ad01713516156929a9a731b7c5f34d338f4234c641e87b088c702342314a0380c202e4389883b0e0601dc00292a48ae71b842b9479fa4621e7a010c0210d96107450182b09a5b0cc41dd4d298d960ac2693c6cb0d922f86046846694fb1b2c20e82b094071264010489780c2001c03b479789f616221d5c4ed0e3d0b1624c82b18b26161212dc2a9056637fa0b2c2bd0bbd0086010816504b60b1410e81db1cb90876158808103820872158c0db1b05087674482b10d921b2c91d8e770922023403080b90e2620ec3858e3d253e125410e8d44858b00840b28e890d921b2c12d923b1cee124404680811c4e354c70982b50bae1e5c1628e5d03820eaa3cbc16525b10eae1d586c90d9648ec70b8e7687571b24365923b1cee10c490b8e6884b7059496c81651cfe096c72e802103b50b1620e80610d921b340458d5305764a44709828107760a0c15a81e5061e087c3a5883b0ed20b1c71e425b82ca0084744848d010207040308e3d056e4bba0b2c0212546059210ec2871b8209920b2c16517c200840b2821d04b60b143cb808d0d961b2406a846707a60f24151923b26b2070c040806101721c4c41d870307564a2c2eb8a031c110b1612a839d05890eae0ed8e5684b7059420e84951b79087601092a3004208743cb8165011a4d640e180810d961b2412d83ab01aa0a8c15d84671baa381c71783d30bae038c97b8e528757096c0b286cb0d92023436683aa8f2f225c72f425b843a1b243658165247600849ac81c3010201847158dfb1c3a0ad43cb8a7d25e6096a3cbc0211c5637ec15a8165011a1b2c36480d508ce0f4c6ef425b8e9e0ad420e86cd07760c3c694421d82ca023401093590386020403086cb0d92087406a82a308ce0f4c12d933f1b9a) (ReplayFast.packedGroup 6 0x4fe035813e828301ac0a040a9810e02a2053c087014d02b604380ac827b01ac09e413b80d604ea2e3c6930b8d173634985cc8b971a4c2e544eb8d2a13aa31dc6c90c7518fe364863e8c6f1b2431b43098d2e0c22186c69706190c1e34b83068d8f1a4436343878d9a0e1a1c1c6cd07050dfe366837e830702240c14181811206020c3c089030d150e3658542885301bc214442b80de10aa212c06f084933d61ec922899e301b48fe4ced80423452675c0211a21339e0108d0c99c700846844cb18042340a5f3c02119fd1ee60108cfa8f63008467c47a3804233d23afc02119e11d660108cea8e9f008467347318042338a38ac02119d91c4e0108d0484d3008468c418985864b9205cc2a500f7020c6ee40038f46000c8c991c9229244a40db91af010206247a4814f210a03d40728e5900d604e409e81d323d601ec141828522f2055469491d480f707ac153806504ce1d6441e87150172123c03d4189a29246bc8e4818917ce0f120c4d12901ca07ac04087b880f714048f440038f4601ec0c48713223e3cdc71c918323463f5404081c105660d940f580db04d61d6c3af882d0fd61d3c3988269238644f40c7872f000641c414182891a5245ba389c2a90e2644547d3911d220e01fc14381eb19611c4e15480810e261ec47968e231f9a44e40718039031e053c96b906705060a2c8b48155235234a6182805901ea01ac09c813d018a140427c8503024607cc2748219006a168c1f147b180ca070404082a900d60d940f58d4d04d604e409e875903a620f438a876b0f62038c05c80e31a520b2e14382ca9a533fd424785011fdd1ec61548f011aa63a72389c081055245fc78f91331f860d94071818f00720a1c3d8440b891e02e495287130e2a20ec41e87030dde01dc2058014831301ec3d18189223e3cdc8c191a3010207041b28061056607ac13587590ebe20f43f587150e6244f407080b90e5e41c407a806b027204f40e991cf091e14048e6472f810203c40c68166831301ec3d18189223a45fc79680810382019489c814f0e5e419a525c5ad00691cbe07a8053055201ac09c813d017e05548d4872f007a00fc8b491b3060a4a123b1c24323751cbe07180870a0213fc8da91b9091e02e494a8713050620ec055870300ee10c424091b28e5b1de4382c8210ec5062603d87a300d6062403287051dd6441c0a7902901ea04e409e81d3225a06ec071808305524bbc247850122551c160f5806501060aa4035836504d61d6441e87150ed61c1439680f5027204f439780e30e930aa4167472f83a607041548f011ebe039405c848f0a023d5a382c2a9010607ac1b2826b0eb220f438a875b105a1d3c38286f303820194078872f031a3c04071803b01724aac00a8077090e173c1e4840b084e454a396c2a9010607ac1b2826b0eb220f43b5935d1d71062604182a900d63c7c88a913301c607041b2814f20ae03d409c813d017e074c8cc8749107a1cb43ac826b0c8e003c0c4474980c21c5405c848f0a02465a134c0651a5106ae1c9829a80f71e8c03d911f2306468c040836500ca0acc0f5826b0eb620b43a78a4b1faa44f406e818f00060a248b7824125360c448e1407b8f460aa41348749223a020489c80e514963f340c78d7300f60f120d4c1ab0dae06a26b9c037009e45a414592d680f701ac6b980f5027202fc03d4d739f9a419c0209139223a063c072808125ae0a2c6b1c24122d1357615492e88e930aa404181eb14961d247d39107050e32c61338759107a1dac166474983d6020c154836504d61d246584d5381be0a1c0c7800299631d6c416874f00ca0aa4658929b050e0c447ee4d4d81da03d43978d399a72063c0c68f7c9a733ed40c8903c8e9307ac3a48287050a34de1208fba8e930aa4041836504d61d6441e876b0eb620b43a482cd1f6a037c00181911a6e013481e400381060d94135875f0fd61c44397800301250b3615482cc9a6f062c7da8191207a03d408e82f1060a44bc02182009a530c4494d4cb18eb220f43b5875b105a1d3c03282a925360c448a182cd81ca0b32397c08303820d94397816684d30aa48bf9115010607041b2913301ca292c7e18287031e09a43af87eb0e221cc46584a4b80d6292a53ec08314f9273e96887588f634cac13447a38f461ec48c991c9235e43948a489cf029647524e7d129229202045f380e5139d2f9e142824122f1273e0f587b9854e37723d8c7b1223e460c8d190d9010207041b282b303d60c5c3dc826a8f630aa498b8be70f6243547e68317139e45a489c814b048246a24e7c0df00ca079c14592328f630aa404181eb0f6242a47ca836504d61d6441e876b139d32c6049800302cd273e14380df05951ec618b81eb0106019415487b11f4e0a1c4e747b1862e07ac041806505520d943d84be7855245fc88a8fc301060d9406f828714fb32c41344a4b81ce292a3d1c7a31e9243940a491489033171420047a38f463c7c40c90cc8c8f020c043826b04d207a4141864722c1242e2b3856525be0eba40cc14922651e8e15987a3062e42a486c8ed521aa020407183651b391e8e3d18eeb2152052488347b98eb220f43c9936a885b01bc21647a38566019404087a306ca07ac3d8c26b1ac61d6a3d1d0d50f2a3cb23cbc2871bb91cbe397826a8f2b052489c475d8b0a161c26485408e5f)) (q (ReplayFast.packedGroup 6 0x370c0299349029235cc14180a7034a069c6bc4dc3836e039407481eb054a020c043814f0292403c035832303a204fc27f850121364254247883f0bae062484f4dc187a20ffa6dfc033080136f60a4900e9b631a4436c4da980f6441a6c8c2a70ba648d41104d81935a44526bbc02f0431343e0728d728eb703a400189ad00f61d6c6bb80e51a1e33ac6c18f0f1b6236a26bec2831b62029a6bbc05326291d6e07481eb054a1d6c1338283050a36046be475b810e03940db81eb00ca0a94041875b156e4d3c4e99345043e0c3c6bb8eb902863b5403581d1027e13fc6c88f5f09263d8a6dcc4ff027d35f678780551afa029a6d9c63d0b4216bc10c4d9581ca0b326c0c0e51b013616187871e80f726b40f58d9501c601ec6c2479781061e5a03dc0e900f535ee1b183ba88174a3c6bd407b8006020c15289ad03d63654071840b207a372c010807b1b6306940d386d880f7014c07181eb054a029c141807a88170194078803b028a054c85e91430646074409f850109fe454c8ac81c3081536a618280551aa602a409382991b47154c36c4d9d83e608626cdc8a300ed366637987729b2b26b40f58d951f6a02e614380df0171365698b8f009b230b0c06b8487094e4ac40e18f5e9b0b36147da4d8f83a2362607a81389b0b0a1c05c484583d6020c1668845050e3eea6c1c1eb054a0a1403d4d818096039c041884505064a346bec0ab0aae0e540d64d7b891e4ac26bccd911b1e1b626bbc04b262935ce0f580b89ac717142014d4d8fae208a4d6d1330006353478f89ad029e415c9a481492199357607484810155354e0298d4f81d2029a6a6d13301ca4c5c7e1818f10870a1c1528083108600144224d49808607a46a2c093263e099a53ed2c90e0d20ae1eb83d50d1d1e660e187ae875b0a9416743a78efe1dca166c2a5050a07a403d4003a642000c18783a70f320b341d3932100060c3c1d691af227229f419c91a910560554796482b9f9a44e488e818f105645a46a280df054e35741114d458b9e09148dd85d30baa46f48da84a51a3129f67e69139223a063c415916914fa3cb40a4814f21aa419c07a8059060a04740918d298aaa34561ca81ae94fb3f3489c911d031e358c415c2a70ec7037c02187518516210a323c04f26290eb61d381eb054e0b349908003061e0eb47d3828704ce1d6c4e98d10875b07ac153864704d6099c1b282871fc90b361d3932100060c3c3cc9317074e4c840018a7d223a46bc7968081038244e40a79067061e052486a80f500a646bc0718e23054e021c032932102aa46a49a691b9059a087c0f391691a2a46d44158762859b1d4494792b30e8a4d549588769075a0b342b1828303c603a40c580a69a3314042154a7d874e0a9c98b80652642000c187808303d629f47a491292292038c0a481b7029e344487290850e9a4a3c55b92b104ce0a148bc80f500a639640439321269a47ac24791e91a2a05548ea4d1581ea01ac194831f060a048c270868f03e60f7401a4a7d83d6020c1538065061e34443a68751251e2adc3a2935504d6099c1b28283050a3bac883911101c6053c0a481bb20520eb485492b101ea29f40c581e30ac64d348964a7d81ea01546a78cff023a04ec18289cb8d720cea3ccd1c9223e468c157836503d609ac323c75b0683274c10f433986721a041a043a7a22a464c8bf918306ca0abc1d38fc3050e037c53e43a7a22a464c0e0917f055e0d949908003061e0e9c3c98ab704d6003c3cc818b01d2191a4d6c15523151d2e032874a801302140044845854a3772421c07f25ad119e03f8466816b01fc05a483f80ca4a9241ec065135920ee06e93049067013498a482d810a272a415c2a726111be603386f89053020c99e4827810a3522410c48b1bc5207e366923e84cb01fc132481d80424c1a408c021243901de030807682cf02040b3421f80ca087a04bc07f012d099e041826682d302040b4416d810205b220dc067083510660338418812701fc049444d810a113220bc067082d107e033841e82d702040b5422580ca0892111c065044504c6031813088970214225444f810a113a04ac07f0129026603f809884d7020c1354451810a1142402c833104d1f5641987d48f0720cc3c1472790661c9a3fcc8330ff11cd641f8734802b20b400a47f3905a20123d7c83b1be91e7641d87ae8f231e743c8477d8f3a1df23b3c79d0ecd1cf63ce873c8fc31fcc3f047d78fe61f5a3e6c7f30f991f063f987c08f5b1fcc3d6473b8fe61cea405c82110211efe41087be8f5720843d547fb90421fea379c8430de52026421880a9003210c400479b8f3620223f6c79b0fd91fae3f5881e900f1fac40347e9903a1fa23a2c81d0e891bbe41e86ee8e8f20f43a346eb908a1baa337c82b0cdd208e414866e8de7208c33740158de60052377c6ef002934460328d448e5f06dc3974d0da61a4a5a684c08b249d341604592449a07022c9234cff80b248f2282c08b0a0933ee037921488bf023422f40af810e02ba055c0870155172634985c886171a5c1854461811a1182232c08d08c918e63648638846701b4119428181160a0213cc08b04f109ee045827a84fb022c13e4cf98116481213fc08b04fd0e0636683808a7b1b2c29e463d8d9218f229fc6cb0a7d150636585408a771b2c29d442780de109a09cc06b0271) (q (ReplayFast.packedGroup 6 0x3ebe8e7903703223eba8eac6e5110144068ea9100a4471a5c73f521d8abe14ba90ac08d0112481e2648540a40b1a8416d834905ee47f61d3831aa3d70e541e051e98dca23fa8f1c6d7078d475681181931f41473e0c6818f1eed473637d8416a39307dc0fc868ea38743641cd80a8a37b12341e785d7083d46d62308be10a9225428d9c08509161eba8d7c2b303924bc28d4c0df01ca3a428d1c1cd06f606028ccd2170a7a13942ca8522a327129421546ef83de09e2209c0f3037e018c9a292f10e3e1bbc4e9841304491426265850907ba1a3a731c4c91cc5460e2cd85bca2ff44e406b8089245d45e615382ab20b94586294844aa293274c1528a34a2870164091513d8bda08ca89cc08b0576035a899c5a9225f1adc347512d8726028414f49cf854a0b1c4e7933284cf0a940f4828504cd44ae24885d1083144a614592d5012d447e0e580fd02814476251842aa1cb12748725115a02213ec806511186f6340a39cc09108ea1ce40cd4e498a260ffa713c3b105ca0dfa4dbc5990b7526ce25d84d6931f20043fa49698a9a1b624a8c4c90a79049e07b81808243049c00d8120925b26dc88889510dce24b44c749418fb2066a496ce2713663924257892d0f7a250428b87c907ce490c4b451119c4e26cc4db86e70a32263a883c2bd0a0943961ec8426a1bf1fe440744079cca11ca1fec3fd003e101a86cc0e9015543561e983fea19b19f42e450bd8c3238ca854c77d05e941c63df8472a0cf11646ec4fef85be48ba7eec7c70fee16e47eac66909a93ed626184ea9f2b0fd42754f638d721442787c7c909b93a263e484d49d0f202c3154e858d1217242e3805d07aa0ffa73fc3910db139f61fa85ca9cf749cc6f24e7784e20e12739c5a10c6d39c62a484590a7539a62a58e629ccb20243dd4e6382f214f272fc55f0a61397604080851c3e12f43ee87c909ad396e08c84ea9cb316942d180349caf130c29d4e53871a1b62724c08500fe12bc23889409c871cec71fc113033538f63b3828e9c7719d431b4e3784e218e2719c5a10b9138be138837e9c5b1efc3ef4e2b85aa0db2714c0850106388a713c6e5136d389624c84b501ad388e2cd862a9c430d843634e1f897a14ca70ec2bb06f64cb270cc4710e731efc39c4e1780ca1e9c975928f25e2002c1104e13810a12343d74e118a921502704c3d10849381e02b80a8875f0d941d747218832097e12f80768263018c27888210e4204c26ffc03f01c610d403b4dfb8b4e18da6fcc551036537d66fa8f0101b63ed26fac0e101ba3a726f6c04b015137a62bd84c90a75378e0e580fd0301376626485450aea14ea525c501027a376467d45e98b5e292a2f1c5e30bd21a3a6efc5b10d1d37762aa86d89bb30c7c1948dd587ba0f6c3474ab981060abc55c471781060abc1b28716915b22b41104dd190560ffa6e6c497084d372e0918555035d370e40287dd0a5936b62eb86489b53140409e4d8385ba0c1a6bec4a3085935e61e8850119f535ce03581d101ad35262d085c69a8b16642de4d3781aa12da687c52502d91e5e1da80d68817075420540998796105a03dc65301ad000e001809900f6447c8e187971e6e055489e4797a3861e5c06c913d02a220cc8384797a306468c0f58081055a470c98b8fd5227a06dc0a8814b031e41c486c879701ea4d340e8916f0276473c122850123a247342ea848f107d1bd637a8a34831307440358188935b140409d8031084901ee04c8003135a01ec8d48d0f1e5a055489c4d0fa352447404082a700ca44e407281b702a2052c83390d501ea074409d8139269a140418791b9236a123c958883d251e175410f91bb03ce09148b4484580364c52421c2190c3609423adc335065a1a3a205c2c3244502e62d0863c80f726b40f580b9013201ec7d391251b52055498b8eea80f7020c4d682a700ca0264001807b01ca06dc3ad8fdd029605447ca8f7d03a203d409c813b269a0c3c2808ff51a22102c7f7475b80f606dc0728083135a0a9c032809900064c5c3ad814f02aa052483c90df03a203d409c813b269a0c3c28091e31a22102c8ee475b836e039404182a700ca3cfc0a581511daa3ae40e880f5027204ec9a6830f0a023d7c688840b1ead0266001875b0132468c89e88431a1e3cda421cfd523060ab488f913d031e03743cb824122dd1e5e1448d4881331d6c00189ad1ae60264072911d03d60a9c3cb8fa68e2303940c980411a89026604c8711029e0524833934921a91d4616a83668e230a9c0f58711007235e2388c14f1efa4d240a48f948133039404c8fcd1e5a063c1208711008645a2388c2a704821d448b440999afa02644218d82813335f401b81eb01ca0a9c0a188431d3a3ae4143818f1a9201141338f0f1ea24d3c18284e90e22048c04c803108d20ffa421c845031e039442148459a6e03940fe88449b073a7476a804126923ae26c0cfef0baa3fda6bec1eb01ca0a9c6bc8e9d1b0634da6bcc0e5031e35161438d449ae726b43ad8d73223a3e9c0f580b89ae701ec89c49ada22a26b48bf475b80064c5c3ad8f37227a343e0a7814920e24d2486c4795892e12da3add31700061d6c7968d0f20ce4d243ca90d49a1f053c89c41a781d2069c24180a88eb703a46c0931719d636a43ad8dad1dd6053c81480531afa343a3adc0e91b5203946c080030eb6) (ReplayFast.packedGroup 6 0x4a5c4ab8405077627241f683a31fc525ce81b80c7018a021c0458fc71f160c4c1dd8fc892bf05847c28f9f06260eec7d0488190da220487c48ef901618a2440c0032162220244cc10909ad220644c88810006238c42a903712be4a5c28a88ef10d1257e440800312be21a44b2c6b10e51257e00188e310aa23c681b80c7018a00a400c811f0776406a477c0c9018a02244af858111e1226606480bb011a02242ad88990a7e152425b48998006220439486b112be25942af89729103226444048e9811a02242a5853e91330e5444c48df8aae237a471c0c7005608cc47188b18d5e1b1a440c4ed10aa000c81b80c9018e031401580891162160447486af04660eec4a388ef12ee0e8c9198161110125de8eb90e7062a46524a3c94712ee15844c349478aba159c4ce48ff825e438485f81551dad23c60b088efa24e42ac18a911691d3000c39448e3818e00ac30b823291bf0234043802d0032186485346eb8f5e1baa458c00309da1ca4443c0c9018a0234044867f0b0e150a42ac85511de1b9c47f485590da23e44438003258a40dc4748519116a21540b08887011a021c01680190116022447188b10a9e237c0488f9d04ba23d405c88f1080a43ea458c8e3116a21540b08691110e02ec0148019011222c408f9315021e3a940a68ffa91d322d442a8003018e031404680290032022c04488e9252e15148e7486d90da47a2458c08d010e0064045808922363e7c12e828911ea443c73f8db290db40dc00188b10dd221b485891d5252e1b944ce86e5018e021c0158089095e251c04890f721fa3e7a436c00311621ba4858912123aa1b944ce8003206e031c062808d00520064045808910da473e2a083bb0d120f041c8863d024a48d2436c6e5095e261c4a38161018e021c015808910d943f687e86bf046618547d45125811a022c05c8087005a006485351218006478a87ecf9f1f0a0c547cd50fb87da3e8a87bc161130d21b6048886d1f0a1afc18a8fa91f36185411950b1872a0f1a852c3ed203b208c7ccc7cd09a9226e3e688229133000c06380c507760efa444c6510cc1221681a9021031e3dd2436c08d010e00b400c80891f3e449423583ff2241000e81b834506c23e640018889248e221c1ad8899110a15544364885910a0b6c014801901160224446812302220bdc3b9877b0efe1f3494f90a509ad22661ad888505b60d1444c888d2162446244cd01d10db4a5c44c835b110a0224424886d021a05847fd812f112a1ba4289889a91631b9445850b1811a022425c84bd0a822262853c4030909429625e88950dd248c280ec8b52451406e7d591cf06ca406a7d7c5bb1f2f1fec3bc48898006491c4444ef5841e0a72709c2d3021a0bda6e5c2d305ed21b6014801906b60472001c3611f3240dc001886d11b522d61ca808701124b0a438c6e5123921b63508345011a00a400c808b06b622d4169884f023a216408682f70ee61dec3e887cd0dd224444368905252e243c2898909025e12fc27a9003201e14a4966486d811a135c4d984bd12123764487400386b6000c427c3951b9514ae70992c0800700a400c835b023a0d847cc8345206e023404580891f2e215442786a105b63ebc77a825d06ca21dc05c887303fe2ba43b9877f06360c64374812f043621c443480031bb221b429586f30b2e18f277ac0290032047405d808b1dea40c48018149262a3ab277ac0bb0032022c80e90b1028a4c5477a501d8286053c98a8ec89f5f023404580891f5e02e443b825d214e40740a190fa9f5f213c14180190056022410c887303fe406487b814321493e5e014801906b6047481b808701123eac7d792cd21fa3e140a18f969f5f0d6c0148019023a3eac06380c5010e0d941dd8faea1fb0a1c0c990fca59b021c0448f69050e407a80dc0870112406c8e752cb873a0f0a91ec59b0b7548d67d5825d018e03141dd9235239d3eae045923d1f56063c0c890309f5748f4043808b1ee206347d552c5818e03141dd9320a58715440d752b58b36097431352ab888e14b294fc2db253d4a5e04680890a8e4a5a45fd2ab021e043445f52ab909e0444432529f8d5a04bc94f831aa54b3fec7b3818f1ff94a7e80183651ff54856356926c9f3324647cc929f10fa05844c292150a8a43e290ac9191f324a7c43e8161130a23e40468089242a14fc2a0896d0ab612e4261926312ad4a8e3bd87cd1365498e356812f021e13d493184d6a53f0e541ad8dcaa537166c12e928b888e18aa927c4bd2233044492f510d85ee442e3be87ce9b97021c01480190112372a7ccd24f10fa0d6c469929b25163e644554dcb9b9606a27ccc08d010e022c0448f9903fe269c05c89bf04ba3e7414591189f33021c04580891f32442c143910ca5370d6c46988f905b60d140468019011600ac0fe8ae90ee61bb41b6929b1156086412e80b9137d4a6e1ca9244a52f130c2a0528b810e022c14e524fa49e062c04380290032022c044835b023a234c0868f69203e0a1c80e5285897e4802927c8ab248f0e4c922c08701160a7a80dd01b062e3fec85181931f0943e64cb86e71391406e043808921f2406c0c98f9aa47f202c3c6523d810e022c0448f9d21f6064c80e523591ea0e8c4e15233930e0e8c4745231811a22646ec889aa4531ba444d51cf810e0224880cfaf220140de01480c50271))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1427e80cf017a36f425b806f20de40c40fe86e913461b5c2418f7b05420a2c45349a380de1ba46b386d90c360e4c91189a2a06301bc8824dbda60a10c43db88a1804e005c34a8693080635923dbc0cf017a12dc32f88a1212641b40718dbd0f6e423423c89468f6f01b482a85d7056a1244035900b019e02f425b8469019a032c02f8023004a02141e787b70c42188c831827b05060e3494a86d925aa06fc2ab8183204936f603690552126175c15a849108d203340128dbd211a0f3c3db86210c460a048314dbd80da415483680e321260ad423480cd004a11e423d86d91ef20e4c13c9063050e28d498e8264914311a423b848108fe1b641c488a1072636f2450c06d20a23dbc1c9806d20ba415c066802504f218ec82782870c4622826dec06b1b7a40540a490429b7b01ac8188dbd207940c62eb82b5092203340358025079e1edc310862304f6400c0a490309abf4c1406780cd017a01bc036802526aa41dc6af9053096e10c4219846920ea41f423b847f0cbe41e436c907f09120f3c15a85d70f6e1884311906105020e3413d535589fa01ac8f484310a4613a486dd0db029244fa6b1c027002e358a9a8c1a5014d389e0658023002e0684713838b02494d2e8d3828723814416121904a9f4b3e9488281911f653e960c9818d1f494d1e27e8520a6831a4c36c5115829e052488a533d80de01ac85d814520753e5626085531f294cce30686b523cd4cae22c8636a6530f3c8de8d339a66112a993c3bd0db14c8e1e7844aa613032c0118183203649fa983c6e913614c1606780cb00d21b2c2c28cec9347229c46781ff13454bfe76e8ea71d16063c7524edda5fe3a440c88edca5ff064c0c68e8ea5ef07fc2df4721854e3cca002c013000a1c8294fc38f253d4bd62cc85b8a16b0e4c1e346f780d601a485a412b825a04ac37b52f38d664bbe1ab86c6a5cf044426e52e39b320bd296ecf970b714b5e43289b6a16b233485a92d725b33ac40a58ea2a5af01ac034815121c3050c76650b580d623340348ec31d4e051c77c4ffd8046005c08f83990245233646681550292053c80348cd919a40d40a68ffc919b05140a990b489fb13f487040b180d601a4751806d1d5603340658023004a0e4c1c48395077a09e40c08eb31d5a3a9418b80b090eb23349048874a5ab1b2c06780bd24de12da27ec0cf0196161c27e92cca1c30d8487052c5860645161ca811ca1c301ac96292d521c205248a252d5829a055485f52d18d624b361b08728a58b01ac0348f411dae052c78152c3828a052481f496f80d601a476b8f0302863aea4b0c96f0dce2582960c6b30d8d4a7e2a58179035948d6037806d00d605240a79001201a1754809523387161b62904c399241148c62a586d8a45304448eb910ba21637928f4c06f00d601a486e8f3d029245028f3c06f00da476e2cf85f69a9b1aa46a684f2a3af04444d946358c6618d42f851cf854e385a8cac2a7107d1be637c8220a24f0a0413d82e522430e341c0511b8396445e280813aa21f079c883c2b5044143f69158426a1f7129421350f78cb6169c2f84d2d857e34b286ac0c301821972855c3d308bd42a615580df25e11ede22686490fd61eda853c0a70156406e1c792089f9314a40b64fa189960f843474225855a08927c2c19f024d39fe2a484531bd11bd62eb86230de9389e0d081269b67128431783e108c128964058624930f202c3ef497790121dca45dc3891c4d16d63b9877d0de620e42da86c090c321840868111144921864f4810f1645212e45d884b0222218245dc10f021a22ea4a3c6cd07121b6248ec4c1121f1ae434742f987d613743e587cf0ff61df42de866b05f124261f586678b3616e2332c6650cce497a482c4c90a76439428848ff87d218142dc48f187d63f72471c1af035a014c05548df8b4202e4883863691b7116424248ad8c0216642dc889588da22363e087fc910f17242e3805d21a922061cd80a5053d21de02b80ae90e3476c7a2843123c121b678b918708624622434c59b0b76219685487fe90b3082c14e4855a48e0c4a424c8ad00ed0c4e424831310e224622c0d1ab1fbe0a1c8e243139092215400188e30b021ca446d90370192031c06286b10d5e221c4b992251212244c1dd891d128e245432e864312ee0c4c8f34581909221540019037019202ec2c089090d621454363885911be12da2c0c84910aa244446d86ad0b020e540438089035206bc08485550a96241448784bb136615743e287d109e91606276884910aa244446d8003206e032406280bb0032219494b890f0b024c542ae88fe90cb212481b8859920a216404380290032022408f810f2549215646d9037010e00a400c8089116a145c42c89090a32241408f8868909340dc42a8881116a21b428b8865112a212404380290032022428c811f111a21a6087812f254921960018517116a40dc478886910ca21dc12e80bb005200640458519023e4c54097900321a2054c76448658a2e21a405d808d005a00a400c808b017221cc28c8865023e217498a8403025e0fac8058ed102a6436a478c00311c622d428c88f092e70234045867d0c79257e08789b290db220445a885510da000c455887d095e40dc06380c5011a021c0458089128a02444b9825d137e02e44c3895f1309261e4d38945018e0314043802d0032) (ReplayFast.packedGroup 6 0x6f4034805f114e3abc75c80e5010a4a52209c6d50da2033405e8069002e00941419347214e3aa47578279050a3ab2095c12b019a01a40128eaf1e6a3c2c74b830322464d6c1c7888b04f243aa095c6d70da201a407282a7131a01244d18eb48093032c034805f00460f2c445839b071a0e5c89181811d523a2c75281e7009201fc0958412911722446b185130b96222c1f5889c931b01a4982838b071e448c754828b1d151ede12780b102ba01bc036806b00d2008c00b8f1d1e2e3b1c7558f1b09e210bc79185950f6e0c0c7fe935b048604742899347071e22449828f148f6f01a40368cf70f621b62127c24f00de01ac3db8595131a40c483651238046005c08e506d82924372818c59500de01ac45080211347008c00b92c320d92636010806f0046005c81d91411b8e41b23dbc24f00421edc4c6806f0e4e40ea4c6c24f00de45023dbc24f23d201bc03587b71143052480647b780421c9a04bc28b012d09962cf85c6849f0994257824e84cb10cc21880210162268c393802111421edc848424f816210c4127898d04ca40c4362851f09ce4b0c0109144a09f0c3c41e5031886202c44d1c06b21b5099621880b104ca2636035900b029240e2132c0212586033c05e84b70b2a144c8a7424f886610c4058806b206243b2058c06b004e005c12789a304ca0ffc274898d016210cc8098149208102c60348027002e0ffc274874f09ca1bec05886d8931b009c00b898d04cb093c0ae855b00de01ac0138023002e0994274840302460c1482785c90d8a147c89186850cf61442891d2d504c942a60358069037a071c76144d98f8e1362827c68325a909962578264a06b05247b54e2784863ffa132c0690e9e268c37d83e502ba01ac13284f11d4610cc3db901284cb01a43a7815d13461bec1f28e2708661edc7138469091e01ac80984770902071c84e8f81079e0994827841e84cb036c042806d20b6033402f80250f424bac698889f25e2113413282ad0c420a0c13d90689c4f01a4234848f019601b4035805f00463a8c7558e2708fe11dc24081c71d723a2c1e790351d7a175441087a11a62112c29285291d4a230c0d98182a06b01a40368eab00be197c75f8eaf237a4bac8544e2780fe0214745847d1d7136f60f3821e9ac701bc03586890cfa14424d1c06f00d2339c6de84e92411252e4d18eb69187032c011927f071e060a127c6fb07ca05740378069004e005c658935f206a0ffc20184771ac641dc1278e270db1093e034806f23ba156c03691230a7e14a44a5861b049e07f410984dd118644163e7877d05f9358e81a815d26c201a4013801707fe11dc79f8481239e3d0c6b191051e19473e034806b1d9a071c0368f17091e017c2ea88211e6646a48e75361804e005c81a83ff00d232c496a8433004e005c81a83ff090211a40ae806d00d6017c80390531eea41f40e3803901b6358c824933320d540d6274903500d6401c03481491d614d7e013801709ca11fc1ff535d8d1a1a04288535b8046005c1cb839b02394d660f5883ea6af07fc17e8f970b7d28d61568a34a413009c00b9208a6ab153c1ff5351871a0602999c2a703ce0a2c9995347817a005c9a85333816a025c207870f13a6088298ec06917cd4c1e1c982a0a60b03340348025050609e49828e93050a3a52982c28705163c22875c2891e4d1bee01380170d2a1a4c201415d82ba1bec87585930b2a01a46768d1322894b56274908c8c97192c3dc52c38046005c34b8695024543ae0ae90eb086201bc035859321e205248aa50eb82ba43ac37d5209a11a0ffa8a7cffd0db143ae01080270046005c87584e908060ffc091811f0d264822875c06b0b2643ac0a4914e82bb057427e89999332264a8bccf43085e3cea4ccc6e513311bee37d8dbd80de01a46de8eb6931b186c20046fb82ba033c05e86fb086210cc8bc90912142164c25b846908ee4274821904f131945e637d843122f22284034874f0f6d45e637d806b0b264b0c80846fba2f21bec28b84fc8df701a475d85930df545e60348ebb0b264d1a453c06900da3aac1538eae82bb01a42c588a709fa057475d86fb819e02f425b846900d201b4755806b1d4601bc75b805f0a4614842a98f9509da13042758ea708ee12040dc8eb91d16021424480dd25aa197c7578ebf22f21bec8de52d580d201b4755806f1d6e3af482185d5133e26c20aec58b260a13f4453815d00d201bc685858b0a464b1627391458046005c36c9223228941fe32085fd0cc1057683f815c8e4f033c05e8023002e12dc84686950aa641b20aec4fd114e0574036806b00d23c5c76687270372148c2908f4309d213b432f8f3b1e8a3ccc1e584910bae03948e7841e8e4f01a4453806d1e2e13f40138017085e175479d84e90a36100c999930682bb163c3f8872702b948d62cf85c8933f180c302899ea20b07f40368069049143a601180172289423601180170246047c6afc697241120de3d68836914f357c453907f89fa148c2738695260a41e6011801720db4b1436c505d9a621d3282bc6e7138941560a490e8a06305248a848a7819e02f44539031086210cc8509091096e11dc234909d208613f4983904fa46a4102821c3cf0912033c06585cf0b0e161427685251a66107a818c06f1b7b01ac4d1d00d0bf3052481d45f58bf219f42fa48a79abe)) (q (ReplayFast.packedGroup 6 0x222c0d08049019e032c05e806d00d601a412783e50862011c2178ec71d863b6425b865f08d23b2c76d80e5054e124414b81a308f63b0476a80f1031a06dc00485290a4a161476b429780d201ac0368ec71d960a9c76180e508d20a5c36b805f1d1a12140c9883b06063b0485488c30a6e3b5a127c88b040201ac03480ef0eb2068402480cf019a02f4036805f004a0d047638ec3052e3b4425b824f08d211dc7468ed50082064c24483cf05321c2c395879d08961134292862111863b0407881b71076059c156836305023b221a0c433007601ac0348759019e02f403684b708d20d04127814f215e43047c3824301b642cc38790ac868301ac0a790b8840303bc44581a100920d0421882010df616543a3c06b00d21c9e3ac86d88df701ac37d8d868403164c03582010e4e06ec0de83bd21cd1c9e03590bf03920ef485b4201886610c401d859300d601a43ac806d00be053c85c90af218242fc127848f1f0e42cc03f80db054e4d1444f8747048642b40f3828b0e4e043410043418b2601ac03480ef0eb206840248ce91d863b5c854895b10ea22741a08e8c90eb123c03580690eb202f400b824f2386068c768846908f63b041e58ed501e20634294844b155605a21a0c06b00d203bc2c98ed721523b0c2c5804901ba064c1a043598a523b521a0c06901de01ac0368ec70342123c02f8ecb054e2732181c06900d601b4763805f1d960a9c9a2889f0e4e090c7624297819a01ac0348025010601fc0408ec91d1a3b0414b837504f103be024814501dd07162a984ea81df071402480ef1116068408480bd00d2005c0a188e5068216546778ef70db20c0c0348cef06b1104e33b86710a210d6674891a906b10d0620983410a41104e03486c5134610bc77e43418212033c05e83410a4613042758553096d0d0647280cf017a1a44362851509fa156c25b8d63082621d20e2c0490286222c0e281a106820122453c4bd09a90d0647286fb01de042406780bd00da01a402f81451de6093c7488ef7008246a41ac84b708d20d021acc06900da3bcc153807f11ca256c2c9896f038e123c2788d270e3d071644581a10092042406780bd00da01a445381451346253c1ac81c51de617544d8899f07ea12dc289859312ce13c44b741c5828a253c27288e50df6032c05e806d00d2009c01180170db2071420091e70d6e0ef41ca83891de63bec0548181062e3b7442841c58df605144a784e511ca1b641ac84df01de0424037806b00d211a40e28eb50a26144423b90431e013ad60a2894f06b23aa62578520838b173c35a8521077a01b40348ef31df611dc2c981c5062e3c04098896e929f239437d8027002e100c1ff88750b3e479c20986c30a3d2396034875e90eb01b403489a310ea17547794875929e0444087887486b31bec036806909ca146428a84fd060213c41ac86d91de62394693c3bd062e3bea4d1c0691e09229e0a180488e1f0a9c8944341914e079c153809726661c3c0968340931b19442fa495b8b2a1b62453c2431de114161b78504913b020403f8083019a032c0348023004a22747478e9506ea09e41cd8180913b020404280bd00d2005c0d191c308f63baa127c6fb049d224615587ae9117012408486f6849f033c05e8017090212dc8e1824f0db11ede10c82488e4f0a2c0494721886a39820d0c0490e42042499e81a08e4301240a781a08347032c05e8023002e068c9a880a6860712bc8e142998326037404a424f804e005c2a69354834301a4037804900d6057676981431dfd04ae2e380b18d1213aa024c0cf017a01bc034815d0162093c02484b702560a640d08eb700d201bc67392c521190686036806b00d2123c39081a11e363b447aa81c709e23bf479a85d5054e039470b841f001a004c8ca41a18e420c042478299019e02f425b846900da01a402f8023002e10bc75e8f051e463ce484682a709ce1b641818891023a3a840d0807f008a20ec77747218602033c05e84b70d8a1c9c37ac5230a42069e2a984c109d504ae0678049017a12dc12780b102ba01bc036806b00d2017c00b8cb11a023ac479e8f171d9a3cec2479179038e13c41e5865f0e4221c479985d7083e1ea444e8e99034e11ec36c8f3f268e1bd414b8f288093093c058815d00de01a43db812b11163bfc0348efd00d23bdc034806b1d8613c4753842f1e0a0c0424785950532156c15386d9048622444c691a90091227603f82a701be1c72445c12b049e01a477c412b8f6e093c058815d00de01a40de812b196234047588f3d1e76123c8bc83cb0b2a222c44e8e9911221b6244ec06900be01fc06e87210e39222e034806f1e7a01ac76684f1091e1ea420f85d70cbe3d12095c24f00de01a414c85950256222c75b4891a6b64d1a445c06900de339c83c412b8b2a04aa209c06f00da1ad42fb41a5854e0692095c15d060202c412787b702560a6436c43018ab6033c065806f00d601a401380230d0a19ec36587591a4e4a0428884f1103a256a14cc0690046005c34b8695024633920d2c2ad1e4d04ae0358069053204ac0d28ea2853301a42178eb5034b0c0c874412b89e20334034802502560c040d282431d7a3a848918ffd26b60e3c2898f3904f222441438f30834b01a414c934704863af2095c4f10ab6123c05e80170256470c23d841311160c0c0d291229117) (q (ReplayFast.packedGroup 6 0x349c29e4f0f84de09b40138fc9092a1184018801f07a6049493992bd1e1e044c7d0ca550dce2902787c46107a609542208f0f19823164667859b1c460fb4407908f0dbe1b6c840909306ee15cc1bd83df0d9a14f488286d317560b4c35388050976325435a8fa09e1f1b9c66c8c6b1c460fb4787880ea57b2d743738b48a4e709bc136825508821ba43728b4b18b6290c66183ed0226388c6b2880f1ca61ddc29a8f35220a2eb2934c1fd05e9085e10b80312425085e2cf860d0b92171c10b83d324561182933c59f0c1a1722931c5451ca543a630990e8a4271254230520f8cc212542b9520987da490a744c9df13d2278c1f68e88a11b277c4f483ed211947a635a85f0a3bb0f6424e84609f93152c0bc8fc8804f009c8ee51e782be14c28eec38d08f60a7a8e7c39d119d1cce3998e1e9ca71b3472951c3a62a09328dec115006944f63fc91829df712545f04e5b811a00d408e8efa8ccf154c1fb8e5a843b0e4c6d84045901e1fe43334027808a009a066d26906d9009e066913d224a0e4c255847b09660a84013821ca35f00bc018828101aa2f82892c0d101a644928d4c031003e048a8d1c80b1c4546562658034a2f305c40d7514fa4e61d4289ed13d0cc145163e687fca27b128415e9124a2530f841e985c6a24f07e40f785c8a24b0a040198be0a247072c07e8182a23720c4883c7750f8e0bdc33684d6a20b0ec4893402797c2009c89c42658c1e0992875c20f054143a63578e20a17f1ddc17e50b7806a0bb4857c4cd0d1d42b625e8e1f24ce1352846c59b211a16e2854c4cd026a3d8a853c4791b611cce3998e3ea0f319c436c4e879d0e1f7a066c38d04da02342558be1004e349c23c86cd245a19e42598797224101160668044a0db1b9c3748c00819b03342a4906c819b023422a9079014a0e6c0bb936f00be0332715ce2b24e62ba2846d0df0c5541e62a4817920db484c29e462d8b3a190c316504387d6490a022c0450a92410c29e40cd8502033401a50438cee1524365922ca0631b9c5ad4fc98a7a19dc3658e529e6b0d246e54045895e0112425d33716b50116022808d08a6212c79a88ce80df180c65e40458a921b2c1c686d904de05fc1c6804508f61154046806f0d22266269ac3eb2305348e3ec81968a73441426e429396561b945944045808a11dc229847b0a92115436582930ce248b2149c6cb0a721a4c36c829310a3186c2e6453990a202346f185390d9634d47e486d52392348c14082bd0e313f2628d8511054207bc1408f1b178d34d634891c91a460a043098bc69a47472414085b1019a1a3c081803492a707d415c8280919f0e4c1e14851803a006c14080d10301212e06080bf050200bc0c040b58c361722022c47b0a921154365808d05060e340bf837d06f609bc36c804500df00d402fc20d05410116338869108d2005c035806d024a0d0c23b88cf12a601bc036806900be21444258d691ac235946ab8d6719ca072402282b3091e036c05a485180da01ac69a8d1f1a4634ac089831710a1233e46a86e5119d254e37489529d13166c31584bb1d12203a7a2cc7b0dca31f279dc6e514853ce63728b4a9e6b0aec8d181cd0046035a798c69b0d422bb240cc05d10312ae60e08ab88e2f070438b48ad87d222b2762c065235d04c60e38130875f0abc1d74711854a1c42731c0eb1065025e02180969b6b070c7e448db8a92236a48ec695123936be25d926290530abc414474981ca1d22413c489104d208603388209b57152c7624da18a9e4492696c1d11a59367e07e911a9b0b0b0489e4aab8a96398a180c0810d921b2c0428daf247636ac0418da1267e367c9768db50d0619ec55540f38d961b349a98184819f1b3401286c9019a0a0401180cb25024af403580690eb21c54079806f19ce009c36580cf17c233ac244931d00da1ec4153830119da162427681bf264238546c283ba8a0b0aec2824d098c62342267cc2b919f13ca66b18edd01553c8e02a82189e3718542134f1588c611842618efb87a613aa778c0f702393b7600e801f1d9b09ec06a8460800b175c0024ec582f214fa75ac1791c7b14f4346922e9bdb02040418e2a9ac70304061827b00661182693c37b0785341625382bd01ad2aae2eb85fb1259273614784730ece1f0a457c07f010622bc4d489b183fe0a3a4d1ce2903fe267e71e881492df0b9419d49678d1617da37cc0e90159001600286f8929f129c472c1d50b0908960f58224913b0164092488b87da460a43ac11307da359241dc6a90d3e1a9466f474798720fa46324727990a0fb4631470f81ce37b237dcabf07da2a922eec5450907130c29e444d839e049a1a0c5ab00690c0e8e0829987a233ea14bc3bb071248ba127c5dd21f508060fa8d04834b03f46f841a38b5a115c31b41a18aa2483a0b3c1ed046503be138829a817b014498a40498bae441a004c06b00d203bc0d082010012012476180cf017a12dc218816700d611fc85c416788621bec3a340498092053c10080cf017a12dc02480ef00d601a40d18e8d0326010403f806d1d8e33a400487590342033402f802508d20a64385872b0f3a093c23f854908f23b449848ed507963b04244844d01e206dc41d81670c4206941b18280849f01a40358ce90e4d068e0778009040201a40358ce90eb2033c05e84b709061b62004c20101de) (ReplayFast.packedGroup 6 0x1f060fe92668df71f0408983a923ba085c2208e3d0df62afc37389e90dae151429a8383245e0e7416886810d160b945c080911a4e33045d286a726220bdc3bc877310161dfc5308319197a086c30985f697031b9c62a8b8103fe1de43fd918307d6300a4f4c21707521f0455f86fb088238f408986cd13d202446938edd07ce0e246d88c3093d30ea48ee86cd08823cec2cd81ff11760e244a38db10ce219d45c382d305f61de43fd880b0b76298431285fd13d2318a79dc6cd21be317a55fc6fb0882085c1d487c11c7a044c55f86d70a6a48bc168868105ca4c140488d271e760bdc3bc87bf08e13cee1a28f3aa60b318499b81ff0ef21fec8c183eb18112afe37d8441042e0ea43e08e3d157e02446938e43a11a336255fd08d18d51bee220821707521f0471e81131c864c1436b85450a6a48bc168868126661b9c56286fb157e166c98882f70ef21fec2dc85fd1c414cce56b8acb07da41c4988c3450e514c1610b83a90f82110471e8e4302261b3498283ed11760e246d88a7905a64cbc838d07105ed4c163668ac921bf0e246d8508d8d22251a76ec11308e61ef43e187c90e7a136c71f84b902be14f2721caa315421b9c3488b13153538f608986e90dca423476e80911a4e330c2a28e3c9a4f07fc1f68d269c7b044c45d8389176638f479a815f1c861dea76ecc611176166c0ff93370ef21fec4058edd0b754236372811315962a8c45d83ed14f63cd4838d0810ef53cee3948cd88f831f04794d31d24252c4e2a2894694c3167432186248f83085c22087c10a8a2984589859b07da3ca499947c18f82085c3668441071236c45a78b1914ce166c1f68f29812211cc3de87bb0ff220242dc8edda0fe1892766c09108e53a263748f3893d319042f847c1842e1104203859b0dca29a458d809107da11cc3de87f911fe2c3a203c6e516a10f7e33b86d887530ea41ef86cd080e27341c48a2b14521b9c6d885451445101e37289cd14550f7e1d482171d9a4c1412a8441080e1f044f483df191127a612a86cd088227a471188150ece0e247448db10a8a2a940ff828f0122311c3738c40954b2aa43738aa49d132a9c6228d0983fe024414749e987be32023e0c441042e095476693050752101c1ef8b28880f101c3e0899f8dca322a3e0c6e5188e2aa44cf8c82880f1b9459543a9842e3b3498282550d9a11041c483a9139a101c3e08a5114a636c42a286e7147d1f064e683890d9a27a46848db10a8a358c71188130f824cf450dca1f0dce286a6b1ca490dce28ea684ca1d148e437c4ea49e987121b344f789f11b62151437389e6880f27341d482171d9a4c1410091dd080e1b9452949cd8a9616360bc89470cee14f2203c2550882101c2c685450a961bae3748f3a8b1b251c33b853d02f21b944eb8a1f21be2922203c255080e152c74489e9211a17f42ff89eb0bea1ad468485f6880f251c33b86710cea14f40bc89e9211a17f42ff85f713d50ea61c482171d9a4c1476e8f291ac6080412a91dd0d9a11040c581250752101c08986eb2622151429a858d25be315c1f68e190dce2b0c0ff80911399386656a8e19012241c43bc4c5798ae1b9c634531187121b346d8894715a64c446334e1995aa38645de46eb8226095422086eb0a8a14d496f858d1c46203c40987770f822e0499ec3ed08d92e0699b86e71702386454d533795462e2470cc1ff1ad30b4c17d498998b21b9c635458d811a110462a858d0dce262455f80911efe1b7c36d8f771f060ecc1da84a101ad163699b8acb01223dfc2c68e190339358666c86e71981315662a86e718c11bae12a8947267a19dc6b38d571ad2347c711853d00ce123c03f881502be0dec39e81971ac2163406e81bd0dbe0acc375533d87121b346d889471592317c988c0911a3d101e2038b5b16b236c42a29310880f11042038db10a8a298471188130f822c4c1f6847301224cce53486e714bd2c4e58d86e7162529865a886e71685101e5338b4f080e2c621d4cf29040209548ee844114c2044c1d486e90dca2b54634933319994b7e1c482e507620e02457c6b712dd0ea608982550dd21b9499b8e23101e20543bb87f90e7a1d9c79a88af075215145638c5b03fe222a1d4c363128e19dc6b38d571ad2347c29e8067091e057c1bd81971ac206f406e83a905664b7a99bcacb19863184999c5450122347c4a34a61a63629843728b1b16a2101e04883ed080e388a530ca6114b60fb471188130f8211b286fc59b07da388c0ff90df0b79267e0ff8091133e388a1efcd630d9a125423083df096e15146d883750a793b3601780311d994c1676e9305263b0f841e993098c36171a982c461245607e40f792d587fe172a934c05501513f261699268842f009c7e4821725a90e9e18c83a71b954bb67cb82faa5ab0e3490752c58ffa1ffc3be87cd24e7441417d5263845e17da907c29b053e015484951058cda136a849c0e9015142063e684dc9a4f222c43ac88d08e5085e013821710ea0e3424a846107be3d142a28d269e8b3d14787c6e70dd2323210bc21710eb43a430f920e84df1b9c665421790ea009c13782170c36483a43ac0271f923c3c24a84610062007c1e9812510ea33546708b5918ce29441f686e7022635949318cca90eb1ba43728ccd19ae2d6c6348a5310ea498a787c38d1e1e151493186771a4f)))) (q (q (ReplayFast.packedGroup 6 0x15842af8b2c82eb05d4939538585d60bb401a53838112021c0d84efb9df612125ccc69f0d422e621f1c3e300694e061fa937f87a611829bec6930d9a0bac2d2868ea6f715549bcc38f26ef1a4c36686d8a6eb31ac9b9c44708d94dc630788b0a6df0ec4172813b06854dae2fb85f326d31294212526181a2075493053678d262e92512c3b111761ae41aa8a248c2f185c4585365868a315a9b1c3e10b8d4d861e98464a6bf1f543ee535b8d361a845de535580a6029a9a9c1390a2140c635e826e968f40c45a3535183be065a977c6cd25dd4d1e048910ca68b1964330533d99521b9c65d53378d6e16ac34753338ace157c64a53138d6a1482988c20106fd390e93986811c8549ce9178381057609ea013d273004e35a4982c6950aa6251a977c2e512394af6345837ea4e7009c34a8547128d498e1a382f49f431ddc3fc82fb1f4216f292bc3e9186d4436169810d068e495c0cd50df87d230fa85fc6e513e1429e1f48c2aa103169410385c8a037167c30685c69fbb1ad434742d985b20052620cc4123053e861f2810909d529866678a61198d3e662a384c31e7701746f9c05909d5009e6f9802707121b3485342178c3e0d841254027804e085c4258f449e533e643fe4edd8a22147a511c7bf1016222c51184729c8718542f84ac38dd2330a23cc11109ad009e10b884b004e1a4423c86cd1be62e9456186d7214d2e96366901a804f085c7218479042e009c42586cd147e0e3c55f8d690aae1b6424a921717c200cc00f8219174a27a46b081ff1bce0fac71ecc3f18ab1b9c6144ba58dca1ba46618c2b158e07fc1f58de6957f3a2495e4aa580ba100a457c3ed1fb9156611788ae88f3085c721847884df4c4c372826e88f3062c10b86cd071211e44258db1214e1562425c4af1ad111e610b8479004e062c4258113157e1b943738ad319aa332c257846308ca2a946334abf88f2085c013884b0226062c66b8ad519c21ba466684af08c611946348aa5818600c400f83d307da024405681251ef111e610b8e431be6009c2578e3d154a11e41c486cd214e1b9c4f48d6103fe315465e44799be6009c2578e3d154a11e455f8ba49d6b29ec0978ab49c7b2a9410b80271ad212bc71e8e43a63a3bea71ec6e90dca330c56381ff197a0fac6154027842e009c6b44abf87121b3423c8db11c8630fc0ff83eb19792a963668aa51be60e2423c8abe9c3312f408784d69be7085c6b44aa5842e2a946b4c49508c5358e12a8e229a870d1c17c4d2787da222c3fe87ff0f9a1df40889272900f201c3d34cbf89761bca65ec113258a460a63cd0810ff931d6087819a87532c6c3728b18842f085c1d48549095e1b3486f8f4498af0b4c17a4c419f2e0bf210bc3a90a92085c601c693128d2e3e35b833e8b1b1adc93142178752152410b858d095e2b0e8468a3f8dd63e8210bc3a90a92085c51f908d19c21b9c2578cca947f1b9437484af19992896100896e842f085c1d48ac30a92289451f8b8f180607fc2578549211a044c62086e717560b4c17d87790ff6460c62ac3eb185131065df82d305f61de43fd918307d630fa601c4af174b42344f44b8f822611045c781ff128e22ec1d8867104aa0804711896f101e0d1485f4b8f943612bc4f44a3f8a92423451f4b13a21a475a51fc4af1ac1289608986e50dd22c4c51f8113171e1de43fd8a25095e30aa5c7cf35095e2eb251fc59b0dd21b945c781ff147e1ddc3fc82fd0d7e16ea51fc441101e28fa5c7c4af158d2c4e2578cc295872a942a486cd07122afe6d884af25792a9637286e9095e2d2a51fce2304aa22ea512c6051211288e1448e2294371acc30f92ee90eb11cc44685bc8df71904512877887530ea455f86cd0df621d451586e50dce28a462b8a2290eb1bec43a8c8b0d9a1b943738c89071236c42a28c7890eb3ca437d83a923ba085c3668441143628fc43a86e711760e24561859b154a07fc5898091174a36c42a28535171e48bc169868118061ef42384c038eee1fe417a85bb068a17f43634ba58d9a0e2455286e71626024445d8abf172a3d1416985450db22e9431286db1a8637cc5d4c055015d2e96407877716434cbc17a4b13988a31546204aa5954e31545524ac39902315463a48758df6110410b91dd0752286c51f8c471552320c04881ff18220fa443a9182947f2cac59486e70d222c4c5904a1b8d9a1af47a286e511760e242a28b2b1552320c5cb86d90b3607fc16986a1069219e4338867505ea0dfc3bc8773073a1fec405877f063216ec312821b0ba619042fd8c868df70ea455f86fb1436294c3728a510d221b9c5898a3e94373ca410b83a9157e1bec56186cd08822e945d483891436300c0ff83ed112a222a601cd6318aa291a50dca1b18aa28725d4c6cd13aa275c3738c5713a12e9655f86e51176275c50f8a49140207fc169834910cb21944454b8185a60d2417a4ac393e21b3437289ef0dce315c4f34abf8a960e3c75a46fb9e52085c1d486fb1702044c366844118062afc5618091174a1b9c45d8389197a07fc1f68edd08e615143de8ba90eee35a265eccd518aa32fa5d2c11317492b0e3668ad515a61b9c5618c57871231562a28db0957f315c55f8c669807044c3728c69174b335c45d83ed1c312e065ad86e50dce2d645a38abf8d222c4a37dcf290df527a656b86e71589) (q (ReplayFast.packedGroup 6 0x1fec47f8c2a97332894372859b062a027c65f8e8717322b1a743d3ad11764b7c12a815f192e4ecc98284bf18b6111c74392009733046c0ff8a250b360c5404f8cbf275a2e643728c9727662eb425f92e2944b166c04f8cbf0aaa046c18a93ad071e2b1465481ff22c61304667930518b2111c8d18fa105a628945d551a38fba203c315862504aa1b6c8f3922ea2c7046c18a93ad158a07fc04f8cbf1952166c64a84bf22c62eac3568c7ca2c70c549d6809f197e32a464a84bf11764b7c12a815f199e4ccc982852f18b21f7c22391a298fb0b4c337877d24c5288e262936a86831ad434781758b520d0204fd3ad04de166c4b7811b062a05d49d6838f013e1b947a293b318fa2b1c5d284bd03fe19c45118a25175a20be350882e944725bc64b869f25c62eb445d92df0402288a04fc59b12de046c18a93ad02f2027c96f9261173212e43728f45105e2eb2108c5ab045217da08dc11b0dca084265fc09f197d08468b1831504222d2a8b1c315071e2d2c34b8ba527be31f286fc1fd247143261f784ea82370c549d6838f12de046c5a443158dd20c52511c17126dd0c5651193ad12de0c545128f0f8dce1a545df8b5d19c22b5c16983470b3607fc17a87790ff62e942de90df18d539fe3fc877705fa0bd4084866b278613aa18ac38f062a349e1d89324862b1b9c69393ad144605d41c7831516ba057c65393390fba338425f859b27962efa18ac525103e0e04917857f194e2d746708ad7177e0ed4100855d097e166c0ff82d30d5a05048b1866f21921df418a82f49a4f4eb4693933d013f0e3c9c48179103e49cc9178201013d349e37393ad12de32ec65fc4c324c1288e5118211871e046e08d835b0611081610282110069288e374896fa75a1f046b093ad071e25bc5118d27199e332c5628b490b3607fc65f868d0cf21a2c17582e517562e9473f8c59271e222c0bc854b0a821fd422091dd1012298431286411c8532fe9d68d27158a288c5a481ff1996166c667896f071e05d465f938f1cfe2eac96f815f02e24f6c45d8201275139fe16986a70cde2c863be8b20997f4eb456281ff1996166c4cb8ccf071e05e473f92df245e207c9398c591756080404f888b05a61a9c64a8cbf0fe9349e9d68d2713d109ce0478472813f0e3c0bc922f03f200cc1c083b50a962aac264857b0a8209cc04f84609a4f25bc51193ad1e1e19e455f826f03fe2e9469389889e1f25bc51193ad02ea2afc13786e703fe487499e938d177e4b7c0af93d713124ed478753d7a5be05c445d8201174a4ea63388a2526dd4e369d6921d267a288c55f924f12dd48761c781790a9649cc00e93a91cff0e3c0bc922f24e607e41008381076a207c9c4809f174a09cc33b8e7f24c1288e9d6896f071e1a5c13789e90b364f5c5d28c5907da4f7c9d98447271a057c511921ca7bf1a5c9d253d785be4eb4137869712de0e3c37393d719762e949eecd6318d54f6e5d28c59243a4ed69da888a86730b7c0ba838f06714f661f68c7911154f5e16f838f02f2207c91c496fa75a3d1219cc8bb07620d3c100896f0d720ce2511c7dd0fbe1fe4511538d85be4e3c665922f103e0954185862b0212203c3e4938c8f3b1e743854045808a4e2a417c2d306921bcc80e85b5105e0bd42db86c0a5c70b4c1a492e28dfb1ab437e5397a72e1dca6cccd9905f54f56957888aa7a707fc1f6888b279e1ff29e8cf9723054f3e3e688a698fb31f46665145a28a460a716ce2d08d93ca6794888aa623226c26d42f982220be24b7c2e5262225ba63eccab18b6358c63e4175871e00bc0ba53cd85a60d1c08882f6a7970b4c3568804a793057c0d653c78f5a1ff29e2c3eb188d4f0e1f285bca717166c313472d83fe0a3c39682fca4c3152c0bc838f1cd21504930938aa7831d9c3ff53bf83fe21a29dec7750e494eee4c38624a49f0b4c1a3924ea77318044db53b783fe315a6b1c44707da229c85687cb02be202c6b1922ea76b49943fa47c1a75a1f0416f9282a76732ac372933ca6f300740179378a4bf0b4c25e925ea7630f9c83853af835a06bc0298122a75b0e3c92c53ab822241c29d4d0d9035d4e9e0618586a74b152c4a353a381a612da9d0c10102794d7e9af91faa73f132c3475397a4ca14ba9bdc6c70d6214729bcc12303594dd625f855d24994d9e3518c169627044458947c18f82152c9bc5243893e118263dc3e724851f0655f9367272e1f04374933d18f612f437386e904de30fc1f393752736135263dc6e913111f069cb936718f64dec3e0938f1952332c62c8c2907ce111c26a93918f961efc23647c18dca32ac25e86e504de2eb49c882d30d420d2445387c50f9e1bcc3be859d05ea1f04664539d90621b029cdc7bf0f9531ee55f936727364dec63d826f267a262496f84bd02be48043ee87c908f1487662c938f195248046654f0fa43a387c635844719c131ee7878c7aa7374d9c96f815f272e1b9413786e919564e4462d844721590f061c783c0a733007401983fea72f4dec7a2539580a20932897c6930b3e44ba90ec4bd24394e4e30d82150b994e4662d83e718554e3e65484bd18f54e3626d8c7aa4c30314930538b893e161a139c02503f609cc06b5389811200ac93953878d361a8434e8bb886734b7c1d8817102760ce2596cb591632111c59f455f8abe2d042ae8b368abf) (ReplayFast.packedGroup 6 0x4bb431c919f99f2264a8b7d2ed25a945a6044808b245d3eee7dd916f050e45a28b2d19f22ca0a2c7e353cb811a4f2a9f6c1d50701243e36590df121d4fae5f393210c961e8a9f4c4990b0d4f9e23085a3110d264e2fa899319e9243e264890ea6631b6499881aea7cb1d7429f53e3a63a11829f0c25d06cd4e8e05f93a2a7bf429486a8660a7bb072c09d53db80ba171a9ebc60d111134769488d1d050e1ee29e9c1ef04fd4f460e580fd027132460e6927e89ab324426a8ca2a79f06bc0d98e0d26414f2e1e98034a7870f4c24a845ea78311942d183d30b954b5696a8e72a76b4d6c16192a8a5ab16848b1801d00664b529d7d31d08bd4eb614d83c327530aec140538fa402299a325c6c91c9e192a9c6c33f0676074409d53898d1215024b7c83b12dd4dbe25790d8a6b70b0c32e530f8946109a8f3d1e715ad4bb62d08e730c7a07bc8b1522b84ba0a3a0bbc54b09a205dc59092430a812c862a58b210a7a11840bb922a82e705cc29e52e38d6e437c347482d854a20b2939c0f11571498e13f91631ce549862618b20a4970cfc90ec1010d1d480657d825d16b1479e670825d1801468e35c90aea2ff17243458306a2c718f432a827885c30b841718034a1bf0b9c86f4d5d80ae35728a2c4c91641437e1748034a14f3b642788f5aa14b12dc24d86609e5315846484f0f98b6111c6554e8797fa190c5fc4e6982de035a721c6b9099a0ba43474d638d761a3a65fc05b07fe048c16e882a86730ce400486e5126d32562a88db081f303e407d868e98fb1b2436c47c18d361f02636c2e906752e662ab84849643152c29d4abd85aa0b4c5b1471783d61c5a555c09d035d1a7634e8ca094c3154436c479787661e5a512c6c90341267e1cd809d053d264e35a85f2930f1b9437fc34b15d905c6366809f0aa205c434a838f0db112a635684bf088e159c37f84a891ff166c47f498182f215024b7c6a3193d24ce56781ff16a922ee25684b522fd22662cd86248b6b0944323824a89ab111c6254339801224ca0b8c96f13020ce426a8171133e4d6c3728b5b15aa2ef465c81ff05a60d2425e85b48673027c45d82ed067112a62b384a889ab027c0b886e509aa0b4433c82ed05be0b945d28339130e226453d8ba315da4f4c5c44899932612f437e889889ab05c4372896f130222ec4c38a2514f62e8c57681ff09aa0fac5bd4a25813e0e3c4c98d63097a1bf44ddc4af1635264e55e8b4103fe0d24169827307d6308a4c3cb2b172e2aa41a482d3277e18146084981871e1f2a44cc4bd0b362bb444c8b1a92df0e3c69348bb82f2261a44cc6a1214916d617a877b0b6a4f3a37ec59b105d12a625f924a82e3027c1c7817105a219e417682df05ca4eb45d284a906721bf444c8ad318ce32dc0ff83ed114e2c843e748998b36226425e84b109aa40740ff8ad70d4e29e2258c3ed0961226655d8c5103fe0fb499782728dfb2c645ac8aeb167e2d741f6859b097a1a9c80e44a9813e15441c78aa71912311459481ff0b360ce46388447181e0fa423e887502124c3a19cc551071e05e49d74171813e0e3c9c4833909521bf44dd81708dfb1bf419c889909520e3c45d8d631542301c1f584d503fa07fc91c8b1891770e3c19c84a9013e13d49c4898102e312b425a88bb130e05c406b83b3078522ee2a886cd24451f2e1ad83c68dfb0ce444c84a9013e13d45538c89188a31c42238c0f07d211b43de87f9230607f40ff9239165113d62ba8aaa89ab451445344a98a2e027a19cc09f0aa20e3c44c93ad0dfa22ec19c8ca318ce338465b84bb07da159c26a87c524ca14bc0af92df09ea2eea19cc38f13260ce44c3815f0952358c1f68abb192225bc59f44a998a2312c58c84a90ace14bc3ee87c923ad0ce604f8551071e0ce45128d6307da324425d84d50f961fec86f888a944b31446258b870ace13d24c9d3dd1975261e04f8551071e4de493948bb813e0e3c2a88179130d1bf644c93ad18da32346448c451326057c0bc8c710952159c22392010fbe202c711825511761bf45ca4993813e15441c78987903e49cc91c937892df12ec0ff8f28913312bc04f44f589761ab409786fd09ea057c3e981ad0f8e2262432d3c105211f0635286a7173914c625f86fc89630fac60344a9897a12fc6364315896212a406b411b930e480204fc09f0f82046c9d68cc10dca330a175c34d06962b9208dc6e9013e4eb43e08d60813f4eb4137811b10ca0c5404f82e505a228943728ac7175a4c140ff834918b6429c139d3d105e9046e43285550b360c5404f82e505be0b4434693ad071e2b144cb899316922eac0ff8fa10f7a1f744078ccf0d4e4c1463e8c59023632a425f8447192a189453086410db60bac29884eb02be0f9413981b082370c549d6809f05be2d2434688650aaa2b14168859b03fe3e844078993132e0e3c0bc8e6924c215042bd844102361894530864105d52196512896f062a027c172867905a24eb43728f45158e2eb45d281ff0692219462d4a25813e0b7c9d68abe88fb07fc9769182862b1ba404f82e505be4eb4787896e85d70bb4175868b071e046401a84211c860de41e1411b8aaa13ac0d8847d1e29027e04f93ad04dd027e04f8cbf0aaa046c18a93ad0b3628943728b9909824ecc563834d260a07fc73f8c5b101e111c315825511762eb416982f50ef2))) (q (ReplayFast.packedGroup 6 0x389e28993dd053213a42c5823d1c4e3acc0a490089c4f407c4cc8e27091e3aec0a490109c4f0aa403381bb01ba01fc38f84671c4d1c7e03381bb058a1fa40a48ebb1d5613c418b856d0e3e14949a1501f91423ada80cc18f0326023c8158ea52202409c0de848f00c210cc816945d203e119c1219018a8bb0aa480f545b81e61c52a2cc4e9032619342a686950e9e146491684af28b61b94a2c537f892a4dfaa2dca930122301aa2cca9501223022a2bc1812897006ca2552d985b60da2810d45725b24f748105457868a055496c93dd1d4951560e78180a8a7074c09f545182a24b624ccc99928363aba7fdcffb02923a9296cc8cd25b1513e198832707893e7604180811f39273e0f48285139d51367b98f6d059a3dc275aceb501222e240978c4ca89700c4200482b806600c4177882aa893050c0a58f748bbf020c15285dea88f0e6c64a54458b3e183c2e453dd81fa4f7291bc04d246d510e0268122a88304fc09e80bf108950fe24e83d9085950f670b8419001b0034a1dc013107d50e61e99242a86f124c327543187260efa941d31704912a7e22c8e10953b03d409e4a9b83a204fa54cc1131b952a261aa825086bf0d7c53ed4311541296e0718a7d00ed274616983491625136602e821886bf0d84551835f152e146454d435f8bfa1b1c3588a990d5e2a7c3598a6d0d3219f41af8a5b09762a2409781110c02104454e84f70b8e1f4c1f284d886bf17f49418aa113a22a741af86c70d5e2a7c3008a8893a30d7c10989d0a50717f4a1b8a9f0bfe2a7410985c90d164a0aa1bd433153a1814544430b87160c2aa1ac10f09b950ce1099266a8631b945514a9b8dce2a6a6d8c353258127e62d484210bed279e3648db086070c0c4f3839128690c0e18186e51482286c1a389f8a7ef171c8b1847722dd43362d385f29b070d1451dc389078d15ae2b582c4945f1254329863694270ee41e249d1a19a1b1a351c61b0cc113be1c882131b050c0e181861f28650c0e1818439147650dc2778a130c02181451e90e9148113be4e886e514820d84a188253251a4fda21cd2670c3619842e485cd0936168432e90d5058202f41264303a86e50e451f8a3d03fa27441b0861f14361b1c33089f90cfa1ac43208a2f09de28ec10985c713ce0f946ae858305a6284c17a84110ef20c0c7ed87ab050e10e48d3807119e20942277c6a30b3249641c48391140a279c16a83a315d21dcc420877f0de61b8c277831aa87343a4a195437872650d692c8a3ea8630d848749430a8671b945205431a5e633c4125542f869e49da6c1c34f1b05509e2cd87fb1016509c2dd542d80ba4f2a7ddc25505123eea6e4c0611b9150ae04582b901ad50a624483cf082d03c607881b702d109f613e827903f218da91cc0e9092a11ec054801f08bd26660a781492009210e2d08638804b01b40348017004a210c124496b8a8e120a4b0c219049924de071807691ab231c37488d491f7169c71b48d592c2231c4cc856112d6235449b8009068a0d1c47d861f2581415e0af8da6926f24842b08936938b1554924496b938a15844b54999918e13f482b40cb819e032c01189470db20e540c048c7918e2662494c14502863c12475c2dd2471231e30f806d00d223ac463835f04a123ae4948345068e4b044755427a71607f412a829aa7f302a41504e2f871a38ba494c009125143ae1c990ea875f07041d74b99814a2e623e5c3910f9526062a5898081df0e34077409781be025a3a5c54527f10986130874aa84b12bc3288460a847016c920811e860f0e5c1058306a84312fca0fc1610a5d50760898de4a8270e5c36c540780b60ffaa02d27d24aa37928bfc09d0541230e02b805b03510e6630d88c30732084c1ad917ea727021c0468484a6df02240468540a6631adc11792d5826a0cfa19ec33d046a0d0a8d1d0df2345482e211865723d129861fc93929187230c2ab861b0d260e5490586d90b8e12049e748c38c361a4c461820f24ce172434185a114c1498635b822f26d5039e07380aa9cd3168c1f985c6964309743a848c38c364204a02941328324cc480d92d507e6501c33086570cb212d49b793e30aaa137c2748593164206cc0d492610112230c734541b829e050c76553318d26186ca098555266150661fd9392a6630e5433093310db212b4364935b078549862c981a924c202244618034a82f1a2c33e833ca827501430d869322de504c80d85c70d0629861ca8a6127bd50561ca8a6092df1a6c4b75413a80e35749208f29281d50462f5868ea81f0e546fc540d897a136a8b7c5a1110e45baa05c61b24ce167c1179409042a3702a03d4070c361a4c998c395214a02fc0749330a8131adc2fb54078c36501436b90a5018202fc1e386450785501634986cd071e377430d869327ea027c2d085c71aba1a4c9fa809f0b42186c443863d0b8e49041c783c30762387479481a8898f130c263927ea807169410485c8a803194432c8280a7ff06cc0d780f722853ca602d812299534ccc7948ca8a73f1a0c36c483b8d724e7a34ec83b0d394ff61bd81a8a7f7195431c428d84ba0a329fcc57512a14fde8bb8fdf051246aa870c8cd1df243847584d1d92ee189a398cbe71a3a1cc29fac6cd071e29829f9c77d10721b029f8c3f3098a13aa9f7c6510c7142be35a90aea5ab1684933860d0ca2) (q (ReplayFast.packedGroup 6 0x64234846b08023b4279bc0df1e6d3c9e0018f269e7b3c7442a4f278bfa3c9a4cbc6e7132d3c9e7938f098d6e3c22793cf1d28620c4a78ec08b01123a52784c22f0bee1a2c19d4003811602241aa80031d2b0e241c149738dda369a1c5c08b01120e2c7f7425b9042096c6da45619d2a3c241458f2684b3158487480891dd2021c74d8259116a21f40c78efe8ac33cf4202836112e510164d38601126909664e489a719ce0324062808d005a0064044899704b21d742c28549252e2514202895707da3d3a12cc0891dd202347ac82590ac226144b684c90a8525ce2fe86c70192031c01589730d6619741198f5d0ba63c7279ec9b5018e00ac2fe8a1b046623cc78e8361018e031404580890d8e3cf4340829706223d1a84ec03300620bba058c55307ea02c473e50838062133c70894550a754146045808d017108262d282091cf90e5e1cb820b053540ae3728b0ea04f0d14812c6d5078d408e10d8248a04319e436a808b010e45a414f8312a03f14a459f501988ea22342df466b8cd60bd2181c3031485405600982209c0f120470350098cea4fea802c6910d2a1a5c6078b0d2007044c50b4a29945204444f74fff845609427d8c6e719bd3eb616a8fa384ba0db27cfc55313cd3d061ad83be9e7f0e241df4eed8d2a0e6c6ee4ee589f633d2771c0f900691136708844d0a753b4e1ce83669b7f00746df4ecf841e17226d5d1a300692d4e22c8daa95ef073c9f6406380c2018a531ca6315ee09745a9406380c6019c7694ea585521d8a073c6950d96151c36c404b8096039a713c05521b1366e1d182db06cd284625f92aa8fcb169c9f742cb8fca0b2c0c890fe93b7155427548198ca237ea408c6d50da606b23f2c19305950016248800481b7036c03b4745857a0a023a1c49708551d0630d8e328e7f0d54117824a8e5f0fa42dc45df8cda13da233c3a5233647bc2eb91f6874b0e948cb85d123390e962ea85d323e10d661ac8191031a3ec21accfa30326440a18ac3151ef50c96812818f20710c5681d818f204d0b2e7d6818d1f3d095e0c981912211078e4d388ab03fe234a00ac4e90029042e0f187450edd03c6017811c8083472413c40158b26137c18a815101ba193416580410b16050c23385190a2601fc2a686950532005476b8ed321c206f4033848f03c61d0439f92a7113e1ebc04980f11d820a0c3ac894728360aa41438ecf1d923874192871e81e33b5c0af80f123320d6200ac5130532137c18a815101ba193416580410b16119c28c807f0d2a4f748cc8015036e078c3a0873f254e227c078872f012a024c12b825900ce1ebc0858f3f0a523d0212ccf590a523d5a12bc4431ebe123c7ab410b85060d8c40882a304b2042c79785291e59042e13c802f23920ca409e401581ba193428993dd062a05442338041011e503c165807f0a9a162c34a8eed1dd23b8c77581bd00ce0f3c0f187430e821cfc44f91b301260a8c141810b002a079412b8ee1128e09e2085d3dd01da042c09e8df125be0d3c77289db074a27c22e0c3550789119e0a783158a26164c18a81b7037a177c9ee902a862b037432682cb011e503c18a84670072162c0f18d9b0e85119e2c985131d76146426f8299141e3adc2788ea327ba3a942ee9199200a284218ac0dd0c9a023ca078513059615342c58695062a4f7428c84df0b2620642ef81e308ce1cfc7518ebb0fca123c27885710dca28c2233c8190072019c9ee80dd00fe078c3a0873f113e024c14184670292404424790151c4e1eba233c06727ba037403f840d08ce1ebc71384f10b82421a713c5c1201120669ee8299203d0c56289829901ba1934047940f0596162c34a8819036e078c39f87e5062a164c2ee90970a32485c84a848b1c4d0c5606e82cb0b161a543268513103206dc0f1873f0fca023ca0783150b26162c2ee8ebb0a32485c2478e271d710c567ff80dd0596162c34a864d0a2620640db81e30e7e1f943a092a70e9e023ca0785930bba146490b814920320c540e89003027603b40b45019836e4044807848f1c4d3ffe16586950c9a144c40c85931ffd400e80184331d7640162948eb8a0074284294909c9fff019c06e82cb0b1606dc0f18741113e1cfc326808f281e01fc2ee8519242e3ffc75d9087213600e424480930f5e0a0c2e04fff80ce03740db81e30e7e01fc24787af1ffe3acc1548eae9fff485c06e81b703c61cfc3f28741113e00e404982830b824214713c529146e1b942b745c185520acc15783c320a2170482f481985321d3c06e807f0b163a948138061086640b42c9902b037a123c0f1873f0f5e3fec18a945d204517061c48cf8862b01ac0e88a9b02760c8c198832d066a0edc014801b0062492c18a85c10801177e0de81b92021119e9ee829901ba05240e68061201a10cc8098e270a7611dc1e9937f103240147ff84670bbe400a80ac1cd27ba018406e807f0292404471385250a7615b423b937f0fd20b1480282a520070aac80186332029389e4a38184859713a4289864d0596062c0c7945b03261a5481083bd12b50b1e14382a5058d1c7e8e48d0285970f142c985130b161934a2c84e9053240649ee818b03260f0c1c983891c4e420c80f81bb01ba01fc03391011d463aec757848f05521ebc38f876919f20b2c7565101886642260a49012a1073acc84184332111) (ReplayFast.packedGroup 6 0x1972165c2cb1109265e0b38252930b27a4372897b8dd22b1a493c38d124d259e4b38289050a3e324b3cf89050e43124b0c50f0d1d05ce2a58172837f12fc0df4945a1b605540a690b8824b014c092493f80b60492498c2b5140524be32890cc924f0e140e6837e923f289c08889ea91f310cc3cd48f58222043c4f848f38d1618c414b485d90ba388246cc5850626035a466c103030121762c9885c90e71954330485d8d6219fc24c92250b0e4e8c0e78a9e90b31a949b3484fa4460e54090482d919a4384a288ea7028e3b0a2c6c88707f914b62608fdc880b497417d438b8aaa4e0a094c0c9018e1972001c7cb000604a437288d88007006405d838b011200a4178852d031604740438405262a04a41a680c50a2604ec870854d1a4a1a549938002880b1014094452d8252021c044852d03524752296c38b05e2021c0148019011234a408e438b85e204a404380290032022409181a90a5a0e2c439860510b90e2e2968129011616343f2838a8b1b14b409486bd0a460bc400c80290246021c04481a9117e163441681290d7a12bc04489310a3e247c3a58447124d20b609486bd01121814291851f134212bc3a5893f088e25ea296c01902521af401685fd0a46147c2578e49203614b22c6c08d010e022469c90288a5b414406480c70cba1982277c55307ea4e4a202c6e90dca26721c5c38b025218142ff892e87171b944d541bf888e4eec2964129837e04a487c43138d960324062808d01124f92094c129005a00a400c802b21d243f2112c289050e411a0dfc129019200b40df8517084906fe2578945248e22ac04581bf0fca26fc094808d010e22d443e8091044a26142238fcd1a7e097448c838b06260d462a689468627234c43e808d010e00a400c8957024a044c7be4225819200b4044874b084906fe094802d003200ac01490fc825306fc189822509de04a420289b486270c4c0df41298bfa04a403881bf06a20c4e1c5808701162164189435186a20c6e1178250837f04a403885fd037e491c18d8129248e06fc1aa80710192031c00c802b0bfa094c10c90510b191e6e01c860b01b617e63cd87088637006401586b7045e476c4b042b1812211d20dfc1290562234c47c82d3018a00a400c8139068e213c43e811d021a372c3b9877f1e7a0e740468087011217e418a8fab254a0c6c69c81bf029220b481942b18bfa0ac22fcc0710bf205140a790a28bf33fec80b42b1818e0314045808925e60ac4710431b8d560c6418d85d50bf1150e9ad8660825304a482885430f670324063858d8cba1a8a2a1c543025217f42cf858c8a8704a482880c911ea150c9ad86a28bef4d2c7ed43159f4a0c522a1c8f5025217f42a187b3062623cc2fb83891156244c48ac235078d150e06380c5011602242a182969227021c04585618ac2244c74982851d2d244e14382891e1523d647a81288bef167c35785f7246a08d436348f5810e022c78e8ef5062523ce11b92668f67021c0458ef4825302ec00c93150251150e340896685631a04158444b803202ec98a43879eda16dc7bc42ad8b0e15142a042258bfa4bca094c22502520ab450d89b4855b089412c8601143624d212cca1b134d089609482590bfa089415685d51c4226d2156c0c7019203140458089055a19741d2868b05630a5c79e42ad818e00ac119808d1e3e022c1588f250ba218ec4d742258cfa1a04063802b046603140458089052e0e1c11283a5055a23d21d2c08d011618f2156c9af138624542ea83a31e31089681b80c7005608cc064808b0c42197411282ad0562175447989b90746244a158cf130c463c92156cf2b0c463d32112c0c7005608cc0468f491daa3c7c1d2831711e504a606380c50116022479381290d021adc14b412988960ac411281291e4e096406380c50116022415686890d16144414b8a1b0b4e02344e48985137e25b42788f5f088e25142578996855b112c158822502523c9c12c80c7018a006401585fd0bee0ab4346832b0a220eec923838b21d2078c10c896d09e23c42156c5fd011617dc79380c7018a0224156444b9e4e112c87490f88897031c062808d011602242fe85450a8219fc344868d0bee0ab61178296844b173c12c808d010e00b400c8225055a3a3476a82b10a4a4a5c22584031da1112e1e78489085e11ac69984188563032406282b0855b3c9c2fe84ff019203140468029011205042c38589066215149c49408844b3c9c046808b011217f41128ee11e5a3b2479785290a850896793808d010e02242fe8ec10a86089474e8e8f0a523a7a112cf2704b203140468029011208947758f5f091e070c09c85cf011a01f418783311e3e0ab479b883c844b17f4793854304b20314014844b088e08940a086b706460cc4a0485a70d8e26fa112c2250a8703140148139011a022435b83230662502434485430d8e2612112c3cf0912173c0628029011213b4112841e889709642e7844b1e4e173c12c80c5005202243d982258f4e4a3c11281388f670f3c24485cf018a00a42fe841f09da05041918e6c844b0c3c19882251dbe14a4790444b879e1224062802908961ecc975841f1d9713b409d4ec184b23b5c76082a51d953b060468ed5079e0224760848f0a52021c746807d1e9e3d1c2254f4f8386123c03387570e3a03747614f47811a3b540438e8d005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d44b043878002348468f83211ef60e1c2448f7c870f12cc25a8db30d1e14342c343218a163c62164c0b3020a07843b78f1e83c3008c014800101b24b92059c0fd1ed207041ce82231ede03fc08280ed004600a401780011f060b2406c80d7092e126424a8f7b1efe3df42eb86e10a5202cc40d87b5286e209c0b4c62104b63dc2059c4991efe12547be852901664ab43f481690ade07847b542c99f0603f47b481c104463dbc0328081020a0c841c392f125d60b2427685011ef6175ca1d841e859303f47b48081020a07041118f6f00ca0e1c95887eb00620eac7bf82c90bae10a47bd42c98dc20414a1b862105910eae1c380311afa3deca2982231ede175c07e8f69010204140e0904e870f03fc07e8493092212347bf8f7b1efa041ca1f432180020c8435a86b7027d0b2607e8f6903820e741118f6f01fe041401782c88643173c7c180fd1ed207041ce82231ede040407f8105005e348468f868f0b4e0b2612d8f711d2603fc07e8031092612447bf8f7b020e33ea12dc281224209ea111d44f020203fc0178d211a3e08cc1118f7b0bce17bc3474223820203fc017823301fa3da40828222849f11441b18ede8447347c690821f1f06124403380811ed63dcc0db92b883cb4b1c95b41058546041478e8f83005e079411186510465088e0f28f7305523ddc1908f6a820b041478e8f82820b126c151802f020a0a04789410580520a8c01181e50062006c6908d1f270a041432e821f8bca5042082c03106c6079415180ed000204042688105099a3d9c5f08f691efa19742e785ed1ef6096c2c48f7e83a73b942688588836b128431791b4816f007c98a4037848e5122000cf7300023a2c7b580e505923dbc15380371f0201940da80bf043e3db40e981e70c9a4c541c385cd003e24ac111876d0ed2274c3d78221016e173c90d8f7a84473dac07282c90f4d087e05f864683a70004745864d05923dbc7b681e7006e00047458f6b01ca0a9c7c080bf1ef210bc7bd9315003e486c2e78930806f3dac1648f6f1ee60a9c07280011d1609147b68f6b05923dbc12394491ece07440e581d3043e3ddc7b48f7f13a60204762848f006e3dea10fc2c91ede07447bb82471eea0c446de40378926122c7c180371ef907967648f6e806f0f641274001806e3e04000865f1f0500de792803705923dbc0da81e51ef61754219943d05663cb47bb41e585923dbc79b8f7f006e06d46908d1f03ca3df404280011f063cb47bb8ec513a6087c7b385011ed64da40aa803114963dd210fc2b3062e20f410f85cf001e0eac8c941e587b20b247b78f370bfa034c0688d211a3e439467a87a50b9e07947bc803f086a01dc38192b3146a3dc4111923b236a13240be872ba3920a02111c5a70c6617ca0f2ccf521ca11dc9d191dd0a26169c2c6403781a6280c7c18f371efe123c2458f7b1efa0f6401b843521ca3de423b9425274500de5018f8301663cdc7bf848f1ef60794381848b1efa0f6403b8037007e3de467a84771c924e8a05bc0b705923dbc2ea848f04463dfc0e981d51ece0c5c7bb41e5a5661cac05b82c91ede38242e78a3504423dc40f2800f056a06d406980d10396074c7b48f7f09163df41ec863305022f841b18d0e9c1338247bf8f3783a60ad2796c1d10569382624590e51ef90b267b582c91d1608eca248f671a3307441e242c9836a0524000815501c23d9c7c18f7503a2072c0e9823d046a3ddc7b48f7f1f023db47b982a9010200f41648f7b0866123c6e442c98bda0b22362c033084d177611c8f6c80033dac50180011f0205547ba85dd047a3dba2eec0d3140600047c081491ece05547ba86c51c123dec07081b500c207447bb82b703963da404082c50fd24ac43f592f113a64bac0e98f7f0dc23464a1b86211e5a13b42ee4f2da02a107a2eecf7f1ed206d406985210a3e162c2ee856f0a523df45f0846307a613140e24e098a02382421285210a3e0f6c795c54d09d534662e785d71a323dea000cf2b1ede000415ad0351ecd000615a81b51ed6038479680009e5701840da8f2b1e3a3d9c0e58f691ed6020407087af0ed23c7a501c491092612347bd8a031efd3cb621984351ef635e47bc4f2b9e4e08eca248f6a9e4f40d47454f2581c63dca78fc2cf1ee53c761558f729e3312942164f139e263dc20a0c1d102813c4e1528f729e230d141e24f0b86ca05b277acf6706623dda69ec2a51a793bae07f921c9dcb07543198ee1855a162276fc62105010c86190833128923d9a76bc6e5266506ee0dd82a90f5d3b4604182af25e13b261538f729d873dd41938f669d8343a429049af81fa4d32403c1d302751e9e9b68f6e8c1326bc2eb87a7251e443a20cc609083114d615e84a10c66118423180330a6a0a04729827a8c13201c3044e9780ca1c7441f875700261142749c08326b1270e0da81bd03723dfc4e18f669cdb013c90c4d3981ca3daa699c47726fd34a632f8f8092634ba411046498c421922000c5d3000224c2692c1c903823dfc29b8f68944f3da4424c1b71ed5002e0de8f6a80030004005884894073b947be48978f4e1c1c44b912a939307446dc49c389fe12642c98586937313fc7bf49af8bae0f2c248841e935739ec6d3410b8376042a4d0c36f0736340a4cec39b013a06ca442c0eb04a50f762f682c1094a439421383dd0c7a) (ReplayFast.packedGroup 6 0x35c69c801305820af41618f6f1ee23ddc7368f6d289a273c130830f062e078609c8f6683a73dec69c80371f0219347bc842f0796074c7c192b70f3e44aa0e9c0371f02074c0758d39000601a4000849b01ae0a8c16082bd1ede3dc49748a3483a703ac01b8f81000601a400085d50ba23dbc7c182c125c900de0e98f67006e3daa0e9c5fd038613b41228d291eda3e0c280864d1ef608fc7bc86091edd070e0098001027506d67bd80130002445a0b6c1c703923bd20b4c14902aa3b0a0b1c0d900ed041e2d085ca820b00040368707258e000c06b82c11ee605a47c141018c661d12059c5d7001b385c006841e8027006c00992191d15004e15a810501da00c46908d1f01fa03fc0808f69010202cc0b180131f060b0c15e82c11ee63ddc7b88f6f1a720d9403281c3020e3dec1908f7f036a3df46da848b1ae1041e05980131f060b047b78107057a3dc40f581051ee608842ea8f8105863ddc68883111eea03f47b483651a72090c4e78f6c820f02cc0098f8305823dbc03280fd1ed20b0c7bb82bd1ee20d940f58f731a72058c06a8081020a03b4018874d13a62adc95392f104d605b42448621020d070e05980131f060b047b782bd1ee207ac7b98d3905863ddc06a80fd1ed2040407f81051a42347c2e785e31ef613343a982208027004c7b941078a4a2f847be4013820e3dec0098f6f01660354018822d0a0210b2083c1071d16018407e8f691a72058c040810509224ac496381699a724ada083c0fd1ed202cc0098f6f057e3ddc15c8f7106ca34e44e782371ed9004e69c81071efe124c0b1806501fa3da4040810525e24bac958928f000205a47bd85d7009220f4009830f083e13b409f41698166035400089ac820f280c69c816301fa3da40408105016603540188001020e3dec2eb883d061e36e20b1c0fd144d041e285842481673dac0e18f7b02c63e0c01880b309263dfc2858cfa816703f47b481b702d2070c7bd80310166173c21340b384463dbc03280fd1ed202040828029004600040b480d701b24ac43f582c5255a041c7be81631f0602cc7bb80ed006220f418783bb06c605b4292864917c1070e0838f7d02c63e0c0148023000205a406b80d901663ddc1118f6f00ca03f47b480810202041407680310bae12447b581b7058a4ac4156883d1c2e20fc95687eb1efe15bc18780130c42107c32785671af605b2083c1631f0612340148023000205a406b80d901663ddc1118f6f00ca03f47b4808101fe041407681d31ef6078409a810707763dfc1b181c31ae236d20f0c1d31ef6058c7c1848d088200a4011800102d2035c06c80b31eee088c7b780fd1ed2040408280ed006210b42e782971dc23dfa0e9c1631f06088c7b785d70591058e0148023000205a406b80d901663ddc1118f6f00ca03f47b48081020203fc08280311a42347c1d58621079e3df422781d3070e1a3c31888f31ee20c3c09a81eb1a221d344e98ab71a624bc413581630501074e0b48d1f1a42000407e80ff020202cc7bb83ab079e3df4014802301ae03647b4810501da0cd40f083bb06c63dcc167876b254e36d47bf850d03a5113e68f8d21000203f407f810101663ddc1d583cf1efa173c2f182c91ef50f3e317863303c21a3a1d5c029004600040b480d701663ddc08080ff0062348468f935b0b9e178c7bd82c91efa12cc23042c98052008c000816901ae03640598f7704463dbc07e8f69020a03b424482971efe2124156c081107a0c3c4e4429780ca02040e1883d058a0c3c95683bb06c636d2140c6210b4e114478c83cf1ef5093e317856e83c30cd414b416983c205a47b88487018602cc7bb82231ede03f47b481050052125c0c484991ef63e0c7bf85d703863a4a0f0cf6b01ca3dca0b4c0fd1ed2212424a80fd1ed20204082848704463dbc03282c5255a1c743ab816901da00bc7be81e105020d8c6da84991efd07867be8f83090e020408280650e3a1d5c95887eb0c4239cc0f085291efe128c6d68f7a83c3121c018801b08a2113c1e6846908023de20b4c48701da00bc25284a709423dec7bf8f7d0a5236d41e7824e8167088c7b7806501fa3da404080ff020a03b4017839d038202cc0f082c9255a0ab424384a5094e128438e8f7b1efe3df43ab85291b6a0f3c1b2816908a10ab616492ad0166078407e8f6903820e741118f6f0102040407f8105005e00046908d1f0756173c2f18f7b099a3dc412d82ad0c4218cc7bf8f7d091e14a474b44cd83820414076803103d60d947498a3502da12243a685251efa2adc5f0862104d50ab612d86310c661a3c35a82ad0bcd0eae01480230002035c16492ad0166078407e8f6903820e741118f6f020203fc0768031005e0e1c28783ab1efa133412d92271ee2149478543ab806202cc28783211ef6078407e8f69010204140e082231ede019407f81010052008c00080d7070e1c743ab83cf0cba01940008d211a3e188422885250bce1a3c31883aa8bcf14342c4450f8166078407e8f69010204140e082231ede019401880ff020200a4011800101ae0e1c38e875705924ab41ce80ed005e348468f8f7f0bce3df42948db506ca3dc412d86310c421a3c22883cf1ef6143c78c45e79ed213342b7cbe108c2152429e44cd80ca188431983ab8e2e3dc21c3cd211a3e0e1c7bf848f09163dec7be81b59e32)) (q (ReplayFast.packedGroup 6 0x55a311c05b09d2490409145ef8c3217222f3c2d505f5178689890cb02923c5a2eec2490b730afc11945b18ace507a2d4c3a31509163e16d88248adf07fc3fb87750cd616ea29cc1050d122a7a295c5e90c79042e085874881970b0c0ea852b1a2a02240658e25058614ac0ea8d15072a0f1c95d81790c890f8e08c84e907c5032e2958d15072a06cc96180ca8a57152c2a8894e8a1f0a042d89251003a0472286c5990d5219ba226c4c308b21134275450b8b42041408388db00aa0a546a744e78bfe4b5a0c3c181030e073c29d44cd811e259c861828b219d129e047828722c912965838aff07da2c02182c3052285128e48f810f021a2c92210c1130a710d76218835c8837122c8b043cf835e014c0d641b180b201540d8435d84be50a207dc0fb23290d4e313923f06cd0c862b9935b06fd0c5e1c980e6861b3edc23591508613014c84942e38a8e154c18b83cf06a6106c17184471976145464942e38aa60c5c19084e70a8e15341718d69199e077c81e810d0f962d72171c553062e0d4c20d832109ce153428a8c1d05c64bcc30c8613193622b465042e3992e30740ef8b9f05c62cdc086834702ae372c3bc87bf08da11c41f4808f1d6a43ac64d42e38dae0d74184830d0d020b8c363813d048a20b220dcc6b0a2a31321a9c3170642154c2a3854d06a6314c6358c5b097e15740ef8a1b171249343ea87f10b1d0d4e2a68547079e0c5c1a98c23088e30fc25f8c2b0aba47ec3ee87d5249a286c5bd4353879e13b4190854709ca139c2a9854d0dae106c2908421195632d40ef841106a62e8c09793a30e8604fc85d4157821a0d1c0ab93bd1b950d4e65581df0dae0d4c5a0810d089e32bc1f4903886a70d4c93b444f8c324bca210c447097e10842ae8cc90b3a1044354844f0a66057c0b08bf125be2eb409784f70fa61f5c406862b04aa48bc1688822890f3754214444f8d5210443ee87d509ee04bc50d8bac884312fc50887dd0fb61f543f784f31992077c2c7441b8a9a13b476043cf862e0c842a3854d199a32e46708515194a077c2ae84bf0b1e1fbc3f887db0faa4ce4926815f02c22ef496f8bfe862f153435e826f0a8e154c2a683170dd23c3a18bc3210a9a4cec2a9854d062e0eae3748c5a862f1394374854d062e330c80d8cc907561674563809108e21eec40486250c821a8a1d5c54d062e330c1c3c20f08710c86529854d147e154c50f85471472111c2a68a4309ca145450c8a33097e15748fd81e10fba0fa43ea8a49203613cc52743178c0a0fa42cd88950e5d0c466548cce82e715e40b941a3806609e413f82bd03450c2e43285ba859313042629260858b20643f2921f0c690ae632888fa80f7195403d42b587da16e20e2c3f703890ab62d484210be10a5e1a783be850300c400f811c84cf0984510810d163d0986087811113c900360068fd71f7a0a147e7423984ba4592111c395071206020f2c07f054a0a1c94a41e1888e38b450841d385aa07fc7d6825d1362064417d41c78226442c26e41c38d96152434b9412836b09746cd416d8c0a16fa0b4c2710c79041622c863c81670e3c36686951bb901ae1079266807b0484870403781ca074a009c3950785003600691a5051245c2006c28b050e45aa005c47b21b2007c9094007872250ba000c00102d9001616f830a8003070c0068f7300023dbc0e184ed13720a9c247800b000a03640034001806e3a2c009800102d204e2006c5011ef500160b681b5000a270c7b54005802600040b68ecb02da01ac0068489091e3df40028f7e801b3dcc01e8f6f054e34e4003c00d016617546948f82800b126401b8e8b00024b3c00284310b260412002cf73007a3dbc15380371d1634e40028f831a520af42ea8f71146a1d5495987a90e06106c003893682db3d9c01b8f26820b3de423b84b6807b00f415c8f7105823e0c7b98d39006e3a2c0b68f81020a3db41668d3d0c42188c3b68f7d114634cc6ff8f78820b3dcc01e816d1f02041401b8e8b05823e0c69c822d21ca3dec95b8433258e225a082c1ed1ee600dc745803d05723dc41608f8301aa031c03680131efa188c0828dff1ef2017401a83d107ae3dec31f84330ba208b461a416d807a0ae47b882c11f063dcc0b68f7b0bc243940e38f7c82db00f415c8f7101060afc7bb82c11f060a8c7b98d39006e3a2c030849102da07847be8d3307a611dc90b862110861004692805d25623db49a7826683c300f415c8f7105823e0c7b981c79a72188c11c944c82db00f415c8f7105463dcc01b8e8b1ef200fc2188d39006e3a2c11c80771eda1c1c14292c8807b01b400092cf1efa05b401e8f7a82db01b4000849701ae00b40018f810bc2373201ec06d1ee6000401e8f7f093250ac06b8f71000634a47c1862300063e047b88d39059a177201ecf73006e3a2c01e84331a523e0c00582ab1a7200dc74580610a5500f6244808500da3dcc69c80371d1607947c08d291f060aac0b68dc9007a17720b6c013000205b40e381e083cb3dcc69c80371d16000400180d709363e0c0f2889682d305a47b541d385564bc201bcf7301d6191c01b8f8104463e0c001806901d600040e9849701ae3db41308f6f04760afc1e24261806e3e041518d391ed6174c0f382211b22274c142876d1ee21d2415d8f76844700dc7c0800300d203ac00081d3092e) (q (ReplayFast.packedGroup 6 0x2dea32dc6e51865127632d90f7093a37ea2fdc5fb1bf528ce51992429d970244764c16122193b1616a80cd84ba0332761d44b107535f617a88690ef217f44058d7d0cc13b060868a20938b1a544e240cd888e12fc0b080cd0a65033e77686950aaa033a613c6e9184d046e08d929a819f0e3c0674e9782c24e5a749c7f510124e2a745c5970c4d05361409212828f05340a38ebc9cb732440094e599792382440b4e57a4fe3452724c4c10a4138de41584009c5b08bc4328ddc9c4b44f43c54e179b720cfa704ce0916190b2634482c89c1307fc54944e3839a06b2004c00909c520ee004883a986b002461a493f801224fa44ec00911391e4e00487929647002459147d780121f5a4e7c009139d1ed600487b48f0f00243c3452b801214aa1f1c00907c503ee00480fa82eb00240ba434180120d0203dc00900f5381e00492ce9bff0024a164ddd80124b8a6eac0091cb1372600490b69b7b00249e5490f8012243a3cbc0090f2d0b8600482e09177002445d4db98012437a102c009040936d60048e5a9b67002489c4dad80123892205c0090815035e00480d6806b002401a4dab801247fa6d1c551071e068463e81708bf733d42fd4a43980e306c61b8a170d5216645214d9186462a6a616d0e9185935f63208898915f22bc9ce4d7b8f12415c0d64d71897a04442024d3d82260d244e44d398dd22dc2694c11324e227243e283450dda50c41ce8da694cb110440c49419c32043c4a049e7872a155c4f348d982220d1c4e44369873a0da213bc6e9184909d634982750cfe09da13ac009153e05f473884590a9212bc25988d900f609d431d492380122a7c738845906f618ec259840a924309c495e816891ab02bc43b805309d50fe6057887700aa041a13bc00907f241442d0926f04ee142a1fcc38f246109de08283f904ee0dc449f48c7981e12c461846f78bd21a3a176c2ed05be04722f4c0090bd107a68018c0e830b0dec0c2404380860a240f48093263e20a227ec0f502750ce6775813a82ab3b640aa90c0852305340a58f04819f31f404f4025821e299200bc091052100260048345216a1f2c012400986724b4400483610a3a005c37b40098012146428a8921019e231c27e855d124623542a392229a4b151463e4d218a8e3ed268fc52508bd343e05581a89a0b15d44824bffa20a0bda011c39b014a0a8200bc0cf0046005c08f8ffd19292ce62cc8a6483a71fd43ff86ed0ece1df40e940418c6e18f415e804091b312ac25988d882570fd42a9812a96471a4c366937d216d138e34a80f909c61f5a561c6e515852c564a9829a894b129459183e71629157e2af8bff167133360488000997f1b9460e4cb980fe02147d34cb594aa28dc2b38a3086ff0e341bf469b8d3e1a6a41dd1ff09d51e4e41d8daa89131224877848b21e11226247848921e90ebe0e083af06ca1e4c953816a927f1b2c347889d89a2133c01a41e18ace07822e5c89d127e172a652c169094238da650c4e90241325e10787409927429c7b24c4d80ee036c01d8000988709c414f433b99f2393c19d4c35811634123ccc0810f310de60e68379119930166028c4307d631725ffcb4b0ace2cba5f0d2790d812d6e34a8da296b30e241bf4343900e0d0a5a3c027109101a6034804d1dc508961128000967b0d345344b3394f20d1c5334b27835206cc2a58c90962f020c15292f09617020c03f8fca95f30d6c8584a6587da31e415a4a43822612ec1f6931094670a0478a4a298e5e1664957472f8c0216643974a278c021ff43d691f883f716bc0fd4635841e186c3a086610736083c30d8961280618d2444c615111128869f98de49407025c96992fc93f3083c2e68661280638cc31ac8270c6923d647a8a2b021a2caa4f6c0290239273e101820d006927268859270938728a4087810d165126e68208929218126b6a2584ea85670acc157917a92d333c411982c110852586107885092a30f9c0e3493789fe378c4a8472b8d0219e4343868d0e5524c60c385408d371a8434d8b9e92571f043568bbe923f32a465d42e38aaa0b8a296c6950a59115622a9082858f037c1634177805e05da47dc39522fd23ce2449322890f19d424342ad8d6a0ab244bc55321911cc694c8730912b1b24a2340db8072036a432c6b513f101b6036942a8d3b1af434e48498a8e395a41fc07f1f3920f60e592a0904f03a47034825a48232fa411c657284905de00d817690371b449e747f18d9a4faa325c6cd0c951a7634d869c8fdf0b9c99b47eb8c42009a3f4c3d107b613aa3ebc05924e91ed60e691388f4f14dc913477183921b843b844878cfa1a2c34184868f3f0f44200478787ea39a42e386890b4a276c33391bc8b6316c45a3476f83de1d123abc6af23b608d491a475585b64852335c109279116c62d8931b16b21a441c486cd12b516c65ad875526362d6457c851913da4c6c5ac84af162e2c2c5938121021e0f9c26e87c524ca16c428b8b328b6327b425d866b0a8a16c459e466b895e2c5c33589ed26362d64348922d14ca024437c80008eab4c6c5ac8753872a496238bd40b20351c1e34a89688cd727b436686cb0f0e2be40b08b3c8c9f0fd480d410b81ca042a324c5bb1f2e179a322d1ad1fc20a1c8e3463f81fe0bba31ac2a1053a0e343a2462f8c363b3a266c4cd12ce3e2a312c1df025e) (ReplayFast.packedGroup 6 0x17434984af07fe219441582370ca5082e37286e9175907a6a0e8113254500160f480050dca1f2c10f41e98416001400386bd0c0a0e443728805183a30f45bd81e909761bf4587420b8f96082c00286e5043f001c64d880512e627445d9420b8f96181437288051e1e2c3a07dc6e716e1001641186971e9a0e4c00185fd04160e5c1509317049a08a44a9933f05be001402980fb043e1982411c0070dca20144b9834d0222330c00386bd000617f43028391187a2dec2cd86610cae1964374882f104612f425a8c2301ae05f43a54f4d8f96001c372880512e60d340888f0f19872ecc61982d30dd20bdc661877b0f9a4b9c25783e718c13c3e0888605187a2a540ff86e927b23c3c615480781ea201a7a4c6930b86339a7a3c39b26813d0600181309e7f03e408f4f3d80aa01640d94e438b3e476c1e8936a98ab0fd42e343f1842a081c01a431f80360fec1f885fd1cd21a4c00185c70d121a0c33e8c5481db0c7c6e8400781da001c35185c105860ee419f46538e624c822b2c6930d921684721412b8ca642aa076c00701da04ac2fe83550d4642d421c90a5093603ac2e090d5078e159412885a11a92237c8b7832b066635f48554ce789be1a3a2c3c0f5023a01641f8457f8b0e4f8c4244507a4d20a7a1f8c0030bfa17342e483fb1ba90b1600185fd006a3754118c3f10b8d04ae07686bd000e0e6400185fd0a46148473483f5025617342e38d491b9a016467f8dd5215204d435c833d0d4643542054131896612ac06b40ed800e1af480d926700ba167c35b85cf061e000c2fe8f3d1e7e3d04734936b1b7208c411b8d7d0a0e00d4162857f26c24c649908ceb01da33b4212833119ce04c43ac4f418e2e3cfe80d859f0bfa0fc49304f3da036499c02e859f0d6e1a4c00185fd0846148c73484c11bba4c841dc8e5901d603a43984da38d9a368a037c60500dd3cde2a286d89a4f0e246934007800e3c6678c8f2d8dca334a19fc0030bfa198424d833e9e4f006c0554f258dca3c7e3748cc89e3b1af428f4cd39866180c6694f198bfe1814789c6e518713c2e4b5849f1d2d09f613e863a9deb3484a2b896a9d2f130c2a385f1926203dc2a044238cae108c2f84e59800617f49a280d695972924565809118c1382605f80c30b0937ee05f93a69afb1a5436584c30d1d1c9602684ea8a0f1a546d58ddc867f12d406b40078d6e000c2fe822f0e4a21941aa8007216a092c18d804f1b720cfc283929d204a3672283c6890a0e502262ac7d709d5299602e93948e4b08bc35b85fd06aa42d439f831b009e1c94521c7cb043125ce587860516a1208e661860518552016608860519050e8626183a08e4b00bc173938c8bf7075406b45f39d2e37922b2c3b11e7d156634485f2880b08c4a0443a18d2a1b2c7cc8d9c840b0ec41aa8558800f0b74003820501ea0cfa1adc3b901ad0c6625d81130809081610288ea860f132c1a041e985be0d6c1834173872230fc5bc817318aa285c5e482db187e0e8c3538c3103d20c6461083170a262a4c60d812f07422c341a391fd276d0e865e481e9142e0c6461086cb0a9a488a18cc2db074605842898c1b0ace12fc93541e9942e0b6c1d18c0f074230842b28b0d03d20c645498e0905f61dcc376930b0ea2057c12a825d0e9630ec29c87e514850c6618c850d868a42d218cc3a1184215141c986cb0db219d433886770aca2c3416d83a30d4e2a643b9877d10821dfc376831926161d4410d815f04aa1d2c29e85410356306c2ad844103fa12ec28686e31afa30dc32085fb187515961d08c210a8a1b2c91143a185b61a9c0b084bd26161e2c3c788050fc216642cd83a11c3d05ce1c88c3f02e631521d0cc3714ca30ea0b9c39507222de45e48c3f074630c449a855121620d1457c8b0d02e630841d0869518fa30ec009856515264edc12e914e8b1f1bb43a845658d2a31f477693352512076c94c83cf262a102c0528d69103905ce61f8bc921622be4586834516f20e8c0b98a931cb24edc0af87730e961dfc3aa8c1a82e71b2c5e490b115f22c341a28b7905b6233c0d0867702e60eec16182bb0cc206ac80485fd03fa21a461d43a18722303c5e490b115f22c341a28c2113920e4457c839f82222c321c8cef50dca37ec4b98bcb1e164cec5e58f13073a0e841cf854d17960b6c50c8c330d42144c60e812f0aca308c26183170b1e1c943c08831063a1b0410d85fd0bfe30e41c88b0f021a0564038824d1f320864330802f0066208c498458f8eea384c1c88b0e8acb04bc16d86a102c212fc29885650b1e1e043e98831063a13dc36085d5287a0e440ee8157161d163e16d87890fb6163c1b685330b2e166c12a84410c7a30f2789ca191e262f2a0cbc197002a066a789c2db0a26307490a87810eea384c3e58b0e9e174cec6198a1918223c2c1ce8391161e3c4c0e3439187223d02785ca191822147c78592d90f16043c3e484dd1e270fb4787c4af18113c2e0af81610e96308a4b9c9731deb1b941a58b7a92e725cc775c6e5267525ce4b98dfb0dca2f2c009839d072a154457c8b0f1af6144c60e4d7b85b604bc90a92050f0204246bd49739bf61b944b94ee584aa06aa4b9cbcb182225cc771c39d002525ce16d8af9161e274446c8111183a308c17b874b0ee6057c4b94ee1873602942ab81ae9dbf1b9c6124dfb8dca)))) (q (q (ReplayFast.packedGroup 6 0x1b3c40d42318b4608c244bc08119711316262889687c713841f1496186ae0efa0f2c0df03c91d5e1c993ac889b183c3ab435d807e0d721f0c549089906ee07281ba849f0f84127471fa5221c7a4a8c08f1f751e1e2778786922b1a84169927b0d8123be74b846101a6049c78548cd8e8a17d243bd3170541212e0698ef4905f0e8c3aa45df825e177c90a47718aa2503c07b8d148aff0b6c7d14211800617f433f82111b55033e36680ce8aef0a9c52d405f8736028c02f409b8136017a2b9c17d0ab214fc3468af68ab305f42a04493962a0932101c01d04064fe21cbc99704a10e4625e92aa86bf094c128816705821982190c693249109de2fa91dd0a7619fc2ac4213818202fc1dd801283d3124c3b8406f8cd216f2002c7cb000a07a4815400580de0e64002406f8bfa084c4fc821303d20d7c037421383d21b9413b8213152909de37281e91431084e1098277064201bc0f483910dca02441cb882318463b245e54397872e057c88643918dca07a4604432183d23baa13bc1e9042601bc00285fd1cd21a54003800316ee29ac4f98b6b2832420404880af006a09dc2a6810d000203dc1cb8b6f08ca111c7d38d4102c21b641c48b5e84ef001c0f48d38842707a42578eea800b00142ff884a800b001478981e9800a07a4301857e83d315dc2fe821313f207a2109c00503d2084c13b860306421b9466e4321800a0c843728a4e864312bc00283490dca2b4463280911c26208c21c877917f607f4382922a84ef180c00386e5177107a600286051e5901be03781e904ee3bac1cd8005000e1af42fe839907224fd433c8661095a0c8213bc06f03d217f413b89f9000a001c35e85fd07220e34257866121aa12b42b985078a0e0a6a13bc1e900de00142fe8c270bfe27e413b47db822641c2037c1e9000a01bc3ed80050bfa1984256935b00251f6e3018605105e1f6c31a8c7e905f180c302863516991f6e3ed86358c6a2584107882705411f6e3018605000e2ebc1a482d30fb501be4178399000a01ba417c00500de07a42fe89f883d307a4411882e90970014796482f9dd6084c0f4882380060e2425a84ad100b1e5c1e147db8c061814522811320e212bc35fc3e71809084e30180051e4907a60f48007000a17f410985b11612296456d8aef04ba167416d86610c820d4c1d18b0e8427084c00386bd03d20e641c8421383d2084c3728c10842707a410984af0df21b9454a8a191812044c048821e83d307a430180050aff1b945ab41e983d215de00286e50732108e3028cd283d3001410984230c0618142fe81e90dca321a0f4c6e505a60d242578577095a4f9c2bf8a4f0692071c0f48d3d07ce313c6ec8c488aff281c5e78113276115de5228bf312a23172211c603000e2d945c889fd05aa044c2578b8507ce1afc83842139dd60014109839900dd084e301800504261ba45a24213800a01bc30180070bfa084c1a486a30c821ba463b8cc517d62b0451e825d038e044c79a83e50ef2171c4058e8a84271ba45d3406f8dd201ba002c21300d60012210c42121490d7e00386bd07220e3436687071dd5084e0029433000a0d7c21140058426108c00280070d7a0e441a8c69506a1108e1098eea858b167c62a4213842601ac10982c50c0a00142a68695000617f418b8661245a195c25a884b1cb24c842059299039a4c5c40e86e5195d1086074829e858b0b14035821384261084a19835fa4ce001434a854d128e4f4c80d83990bfa167c62a887703fa001c28986610c82195c32c9381084615dc37286bf06be294c50f89f113ae282c51c8c5704ba23bc3bc435f86be16c45a08afd163629a4223857d84ba02447e6435f87ca315c3bc87730f7e1bb41af8475002a3ad40ab435f86be31a46298bd302c23eb22bbc5fd0b3e315400386e5173e2bb45d18b691712280453d8ec51779108e2a684c3072e14ec0e7833e84271084002901b0d2a084c2728946842715fc2109267042617f4002859f18aa406c35e83990dca108c3308657270215dc3ed44238d7a0e642fe80050b3e3154372901b0d6a108c9c0857d0fb71ba49d986eb157e316c5638ecb17e115f626085470a7615046be857d119915fe003820a8aef130c2a3853b0a82073c2bf442188422be42108395000a155435f86e50c0a001c16289731766335c16984af002631841ce8513193648546bd878117ee1dd43ed82f7021206b494f815f250a32ba210c7cb0d7e1b943028005000e0b144b98a491766335c2578c611596384c886877902be1efc1cb8caf088e11c21cbc54d098625ac2a0857714650b163028ac2843f048400041e187ce1082002c00500d60014933901b00ba1af434985fd03c20e244a3847f07fe0f1c11a88650a3d0786002901b000e499c1cb8d3304260f941cc821f058a201425781e10dca2cac6378c8b14562aa45eb8c73188e0b4c06641e1971a2df45cb8b9303c22e2a402c6bd1e890b16351865924ce17f4840901b00ba1af40018399113a0b1492086fd0a35087e002901b0d7a0e644138007043e3d121cbc3971e391bf62a28930858b17f48408003058a3d0444e817b1c210e5e2fe80050b3e1ad4933901b00ba000c34983970d9a0e248408dc9122a21921cbc00524ce406c1f28399000e084c413821f0d7a1b9437486bf157e1bac0e38bf0843f17f435a92672036) (q (ReplayFast.packedGroup 6 0x23fc320938707261b048e788310f121dd43fb883504aa1f2c3728ef71df6509c3a892210e0e23d44958271177a294c54c8c8a9257372c5b448ff8726491c25a84ad2472080c2ca83c303b61e5c9938e3b2751127e21c849f0aef17f400286610ca23c62211c6bd084630e224fc49f248e06ac98393170aee1854330824d096a12b432889530f2e233a24fc439101a185449586510dca1f2c2a287350986144c37c86fd14661a6c1c4849f0d820f0c2a0883106f61fdc3ba800d1dee2a8c54a88ff15a91cd621c812111ea1cd41fe904d21222b2c0ff8c11163528ce5a386fc92571c644064275a0a209d241dc6c9107522762a5889c88ab130c22a44a189da24aa127c4a1049d213e36b884e8d5b197c9fb45df8d5a177a24fc49f14650106364804087c704541f14307805a0c1a2c3c58702411c3e3e58d9c84eb1b2413a41e9856e07a2133c18b04cd15de9c386c110621dd440681ab19e24c1c387839305061f2c21c831718ca04841fe86e51dee23d46728d5b1aca355c01f8c11278a15da568c7f715a1203621c8f0c8c5318a453d89d712e629a2314c80d0ade003458d8b410b6209543144f0d8f963c34787d3871e171b0441887f70dca2b4677c856f15a23c2c54a4f0da70e1b0441887750dca3bda785c72f15453bee3e58ef996ae1f2c58d872f161d3bde5248b5112e62eca77ac6e516353bae37288f4992306cc07b8c9088bf05a4652845e8dfb153426188ef0dfa3a4a765c6951d953b6609e81d69d971b245e74e919d22320a63fcf9725ed2b2e53d8aa318fe2aa239acbb31906292456586a10d8220c43e3873512be326a608c3ed07d23042764cf0d086245d2762c9f101222c6a3b8c8e30f2e1dc275ac089011a14fa673c1452175210e1fd83f31b72339a41dd051020e159441d412b8b4218f409588429a0b1ae42a289371a09098626e88a704c12aae3448aab13b53a5e1aa943090770fec1f9883a8ee33244793877091c715441ca88e29d2723bc6904e9182221992745c693273e172272bc88521491dc62a887711cad34162a28d049d0f0e545774e5982261996332911b0d81358e25e866e8b1307542c448ef850223ba457d39b1d991bfe1a686fe8e3f1c7c1e2466389be144c6b14025804a198c4574735821e1cd43e3819b1c32057c3a58cae9c27151429e4de9988a024455346f78d921bda508cc99195a33545088c5e927f375449f4d0f97a2111c5f240af815e02b400d8d0e9bbf317c656844719a93726749923c9afb07cc6ef4ac1988a111c64446ab888e21d205cc44101711aa63558b9d0d522eda355c6ab0d5a327a104cac104111e1638087849af702446284a5b8bfa3524002494182c225023ecc7d912bd212e8ef8a5b23b117c6326824c88c317c4230924301a6049c29e45d98822176237ec84b28961bf2463cc77118d23a64748cd4935b13a44284359898226b2192c359064a00026a9c5bd2306166466d4d41888e43ba69ec0011d2205147c34315862a10cc97f4d39803a08ca687c0bf030116b631c863b0b5a117a66ec6bd0a4526664cc90331dee05148594cd39aa63bea662c225208917a600c85e8998701ec31c45e9805a100c9c941a38bd2068c01a4cb9874a1a249b74ca982c214ca63fc6a1115d14268728849261e142488e4c799876301c2238c20919b254c46649b9899a05142b0471193721c4475e40d5a1ca03540198c7e8d7f31dc63c86030d7d321e25a864691d32fd412e8ac890974d84a1c884b1e292276474889d0a79317625e8c8896df3be462e913e931f3a1c60045d98b3217644c785ba88af32245b78bd48347068c22b4c7f8b5a144213fc63304fd30e661c8c3f0bfe30ca63cc6030c0a31fa63bcc7719020f9c1f58c5e98ef0fa41f58c4498e722ac12e891898df1a241d28daa98d346c48e582871fd131963658f3698bb10c48a04c538d5e4c4a4b2c51d12ca148a06ac42721f6439406a827c926318543f285a7103219448cf46378d922d6a288d1630c6d1156018854708ba24c2189c4550a920c4c01a41b99a5a0afc0dc851088af115c31e4c4f93121b941d54c478dce331a472cd8f169a2394288445b88b637a248fd271190905560aa8f43228e0524871431199520c4448f855d194d2a5e1f483eb152d06e60ea83ba836f06dc0dc871525c21d6261ec4e9284526e64dc814f2111309e3cb93a898471b242d3852c981345447aa814921d92c9e59383c2980b2efc3738baa9253196c618471192523b620f5c1eb0e212fce6258c6b0ace31425ebd2fb15ad2f4e2a98484979f15349164baf8c7218ec04685e8974709041e34b939dd638f25c8cedf18650a468e091bf08623cca0aac29102a900ee01d803900012e3664c8cad0ace33625c5c41104ba469a5bec3eb18f224225b7c25d154d2d3606a92a8923b1384347483b9baa36e448e4209816213bc1fa855327e23bec02a883b0412353a58ad13302ea3772147c1fd051d2be633484da95df1b2c9184ac187ea3482555c119022a375252dce6308623d0a522c10f0222277251ec13f223e2a7405f8d0e9473024412e8fce94570a6c1508cf12505287e0389022943310448db4a078d9649ba4fcc393155524ae34f892a849f1a24127484f8da2213a4cbcac31ac125ce1a38e12830b07340c24921871a248222ac54908a905de01881769037) (ReplayFast.packedGroup 6 0xcc409a875b0dee165c03c8a890bfa0812135c0d700f6125413e4069868a284c1a2891500d2151c31086951e220edc290845b01ae31f406c86b902361f2c2d9834507260e8444285fd157e28fc4c489e9040a166438a4205812207fc2dd830b0ffe1d9c3be8d09054a0eb43b58ab7021a0bec2f382d704d501a626186c90d2a1adc11782050b4e1fbc22a869d1f32092434a8068922b1a542aa839518f923fe56b8ce114aa2d740e98c0083f71b24173822703e647240fd48fb83fe176630085d883a707fc0e948f195261804567480d8c2a0c6a400ca1b0a351bae35b822f0dd51ed602a8d4e8f5b04c43c4c3b707891c566238cde8877353c5e941cf9ce24cac0828a9f1bf6073c61a435197ca2cfc5908cb6808b2d742d88b552402011208dc7cb0eae046c3c4850d069a1b940908b3d11ea12bc0128ba91d8a000208dc34d0f1214343ab851306a21b9459b8b3d13e22bf438a8b4102c212fc21d85b1023626ea21dcb370876222425787ac8e2b16cc38a84af0df91c5659b843b11121c543d6cb0f1df22c6c1f48a268f131f2c35e834d157d1dc602c8218808b190c0224757872a4cba38ac4c30b2639c2378cb8f01ea4e32375c615125d1a76364869c828f0c3c839906900020b1c3b689d31a22416c11b8331028e404a34fc0d101a61972335c02f05ce089c9c642bf8eea1e2415f44e78aae1b241c783df092509de3e584e704ee0d14858816c84ef05b413b866b04ee12bc3d6464b8c962f9a335c0a50aae34544678e1d1101199633d9078892711644c04427933e1e5a15fcde50cd6369a0d2d349034a06b213bc4270d2a05b41ca855518fa09dc06782bf1dda4c845a6930d03b60eec32e84e30c2a398c134427782da109c34a83950aaa31f400982771dda394c02f81db25122d3498a935b0c2a09a2213ccdd02da109c1ca82bf0026124c6d183b50766127e33c88ba892705b400990b100be0e549228213169a4c5424982430cc209a40c481a11b2e374c0a48d168927004c2a8839503561d5c3da9378884f05b41ca82bf248a1af4444938705861b94249820b0d821af44188775279a3d12161c8890d920e542a88013034219dc3388675145e0b0c47d809d27fd0b0e2a883ab01ae35cc27181d52352109c76e42bf893e05b413b809f0dca124c4bd88f1206109de24f816d0aa222d400986e502e2084c5a688e3039a1dc406b82c3057e199430a859304ed19969c38664893f2224787416d8f96127c0b6460587261a7a2ffcfc50bae3fc20b6c16d09cf001430286bd0b6617fa0b6c7cb0dca05b4406880109ce0e4c982816d0aa61a5437486eb0db2039c5f880f31956058438a86f11b49203640086bd101a3d1472c86ea91e34efc3748abc88bf1b242a78da1245a19e433a845e8e7f07f4772469f8a92116450386770cea14ec708932b039e176e32a81308adf12bc55f44e7901a139c39f816d101a4c1437285130d36176c36088310ade2a1c34f8ab4901b3a24400c4af02d91eb62738e888e7f1cfc37287ad13ae396455447ad8dca15bc41887ad100239645cb47ad8ade20c44008a008e7f1b947988b2b0d8220c44788b0e89cf1b944bd81ff09cd176e4eb89f114161a6c2ed416988b205a449086891245117e1388e2f194a44b43cb416d8b661f2c0b6418385be09c473b845f124e00c40c1430780620c1a0b6c7ad101a0d340b641d383a648f20b6c80d02da00940fe873f0dca2e22406c16d1de9200635086c082db05b43d6c605000a1af42ffc8890dca30e20b6c6e50dfe05b22dfc0591aee04720b6c6e50bfe16fc0b644e78dd21af410582d309ce21a4664888904dd1d1e6df84d88b7f00940fe88010b7e222439f8bbd0f5a48f22dfcbb918ae1de43fd87470b7d20064db87ad8ffe1df408682fc82db1b94587802503fa0fa40b687fb106a3cc436045ff8dca1eb42ff80051112293a3d6d0bf069a42fc372802503fa280439fc2d30d424fcc17a41bf8ace06fa26dc3ed09b51a7e086869f14411a762d38ddc8bb707fc5f043ab81a20aec6614025804a10e456183ab0bfe1b94002802511123c7a21dc7cb11122d5a1d5c3ab0876009435e8a3f216a0d141aa810d122a082a1d5c0250dca0eac372802508761af43748a3f158e07fc0488c2b07d24062249c6e9169510ee35e87cb157e00962498025000e23ac21c84a50e7e1fdc1a2834d0d3a1b945878b1b166e3be45ab83e908221fd43fe859910021eb42ed8a1f08751cfe012849311d610e425285130e7e1fde1a684068e7f001c1a686e511ea2cac58d8b3916ad01a603480511a4100962498d2711d612940038439004a144c34e873f080e1b945248ec117ed1cfe24988eb004a144c25287350d3a001c785466595a24e72252c6150e7d00962498355000e23ac21c8121004a21841fe9075094a1b94748402589261cd41aa800711d61994012473586aa42d2332c43907fa048437288f5209241d433281ff152e2a2a012c493000e23ac3728b2b163600944f84629a62a02f40268d208aef1f2c24f44938f96124c24fc6e50dfd124e21c85770fee185424f924707264c1c3309317096a12b4328865901ae0f0c1da8492893f20343fb8615093e194421c86410f961cd428986f90d361b0441887750dca18a477b480d8e321fda39ac6e50e691fde24f8439101a06ac1c993071456))) (q (ReplayFast.packedGroup 6 0x10cc88a91548f5b44d4790814f20b107ae74f8f0303d63aea3c9d0871e96051487341f38b423b3a081c68f03e6040c6ff43c1a42634cc9b14315892a02341e08793096e03ac6a48495215602342d083c10f264fa442e8399104e163429b84ff09f613a451f8b93062a1c423c9c8731b590f0624a8d49215615e49d141b1836606bc07b944280ab1e4c30d81ef0782268488880550f2616440d88555048625921e0c79304861eb402a80c307821bba3d6c557073216441ca8f3c80ab1e4c30d859100b20154a0747938ece0e643e581ef0ee23c8c9fe80128ecf07bc13c887327a510a6214842f086a3bfa2c8c1ef1485124e1c786cb09262d4c33b8590856b166c1f682b5111617f40fe866103564c1c3208255011e4e2c7328474870b05e4577867907091c960ff87248eb707fc6a247598d26480a3a0cced09e21d62392c7cb15d51bde1c98b5a8de3037c58b4429a29a10cc77e40c3818234da05bc42b0852030c05b46eb9fb63a642188fd88d3b01a4214466ba46e01341408e168c9725140a4843121b918c676491728c234f4c12545e78c3610e464382508af7170437583b9076e12d42f3442d805e006c10c433da312123c8c64259a62a02f439240c9819200b42168003011626d44b689351432052e63989be808b09640a5804501760d1411786110b6909660a5804520a21eca022c7cb008a052c465834d04b1052e3e5814a85c71b9c1714313939e0a72174c6b905d1052e286831302960d148588a130c62009419e861b0af50cf635e8045067918c62578312867b1b9419e460d98f60f9c45745e7895a035a1edd11d287e10a41ed853a82970c4c1a2814b0c3610e4509857b896a191c284c4ad1ffe035a185cd7b1575052e02283450626052c28b90b1148e2d3c2898c8102262b2469384af18be024418584a502422ea4000430b8a2e01145fa8c81148e34144a08cac82970c4c1a28a130296186c25684b50af6035a0a5ca1b008a30c464c83450a12334420890b1148e2b245a78a13021a0c2c37c8c5f0122000414084fd08523e4c0a58fb28b774a345d482528acb1b24a0a44cb8c36420434986c90b4216ec265431394360d14189804180821482189c313008a2b0a265c61b21021d042b292ed1bfe3522020c4390c36010410a84ca8af708ac2da4509845e185435b84a5101a16d4335807904310cf63258b5086270c4c375833d14360114660834520361834933805d099708bc4328db926620fc219eca1b008a3304020c61b0d721a4c69384390d46126c19e931d0996168c118804127bd0cf610a86b907e236e42b2813526b60cf222ec6b72036183428443138bce0d1434e845d10020e6430d908109921ae434986cb1a4e10e435182150936150c189859f1c590c4e69393df26b61974189822b18d9150e2d086ac8a1308bc721427f8e1a18c413f926288bb179c34e86930d960d1426186eb08ba186ca0c8e69210236e401a890f225e142409a90a9282e15ec2a1445d8d72130c34985a110761594977804108ba0fc2375ca1b0a411a7650d869c8bcf286c55f8a1b0d3a0e643738cbb14aa349c21c81df021a30040fe927d24aa179a34ec045132d192e1a68cd885130a248d045d98c1e1b1a2ddc2e50b8e172402e87928963086426c8df28717192c3d143518d661a4442142f38d6e1bc20f1d2550339074e52881131911054e64281131499051e00082250516417a08dc4f90eb501a614087e8809f021c00c808b0056078c4558219198901163e5811b008a286c04492df1232013c4df92470b36234c00185b303c622ac32481d30212044443e8957072a0e2a027d2470f96234c00180bb003200ac2d981e3115608641d285970c924c540a98912808b0d1485a834500d242c450d87cb0236051c4e185130b763c4402282f314361f2c4e185b3009e043452a8a4d142e28c4528896f0c86176219fc10d13a9051e1a290b5068a01a48588d2714361f2c08d814714ce16ec90083c51c9e01140908b290b662c341f59063095e0ff2022ca13076e1f2c50d8a671a4e16cc586804f16aa04c43008b1907d201120a3c34500d242c46938a1b0236051c5428a0903fe16ec5fe833f17aa32f41f58bc8867f349c50d851317be286c6938c010d4a16cc5e4804f131e17645fc4147868a01a450990b11a4e286c3e5811b0d3a0f141ce83b71c9e0d4409087670bce1de43b987fb0dda1d4422b84b10c2a12942578ba9067e051a258cd53026212c21a8c3b7073a0b545098d27143616cc37585e70ef21dcc3fd86ed1b4e013c85887cb0b6604c437b86fd02c20d4455d46eba162144c50d8d2714261f2c2d981fd094a04c437e86ea8ecf286c0fe81ff094a2a4c4788aa716fa2b4a37bca4d2772285a375c1ff12662a4c5598bd71576166425f8d4c8d3b0d1403485bb9a4e284c1e284c5876e12d4135406980d2286c29142e985d24b52034ca1b00d1116e19c925102750b261d8838912c101a6693806902360d1418582c888ab0a0426242c9a1621f2c2d9804f27be17f485a88ff157e09bc51f89e90dce074c5f7404fa53a1a5435b90b50c2a129440682c9009e1c3a034c34500d20c2e50987ac840b2b140ef89d480d30d145098d2700d2245434a83450a42130478886eb216a0edc08d87cb01aa2afc51f898913d209ac7048f6301b21ae43648621065a) (q (ReplayFast.packedGroup 6 0x142c64f819b149a0d0c65986930d9a0e244a387590a9a318c64284470c1a30da285c34319661f2c5aa819b149a01045db810d12e61dec3e68513123d0d0e3e58b55033629345678041176e0d0c285874b20ce057c2b2d34718c5142e0cd8041176e1f2c5aa86930a8a251c5fc84d1993e29341a389730ee61dfc3aa83a319bd0d0e25783430a8a1f2c5aa819b149a2b3c631809106ce054c268874b1bb21324057931d08c20002268cc8500822edc3e58b5505a6066c5268c9f0d5212ec61b83e7063240740fe859701690d9e5678a4d18c602442a28b5509862354477810d00010d0e2a286cb07124d020cdc19b0c7d071e16d81b507461e2c3c1921483371c542578acf00822edc0cd8cd1038e1ddc1a393b6838f066c0e38c9f06860d9c6428cd118c601045db92090f9e0ee63be93cc86cf1c542a883950d2a31f21a1c78b033633445678cdb0c5e05c45fc41c78336334417889330e2a071c1a18c8506ce0da602093cd176d0d9e3bc877b0ff61f347ea85bc8687144c38a41c78a261c9a0cdcc6300822edc1698715072a2b3c0828cdb033632141a383430f161f743178bf906ce042417b87730efe071c2898c9e838f01045db834705a6071a1b3c5510a2606b494f8c9f02be4a14659434380822edc1a382d30f06144c64f81c79dc648520cdc041176e066c3bb93cc83371c540828cdb159e15441ca878b0c5e4ddc5fc41058d261592020c6031a4e2fe4526804118c61f2c5aa82d5038e066c3b986ed0ef61cec08281611966057c4da8cdf0dce331c3a5857a838f29343e5810d16a9066e0cd8acf1a4e2fe43e58b5505aa011417a81fd03fe10e4668419b9a4e2fe43e58b5505aa01046318a4d008a04346f287730ef61bb439d810502be05846598317190a48a464f874b0e2904161b4819a80831f2c02086c91a4e2fe40228b55020a0e4c0e38cb316b632140a989c8838f041402089b50c0904166938bf916aa0b541dc8cd100822934022893315d21dcc376810504aa33e4715836702be05841ce8cb30a92116454f92070a7e19fc34684d1068504160208d2717f201140e38cb30a7204140af8de3102e0e741aa9416838f01146938bf9149a2ba43bd873b0082349c5fc8161021a4d440148cc68173293405c83e507ea071c64240b9949a041c28581fd19662ba40b084bf0ee638ac9328255017214ca1dcc04f008301146938bf919b61f2c1dc8b550b1e1bbc39c8cd1136a010239ccacf04ba2d54499938b12ee2ba2020c355095e0102377c3b9119d163e66d858f1d2e2b3a2c7c64119be349c5fc804504ba1bbc57487730dba163a377c1ff0d4633421dcc3b7077226d409846ad869e23ac0f793a90789066e0cd8091119e2b3a31fc7cb16a918be16a825d1dc60d9a301c355216117ee3e58b0c8b83218413b89c2883731c462883e718410f361698bb0812b0f34235841b0f3a02522d4c0d3034212da2b1c4990bf5132e2748f28898b07643b1449589be100a205c9b9028f051c66240f1803a03c2065c40b010e032a1d2cdd50b8d013e64b844f0052148482884ca80530d5485a80291a4e17041dc84c480531f2c0158019005200b445a9051023a491c10c8a1b095e0e9420080250d123cac45f804e86a30d34022834716f108568a78de483e7159c00341eb897e159c6e1417b8b3e183c357823526d5001e00387cb1605040e08681df2809001e0f9817b182a30741a88a0f092a1a8c21c861b210207f40038b6d18ae1dcc42086ed03d61904546810310b22f041d1930b036a1b8c0af81611832156c60985a112d61ab2003c17b182a0d4424a8439042a353c30d90810d462a340f98d2706aa286c13f8c1b000e160224ac35102f618d460a435182f60e6460a431587460d4a0f6c25d1a3a37920bdcc1d02f649640f981ed17820b540818c1d10b2305c2cc86d707262a340ff8ae90ef21dcc3fd88410dda1bcc4db84b90bfa286c3308b6d0c820e8c98586e302be149c2ad853d182507ce022834716d907ae37281ea83e30d8485a41ed997e07ae92d8c1a8393113430b4103a1d2040a0bdc6e51835040e65f8c1a81fb2c3c5748bca81ef3b1453440778dca16a453c403b811a12541e085a11a9238cc18a90ab07a600ec25a858d10e625ac703817b07e1018e0f8863e80770f046a48e3300ba0f4c24a90ab062a1684364808d0d261634261896b020600ec0f6806318a625a2031c69306a2018a01dc3c11c660c5424a8d49215616842c6803b0d261b24261896b02061acc02e808d07a6018e487852080770f046a483d3092a1a4c36485a11c6642ac2c684c3062a25ac08187a5131a12dc07580c300761aec361839680770f046a484950d261b242d08e3321561634261831512d6040c34093a3073200ec01781ef16b2060201dc69307821b242d08d491c661254855858d09860c544b581030d620e6435a83d30f4a057c25b80eb01d2036406181fd1bfe03dc07e817f00c600ec3e5862f072e0d144cc871100ee2e4c0e48817157d07260e486e50c062fea03bc7cb05520b3c3b481eb00ee2e4a0f5c3e5039207ac1d18c0483d72d746358ad714aa043439c41c997a22d9c5048a85268e2bea03bc1c90c0624b43d78f1f0ac62fac2b183a3174d00ee0618e330c4207cc377879313321c4415482cf0eda228c3d6803b03d63cba01dc03b00ee) (ReplayFast.packedGroup 6 0x19f402284f70fa61f1c4af8c7b13be153c080811b87b602248068151217504064f2826124e2410c1f285c710c1038698b81b081bb185c966861f06be19fc4b293151066071206dc345008a0d7a062c6890b8613aa019c033003e086205dc6af04ca51142ec844d00ba370204ccf4506c2259204ac59d0c86014a049c16705824afa044d3d128a64e8429e40878a9e1544012405384ba0b6c18a404387264d0201fc50126d100e604280118e9206ec3b4400fa26202ec0078f170022432c0a1883320a5004601c918f002202240078f1701760914731931722be414c7e0918100fe03740c98ea50e4646143858d9f135e06248c4918d067a464403381bd112100e605d85fd0b6900460078f1701760044422934d231a414c05d80bd230e011c889818d1c02380c323931722be3f0406e8095231646047528723230a1c2c0e881390276445c08d9189067a093c033879905564642008c00f1e2e02ec419400f80e2053c2f0905301ea003c00885011b5204ec17980d30855004603885e11a3201c408f833d2312053c82985e101ea038409d84ed0f96132c8c3886d007e097c04c400f80e2047c8c681bd029e414c2f080f501c2018405d8e011c061a04345800f1f8201fc01c8043061e0cb417282e705ba132c8c38053010e462419e80930022444c41e8de303964f747039144802300e48c681bd01c2063c04a80112315024e06882a306724bc427692eb01310046046815f230a00e48c680610022024c8bd82b302d5024e03f827902020a0c8c88093056e4c02043c50127ba444c0c7809519ea462a029c0f50996461c01c807110da140467a8cfb27ba462c140911303160252021c00f1f8201c408f814f20a6178407a80e10742363c9e88a9d1b520314068911309da462419e818f002221b402d84e90f96048a008d113230a4634008918700b613a409182ff05be0b848af83c907a6010c20b918b22f61e84294872b1a62188422840118796105c3d4870901b5003e345868100e2047c8c681bd029e414c2f080f501c2018405d8e011c06014c0b181d10396444c09b8a9d1b52003c0548cff1e7e0bb473e84e90a2a21b40b9400f867a46242768081230a014c043818b001e07dc01a83c90022105c97592f105524602008c0bb1c02380c4368d5d090216a2007d189010245ec1598ab91da24ac4008800f25d64d3c41484170506357443641378396444c04081d1230a03440298087231a06f407a830f05ca0b9c16e8db9026e047409183c90316227427481e322f60acc1b2816b17b214a48c583d923120cf443691cc82d70d94040890b06ca02040b583af255a15aa0f1c279052a09220b1c053010e1a2c340811f0bc203d47008e0307420ce419682e505ce0b740f184ed0a0246147c2811d02460f248c4833d222613a41f1808110da105c9758ed125e245ec15b81012321047e89883bf1e2d02ee0758f1700c203a47e0803900fe44c48c080bf0176380470185e1029e0e8482984fd01ea13b428084ff23120cf48c681bd023e058c38188a3252606ec3788099082e46148bd91870792046c0fc805b0069047e0758f172262178405f814f20a613f4280850301ea0e847008e0310da016c2748825023e357c79443bf8bc2053c27f880720a50ee607c87d6874344c478b85e1029e362482943699ada35ac36c43678e1a19821b1d05d11e50d0e16a81ff247a097443487f5068a1bb476983be85f7139c04f402380461dbc44042c3948a28340868b0083c736e44e541b7836e1d7a05cc6cd224a4a02020c9b500822fe405c8fb1198e12d4256879682a70e4c330849b0f2e4d6c0748c428173233c05c404182a602e431a804082a70e64020c63f02a632cc05c82c303c61b247768c850082493c5db42c3949a0b0c64281531966058405c87cb1a522d52161c0b903c63b2c38a415381720e4c0a980e71909054e31f80b903c626d4178860519be054c26980b9136a0b0c623415399be3344269872702a60bec3e784dc85f701045db82db01721df43c882fb0e7e366a0f1c63f19b6078c6428343101e01045db82db19a202e461b83eb06c642d433083450c8209cc39f938a86c7334461b8041176e17f448483b90ffd0d0e31f877706d1078e020836301721c5434a8bcf26422d349ad81da833704344b981df03c502e638a819b149a1f2c5aa80b919a224cc1a18cdb06ce321465e83eb186d0d9e25780b919a20d0c66d859b0f9624cc567819b149a318c04883671966111c92b887486cf2b3c0cd8a4d18c6153405c8cd10686336c2cd87cb126601045db8b5505a6144c2618367193e23547d087610d7634245a383a128a604bc4b343438f9602e4668893300822edc5aa82d303360fe45fc84af18c60d0c28984d087f31f2c05c8cd112662d540cd838907f2318c31b8c8502a601045db8d43186d0fe61c487cb017233444998041176e2d54169819b06861a542a68c7c868711a464281530e4e0bec962877b0b7a1f3457c40b98f962d540cd8a4d159e0104349850b0afe336c36485a101720e244a387590a9a318c1fc8153012200042e586bb01f102e61a18cb3033629340208bb70f962d545678bf902c215940cd857f19b6142c64f8041176e1f2c5aa8347017115fe1a18cb300822edc3e58b5503362934567858f17f205842bf878b0c071ddc4b9458f959e))))) (q (q (q (ReplayFast.packedGroup 6 0x19f42d2936f127e05fc6998e10807300e40b4808a82db19e41b986d882d3152422c8cb90a7218ec0be85da811700e4045854907124c144a385730bd219e45ac83b3026103463928bb0811700e43658549014e009c29b894700db1b5433c922e80730e2436585490072116404586d900da114c33c8af703120e02053c697246501b6365806d0a79022e36583750a6e1b6434b802680db009c33b923280932f1c13d40398142152436580390db20dc41b783750a7e481c70884c3099e01b424284af0956100c00e804880db15240508039274a1b2c36c83750a7e481c70884c306de0dc425980a7003a12bc25580498092197c15e827b10ba146a024ce110d12152429f86cb2656096c068875c8073022c2a4852508d219dc2ac853b0072121425784ab096604c40368c35054619849f484ed0c2a160c0b48de11c8238e46fe8e3503ce0d8c024416982d2383c6958e0b1bb623cc3ce809682d305a40b68a031a7505b60f3816d0e9a1dac02492fd1a8d05b6698889f11e6025c69f41699bee37bc6f58491265100e633b8e1106f605fc2a4853b1302156434a869701424a3409284af095612cc6a7882700da30d400f93e909da198478d80391bae37146db8dc70c1236ea01ccf1b02d200e40a78cfc807300e40a78d0a807303940b6803919e60d746f7416d829e341a01cc0e500723a0c1ae8d1a8073019c30484911c1e00e470241699ade35946aa8d670c12355a050c1690a920e3436586d9248a15cc0b68679071a491414f837f014212ac3cb416982d20e342a486cb0a6e114c36c838d0cf22bdc890922f031312cc6d9416d84da04c20b4c5491d6a05a42a486cb071a0f7c29d416982d2070c013411f8f96047c5a781510c36022208fcd830f9615bc0b68889008201143e58aeb16ba2bec1d182db0d4e047c0b1872f14521fd442086ed2616366c12a81890c8218ec22088ac8313057c25c8b5d0dc62afc2ad85271c262cfa0b6c0450f962bac5ae8afb07460b6c28685b1271e166c1a9864300821854373813e82a31f2c55f413f8246022409f834706961f2c5a4413f827e0d1c09140dd868a1b1c33e88b1011201141af8a2f01d6037425b413f868a022436386b10a3a0d143e58089024622c4022835f0d8e1ac4597812f0cfa2d145829441016e104487986011686315409f412381120114091815102da2eaa0a8c045069a05420b6c3450d8e19fc044804511620d7c99786d70c9a398c275937a82a31f2c57141238dce1f2c091815082d7011413b82ea82a3011437f8bbe82471f2c091804517662bb402283450d8e1ac45cf869911622ee485a8a7b16f623ec3208660827f022402283452746171c09f86230c9a20b2091c123011201141a290a5078a0f1c1c4928682470224022834514c212cc98a835f058a2592080c5450a76171c23b888681131d5c02280890a2e046c3e5932f072604041a6834b02d6048409184af02a200920b5c5130111040602280890a2e4cbc1c987cb16661d5c08d8345095e047c04885bb0201058e1a88b0c823f011458c8347170d040628980db9386087a044c7cb023e04041a28163068e022485a8a668113040428f84af011103369e88a9d04ae40b40c790408113058c08f8101068e2cd409780db0eae046c6c18afb05b62bec58c80910a9a0a0c59a8045068a22242d89201019a2cfc26180890dfa23547c58cf90bcd058e08f80db0eae040408d8045173a2bac08681630a9a05ac5d8806b058a2ccc5c380910df2000460182c511122bac5b382d5170e2eec47780cd174105ae2a680450eae0d142868b33111212bc5dd8b870df2166c0488001050205ac2618a3b08c105ae5c38bbb177e2e745d084650ace06fc22386dd1fea3f9424c858882c7040428f415194ae2b745d48ccc823f1f2c1a68045130d036e3ab8045023e1f2c0a8816d069a2b9421c8c8701b50546080851f0eae040408d87cb008a047c575810d173a01041a2854d16f21a742088151213218045d8835f283212d498a4151808a0d14731835e826f404c2ea9000823f04041a583470f962c341a3834b02021f2c59a812f00821d5c08d84110a3e153434e87cb008a0d1485a835f166612bc98b9441163202447c9411b82360d1c1a587cb13dd046e02289ff069a1f2c4ec41018eae01141a2851911621b1c3e5867d0242040408d89f313fa27dc4fa89d9082204443a190990c0227ec1af864d2611046e08083450a321f2c45880450236048c1a290b50eae1f2c090804506be12bc98b80b7023e29b45388a6f14ea0f9c208864d2115048e087810d15bd047e257800101222dfc5c28411213241bc300828b050e2e0c82590650d46208c103827e82371d5c3e58121008a0d1416190b514d60d7c2579317199a2daa080c757068a14643e58121116201141a381010586277485a835f095e296498b8ccd15fd04061a387570a321f2c08089e3163a043c1a287cb0eae278c28c81211162011485a835f095e297498b8ccd162104063ab83450a3222c43e58347025e04045958b2513c2104408d8b1f0ace14c40b08a3b15e1046e1a287cb116214643ab8121008a151408d4101825e0d1c3ab83450a321f2c09088b1008a040420884a313d62d5c6d78567167615140449013085e10cc805864d1d45040625d812f0eae0d1428c88b10f961b1c34c83470242) (ReplayFast.packedGroup 6 0x374402b92410b46501c2cf848700764d8435e812b0b2616cc03180430e21018e02b8df50a2e04ec9ee8df1027a230c44b83270d3e119c251909b1d72421484f806103d1010e6fa804300c610cc62685f90c15018e8a9814921dd010e7808eb902863b52016c0110b8e19f49664021a42a001a00ac9b325ce0f9c0034011873200b43e584af007601d40628011021a2cb2008c03b095e00b403a8c79096a0044021854d063e02a42898e6919f61f2c095801500423a9c65084288043004403a80430a2639a467d84b5095e153418f80a9002a008461e8062804300ec257802d00ea31e42c980430a26135425a80110a9a0c7c0548e6919f604ac349901b0b8e01043418411179e3a6c0808f58802b00ec257802d18f21f2c09580150b0e188c21a843320aa10a200ac4af005a1a4c2d98001002a23e481d40158042029c00a84350866422a021c51f0b2600b403a803b095e1f2c09089c3008604ac3a780c5002212d404486930b1613b406481d90292036c610841b00e610cc84790111af2425a06dcac11c321f3c3be80db088e2c644e489731a1e349c5c340db9c321f3c3be85b1139225cc5fe80cd9a4e2eea039c48b00c202146288cb7167e308420d8c710ada111403987db0fce0b5c16c40c99386048481f895b072602b406d8de9061614a46918e18808700b43e589c3024200ec2578075018a021409585931d4e3aec0ec81dd0916022409089c31d621d3c25a84af00761a4c2ca8043128e4c9c05683671d663abc06d8ead055e0a1c452929480eb12bc01d83c1005a1f2c09580750192144c09089c31d71032628f812b095e00ec1e080751e0233ac00884b5005a1a4c2a68e69063e33ec0548f571d3a029c21780151ea1029e50b8c0701222f3c5494075802212bc01d83c1005a1f2c2c9807522b2029c734851319f6454c2198c2103e630fa053c121138640f203ac03b095e1f2c016801107820224349814f029201d46108b0d187e029c2898c0f139216544a38bc8814f2c3450b86930a3e001c2a68567097e251c2f98bc880eb10d421980750a3e39a467d91ed187a425203ac51302424254280900e802312bc01d83c10022456c0958f61014e01842c991f5037a12d401690810c6a012405691d123763fdc14381e5157615a456b4011825609a434994150256164c0088f65007612bc01682690f961a4c06280751d7a04841848bcf1d42144c08040759e0a04240c6871122463bba008c03b095e00b43e5812b0b260044084814f0e2245740539123018a4424086901e8023029c0089041005a1f2c257812106123284289901b061a45443a18c070862455a008c03b095e00b403a812b04d212d405385950d264d044a383bd072603140308085015a0d9c0648aa118ce31445e8825d18d2112400891a48193018404280c9196e2b4c221809118d200447eb40c99a1e111c51c8aba818b294451b84471439029e095826902f901d60958269095e00ec1e0802d0f9602243498f43228e47940aa814f20fa1654311807501ea173480d85c727ea3d1c8a18aab0a26032203ac089050204841848fdf0a26188c67d91d9109611ac603402d8872083c0164063802a0002016c12b00760014257843903fa1f2c04485930d260e64094802d270e018c084828100b2048408e8dcd0a9a144c07a89470c461b9436080a710621dd460480fd05fa10c46498b3680c704a40169387025600ec0028269095e10e43e580890e22018c1cc8439175207f400286c110621dd477580cc80c71a4c2a680c5128e171c0318662805b04a42578439073200ec0d8812b000a07f43e580890b261a4c80d83e5005a153428989470d36188c3608831106a1dd43d580fd087e10dc0fe8ba9000a1a6c36088310eea033403a91230e2101d603a8710819b1b9400082fd01ed01d654d806100ea053c7db915d2276452c88480cd091e49ca07ec6e501f900b62cf8189203604a4257812b0076001413487cb0d260ffc01686610cb2195c25a80d701424274183851e825312bc0c7803b025619841aa84b502521a7c284418f88ba144c38b4189a7b617220bec693282905a689b8fc703264182095c61b190e19342e64101996a2f5c0488bf2817f16c43218b5c816b186c428864d04a500ee257803a8117418483582cd209100ee05a861b0b2a198482884b50b42171c71993d701161b243498c7d007618f446f91270a0a0dc41ba80bf0d1e164c08092f319e21b0c2da4101896a01ec35d81d7017a0cdc1948250817f31bc742403b8cc2414425a807b0b4221cc2e3803b0b1a4f0c2b181cd090502d62d0861b27b638ca045c08b0b4228bc05a84b5275e168482886931a4a1d2c0be8375198502d604590511ce612d403d80a1876a494a045c5a12612168405a85a10b8a022c2ba851309920402045c5c50b4204ac76787668073030405f8130804f028401c808b004d029e879915702923d6a045c5490d960bec0bc838f092606ea013c0390d96152405380a1004e11640b482750b2200cc7cc8188804f00e43658549014e02840458033004e063c3d381c2837706ec36c41c38712251c0ddc679103d06c60f78048831f028404580390d9615240538033260a0622013c03901421b2c2a480a7011600cc0138b4703132a943da84848117152460140398a9200e43498275016a214453086890d16)) (q (ReplayFast.packedGroup 6 0x344324416b8246187c0b542098c3e048a0b5c123023e186c0b540a3814615541c981ad1dda028c2aa87350982144c27486cb0cf61b344fc820911ca4c82104c6cb0d9248ec5cc87948147028c08a85550d2a0c5c7298e5a8147144c0518031062e033c72d40a38982276c10480a307321002051c4c10aaa0e4c0518f3b0541082639a88811c3a4c8437b41f984ee265a0fbce4d048209a20f9c2f502b1040e6108b0d179230a40818a1683d30cfc53341e38f821284653415b825e056c3c2831c83bb31fc9db41d981fe42ba0ebcab50c862ac2034c0690849073e14e89530499072e54986011591070e1488a030dd5070616983a68377009c2a9845504120fd466940dd8c3e037205cc6cb017106c61ea8494833f3b2c22f40c7818e0eaa0c9c695179d06462d58404831f0e545934157821a4d4209bc4bd1136503205dc60f02ae406c09b83f3017503ee5bd815d002203ea0c4c347002201145b886e716f505f60088e3c82f74a1c1e2415d82ba2f140bd8c0b0f962c1c49482c916e64f3449487cb160e05ec6058c330ef61f343738c250a2e475c003417b9722196c28c8c3082bb05743e58b0682bb05743a9892882bb24a40ae8a1505aa30cc76f85190a2e302c18c800682bb07f450d8b7303e22a3c0ae8c2f21d2187c1b082170cc20d7c442865502ef08cc00e931482bb30cc04a8c2c82b3055479c8b4882ab07c40aa41578d5e184c3639267046205ea0aace891692187c0aa8e89169205644398e3302ae4bcc0b3836104a2010e075804282b33a245a4815510ba2c140ab8b4516861804979925b259a0d8406a867f0cfa1ac41af8b2f01d6104485291f3039e157a0aac155168a055e74490e9169105567448b491696055450d8ae282ab16c4321859d1d122d2452f805324b6018a06fc4c31a42236c1f0819f153d011e0ff859b05aa09745748e2b04e61de43b980470e0a202c37689b1051a189c315875101be064423582b7091a0704981412985aa07fc57487790ee6202c37692b50dba4f82080c99d13f204240af89aa80c7040407e861d00c60d849bd40638202018c07ec0fd020304045f740fd97d2286c07e40638a2a018a07ec0fd04ee2fba07ec7cb15ea187c1b08e210d62147409480fc80c72f6c5e189110c32286c734813f16c604bc09b8beb0e8610443e5941921022bd401a81550ee625cc502855500c63f245e68a1b0c3242f47458bed02ee0e6c5f193c1147a35020aac7cb15ea2f6c5b1877f0fa2177c1ce836101f904de9b8817b246904ae1c9842082031b945f840fd81fa2f6c5b1812f05e22f0c8f58a0512e604340ab877b02021c0454e84e90502056467d864a82532af407e8b6317b60e7490a87810eea25cc8588a0482032d8c5ed812f200e514c9e8907b12d62fc42b38be281fb01141a38b6281ef3b9c2178ee881eb2a844568ac881db17fc7fc40db9cf210c473540c994ce2acc0648a7881a3034453c40c985a60d1c17b87730efe4b2c90a40c5872631f2054d35f26e9029e048819a80eb11a40124073898614f46908f991de1018e30c87868077349c13b402d88ea223439740118c3600442a284af007600b42c9853a8087193432385cc805b44a4016403b89863a12016c4af0076484a008c61b0022029c28c80750d2612bc008802d00764d8402181890152490403980630bde07f428b812b0b26024c06d92c10d6636c4182874f018a374406480ed05a210cc60f8c0d1ae22c22076cebb09e23a8a06dc011008617bc01684af012601d4349803b26c2062405483ff079201cc03185170d7a04ac2c985b30f96188c06280c90c0e200c94980db08663ae475d88211d45036e204841916ea04bc24440c98baa04dc81781491d55031600384331d723aac2ea80c480eb004402185ef014e01d4049d2f3012501d6008802d008606242c9812b0a2e12bc01d936124821a4c05480db01da029c0398063000e10cc9cc80c90baa174403a81431de503b608486cf0da24c84540881d035a1f2c1338a2c8153490428b813b1b1a02a206dc0630256164c3a0806301b61044064c011005a010c0c480a7021212bc1ff812b0d2620b43e586c30192128a06dc011005a010c0c48109095e0ffc0958693105a1f2c36182c301934fd4227882a80e7010c0c484af005a0044095869304d201cc28c87110153490428b813d25821acc07640a7895e029a031c011095e018c053c5190175018e008844f095e004409585170e8601cc28c8063005a490409e80a680e700b425787cb0c45018e09580110a2e1d0c257802d0a323adc81d9241089e04f44504043895e00b400885170a324904021844f0279010e021802d0022146425786930d061a2c33e8dd100ae168ca03859f0a2e121c2d286bd0256164c01d871100c600044a580a91d763a8c27880c50baa174475580731d7d031664e8c8f088e3122054c5b311f1018e09580110a2e167c2438063014f05740a78ce680c716cc257812b00221af401685190b46501c34986830d1619f46e880570e22018c0a784330f3634f2031c4af025600442d2859f005a14642d194070e22018c2ea85d100ea050c77980731e0d01d676d8ec700e70b04979823280c7004433e87cb005a146425786930d061a2c6e880570b46501c2cf940f0945010e00885170cfa1b1c3e5802d0a3212bc34986830d16) (q (ReplayFast.packedGroup 6 0x213442d885f022202361f384dd273611ba045c08100fe0554476910d10dd01e600c838901ce026200cc0190d223a1c0f8861f25e6217404583610c2e01e449680d510e6025c04a808c812f059c72b4095925a020403f8083012e02547cd8fbf1c3a0f1204bc92d011a020403f80831f523f3c29a80ec812b01fc2e985d51fe618cc585408d810a01fc6c08fc28117116473888490992147203cc17b0159006600c87cb0102021403f808300f205544cd8063132221bc6f6878d0f1e202c39d862d1c5238fc496898b0132145405d407980f21b9c48d407980f2022c37388d6811702140418ded0f1a1b9c40589a91c46270203cc07f089e1b9c46b887f033623f2039c6e7138d00f64e386e7132900e61f2808500fe020c4d889a51d9a0fd44a140198d223a1a007ca3b001e006401c861f216a003c00c80110052222401c90b10cbe12b425784b5007a09140128041262a00740128833015a05cc1e28d030c7616b422086290b82051c07a403d81ba003c4448019002200e432f84ad095e01e485882490e8e164c2ca83c7078a141431c85ad0d1201cc29e8de3007901e60148cf10c7216bc2dc83c4807300a4444866106be321c25a8655262a34e41254019801e037403c8097009e478c3c48019216a00e40018a1304d6221407583c504a20cc41138771105900e672585230a42025435c84c104a607ec258401981a6003c03c809723c6013406287890032023406f4019812e003c06e90b123c601e402680c50af6284c35c804f0a4613040fd801904d600e40e280b5034500e61ac80dd009a031426088d5096213ac31080c101b209e401c80510116037c9e18937137207a206fc65f04f900e66da852a803301e402791e3009a0314291888901aa03c400c87710af61ae426084e90072235471e80df018209e407d823f0cd503ee3758291094e08145b740df9066092411593a304d500e623480df0072040c4199355052218c432f81c3055621c2069d0b1001e01e404b804f23c6013406280d301e200643b88025007220cc124822b142604c201cc0190071034e00780790a4242c40078079012e013c8f1804d018a148c35c84c10e3e07ec2588025038a02d432f8bae816b04d4174823f1059025e8f1800f00f242c404b861b0a4602d4444804d018a392406984eb078a20b40e88d2d0272092401784d881a7186c07883c50ee2177205ad1e302f6392412c409780f222241af809581d6193473186f5214901e64448a1b0e52187c33f937b06be398c8f1864d09d5013634a8522803300644f6400f81ba0134658800f0c2a186c81283c7216a0f141ca807901e2213c2878771049216e4199832b123901e606e8cb1105a074403c8331065a0cd4124845b006613e46be407983a204e4017801b1a5a1eda026c00f012a03741229317260e01341e383c5072a0e7472780b5004a01e406981690596025c9c7815f150a0cfc4d540b5816a034e9438832816b02d494380bc816b12bc37a409781ba45940a3810d240101e652889d504722822026d2190036013403c80d3262e0f1c0c78223059612b451f4079a43201e422583c500570edc1ad400fa16a003c05a80fb012e00ac00c88550432129207dc64d2035025e330800f016a190432b865901d6035c2da800f016a193480d80eb216a04fc04a80dd046e398c98b9315012e006c00283c5031e073441f82cb13de21e45048a5113aa291c023859b03d902d6007825304a20c6c42a86610bd617941e280dd196234b481283c7105a0e54140884f09c20ee2007c661001e0d7c7ff849b0cb9003e85a813f012a037498b800f1cda4c5c85a813f012a037405a8097000a072c8b288e90c022f2412e8c3a812f03748e28fdf23561604163876b113e45dc07d8ac9012e1c8c5338a9308d2062c08683e920fa30f48ec400f808200148e28fdf2356160415282c715062b343b6876b04c6274c44f8221001e08dc07dd177012e1c8c0c58074812b037435e8a1b0c2e1ca430f81f10d321ac41af813f00e202dc98b9441012a03ec169811b025e438c86b90dd21a23e3c1528067058e1db44e987f3023e175420a800f02b6079411b84c5218d047e1438067054a0b4c51a8a91159a181c0ad842f081a09cc26281e482374c5c09f811f155e2f7408d8c9c823f001ca209317016e04fc08f8ab514fe075c1d1812323c24ed48e94123911e103c09191c51fbe46ac871812d03c9048e30085d5155a003c11b80b4823f4c5c2c085f70ba21754322800f21aa0b040bb40fba62e02dc09f811f01f629c45b08b9b0b0217dc12e85d522ca08dc007411fa62e2d945da8a7502370974736916481f74c5c09f80fb16ee29dc20885f681f74c5c09f80fb14d629ec208864323be478430090d514e6191c05a40fb8b3a16042fb8067082217445af80fb11ba011c0f6409581ba16c404a8adb15b22b9c52b8b8b15c102562d880dd012a04bc86b90dd21a23e3c53182870822296206ec11b068e0d2c08f83450c2e187c022835f03e21ca435880dd016e51042d8925b012a04bc0918b5714d22c3c57e841104ba434c09fc2010c2102565988b3714ba025457941238dce04fc08d83470696187c08f411b8246187c0b5834d0246046c30a804082370824091861b02d60d14858811b021a0d340228bb10b32360c0228bb1024617f45b3932f0726) (ReplayFast.packedGroup 6 0x1cc549802101a605740ff80ed172605e401380f1118e0ff46d1803b00d903c634a8da281db01cc54980d302ba0bc40548bc902e6039e61f80e71725034e010854b0d960c82010c0df142e008402280731526057461f8b9301a62f24073c129005230ea069cd27004301cc549815d03fe2de40b98027180e02441a88c570ef21dcc382877f1a122e4c12a82d3221a057c74a874b073a0082039c0730f96058a039c5fb01a601cc1cc873502e501ce17880d50d960e1c5c98545245a0c5c802807281bf00445c940d381be30ec1c3815d01aa301c0698317139a303c4638a17056a044c3fe87ff0f9a1df45ff40df871a03541388385241d03562578b9281a7034c2ba8b9281a70c5c28f40c781ba4eaa03fc07f0d8103161ca8c911a29030652d86c08127186402180930c3242043308a1b1b0a0d8412840938c3207241b082510126094a05dc50704061d1205cc20b180902d6219842f1ea5011e3e5800e802b00540234037802a00da058c0150e3902b600a929480c71f2c03140a9808a2c340c481728133037417c407f8dd220c43ba807e81171f2c04b8cbb001e0d5413b808a812f1f2c04ac361001d02360889106811732bc374801119550216143828b22cd020e36a83c2807f140401f803114961a54348851e810332dc5288bfd2842328a03fc159157a07ca03ecc81195a2d3c92f8bb080f3004446381711902317c6ef8cad2722229a039c12107fa231c6b24055814a503a01ecae912ee4a6a01dc0551bcd00e658c89ef0122299a00ac039002a0204041807904ee00ec02286e5123638ac3e588d6807300f400a8073007101e600a86e5007a26a2039c1fd11d6018e1aa800e807b004400a86e5007900e613b8039002900f6374899a80731b944d440199ad2484c2678e12802b006401c85190f9600541ca855101c201f40428083112a325436686cb06021ee467591af0171005600c8039007a1f2c031808d002a2134441821d021e151472e88c4802b023401e851700e60e4c045801500f101ce040807f108e01cc449408d81e60c0200ac69118ca020403f81111cba005443587cf0e7a38fa045c54f043901e6040807f10be24ec039c7d91c7d018e00c80390a321f2c040807f117a218c06e8072807b1f2c28c808100fe00f445e80dd00c6218c039c10d0116240c164910d11c1018e3e585190506023201ec2830f96145c28c8691007a018c4269415072a1544070807280c7145c3e5803d0506146406e81110116018c3e7877d279a01e4046c3950aa2038403ec073192901e642b82c910a5018e0888e5d0a2e1a444d9806280e7020c1808e450f71018e4ae8e8710cd00f601e87370eee1f24031811309ae19b406e82f680c7257c460403d810201fc63a4039803201e401c89bd003238a440a88130f2200f44548393011a01f448b89550d9a064a01ec073007900e601e806310f60254454808100fe020c04b8389122e37b43c6878f0e0a1efc39d89b11c7e26944aa8039051e041a04bc0951152025c364806310f60064040808500fe1b64632854d13061ccc4aa409780fe020c34b86950daa1a4c4688955134a01f43b289b0812b018c43d801900fe020c1c98ecb12aa01f43c7808d122e067c138809518ca1a5c0368d2f11a205fc09281131ab102564a1887b0102021403f89831c3e1f8c39e8e3f11a2060c07785970b4207f44d283ed10e902361c98081010637b41b5836d11a20e7416d829711ed01f6031887b00320204042807f0e761f8471f8e1f11a2260c34b8c6480c7018c00c808d137a289433a87cb11a2004c1ce8551072a01f485a8345145e025448b808b0202042406384e301ad02561388426811b1f2c4688063002600642a88395011a269471488150f2237b448b86cd076a0ecc24f922c811b004400c40639152018c4de80190f962344039807980222692039c07f0106268a031c8a900320e5403f8083020a26943e5802911a223dc4d887610eee4cbc9db403d8f96234200cc03d003201cc3e5806300f202340428081012a47ec72f89710a2a256204ac6910102021403f87dd0fbe1f8c3ea87bf0e7a1e440ab8ded21d224b404b80950a2a218c4818ba508e224e204bc085097e157405484f311ba0b2448040959292241c0598866811b020404288bd0a2a230445b84bf0aba4ce405487dd11661f541ab84f30c2e24b203cc081010a020c70f90ad1cba1f7c1f2880b00f2043c426808d1172279c2d88e2911ae23243168265125902360428081215a0f9c45b40638d2201fc46280dd00c6257428a894d124a0444045890d0592239c046819b127a2e94435408d810a01fc046408b9cf637b2031c0dd118a02040418063129a022c4868ded1c561e2c3c6878f03fa1ddc3df880b0e7637940ab810910d60e5404a8f9f016225f47148978812b1554042807f127a11bc1f289c50d0a13aa045c8c501ba018c4a686cd0592239c31289c510d5018e8eb92290f9e24343be82c9279a239a01ec019132a25d40458963097e020404287cb0a6605543f187911bda00f4031408b8f9614540458154807b266c16487cb11da055401e89630a2a022e04c80798222397201ec0810ace14c200cc03d00321f2c1648691010201fc06e8079211a3a1c2a4808b012a077c08781950e6e1ddc3e4943509ae19b417b88b707ce22e204ac08500fe)))) (q (q (ReplayFast.packedGroup 6 0x1601286bd000a00442914005804a0e1c01280110aee1f2c21c81fd009a00843279305000a4e1c03f404d804a0e642bb87cb0dd210e40fe87b50022056418186e5175a316c563810d0d422e04048877d000220e427480c0807f168440c8651257e264a016c0311e761c3a012c6bd000e1f2c13b802d0fee009437289971766320c35082d313a2044404693ab1936497c41883e700461b04630906700090096372803104ee2ecc350803f0a9a1f2c3fb8025005a251c5fb804d1492043451080051112108a026c031128e0e54a0a8213216231f401d800504d2090c1c58012804b09dc35e8025132d00fe35e81f8804b1b94012403780620e4c02a92111dc238341e1402580620094512800504ee00c45128cd7072631940d093f5216a233c0118b4d095e118c630844719d6091c740402580620e4c0168277000e00fc3728bb319ae0d246328023095e00946308d6903fa111c01b81931c8e0904675403f80620e4c0168277000e3b2c63e854f010e07f43728037976629246418c6106920782016c7cb04ee101a011c0230ea60182011c0370f960374039800700c201341cd81fd007e32b4150808f004631441f4805f0c2a00b4020405f80620e6c150809d0536017c85291c3267e0682039c031009a1f2c59f802318a200fc6568061000e0fa40398be505aa09cc65b8a25267901ce366803f195a001c02687cb167e0184776809918e1013699e8abb00e62f94018808b00c215443e58b3f007e32b40548129072a0132054c75700c1020e0188da280e700c4030803f1b4632b2033c3e9000d008e0338031011601cc5f2808317420e8c16d80610aae0e5463e920d196e166c0118abb036a1e2c3fc80070f962cfc0ff8fa11a6a31c2011c0310aae0e5436c8c7d014a4c1c94c80230e2609143304083806201842ab83950db2020c55d80a525323a5a041c03100c2155c1ca8c7d196e1b64022807317ca25fc12e8083167e1ab41a78e1a8107166c00a834320fe07b203ac38f22f101ce0188ba500c101c61c381ba80c3018c0304067807e32b2030c06700c2025c0388037195a025c5d082d318e21f2c00383eb018d01be1f6806f09b501c601b803100ce018404b87cb146e2e846568073072601c406e854d1ca6022c5f2810d0746085412a84af241d01ce0388097157607fc5d082d3146e1f2c0398cb701ba09cc257800707d23142039c0310a9a22244a3800700822f943008599021a1922038c0972679019e01b8097007d00862d083870c36315401040618f96025c01b8b3e809b31f465b403f80224cf201bc6e5011500c601f902500621b4c36a86910d2a1a5c120931701c2270c01b8247047617c436a82a10da61a4c34883691aaa356c6b280010b6e0a2c564403f807e1b9401886d30daa1a5434b80e111e900fe81280310da61b5434a8697262e09040708075006e356c0008d550476355c1538a02806f1a5434b8120806300c434886950b26148a018c6950d2600c4348806707f900c68128037000e00c434a869700c210c421a804d095a00fc6e38dd301a635d40a28f1b2352354201fc007086a10c433980710cc239e401f81491b2d01c600384310d261a4434a84af18ee01c4256858b0d2e05240a78243004a062c085807301a63c6c8d48d4a80e71b4c36a8d8b034a3952038ce3501a605246bf4067895e148a030c6910d2a148c6e2858b00c2034c0a48d8680c337140de8e3101c6001c03080711cc2197c2478e6f055602c43f680d51b8a06f436986930daa1a4434a86970a3e13b42b886e11ca24d2419181a50b82359201bc00700621a4c348869500ce364c0698523006e39d2033c1491b9d00de21884af07fa399a018cd1300ce00c467486910d2a146c0398d0b09e200dc81240738d2a1a4428d84af0d260ff468388c7095a001c204842b19ea40940318819068a1a6c00280730d8100c603386930ce21a4434a8413092e001c02684af096a0ff48138d071a02231c031902101061e5c01886611a2e036c35f892f000900c620986d30ce21a5434b82430c2a3c6c0128905006246a472d881080e720dc21e404d8d220132033cd130d221a54812851f09da140429180379a16123c0338cfd0d261a54257800707fa33bc0548d07037a345c1e5865f1a3600dc975841f047a01ca06dc5ed0d8a361206ac6910d2a148c28f85930825034e34886950a02147a038c07101b602a605487211a1502a621784331a0d025677589c280e733dc68585d71a3501b635283a324d9001e3e58095000d00ee98b88331bf1001e06f815d000e018c13b40218b42171c2e48693040e198423f89470a85001e01d8d270bf6001c5bc8c3f0d4e008461082d300da303c25e86f30f8a11e2003c00701be057401d859b0b3230ec15c804080db00ec003838d0d9a1c1c5c9400781be05745498b79187e1a9c0108c210f962c3416981ff00da30ec2cd8073180e31e40f580070152303c2898b928153166c25e93d480e7037c0ae8a9300da30ec2cd87cb161a07fc5bc82d3187e1a9c01d802118424c140b88c0f142e12f40898d9880db037c0ae88890082166406a8b9300761b341c48b790f962c3416980df187e1a9c0108c210e0e303c463839f026d00ee01d8a9300da0e1c0b9406d80761cd4549403b97921f2c58680a90076037c073815c807705f40b940218bf6) (q (ReplayFast.packedGroup 6 0x104400340c1802202ee0418004807b055c0ad80ab03fe00f205ac3a903fe29f2046c0b5095e233c05a80250726491c25684b50a0e02341018c26811b0e4c05a86c9011902d6291800f8e6a01b41c9800f0a9a1c1c063808f26424a240ed84af0175003e46787cb001e03cc05a9307262e03041c9865f01d2076c03f8b5b096e2d3407782e302f90306983806d062e491c330824d093648e40748cf103ea206461340b5919e01b418b87cb001e03cc0c282bb04aa008c0038387000a0e4c92381fd03de0a541208243041a4a643308dab16b619044a793a30776054c1bb82710182005c6b4859b1b92189c40787f923060f9421a80b481e7233c18b802300da0e4c0d5829f0482090c330812b08f6253c5ad80f3103903f683680fc82fb4c140368017070e00140a28159026e0c5c0118735000e043c1f486030f7a4dca0b8c55b168e05c2013c61500810016002802680f3001403c404d800a013201cc005007105ee00281e882f300140f140d1800a0342064c005019102fe00280be80830014020414b800a052a0bbc005067d05ce00288c682e30014188416b800a115a0b4c00523cd059e00288d282cb001443c4163800a181a0aec0051739056e0028bde82af001459a4155800a31120a4c005170d051e0028c4a828b001462c413f800a287209bc005148104d600289d4825b001457d4125800a2baa091c0051729047e0028aa6823700145624113800a2b5a087c0051755041e0028c6a8203001460040fb800a329a07bc005199d03c60028bbe81db001464640e5800a2f42071c005150903860028b6681b700145ea40d5800a2d72066c00514f103160028a08815b001452a40ab800a2aca04ec00514cd022e00289ee810300144ff401784de001400b87cb0b62022c5fe808100460e4c0128a51265e04340b091cf1355022e002809d1912020401184bd0f9616c404582d300aa446204ec6cd002e0e4c383826e811700140664081802e0e4c076826e802f02b4002801717fa2b4c3e585b10116009c0ff809d0102008c055805515d21de43828a5118ce1be46848e9311de04343a38224815b12bc13740ab800a005c5fe8ad30f9616c4045802703fe0274137805515d21dec3e687790ff632240e9806f095e319a040c0050f9616c4569808b004e07fc00b8bfd00aa2ba43b99265013a09bc5288ce10a4a058440b86df010214bc2898c5c813b09bc002809d072a1f2c2d88ad30116009c0ff801717fa15443ab881702be06bc1e790b1002612bc0558355250d02760028395002e0e7499280f6802f1f2c00b408b800a02b40088cca802f00140568ccb002e2944008808a802f00140568ccb1a4e2eec569809d0b9e001467086a70b620e24366801101aa009c06e8c6703fe4edc08680910ef21dec886872d0e0a1cec0af8255002e06741c180e5073a0eb40e091490ed9027600280ad1996349c5dd85b107121b3456980410022035401380dd18ce4edc3bc87fb013902b600286e719c102963008006813b1cbc003408b82e2009a03ec4c300450016031800480db00dc77640658a76008a022c96b004500ee1f38006806f00dc1ca8877006e0e5414d933f05062f9c3d187b100ca0a9c0f381b7078638540ed80ad083a059201bc395174642c499086cf0d961b243668283072a031411a81a5036e0274052829517ce1c6c96d81db1c2a032c6768d69015a122c6754025870e1cd42a88013004a4a240454025804a004c39a90b1006e03c41ca803b01b60c5c6b493351a1a008c0ea881c804b42c41ca855106c21cd43e58037004a0ff407088c719c6022a013c055004e2fd466c899700fa01145d883a30aa20e5408082d5057e1e040718c8100da144c64c40e3932e01f40228bb101c6008c080802711b22fd203ec99700fa32040138bf502020b5417880dd000e4eac2578c7680fb040417880dd004e2fd4523810d1bca1dcc3bf899705aa33644d38513193201b42bd8bb0804f03ec4cb87cb169e041c523810d004e349c02a851300f9041e4cb8079004f0e243668c99020e349c5d88997004e2e3406387070aa232046d78a46820f1f2c5a780fb171a0e24366899701aa28443ee8777020e291c69389731761041e4cb8c9901f61b341c48cd901aa317c0118cd5008a12a45d840fb932e009e0878545011e130c071802711aa2b245238c5f0122038c3e58107169e03ec000410f9902009c02a87cb118e2d3c9d58d27079903ee07d80e39ac21b2c07141078242336406e8109169e041c5d882d31b961dcc3bf8513193201b490a8bf502170e7492941078242269c289857a820b00bc76140458e6a0e542a8808701c6199436488e906aa1a1c36480450676386a03cc38f0aa2031c36680d5011e13d4289807882070e5406341018f962d3a07dc10d148d03de5dd8bfd0746338206fca65049a06c406f40b581f602d429480f6816b02d47ac40fb9ea210bc7ab40f983fe0bf2018c0311c6d03d601881d881e300c451240ed80623192073c0311629038e018941481bf00c438740db8062068206ac0312405034e0188340818f00c463e40c18062178a058c031105502a601893f4813300c407c408f8062394a046c03112b5022e018922c810f00c44a3407f80621b62039c0310d1d01860b089aa80bf00c45d240558f960372026cb35021a28c2010c5490045) (ReplayFast.packedGroup 6 0x10405280c725ea4f1c0034015802a198200fc61506aa14640088005095e1f2c0158067003e144c026808d02f601542a68041014a4bd400e87f5024a021c3bf802d905e04b2015c3a9021a04fa00ac6570cb214640088005002a020c45a84b5095e004c01580b0802b042432886570cb21f2c016810d002900b628c80170c820044002808d01aa0274018812d260a00b2018c59b00a60d54092402d8a32023404e80d50a26055c0088005002e166c2a683a90df23c540df807d030601240be84eb27ba1d1ca258dbf0446060413d83c3076213340978124802b1f2c28c808b0a32023409a81650022001400b805503fe00540629305027e019c13982d31a4e020200fc0d5021a02b200ec10d03ba020200dc561031e0212004c00321d2013a001c031000612b42904003809e17f4004805100ba00b441387cb003a153406e8003011e22240e740038006013c2fe800900622994116801d096a035c01b817900b6014402e801b005a209c09e87cb04362224100840b013a044c0668177014201dc0e0401d806200241fd800507ee007c0168827009e000c9d184b727d200cc00f801b003a026c1898719071a5002019c7cb07ca01ec03e8057009100c63e5800907f600141fb801f003600dc016804f0bfa0f9428993a3006a29940198031001e01ec366852d007e015e4448d32807f1304095818306f2494a018c5fd006100ce1fb851300364e8c06187cb003a0bbc1dd9321006614b201ac6b50982126424b935280672994018c5e50cc1002601b87cb009e00d401986b500ae0024341859f0061002601b80350066015c02786b509821f2c2fe800908021e7c018886503724c82004c5fd0066013c9058037006a015c35a85cf000616cc00883f324ce01ac0b193a3018612dc1f8803f27a61fcc1dd80d901d61db4990800901ea20b411a8999059e0eb415382a922f9015e02786b50982000c02b83f30b3e2c8a02bc6cd0982013c00185fd289636fc3cf81751b7a034c90585132746015c0c4813926b9015e366812b02da060a019c0570b26015c25684b5000600cc1c488048067013c14c8211006a015c0088dbf289636f440c84010f96153401b802d104e17f40c388cd011a00cc036839d028201a432680dd023a01cc20583bd02ee0322036c4ad002212d43e580030bfa00cc76c864d01ae08b41264057809e0a641088035006e00b441387cb2746030c9f4806d0776024ca258dbf080236f417781811032012412d8017147e313c02b808d088e3b5c4c2857d020101b601a93a327d2030c0278299042200b4413806d01260012036c7cb0b66512c6df84011b7a20640b8804900af005c3e58c4f011a111c019827b130a3fd44a891b8809304ac03240359d52013c23b881907ea12bc1f7802d104e1f2c00185fd0d6a015c1168229026200d4099864d011a1984024842d0fe2179404c840b1309015e02786b50bfa00b404683f5104e193432980de806f013c2fe822f0c9a2a22016c02d00ae04642aa8395036500b6027802d045a08bc11480370d021ad405383d307de20640368d5d04f601d41098c53016303a4996801280eb0e542aa80cf00ea22ec5ac4037809e00b4114822f045a000c1cc87cb0162028c6ae8037080200d4098811502de06a2058c04f005a08bc3e580a7006f02cc05880371aba206a053c3991d521002016c04f0bfa00b433f86890982288a016c3990aaa17f4053849707a20a643d2879f014612043268653005a0932053c04f0bfa17d424d865925f2271203dcd1f1032005c2cd8abf147e2614627809103fe1aaa027c7cb00f604ec07380f701aa023408980a507ea0e6435180c3020e02b424d865d009e029c078407b8dce04ec07380030bfa0f9405287cb07ea05641cc93a3018605141c3813702360ac43de87770d4610e424d865d00f607f402780eb021e4d941cb413b943617f4326836106bd041607c8f970eb5039e28c8011014b0104052800480e7146428984e90c9a20b409d804101ce006c00f813d0d6e01ca073c5fd0a32000c28984e90c9a20b4658813b00820a6400884df0a9a12bc200810507ae04f4073832f281104ee28c80a500dd01ce28984e90c9a17f44168cb10532137c0a18073003604ec09e81d11e1101ce001803501fe01cc2cf84af0801050e0178191027900860bf80210a22060c032802f28a902f61d4806700dd01a60468069013a022c00884af095a12d406a8005075200e437c806705621f0c39e819d033204240af80bd07fa0c9205ec15f02ce144c022815702c2159c09687971fcd01be008800480d30044002808d095e00e41d480d5013a022c0b384ad0df212d403382b10f7a1eec3fc87c90dda2024034829307fa3f8c7f6879700561b6c0968125256a4c2c6cd818d1fa236540374069800a0ea4033808b0a9a144c06e815700d2064c31180bd000206340a781431d1e4f7474641939fc63f647f68feb1b2213c47c84007886e001a0c7c433000d062e2178006831314942c240238a7a008a0c2c53f0045060e2a0802282ff1164011417d8af2008a0a9c575004504ae2a380228247151401140f38992008a077c6cb004503b635281ea8127004404940e9804a238a049c0930a41021607480851f960a147e94085810a0a2206dc0ed02460e8c06d40e185aa0b4c07040e9a2ce3ee4143916c818f))) (q (ReplayFast.packedGroup 6 0x154c2fe89c50426040c07793150cc2004c99a87310196002c40e400985e2004428a85130006003405285fd003a023400c88890cc20024259870d034e20cc9aa85bf049a0f7400d401da60a004628a80550a26000c002800d00c6003c00e801f0f96008400b8abf147e00440868c4080431454001800d001e029435a85fd1846169c49886510fca206424e91e9055a0df468f84fb0089007e00e8055014a1f2c4c28005000e24c400b80b9003e07fc55f401fa3061ffc3be93b701aa007c096401d80460012006c7cb001a154c28a800300c6130404380dd003a0f9428981a70212154c002808d09662afc008898501c24efc73f80250076005c3ee8a3f26aa165c3348bd30042110465480fc803b000c28a80dd0aa600140438063011a12bc4c28abf004a00749ab4011957e07fc00c400d801a1454001800500aa018c0088555000e144c4c2802582062afc00b80e1277d004628a8055000600142898a3f0022043455f4011930a2afc0278c4e801b145400740038c3600447ca8513004e0044001800900861c42001c0250a2a13941cc80111f2a144c03184c10a0604e401780ff000638cc1c388d5130a030c004827b0019000e02a8f49000607da012c0111f2a144c9d14011804a186c2748011004f406c6a493de804b186c28a80630c9e01041fa84ef073201544d6805903fa04241d285c71a92045c2cb801700e20e1c21d80250cc2110437d82fc804b005c092809d01aa04b405f80528047019c627400780be02ec06787cb01ba023405d809f00460014444800702a2010401283ed189d009608881048047030400cc08d1309001e0548f44800300041ce9253004a01340248029095e00f4000806300321f2c06e800700661dec39d87cd006a036c973801102e500660038025007e01343e5804901ba00a400b803d0002042c019877b0f9a1dcc376877d01c2386406d851302f200e425f866f0b3601ba000c03d004a013402487cb007e037400380010046018c00c87791016494c01b402380c600f40128029095e005c02680490f9600fc06e8007002200140118dcb0ef61cec3e68035004e02d40ff802b023d009e008800502e63102011c011000a0524068804a800300f40128029095e005c02680490f9600fc06e80070002349c0118019005212bc02680490ef61cec01a8123004a00a400b802d0f961fac03280f30a3d008e3e580dd000e00643b9877d0efe008c083814905a61a9c90a8011028e0014289859b1ac60552011c7790f7e111c008800500ce11b200cc97305fa00440684001807a00943e580dd000e000401b8047101e0d543bb8032800300f42578029009a012401f8025005a001c0918023004e006405781cd024e000200cc12300320612011c0170f9603746f282d5135608543b9815f0296097437680450046047c0798b130af600e201bc03d095e013402487cb004a0374003803700c2039201bc03d004a00a400b87cb007e037400384470022011c00283550b362264711803301c205a43b980ed0db6499401b403d804a013401687cb01aa011c1aa8050805312bc01487cb007e009406e803d009a00b401287cb01aa01460928069073a0e8c929812c809f019c9ab404da1620d5400983950aa212bc25a80e9266a01fa024c03f0f96009406e8007026a022c257813f0092005c008800503fe012e0338c4080931f2c04580dd005200f201fc025011900d62a6802d0f96001c022807d02be01940cb814d09d500b6012808d095e011c1aa87cb004a03740038011000a00b401e8017007e07fc620803500ce052201ac007004a0044002802d0f96037401f80f90ee61dfc0238355095e00f400b81ff188200d41699215073a019c083812924a6039201fc025008e0d543e580dd095e00b401e8017006a001c066811305a6372c3b9877f105e485408580e2807b00440028007111201040528599007629f4066806725ba372a01dc1ff1f5e03e201ac02d004a004400284af008e0d54003803502a600ea01ac0250022001401684af008e0d540038035007705740a380ab05a6019c23e4035805a12bc02383550f96009406e8007007603346e58773004a12bc003802d007629f42ad9265072200d201dc7cb0022001406e81ff1882144c0b9403982ba02ac07d81b502b500de00880050b3618843e580dd007a4a2c1c8851302d500b60128011000a12bc02383550f96001c1d4809d024a03540168017006e055c0a98447007201e4096929b247e06d201cc3a9017a00e423987bd0f9250342898292806f009425787cb008e0d54092802d002e035404e8011000a037401b81c7010604b201bc04706aa13b4a2980250f96049409784af017a001c01c86f9000232847c8402d8f96035405e83a90022001406e80071112010405292f50fea1ff43bf87cd00560a4c2a68513010e00b40ab40358a26047a019c0e105ed009e01380e2805700ec26e402781220392012c5170a3243a41b087cb000e00448588a1b0c3e048404484af06be41f41fe80b720ea062c83b4007812e001a00ac7cb0c8202fc0138660800f1f2c00380150129007e71281b4802b1544084940f004a12bc0258e27072a1fc403f40078212153428c8011011a0014003940f072a06b40418d5d1e56131c0e68012800f011c28c8011095e001428987cb009a00ac033801f002a) (q (ReplayFast.packedGroup 1 0x148a001c011260a145400780070a2a000c002800d014a1f2c04e80d5025a011c44480150062005a003c0110a2a000c00680630982002405180070cce) (ReplayFast.packedGroup 0 0x4b80050006000429040058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38500 : (runProg 6 (evenMask 217) (s38500,get4 s38500 0) p38500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h80 h84 h96 h100 h104 h108 h118 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38500 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,Z7040,(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R Z4965 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1761 u100 100),(R Z5586 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2669,Z6410,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4120 u127 127),Z7137,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,Z5227,Z1075,Z1075⟩,⟨(R u104 Z1963 104),Z5777,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2957 121),Z6668,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4375 u100 100),(R Z7298 u80 80),(R u65 Z428 65)⟩,⟨Z1325,(R Z5353 u100 100),Z1325,Z1325⟩,⟨(R u108 Z2224 108),Z5990,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,(R Z6787 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z646,Z4642,(R Z7578 u88 88),Z646⟩,⟨Z1496,Z5457,Z1496,Z1496⟩,⟨Z2449,(R Z6192 u88 88),Z2449,Z2449⟩,⟨Z3574,Z6899,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,Z7058,(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z5013,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1805,(R Z5685 u100 100),Z1805,Z1805⟩,⟨Z2719,Z6468,Z2719,Z2719⟩⟩,⟨⟨Z289,Z4238,Z7170,Z289⟩,⟨(R (R Z1128 u88 88) u118 118),Z5266,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u71 Z2019 71),(R Z5810 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6729,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4478 u100 100),Z7354,(R Z489 u76 76)⟩,⟨Z1372,Z5375,Z1372,Z1372⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6032,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3427,Z6815,Z3427,Z3427⟩⟩,⟨⟨Z684,Z4680,(R Z7636 u88 88),Z684⟩,⟨Z1565,Z5486,Z1565,Z1565⟩,⟨(R u121 Z2538 121),Z6248,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,Z6923,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7080 u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z5040,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨Z2825,(R Z6530 u88 88),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4279,(R Z7200 u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5293,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z5841,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6748,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z545,Z4535,(R Z7446 u80 80),Z545⟩,⟨Z1392,(R Z5396 u127 127),Z1392,Z1392⟩,⟨Z2346,Z6080,Z2346,Z2346⟩,⟨Z3470,Z6845,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z4719 u127 127),(R Z7690 u88 88),(R u7 Z719 7)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5523 u100 100),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2589,(R (R Z6308 u80 80) u88 88),Z2589,Z2589⟩,⟨Z3677,Z6961,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,Z7108,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,Z5202,Z1038,Z1038⟩,⟨Z1920,(R Z5742 u127 127),Z1920,Z1920⟩,⟨(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128),Z6602,(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4331,Z7254,(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5318,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2166 108),(R Z5871 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3231,Z6767,Z3231,Z3231⟩⟩,⟨⟨Z609,Z4594,Z7495,Z609⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5422,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2407,Z6134,Z2407,Z2407⟩,⟨Z3530,Z6872,Z3530,Z3530⟩⟩,⟨⟨Z773,Z4942,Z7753,Z773⟩,⟨(R u65 Z1704 65),(R Z5558 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R Z6358 u88 88),Z2649,Z2649⟩,⟨Z3739,Z7000,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,Z7044,(R u1 Z11 1)⟩,⟨Z897,Z4977,Z897,Z897⟩,⟨Z1765,(R (R Z5662 u100 100) u127 127),Z1765,Z1765⟩,⟨(R (R Z2689 u20 20) u56 56),Z6420,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4200,Z7143,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5247 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5784,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6708,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4388,(R Z7305 u80 80),Z440⟩,⟨Z1337,(R Z5358 u100 100),Z1337,Z1337⟩,⟨Z2232,Z6000,Z2232,Z2232⟩,⟨Z3359,Z6794,Z3359,Z3359⟩⟩,⟨⟨Z651,Z4650,Z7590,Z651⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5463 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R Z2453 u127 127),Z6204,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3591,Z6903,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,Z7062,(R u65 Z28 65)⟩,⟨(R u84 Z947 84),Z5019,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1815 u100 100),(R Z5691 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6488,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4247,Z7182,Z295⟩,⟨(R u7 Z1137 7),(R Z5276 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2058 104),Z5821,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3032 57),Z6734,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z4486 u100 100),Z7364,Z493⟩,⟨Z1377,Z5380,Z1377,Z1377⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3437,Z6819,Z3437,Z3437⟩⟩,⟨⟨(R Z699 u80 80),(R Z4691 u127 127),Z7646,(R Z699 u80 80)⟩,⟨(R Z1576 u32 32),Z5490,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u121 Z2547 121),Z6264,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z6930,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,Z7085,(R u1 Z45 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5046 u127 127),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1885,Z5720,Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6560,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4291,Z7212,(R u71 Z326 71)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5301,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2121 121),(R Z5846 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6752,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4555,(R Z7455 u80 80),(R u12 Z551 12)⟩,⟨Z1398,Z5401,Z1398,Z1398⟩,⟨(R u126 Z2382 126),Z6100,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,Z6850,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),(R Z4732 u127 127),(R Z7699 u88 88),(R u7 Z725 7)⟩,⟨Z1659,(R Z5530 u100 100),Z1659,Z1659⟩,⟨(R Z2608 u118 118),(R Z6324 u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3710,Z6973,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,Z7116,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R Z5207 u127 127),Z1047,Z1047⟩,⟨Z1924,(R Z5749 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z6620,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4340,Z7265,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),Z5323,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),Z5962,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6772,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z621,Z4603,Z7506,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5430 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2415,Z6158,Z2415,Z2415⟩,⟨Z3545,Z6885,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),Z4946,Z7776,(R u1 Z817 1)⟩,⟨Z1724,Z5566,Z1724,Z1724⟩,⟨Z2656,Z6372,Z2656,Z2656⟩,⟨Z3754,Z7007,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7050,(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R Z4994 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1773,(R (R Z5671 u100 100) u127 127),Z1773,Z1773⟩,⟨(R u84 Z2696 84),Z6428,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z267,Z4218,Z7150,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5253 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6716 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4396,Z7314,(R u12 Z456 12)⟩,⟨Z1346,Z5364,Z1346,Z1346⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3378,Z6803,Z3378,Z3378⟩⟩,⟨⟨Z657,Z4659,Z7596,Z657⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5468,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u104 Z2482 104),Z6212,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3596,Z6909,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7070 u80 80),(R u65 Z32 65)⟩,⟨Z958,Z5027,Z958,Z958⟩,⟨Z1822,(R Z5696 u100 100),Z1822,Z1822⟩,⟨Z2758,(R Z6502 u88 88),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),(R Z4252 u127 127),(R Z7190 u80 80),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5281,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2071 104),Z5828,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3047 121),Z6738,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,(R Z4500 u100 100),(R Z7413 u80 80),Z519⟩,⟨Z1384,Z5385,Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z6056,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,Z6827,Z3447,Z3447⟩⟩,⟨⟨Z703,Z4702,Z7658,Z703⟩,⟨(R u96 Z1580 96),Z5497,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2556,Z6284,Z2556,Z2556⟩,⟨Z3663,(R Z6938 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R Z7096 u88 88),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5052,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1897,Z5730,Z1897,Z1897⟩,⟨(R u120 Z2852 120),Z6570,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4307,Z7228,(R u71 Z330 71)⟩,⟨Z1235,(R Z5306 u127 127),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3199 126),Z6756,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z558 12),Z4571,(R Z7466 u80 80),(R u12 Z558 12)⟩,⟨(R u84 Z1422 84),(R Z5407 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2390 126),(R Z6110 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z6857,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),Z4930,(R Z7721 u88 88),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5540,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z6340 u80 80),Z2619,Z2619⟩,⟨Z3716,(R Z6984 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,Z4096,(R Z7122 u88 88),Z141⟩,⟨Z1058,Z5213,Z1058,Z1058⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5766,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6628,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4348,Z7275,(R u1 Z392 1)⟩,⟨Z1288,Z5330,Z1288,Z1288⟩,⟨Z2207,(R Z5972 u80 80),Z2207,Z2207⟩,⟨Z3320,(R Z6779 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z628,(R Z4619 u127 127),(R Z7520 u88 88),Z628⟩,⟨Z1478,(R Z5447 u100 100),Z1478,Z1478⟩,⟨Z2426,Z6168,Z2426,Z2426⟩,⟨Z3550,Z6889,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R Z4951 u127 127),Z7822,(R u65 Z845 65)⟩,⟨Z1744,(R Z5571 u127 127),Z1744,Z1744⟩,⟨Z2660,Z6380,Z2660,Z2660⟩,⟨Z3760,Z7020,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,Z7054,(R u65 Z20 65)⟩,⟨Z915,(R (R Z5001 u100 100) u127 127),Z915,Z915⟩,⟨Z1788,(R Z5676 u100 100),Z1788,Z1788⟩,⟨(R u120 Z2703 120),(R Z6452 u88 88),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z271,Z4224,Z7156,Z271⟩,⟨Z1119,Z5259,Z1119,Z1119⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5805,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3018,Z6721,Z3018,Z3018⟩⟩,⟨⟨Z484,Z4416,(R Z7332 u88 88),Z484⟩,⟨Z1363,Z5371,Z1363,Z1363⟩,⟨(R u108 Z2280 108),Z6024,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3386,Z6809,Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4670 u127 127),Z7620,(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5474,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z6918,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R Z7074 u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),(R Z5035 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5701 u100 100) u127 127),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2767 u118 118),(R Z6510 u88 88),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4271,(R Z7194 u80 80),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5288,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5834 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z6742,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4515,(R Z7428 u80 80),(R Z540 u76 76)⟩,⟨Z1388,Z5390,Z1388,Z1388⟩,⟨Z2339,Z6072,Z2339,Z2339⟩,⟨Z3455,(R Z6837 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z710 7),(R Z4708 u127 127),Z7675,(R u7 Z710 7)⟩,⟨(R u96 Z1585 96),(R Z5502 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6296 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3670,Z6952,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,Z7104,(R u65 Z69 65)⟩,⟨Z1025,(R Z5196 u100 100),Z1025,Z1025⟩,⟨Z1905,Z5736,Z1905,Z1905⟩,⟨(R u120 Z2858 120),Z6578,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z334,(R Z4312 u127 127),(R Z7242 u88 88),Z334⟩,⟨(R u57 Z1245 57),Z5313,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5862 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6762,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R Z4587 u127 127),(R Z7476 u80 80),(R (R u12 Z570 12) u44 44)⟩,⟨(R u84 Z1429 84),Z5413,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2396,Z6122,Z2396,Z2396⟩,⟨Z3519,Z6866,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z759 12),Z4937,Z7746,(R u12 Z759 12)⟩,⟨(R u65 Z1698 65),Z5551,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6348 u80 80),Z2634,Z2634⟩,⟨Z3733,Z6993,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4113,Z7131,(R u84 Z179 84)⟩,⟨Z1070,Z5220,Z1070,Z1070⟩,⟨(R u104 Z1952 104),Z5770,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2953 121),Z6646,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4364,(R Z7294 u80 80),(R u65 Z421 65)⟩,⟨(R Z1312 u58 58),Z5336,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 Z2219 108),Z5980,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3326,(R Z6783 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z635,Z4627,Z7533,Z635⟩,⟨Z1485,(R Z5452 u100 100),Z1485,Z1485⟩,⟨Z2431,Z6180,Z2431,Z2431⟩,⟨Z3568,Z6893,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z856 65),Z4959,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z5579,Z1757,Z1757⟩,⟨Z2664,Z6400,Z2664,Z2664⟩,⟨Z3778,Z7036,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,Z7041,(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z4967 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1762 u100 100),(R Z5656 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2674,Z6412,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4191,Z7138,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5230,Z1076,Z1076⟩,⟨(R u104 Z1965 104),(R Z5778 u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2958 121),Z6670,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4383,(R Z7299 u80 80),(R u65 Z430 65)⟩,⟨Z1326,(R Z5354 u100 100),Z1326,Z1326⟩,⟨(R u108 Z2225 108),Z5992,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3351,(R Z6790 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z647,Z4643,(R Z7582 u88 88),Z647⟩,⟨Z1497,Z5458,Z1497,Z1497⟩,⟨(R Z2450 u127 127),Z6196,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3575,Z6900,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,Z7059,(R u65 Z25 65)⟩,⟨(R Z942 u20 20),Z5014,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1808,(R (R Z5686 u100 100) u127 127),Z1808,Z1808⟩,⟨Z2735,Z6470,Z2735,Z2735⟩⟩,⟨⟨Z290,Z4240,(R Z7173 u80 80),Z290⟩,⟨Z1129,(R Z5267 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5812,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4482 u100 100),Z7355,(R Z490 u76 76)⟩,⟨Z1373,Z5376,Z1373,Z1373⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6034,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3430,Z6816,Z3430,Z3430⟩⟩,⟨⟨Z686,Z4686,(R Z7637 u88 88),Z686⟩,⟨Z1566,(R Z5487 u127 127),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z6252 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z6924,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7081 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z1011 84),(R Z5041 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1873,Z5712,Z1873,Z1873⟩,⟨Z2836,(R Z6532 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),Z4282,Z7203,(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5294,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z5842 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3107 108),(R Z6749 u80 80),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u12 Z547 12),Z4547,(R Z7447 u80 80),(R u12 Z547 12)⟩,⟨Z1393,Z5397,Z1393,Z1393⟩,⟨Z2347,Z6090,Z2347,Z2347⟩,⟨Z3471,Z6846,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R Z4720 u127 127),(R Z7691 u88 88),(R u7 Z720 7)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R Z5525 u100 100),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨Z2596,(R Z6316 u80 80),Z2596,Z2596⟩,⟨Z3679,Z6965,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,Z7110,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z5203,Z1041,Z1041⟩,⟨Z1921,Z5745,Z1921,Z1921⟩,⟨(R u57 Z2939 57),Z6604,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4332,Z7255,(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5320,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨(R Z3237 u61 61),Z6769,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z615,Z4595,Z7498,Z615⟩,⟨Z1447,Z5424,Z1447,Z1447⟩,⟨Z2409,Z6136,Z2409,Z2409⟩,⟨Z3531,Z6873,Z3531,Z3531⟩⟩,⟨⟨(R Z782 u32 32),Z4943,Z7756,(R Z782 u32 32)⟩,⟨Z1706,Z5559,Z1706,Z1706⟩,⟨Z2651,(R Z6360 u88 88),Z2651,Z2651⟩,⟨Z3741,Z7001,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z7045,(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R Z4978 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1768,(R Z5666 u100 100),Z1768,Z1768⟩,⟨(R (R Z2692 u20 20) u56 56),Z6422,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4214,Z7145,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5248 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5785 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6713,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z443 12),Z4390,Z7308,(R u12 Z443 12)⟩,⟨Z1339,(R Z5359 u100 100),Z1339,Z1339⟩,⟨Z2233,Z6002,Z2233,Z2233⟩,⟨Z3372,(R Z6795 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z652,Z4651,Z7591,Z652⟩,⟨(R u126 Z1533 126),Z5464,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2454,Z6206,Z2454,Z2454⟩,⟨Z3593,Z6905,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,Z7065,(R u65 Z29 65)⟩,⟨(R u84 Z948 84),(R Z5020 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1816 u100 100),(R (R Z5692 u100 100) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6492,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4248,Z7185,Z296⟩,⟨(R u7 Z1139 7),Z5277,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5822 u127 127),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3033 57),Z6735,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4491 u100 100),Z7377,(R u12 Z496 12)⟩,⟨Z1378,(R Z5381 u127 127),Z1378,Z1378⟩,⟨Z2313,Z6050,Z2313,Z2313⟩,⟨Z3441,Z6820,Z3441,Z3441⟩⟩,⟨⟨(R Z700 u80 80),(R Z4692 u127 127),Z7650,(R Z700 u80 80)⟩,⟨(R Z1577 u32 32),Z5492,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2548 121),Z6268,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R Z6934 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,Z7088,(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5047,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1893,Z5723,Z1893,Z1893⟩,⟨(R Z2849 u56 56),Z6562,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4292,Z7217,(R u71 Z327 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5302 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),Z5848,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6753 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z552 12),Z4558,(R Z7459 u80 80),(R u12 Z552 12)⟩,⟨(R u12 Z1404 12),(R Z5402 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u126 Z2384 126),Z6102,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z6853,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R Z4925 u100 100),(R Z7703 u88 88),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5531 u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),(R Z6326 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3712,Z6975,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R Z7118 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5210 u100 100),Z1049,Z1049⟩,⟨Z1931,(R Z5752 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4342,Z7269,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1279 121),Z5325,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z5964,Z2187,Z2187⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6773,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z623,Z4614,Z7510,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5443 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2418,Z6162,Z2418,Z2418⟩,⟨Z3546,(R Z6886 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z4947,Z7784,(R u1 Z823 1)⟩,⟨Z1726,Z5567,Z1726,Z1726⟩,⟨Z2657,Z6374,Z2657,Z2657⟩,⟨Z3756,Z7009,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,Z7051,(R u1 Z17 1)⟩,⟨(R u84 Z905 84),(R Z4995 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,(R Z5672 u100 100),Z1779,Z1779⟩,⟨(R u120 Z2697 120),Z6440,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z268,Z4219,Z7151,Z268⟩,⟨Z1107,(R Z5256 u100 100),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5795 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6717,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z459,Z4404,Z7322,Z459⟩,⟨Z1347,Z5366,Z1347,Z1347⟩,⟨(R u108 Z2269 108),Z6018,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3382,Z6806,Z3382,Z3382⟩⟩,⟨⟨Z663,Z4666,Z7599,Z663⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5469,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6222,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3608,Z6910,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R (R Z7071 u80 80) u88 88),(R u65 Z33 65)⟩,⟨Z969,(R Z5028 u127 127),Z969,Z969⟩,⟨Z1828,(R (R Z5697 u100 100) u127 127),Z1828,Z1828⟩,⟨Z2761,(R Z6504 u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),Z4255,(R (R Z7191 u80 80) u88 88),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5830,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z3048 121),Z6739,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z532,(R Z4506 u100 100),(R Z7417 u80 80),Z532⟩,⟨Z1385,Z5386,Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6060 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,(R Z6829 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z704 u80 80),Z4703,Z7661,(R Z704 u80 80)⟩,⟨(R u96 Z1581 96),(R Z5498 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,Z6288,Z2560,Z2560⟩,⟨Z3665,(R Z6939 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,Z7097,(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z5053 u127 127),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1899,(R Z5731 u127 127),Z1899,Z1899⟩,⟨(R u120 Z2854 120),Z6572,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4308,Z7231,(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z5856 u127 127),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6757,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z560 12),Z4582,(R Z7468 u80 80),(R u12 Z560 12)⟩,⟨Z1424,Z5408,Z1424,Z1424⟩,⟨(R u126 Z2391 126),(R Z6112 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6860,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),Z4932,Z7734,(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5541 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z6342 u80 80),Z2620,Z2620⟩,⟨Z3718,(R Z6985 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4100,(R Z7126 u88 88),(R u12 Z156 12)⟩,⟨Z1060,Z5216,Z1060,Z1060⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5767 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6632,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4352,Z7276,(R u1 Z398 1)⟩,⟨Z1302,Z5331,Z1302,Z1302⟩,⟨(R Z2210 u44 44),Z5974,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,(R Z6780 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z629,(R Z4620 u127 127),Z7523,Z629⟩,⟨Z1479,(R Z5448 u100 100),Z1479,Z1479⟩,⟨Z2427,Z6172,Z2427,Z2427⟩,⟨Z3563,(R Z6890 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R Z4954 u100 100),Z7830,(R u65 Z847 65)⟩,⟨Z1746,Z5572,Z1746,Z1746⟩,⟨Z2661,Z6390,Z2661,Z2661⟩,⟨Z3763,Z7021,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,Z7055,(R u65 Z21 65)⟩,⟨Z917,Z5005,Z917,Z917⟩,⟨Z1789,(R Z5678 u100 100),Z1789,Z1789⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6456,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z285,Z4228,Z7160,Z285⟩,⟨(R (R Z1124 u88 88) u118 118),Z5261,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5806 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3019 57),Z6724,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z485,(R Z4419 u127 127),Z7333,Z485⟩,⟨Z1364,(R Z5372 u127 127),Z1364,Z1364⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6026,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3388,Z6810,Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4671 u127 127),Z7621,(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5477,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R Z6236 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z6919,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7075 u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z5036,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1842 u44 44),(R Z5703 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2769 u118 118),(R Z6512 u88 88),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4274,(R Z7195 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z5290,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z5837 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u127 127),Z6745,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4519,(R Z7432 u80 80),(R Z541 u76 76)⟩,⟨Z1389,Z5392,Z1389,Z1389⟩,⟨Z2342,Z6074,Z2342,Z2342⟩,⟨Z3456,Z6840,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),Z4714,Z7676,(R u7 Z713 7)⟩,⟨(R Z1605 u127 127),Z5504,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6298 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3671,Z6953,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4075 u100 100),Z7105,(R u65 Z70 65)⟩,⟨Z1028,Z5197,Z1028,Z1028⟩,⟨Z1911,(R Z5737 u127 127),Z1911,Z1911⟩,⟨Z2863,Z6580,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z335 7),Z4316,Z7249,(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5315 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5864,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3219 64),Z6763,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R u12 Z571 12) u44 44),Z4590,(R Z7477 u80 80),(R (R u12 Z571 12) u44 44)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5414 u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2401,(R Z6126 u88 88),Z2401,Z2401⟩,⟨Z3521,Z6867,Z3521,Z3521⟩⟩,⟨⟨Z762,Z4938,Z7747,Z762⟩,⟨(R u65 Z1700 65),Z5552,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z6350,Z2637,Z2637⟩,⟨Z3735,Z6994,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4115,Z7134,(R (R Z189 u76 76) u100 100)⟩,⟨Z1072,(R Z5221 u127 127),Z1072,Z1072⟩,⟨(R u104 Z1954 104),Z5772,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2954 121),Z6648,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4366 u127 127),(R Z7295 u80 80),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5338,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2220 108),Z5984,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3328,(R Z6784 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z638,Z4628,Z7568,Z638⟩,⟨Z1487,(R (R Z5453 u100 100) u127 127),Z1487,Z1487⟩,⟨Z2438,Z6184,Z2438,Z2438⟩,⟨Z3569,Z6894,Z3569,Z3569⟩⟩,⟨⟨Z859,Z4960,Z859,Z859⟩,⟨Z1758,(R Z5580 u127 127),Z1758,Z1758⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,⟨Z3780,Z7037,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R Z7042 u88 88),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z4972,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,(R Z5658 u100 100),Z1763,Z1763⟩,⟨Z2680,Z6414,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4192,Z7139,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5233,Z1077,Z1077⟩,⟨(R Z1975 u118 118),Z5781,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2959 121),Z6672,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4384,(R Z7300 u80 80),(R u65 Z431 65)⟩,⟨Z1328,(R Z5356 u100 100),Z1328,Z1328⟩,⟨Z2226,Z5996,Z2226,Z2226⟩,⟨Z3353,(R Z6791 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z649,Z4644,Z7588,Z649⟩,⟨Z1498,Z5459,Z1498,Z1498⟩,⟨(R Z2451 u127 127),Z6200,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3578,Z6901,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,Z7060,(R u65 Z26 65)⟩,⟨Z943,Z5015,Z943,Z943⟩,⟨(R Z1813 u100 100),(R Z5687 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6472,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4245,Z7174,Z293⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5813 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),Z6732,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,(R Z4483 u100 100),Z7356,Z491⟩,⟨Z1374,Z5377,Z1374,Z1374⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3433,Z6817,Z3433,Z3433⟩⟩,⟨⟨Z695,Z4687,(R Z7641 u88 88),Z695⟩,⟨Z1568,Z5488,Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z6256,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z6925,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3887,Z7083,(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),Z5042,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1877,Z5715,Z1877,Z1877⟩,⟨Z2837,Z6536,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),Z4283,(R Z7204 u88 88),(R u71 Z324 71)⟩,⟨(R Z1177 u88 88),Z5296,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2117 121),Z5843,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3117 108),Z6750,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u12 Z548 12),Z4548,(R Z7450 u80 80),(R u12 Z548 12)⟩,⟨Z1394,Z5398,Z1394,Z1394⟩,⟨(R u126 Z2377 126),Z6092,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z6847,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z4730 u127 127),(R Z7695 u88 88),(R u7 Z722 7)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R Z5526 u100 100),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨Z2602,(R Z6318 u80 80),Z2602,Z2602⟩,⟨Z3707,Z6969,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,Z7111,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5204,Z1044,Z1044⟩,⟨Z1922,(R Z5746 u127 127),Z1922,Z1922⟩,⟨(R u57 Z2940 57),Z6608,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4334,Z7259,(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5321,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2173 108),Z5958,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6770,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z618,Z4596,Z7502,Z618⟩,⟨Z1461,Z5426,Z1461,Z1461⟩,⟨Z2412,Z6138,Z2412,Z2412⟩,⟨Z3533,Z6881,Z3533,Z3533⟩⟩,⟨⟨Z811,Z4944,Z7757,Z811⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨Z2652,Z6368,Z2652,Z2652⟩,⟨Z3750,Z7003,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,Z7046,(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R Z4992 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1770,(R Z5667 u100 100),Z1770,Z1770⟩,⟨(R u120 Z2693 120),Z6424,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4216,Z7146,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5249 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5788 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6714,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4391,(R Z7309 u88 88),(R u12 Z452 12)⟩,⟨Z1340,(R Z5361 u100 100),Z1340,Z1340⟩,⟨Z2234,Z6004,Z2234,Z2234⟩,⟨Z3373,Z6796,Z3373,Z3373⟩⟩,⟨⟨Z653,Z4654,Z7594,Z653⟩,⟨(R u126 Z1535 126),Z5465,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u64 Z2464 64),Z6208,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3594,(R Z6906 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7066,(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z5021,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1817,(R Z5693 u100 100),Z1817,Z1817⟩,⟨(R Z2745 u61 61),(R Z6496 u88 88),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z297,(R Z4249 u127 127),(R Z7188 u80 80),Z297⟩,⟨(R u7 Z1141 7),Z5279,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5826,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z3034 57),Z6736,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4495 u100 100),Z7385,(R u12 Z499 12)⟩,⟨Z1379,Z5382,Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z6052,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,Z6823,Z3443,Z3443⟩⟩,⟨⟨(R Z701 u80 80),Z4693,Z7651,(R Z701 u80 80)⟩,⟨(R Z1578 u32 32),(R Z5493 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2550 121),Z6270,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3658,(R Z6936 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,Z7093,(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5049,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1894,(R Z5724 u127 127),Z1894,Z1894⟩,⟨(R Z2850 u56 56),Z6564,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4294,Z7221,(R u71 Z328 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5303,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2125 121),(R Z5849 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6754,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z554 12),Z4559,(R Z7461 u80 80),(R u12 Z554 12)⟩,⟨(R u12 Z1410 12),Z5403,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 Z2386 126),Z6104,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6855,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),Z4928,(R Z7712 u88 88),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5535,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u118 118),(R Z6328 u80 80),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3713,Z6976,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,(R Z7120 u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5211,Z1051,Z1051⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5759,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6624,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4343,Z7270,Z387⟩,⟨(R u121 Z1280 121),(R Z5326 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨Z3318,Z6776,Z3318,Z3318⟩⟩,⟨⟨Z625,Z4616,(R Z7515 u88 88),Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5445 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,Z6164,Z2423,Z2423⟩,⟨Z3547,Z6887,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),Z4948,Z7797,(R u65 Z840 65)⟩,⟨Z1729,Z5568,Z1729,Z1729⟩,⟨Z2658,Z6376,Z2658,Z2658⟩,⟨Z3757,Z7013,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,Z7052,(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z4996 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,(R Z5674 u100 100),Z1782,Z1782⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6444,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z269,Z4220,Z7152,Z269⟩,⟨Z1108,(R (R Z5257 u100 100) u127 127),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5800,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6719,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,Z4408,Z7326,Z473⟩,⟨Z1349,Z5367,Z1349,Z1349⟩,⟨(R u108 Z2271 108),Z6020,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3384,(R Z6807 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R Z674 u46 46),Z4667,Z7602,(R Z674 u46 46)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5471,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6224,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3609,Z6911,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R Z7072 u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z5031,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1834,(R Z5698 u100 100),Z1834,Z1834⟩,⟨Z2764,(R Z6506 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),Z4260,(R Z7192 u80 80),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5284 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5831 u127 127),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z3058 121),Z6740,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,(R Z4508 u100 100),(R Z7420 u80 80),Z535⟩,⟨Z1386,Z5388,Z1386,Z1386⟩,⟨Z2330,Z6066,Z2330,Z2330⟩,⟨Z3452,(R Z6831 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z705,Z4704,Z7667,Z705⟩,⟨(R u96 Z1582 96),Z5499,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2563,Z6292,Z2563,Z2563⟩,⟨Z3666,(R Z6940 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,Z7099,(R u65 Z67 65)⟩,⟨Z1023,(R Z5056 u127 127),Z1023,Z1023⟩,⟨Z1902,Z5732,Z1902,Z1902⟩,⟨(R u120 Z2855 120),Z6574,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4310 u127 127),Z7232,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5309 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5858,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6758,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z563 12),Z4583,(R Z7471 u80 80),(R u12 Z563 12)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5410,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 Z2393 126),Z6114,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z6861,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z751 71),Z4935,Z7735,(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5549,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6344 u80 80),Z2623,Z2623⟩,⟨Z3719,(R Z6986 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4102,Z7129,(R u12 Z159 12)⟩,⟨Z1064,Z5217,Z1064,Z1064⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5768,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6642,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4356,Z7280,(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5333,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2212 u44 44),Z5976,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3322,(R Z6781 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z631,Z4623,Z7524,Z631⟩,⟨Z1481,(R Z5449 u100 100),Z1481,Z1481⟩,⟨Z2428,(R Z6174 u80 80),Z2428,Z2428⟩,⟨Z3564,Z6891,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),Z4956,Z7840,(R u65 Z849 65)⟩,⟨Z1755,Z5575,Z1755,Z1755⟩,⟨Z2662,Z6392,Z2662,Z2662⟩,⟨Z3775,Z7024,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z7056,(R u65 Z22 65)⟩,⟨Z932,Z5010,Z932,Z932⟩,⟨Z1790,(R (R Z5679 u100 100) u127 127),Z1790,Z1790⟩,⟨(R u84 Z2707 84),Z6460,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z287,Z4230,Z7161,Z287⟩,⟨(R (R Z1125 u88 88) u118 118),Z5262,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u71 Z2016 71),Z5807,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4420 u127 127),Z7337,(R Z487 u76 76)⟩,⟨Z1365,Z5373,Z1365,Z1365⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6028,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3390,Z6811,Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4672 u127 127),Z7622,(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6240,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z6920,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7076 u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1005 84),Z5037,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5704 u100 100) u127 127),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2770 u118 118),(R Z6524 u88 88),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z4275,(R Z7196 u80 80),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5291 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6746,Z3071,Z3071⟩⟩,⟨⟨(R Z543 u76 76),Z4523,(R (R Z7438 u80 80) u88 88),(R Z543 u76 76)⟩,⟨Z1390,Z5393,Z1390,Z1390⟩,⟨Z2344,Z6076,Z2344,Z2344⟩,⟨Z3458,Z6841,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),Z4715,Z7677,(R u7 Z714 7)⟩,⟨(R u96 Z1633 96),(R Z5505 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6300 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3674,Z6957,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4076 u100 100),Z7106,(R u65 Z71 65)⟩,⟨Z1032,Z5199,Z1032,Z1032⟩,⟨Z1914,Z5738,Z1914,Z1914⟩,⟨(R Z2877 u127 127),Z6592,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4323 u100 100),Z7250,(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5316,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5865 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3220 64),(R Z6764 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z4591,(R Z7486 u80 80),(R (R u12 Z572 12) u44 44)⟩,⟨(R u96 Z1433 96),(R Z5417 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2402,(R Z6128 u88 88),Z2402,Z2402⟩,⟨Z3522,Z6868,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z769 12),(R Z4940 u100 100),Z7748,(R u12 Z769 12)⟩,⟨(R u65 Z1701 65),Z5554,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6352,Z2645,Z2645⟩,⟨Z3737,Z6995,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,Z4116,Z7135,Z194⟩,⟨Z1073,(R Z5223 u100 100),Z1073,Z1073⟩,⟨Z1957,(R Z5773 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z6652,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4367 u127 127),(R (R Z7296 u80 80) u88 88),(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5339 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2221 108),(R Z5986 u88 88),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3331,(R Z6785 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z641,Z4635,Z7569,Z641⟩,⟨Z1490,Z5454,Z1490,Z1490⟩,⟨Z2440,Z6188,Z2440,Z2440⟩,⟨Z3570,Z6895,Z3570,Z3570⟩⟩,⟨⟨Z864,Z4961,Z864,Z864⟩,⟨(R Z1759 u100 100),Z5582,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2666,(R Z6406 u88 88),Z2666,Z2666⟩,⟨Z3782,(R Z7038 u80 80),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,Z7043,(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z4974,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1764 u100 100),(R Z5661 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6416,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4196,Z7142,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5234 u127 127),Z1079,Z1079⟩,⟨Z1977,(R Z5782 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6704,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,Z4387,(R Z7301 u80 80),Z436⟩,⟨Z1336,(R Z5357 u100 100),Z1336,Z1336⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨Z3357,(R Z6792 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z650,(R Z4648 u127 127),Z7589,Z650⟩,⟨Z1499,Z5462,Z1499,Z1499⟩,⟨(R Z2452 u127 127),Z6202,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3589,(R Z6902 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,Z7061,(R u65 Z27 65)⟩,⟨(R u84 Z945 84),Z5016,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1814 u100 100),(R Z5688 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6484,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4246,Z7176,Z294⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z5816 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R Z6733 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4484 u100 100),Z7359,(R Z492 u76 76)⟩,⟨Z1375,Z5378,Z1375,Z1375⟩,⟨Z2308,(R Z6044 u80 80),Z2308,Z2308⟩,⟨Z3434,(R Z6818 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z696,Z4688,Z7645,Z696⟩,⟨(R Z1574 u32 32),Z5489,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2544 121),Z6260,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3649,Z6926,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R Z7084 u88 88),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),Z5045,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1879,(R Z5716 u127 127),Z1879,Z1879⟩,⟨Z2839,Z6548,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),Z4286,Z7205,(R u71 Z325 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5297 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2119 121),Z5845,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u128 128),Z6751,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4552 u127 127),(R Z7451 u80 80),(R u12 Z549 12)⟩,⟨(R u12 Z1397 12),Z5399,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 Z2380 126),Z6098,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z6849,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),(R Z4731 u127 127),(R Z7696 u88 88),(R u7 Z723 7)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R Z5527 u100 100),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨(R Z2607 u118 118),(R Z6322 u80 80),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3708,Z6972,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,Z7112,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5206,Z1046,Z1046⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,⟨(R u57 Z2941 57),Z6618,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4339,Z7262,(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z5322,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),Z5960,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6771,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z620,Z4602,Z7505,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5429,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,Z6142,Z2413,Z2413⟩,⟨Z3534,Z6884,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),Z4945,Z7767,(R u1 Z814 1)⟩,⟨Z1723,(R Z5565 u127 127),Z1723,Z1723⟩,⟨Z2655,Z6370,Z2655,Z2655⟩,⟨Z3753,Z7006,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7047,(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R Z4993 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1771,(R Z5670 u100 100),Z1771,Z1771⟩,⟨Z2694,Z6426,Z2694,Z2694⟩⟩,⟨⟨Z247,Z4217,Z7149,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5252 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5791,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),Z6715,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4392,Z7310,(R u12 Z453 12)⟩,⟨Z1341,(R (R Z5362 u100 100) u127 127),Z1341,Z1341⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨Z3375,Z6800,Z3375,Z3375⟩⟩,⟨⟨Z654,Z4655,Z7595,Z654⟩,⟨(R u126 Z1536 126),Z5466,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6210,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3595,Z6907,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7069 u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5022,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1821,(R Z5694 u100 100),Z1821,Z1821⟩,⟨Z2757,(R Z6500 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z298,(R Z4251 u127 127),(R Z7189 u80 80),Z298⟩,⟨(R u7 Z1143 7),Z5280,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5827 u127 127),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z3046 121),(R Z6737 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4496 u100 100),(R Z7405 u80 80),(R u12 Z503 12)⟩,⟨Z1381,Z5383,Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),Z6054,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,Z6826,Z3446,Z3446⟩⟩,⟨⟨(R Z702 u80 80),Z4696,Z7654,(R Z702 u80 80)⟩,⟨Z1579,Z5494,Z1579,Z1579⟩,⟨(R u121 Z2551 121),Z6272,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,(R Z6937 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,Z7095,(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),(R Z5050 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1895,Z5727,Z1895,Z1895⟩,⟨Z2851,Z6568,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z329 71),Z4306,(R Z7227 u88 88),(R u71 Z329 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5305,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2126 121),(R Z5852 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),Z6755,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4570,(R Z7465 u80 80),(R u12 Z557 12)⟩,⟨(R u96 Z1421 96),Z5406,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2388 126),Z6108,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z6856,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),Z4929,(R Z7720 u88 88),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5537,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6338 u80 80),Z2613,Z2613⟩,⟨Z3715,Z6980,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4095,(R Z7121 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z5212,Z1054,Z1054⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5760 u127 127),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6626,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4344,Z7272,(R u1 Z389 1)⟩,⟨Z1282,(R Z5328 u100 100),Z1282,Z1282⟩,⟨Z2202,(R Z5970 u80 80),Z2202,Z2202⟩,⟨Z3319,Z6777,Z3319,Z3319⟩⟩,⟨⟨Z626,(R Z4618 u127 127),(R Z7516 u88 88),Z626⟩,⟨Z1475,(R Z5446 u100 100),Z1475,Z1475⟩,⟨Z2425,Z6166,Z2425,Z2425⟩,⟨Z3548,Z6888,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z843 65),Z4950,Z7821,(R u65 Z843 65)⟩,⟨Z1743,Z5570,Z1743,Z1743⟩,⟨Z2659,Z6378,Z2659,Z2659⟩,⟨Z3759,Z7016,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R Z7053 u80 80),(R u65 Z19 65)⟩,⟨Z909,(R Z5000 u100 100),Z909,Z909⟩,⟨Z1787,(R Z5675 u100 100),Z1787,Z1787⟩,⟨(R u84 Z2701 84),Z6448,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z270,Z4221,Z7155,Z270⟩,⟨Z1110,Z5258,Z1110,Z1110⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5801 u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6720 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,Z4415,Z7329,Z476⟩,⟨Z1358,Z5369,Z1358,Z1358⟩,⟨(R u108 Z2274 108),Z6022,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3385,Z6808,Z3385,Z3385⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4668,Z7612,(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5472 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z6226,Z2507,Z2507⟩,⟨Z3610,(R Z6917 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R Z7073 u80 80),Z35⟩,⟨(R u84 Z999 84),Z5034,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5700 u100 100),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2766 u118 118),(R Z6508 u88 88),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4267 u100 100),(R Z7193 u80 80),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5287,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5833,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u121 Z3059 121),Z6741,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,(R (R Z4510 u100 100) u127 127),(R Z7424 u80 80),Z538⟩,⟨Z1387,(R Z5389 u127 127),Z1387,Z1387⟩,⟨Z2336,Z6068,Z2336,Z2336⟩,⟨Z3454,(R Z6833 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z707 7),(R Z4707 u127 127),Z7671,(R u7 Z707 7)⟩,⟨(R u96 Z1584 96),Z5501,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2576,(R Z6294 u80 80),Z2576,Z2576⟩,⟨Z3668,(R Z6944 u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,Z7101,(R u65 Z68 65)⟩,⟨Z1024,Z5193,Z1024,Z1024⟩,⟨Z1903,Z5734,Z1903,Z1903⟩,⟨(R u120 Z2857 120),Z6576,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4311 u127 127),(R Z7238 u88 88),(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),(R Z5312 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5859 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z6761,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4584,(R Z7472 u80 80),(R (R u12 Z569 12) u44 44)⟩,⟨(R u96 Z1427 96),(R Z5411 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2394 126),Z6118,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,Z6863,Z3517,Z3517⟩⟩,⟨⟨(R Z754 u80 80),(R Z4936 u127 127),Z7738,(R Z754 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5550 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z6346 u80 80),Z2632,Z2632⟩,⟨Z3722,(R Z6990 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4108,Z7130,(R Z164 u20 20)⟩,⟨Z1067,Z5218,Z1067,Z1067⟩,⟨(R u104 Z1951 104),Z5769,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2952 121),Z6644,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4363,(R Z7293 u80 80),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5335,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z5978,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3324,(R (R Z6782 u80 80) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z632,Z4624,Z7529,Z632⟩,⟨Z1484,(R Z5450 u100 100),Z1484,Z1484⟩,⟨Z2429,(R Z6176 u80 80),Z2429,Z2429⟩,⟨Z3566,Z6892,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z854 65),Z4957,Z7842,(R u65 Z854 65)⟩,⟨Z1756,(R Z5576 u127 127),Z1756,Z1756⟩,⟨Z2663,Z6398,Z2663,Z2663⟩,⟨Z3776,Z7025,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R Z7057 u88 88),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z5011 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,(R Z5682 u100 100),Z1791,Z1791⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6464,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z288,Z4236,Z7162,Z288⟩,⟨(R (R Z1126 u88 88) u118 118),Z5263,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u71 Z2018 71),Z5809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6728,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4472 u100 100),(R Z7347 u88 88),(R Z488 u76 76)⟩,⟨Z1370,Z5374,Z1370,Z1370⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6030,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3425,Z6812,Z3425,Z3425⟩⟩,⟨⟨Z683,Z4674,(R Z7633 u88 88),Z683⟩,⟨Z1564,(R Z5480 u127 127),Z1564,Z1564⟩,⟨(R u121 Z2535 121),Z6244,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z6922,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7079 u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),Z5038,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5707 u100 100) u127 127),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2771,(R Z6528 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z320 71),Z4276,(R Z7199 u80 80),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5292,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5839,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3089 64),Z6747,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4532,(R Z7445 u80 80),(R Z544 u76 76)⟩,⟨Z1391,Z5395,Z1391,Z1391⟩,⟨Z2345,Z6078,Z2345,Z2345⟩,⟨Z3469,Z6842,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),Z4716,(R Z7689 u88 88),(R u7 Z716 7)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5508 u127 127),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6304 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3675,Z6959,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z4079,(R Z7107 u88 88),Z88⟩,⟨Z1034,Z5201,Z1034,Z1034⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6600,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4328,Z7251,(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z5317,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2164 108),(R Z5868 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 Z3221 64),Z6766,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z599,Z4592,Z7491,Z599⟩,⟨(R u84 Z1435 84),(R Z5419 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z6130,Z2404,Z2404⟩,⟨Z3524,Z6871,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z771 12),Z4941,Z7752,(R u12 Z771 12)⟩,⟨(R u65 Z1703 65),Z5557,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6356,Z2646,Z2646⟩,⟨Z3738,Z6999,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4119 u127 127),Z7136,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z5226,Z1074,Z1074⟩,⟨(R u104 Z1961 104),Z5774,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2956 121),Z6664,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4368 u127 127),(R Z7297 u80 80),(R u65 Z427 65)⟩,⟨Z1322,(R Z5352 u100 100),Z1322,Z1322⟩,⟨(R u108 Z2222 108),(R Z5988 u88 88),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,(R Z6786 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z644,Z4641,Z7572,Z644⟩,⟨Z1495,Z5455,Z1495,Z1495⟩,⟨(R Z2448 u127 127),(R Z6190 u88 88),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3572,Z6898,Z3572,Z3572⟩⟩,⟨⟨Z882,Z4964,Z882,Z882⟩,⟨(R Z1760 u100 100),(R Z5583 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2668,(R Z6408 u88 88),Z2668,Z2668⟩,⟨Z3783,Z7039,Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38500 ok38500)
