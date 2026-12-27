import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s21044 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1117021358502264856) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 1117009264277127252) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 765703203097755686) (lf 6375989323) (lf 6375989323)) (lf 925761)) (node (node (lf 7527046286980976582794) (lf 900818886352961588) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 6125057697579801018376) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 972885278631592004) (lf 14967038163) (lf 14967038163)) (lf 3359035)) (node (node (lf 954862087519248516) (lf 1080963974583681078) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136901614297269) (lf 7231799293808627335180) (lf 136901614297269) (lf 136901614297269)) (lf 8634112179769926238370) (lf 3539321)) (node (node (lf 1302685) (lf 125352782102592) (lf 1302685) (lf 1302685)) (node (lf 15503909065) (lf 7674755343157132083220) (lf 15503909065) (lf 15503909065)) (lf 69826572574823) (lf 1117021359777448042))) (node (node (node (lf 872488965) (lf 1116978477548437532) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 8634112179761805312100) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540187664) (lf 882796793409601574) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211535)) (node (node (lf 1140957193) (lf 954862085505450036) (lf 1140957193) (lf 1140957193)) (node (lf 11363446580124630417428) (lf 747672311913824264) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12691760790363645214744) (lf 3342667)) (node (node (lf 31337759301641) (lf 1026922978078392378) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 6789149493632830849036) (lf 1564735) (lf 1564735)) (lf 16040911075) (lf 94567328645164)) (node (node (lf 1351717) (lf 8486457146985404858440) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 7453367393773962166294) (lf 48933703852041) (lf 48933703852041)) (lf 62129454063665) (lf 98964502642712))) (node (node (node (lf 13221666949) (lf 837764097147093036) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1117024657439916144) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 855780693203468336) (lf 14698586323) (lf 14698586323)) (lf 3162395)) (node (node (lf 1204243) (lf 7822257256844736544822) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 828737105206640648) (lf 105015777091751) (lf 105015777091751)) (lf 1558297154224275482) (lf 3359067)) (node (node (lf 120409073868947) (lf 963882476215304256) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 7453340366678639755276) (lf 14161584323) (lf 14161584323)) (lf 66527500738633) (lf 112155286831115)) (node (node (lf 6912663591) (lf 1080973870188331080) (lf 6912663591) (lf 6912663591)) (node (lf 99740291179273090748661770) (lf 7674728324857902694426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 135255098540210) (lf 131948912050200))) (node (node (node (lf 221195) (lf 954857687458938924) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 7969660047360073564168) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 1071957873766760504) (lf 119311307530437) (lf 119311307530437)) (lf 3244331)) (node (node (lf 46731190542357) (lf 7527172402059630149686) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 936823496263729160) (lf 31339772813337) (lf 31339772813337)) (lf 14967038111) (lf 3539303)) (node (node (lf 2080595991) (lf 1026938369496236096) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 6494001592850987663380) (lf 125908377182403) (lf 125908377182403)) (lf 131407411765419) (lf 1053954470104891403)) (node (node (lf 7046897703) (lf 8634040113371674230868) (lf 7046897703) (lf 7046897703)) (node (lf 1495237412451287052) (lf 792723701350400036) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8121147481) (lf 981901273039798296)))) (node (node (node (node (lf 548899) (lf 810733699129049116) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 1026938371241181270) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 7010591501604692099110) (lf 16040730831) (lf 16040730831)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 981883680853590068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 7010501413119470108680) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 7969930299621600002122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3350935)) (node (node (lf 84023517546408279848181766) (lf 954865381221597242) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644513972) (lf 6493947545257412608012) (lf 16644513972) (lf 16644513972)) (lf 1603338648727339076) (lf 3359103)) (node (node (lf 2885984291) (lf 1080992560946430016) (lf 2885984291) (lf 2885984291)) (node (lf 126457663258818) (lf 6493992586751244533782) (lf 126457663258818) (lf 126457663258818)) (lf 132507192058063) (lf 85766202163224))) (node (node (node (lf 1409392645) (lf 954848891365916700) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458380) (lf 8855491123045232099428) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16174948559) (lf 7453277332776530870314) (lf 16174948559) (lf 16174948559)) (lf 3326223)) (node (node (lf 5435957257) (lf 8855419039062914973748) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 7453250292487068925960) (lf 101716973740181) (lf 101716973740181)) (lf 136903762043093) (lf 3211601)) (node (node (lf 10330573028832560988180) (lf 1116994970625966138) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576148527) (lf 6494019602851450667020) (lf 34638576148527) (lf 34638576148527)) (lf 16577781927) (lf 1080958476085461003)) (node (node (lf 55528894341157) (lf 963880279876485192) (lf 55528894341157) (lf 55528894341157)) (node (lf 99135754527527676485861384) (lf 936831192845123606) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 974947) (lf 1116992771199516696))) (node (node (node (lf 319495) (lf 963864884029161516) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 6124949611188743929864) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 936845486496284720) (lf 14430134467) (lf 14430134467)) (lf 3326235)) (node (node (lf 10134659219) (lf 9150422830154240180278) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 855758702970912776) (lf 135802102669479) (lf 135802102669479)) (lf 122610245001371) (lf 3277151)) (node (node (lf 8043618172539877081226) (lf 1080976068271767616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1859779) (lf 8191264172823892541452) (lf 1859779) (lf 1859779)) (lf 7584161865) (lf 125351036977163)) (node (node (lf 100067236438178) (lf 954875279644983372) (lf 100067236438178) (lf 100067236438178)) (node (lf 8043708269824413548682) (lf 972862188887408666) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147447) (lf 954873077803057176))) (node (node (node (lf 1269899) (lf 9150566939844758159404) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 6124994647185017716744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761551708356) (lf 8781532989073698357310) (lf 118761551708356) (lf 118761551708356)) (lf 3457325)) (node (node (lf 83418980732527781374738436) (lf 8634031089679745056822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 1071931485487693832) (lf 3825655833) (lf 3825655833)) (lf 1777873) (lf 3506539)) (node (node (lf 6375596055) (lf 1117010363385823296) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 747678908983590932) (lf 125908377247941) (lf 125908377247941)) (lf 1925325) (lf 1053958868151468043)) (node (node (lf 7046832165) (lf 981901275455766612) (lf 7046832165) (lf 7046832165)) (node (lf 13758980293) (lf 7969822192339821985828) (lf 13758980293) (lf 13758980293)) (lf 16712122552) (lf 1117009263874179096)))) (node (node (node (node (lf 1597573) (lf 819740898383806492) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 1080981566769725526) (lf 129205167022243) (lf 129205167022243)) (node (lf 1827023) (lf 7969822193439333613606) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 1695889) (lf 1080962874132135988) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 8781388844198808289288) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603545) (lf 999913473465630800) (lf 48934106603545) (lf 48934106603545)) (lf 3227973)) (node (node (lf 118209782210711) (lf 1053944574500143162) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414162721943142426) (lf 6272631652368769122316) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1603338648727093284) (lf 119856096296984)) (node (node (lf 12013838499) (lf 131949851967552) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 7969741119849947774998) (lf 1646665) (lf 1646665)) (lf 1080995317913796814) (lf 954857684640038936))) (node (node (node (lf 9463472261) (lf 7379508371979579588652) (lf 9463472261) (lf 9463472261)) (node (lf 11879686315) (lf 1117018060370149476) (lf 11879686315) (lf 11879686315)) (node (lf 16174948553) (lf 828755796904312874) (lf 16174948553) (lf 16174948553)) (lf 3326229)) (node (node (lf 11879456909) (lf 1026919679543509044) (lf 11879456909) (lf 11879456909)) (node (lf 101167217918100) (lf 6789194527430081380360) (lf 101167217918100) (lf 101167217918100)) (lf 14564368585) (lf 3391829)) (node (node (lf 85231410240267290920763402) (lf 981894675969933376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192430) (lf 7969759128750899150860) (lf 105015844192430) (lf 105015844192430)) (lf 57731273498697) (lf 1026919677798285323)) (node (node (lf 125906229502117) (lf 9150611991234194735176) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 7969732114849716273178) (lf 14564335817) (lf 14564335817)) (lf 679987) (lf 109955995140120))) (node (node (node (lf 79791760533807327459983364) (lf 1116987273641459756) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 7453115184498247565320) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 7674728341350577111096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3473693)) (node (node (lf 10403111059) (lf 963870381587300406) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 7969876220142187741192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 120410617757850) (lf 3375461)) (node (node (lf 1279038238836817932) (lf 981901273039798336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 7010438369321756573716) (lf 46734412161093) (lf 46734412161093)) (lf 1630363545429098570) (lf 136347495432203)) (node (node (lf 3288653861) (lf 9150611993433217990732) (lf 3288653861) (lf 3288653861)) (node (lf 8634058124478159274122) (lf 8781397866791225835556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986667575) (lf 1035937872303685656))) (node (node (node (lf 42334217805837) (lf 9150638997438796218412) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 7231799291609604079624) (lf 62126769446957) (lf 62126769446957)) (node (lf 118761551593620) (lf 8781623061066245931070) (lf 118761551593620) (lf 118761551593620)) (lf 3391797)) (node (node (lf 117110136283283) (lf 8486529194683838267446) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542169) (lf 6789068428839538032652) (lf 35737953542169) (lf 35737953542169)) (lf 7181492323) (lf 3482023)) (node (node (lf 1564831) (lf 1053962166686400576) (lf 1564831) (lf 1564831)) (node (lf 7822338331541218279556) (lf 792714905257377812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1974445) (lf 1080983764853276683)) (node (node (lf 3825606665) (lf 1026937271729553492) (lf 3825606665) (lf 3825606665)) (node (lf 114912724033677) (lf 855774096133701668) (lf 114912724033677) (lf 114912724033677)) (lf 8523604031) (lf 119855223881752)))) (node (node (node (node (lf 1335443) (lf 918820090991345692) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 9150639022727563657306) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 7969849215037097885734) (lf 62127843418185) (lf 62127843418185)) (lf 3260685)) (node (node (lf 1433759) (lf 8412634130898297126964) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 7010510420318724866056) (lf 12550824083) (lf 12550824083)) (lf 66526426865737) (lf 3490121)) (node (node (lf 117659959279767) (lf 900822188511789114) (lf 117659959279767) (lf 117659959279767)) (node (lf 104466155454634) (lf 7453223273088327909388) (lf 104466155454634) (lf 104466155454634)) (lf 1892455) (lf 1116978478823964700)) (node (node (lf 15235080355) (lf 8633995070778330677320) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 792716004769005590) (lf 57730333745221) (lf 57730333745221)) (lf 1076488969238724782) (lf 819754091852234776))) (node (node (node (lf 10000375941) (lf 819749694476828716) (lf 10000375941) (lf 10000375941)) (node (lf 11879686309) (lf 1117019159881777254) (lf 11879686309) (lf 11879686309)) (node (lf 5839167571) (lf 1071950177185366058) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 14026940553) (lf 1080962875072053300) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 792708308187611144) (lf 1499191) (lf 1499191)) (lf 1117012018962530504) (lf 3539285)) (node (node (lf 102815008792731) (lf 1080973869248479296) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187619047669808) (lf 7674638245168773726220) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 8121032807) (lf 1053944576715079738)) (node (node (lf 1026919682161262724) (lf 1035937873914544200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 972891882211803272) (lf 7453250302382673575962) (lf 972891882211803272) (lf 972891882211803272)) (lf 2023603) (lf 119852807749656))) (node (node (node (lf 13422895236) (lf 9150503889449974857772) (lf 13422895236) (lf 13422895236)) (node (lf 12819243183) (lf 6124985639985762959368) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 7969930289725995352120) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3408169)) (node (node (lf 14161240211) (lf 1053942375476887606) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 7674755336560062316552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12913148743045081579550) (lf 3506533)) (node (node (lf 86322065875085) (lf 1080980466318344256) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 6272631656766815633428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040943819) (lf 1053952271081603083)) (node (node (lf 3825606695) (lf 9150639015030982262860) (lf 3825606695) (lf 3825606695)) (node (lf 42336231399437) (lf 765702103586127908) (lf 42336231399437) (lf 42336231399437)) (lf 16577781975) (lf 954875276826345496))) (node (node (node (lf 112710479093893) (lf 1116987274044571692) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 7231817306008113594376) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384979) (lf 7969930296323065118788) (lf 14564384979) (lf 14564384979)) (lf 3522869)) (node (node (lf 117110136283269) (lf 8855473083357955145782) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119897) (lf 666609717644263436) (lf 66524279119897) (lf 66524279119897)) (lf 15772475619) (lf 3252619)) (node (node (lf 14966579355) (lf 1035953265466703936) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 855765300040679444) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1080992568731861164) (lf 125352782102539)) (node (node (lf 10920940896786848202788) (lf 8855491114249139077204) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1695823) (lf 8781559996377811468324) (lf 1695823) (lf 1695823)) (lf 1040497) (lf 1080990361923141656))))) (node (node (node (node (node (lf 155655) (lf 128651317035032) (lf 155655) (lf 155655)) (node (lf 90067113590792198824411146) (lf 8855419057754612645974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 6789194543922755797030) (lf 7449862223) (lf 7449862223)) (lf 3350935)) (node (node (lf 7527046286980775231620) (lf 918833285130879028) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 6272631650169745866760) (lf 3691421747) (lf 3691421747)) (node (lf 14430134423) (lf 8781623064364780814404) (lf 14430134423) (lf 14430134423)) (lf 3391803)) (node (node (lf 47832447000599) (lf 1116992771602710582) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416630964) (lf 7453160222693544607756) (lf 12416630964) (lf 12416630964)) (lf 1876069) (lf 3187075)) (node (node (lf 1286289) (lf 1080990361923141696) (lf 1286289) (lf 1286289)) (node (lf 15503909059) (lf 936830093333495828) (lf 15503909059) (lf 15503909059)) (lf 69826438324327) (lf 131949851967499))) (node (node (node (lf 1409359877) (lf 85770363207708) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 8855473108646722584676) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226405969936) (lf 909818391173873702) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3244303)) (node (node (lf 3288473613) (lf 8043744285419708792884) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 8781397851398063046664) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 12691900403601361141784) (lf 3457357)) (node (node (lf 48929945346057) (lf 1035930177333149754) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 7231871351402665394188) (lf 35738356244535) (lf 35738356244535)) (lf 15504007335) (lf 918828887084204043)) (node (node (lf 3557138469) (lf 9150539933640156676168) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 7674728322658879438870) (lf 57729796874249) (lf 57729796874249)) (lf 16175194289) (lf 837769590141796376))) (node (node (node (lf 13221798021) (lf 900814488306450476) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 5460866824533992112136) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 8781505959779352690736) (lf 14295916739) (lf 14295916739)) (lf 3195163)) (node (node (lf 1543675923) (lf 8412553067204515938358) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 7231979435594699227144) (lf 105015777091735) (lf 105015777091735)) (lf 1558297154224209946) (lf 3440987)) (node (node (lf 6862900449933387776138) (lf 981896874993221696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 7453367388276404027404) (lf 15235326147) (lf 15235326147)) (lf 8121032805) (lf 116553870213131)) (node (node (lf 88859811120685952352403462) (lf 1117002667207360584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 882790196339834906) (lf 120410416455883) (lf 120410416455883)) (lf 8523817079) (lf 136347495432216))) (node (node (node (lf 352267) (lf 8855401020266358947884) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 8191020976244990836744) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 7674728344649111994430) (lf 119311307530389) (lf 119311307530389)) (lf 3309867)) (node (node (lf 46732801155093) (lf 900819989488533558) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136309) (lf 972852293282758664) (lf 66524279136309) (lf 66524279136309)) (lf 1004422578034032798) (lf 3359083)) (node (node (lf 4228112411) (lf 1035945568885194816) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 6789149498030877360148) (lf 117111747322053) (lf 117111747322053)) (lf 1071985919098699946) (lf 1080976068271767563)) (node (node (lf 7046750217) (lf 9150548947436481200212) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082885) (lf 7231952429390097743908) (lf 114912724082885) (lf 114912724082885)) (lf 13872496543862660726840) (lf 1026937269984591896)))) (node (node (node (node (lf 1138821) (lf 8043591149838238384156) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 1035945570495938646) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695947) (lf 7231952430489609371686) (lf 1695947) (lf 1695947)) (lf 3211529)) (node (node (lf 1187979) (lf 1026919677798383668) (lf 1187979) (lf 1187979)) (node (lf 12550840499) (lf 7231862342004387381256) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 936859780147445834) (lf 1777753) (lf 1777753)) (lf 3408193)) (node (node (lf 84023517546408279781031942) (lf 981886979388473402) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 7231817308207136849932) (lf 1531963) (lf 1531963)) (lf 1603338648727339044) (lf 3383707)) (node (node (lf 2886000675) (lf 1117021358502264896) (lf 2886000675) (lf 2886000675)) (node (lf 126458200129730) (lf 6789140491931134230550) (lf 126458200129730) (lf 126458200129730)) (lf 132507192058031) (lf 85770362912792))) (node (node (node (lf 2483134469) (lf 1080949680932519964) (lf 2483134469) (lf 2483134469)) (node (lf 1351104630041640972) (lf 1053967665586847844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432137) (lf 792726999885283370) (lf 14027432137) (lf 14027432137)) (lf 3178773)) (node (node (lf 5436219409) (lf 9150566944242804670516) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 7674611221371986198536) (lf 99517816152213) (lf 99517816152213)) (lf 14564384969) (lf 3244369)) (node (node (lf 10330573028832560971784) (lf 918844280247222336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216705591) (lf 7010528436916257636364) (lf 69823216705591) (lf 69823216705591)) (lf 1108016365720846502) (lf 1116987274916986924)) (node (node (lf 99517413499043) (lf 9150566955237920948296) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 972859989864153110) (lf 14027399365) (lf 14027399365)) (lf 974899) (lf 100064014286872))) (node (node (node (lf 1122313) (lf 981879282807078956) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 6272523563778688778248) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 972874283515314224) (lf 14430134419) (lf 14430134419)) (lf 3375389)) (node (node (lf 10403094675) (lf 900819985864589366) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 8781505937789120135176) (lf 105015642841239) (lf 105015642841239)) (lf 122060489244874) (lf 3318163)) (node (node (lf 1286173) (lf 1117004865827602496) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 909804097522712588) (lf 14161633475) (lf 14161633475)) (lf 8121032777) (lf 126450682822667)) (node (node (lf 126455515504802) (lf 963882478899740748) (lf 126455515504802) (lf 126455515504802)) (node (lf 8634004080183119200394) (lf 6494001601647080685604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523800679) (lf 963880277192015896))) (node (node (node (lf 1400971) (lf 981879285223211052) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 6493929528659879837704) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 936853183077679166) (lf 118761551708308) (lf 118761551708308)) (lf 3506477)) (node (node (lf 83418980840616371656237060) (lf 954863185017077814) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639543) (lf 6051198665889813790732) (lf 8120639543) (lf 8120639543)) (lf 14899937488) (lf 3539307)) (node (node (lf 6375858207) (lf 117656200593472) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 6494019607249497178132) (lf 117111747289221) (lf 117111747289221)) (lf 1925293) (lf 1080980466318344203)) (node (node (lf 3825508361) (lf 8486529211176512684116) (lf 3825508361) (lf 3825508361)) (node (lf 112713566560397) (lf 828752498369429540) (lf 112713566560397) (lf 112713566560397)) (lf 136905708208312) (lf 116556688949272)))) (node (node (node (node (lf 1204363) (lf 819740902544556060) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1117010363788755030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1958095) (lf 8191183122324250886182) (lf 1958095) (lf 1958095)) (lf 3178765)) (node (node (lf 1302667) (lf 1116991671687970868) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 6272640657369000624136) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1071971067906293840) (lf 66526426882121) (lf 66526426882121)) (lf 3260741)) (node (node (lf 100066162565266) (lf 1080966172667019322) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015911276715) (lf 6789140486433576091660) (lf 105015911276715) (lf 105015911276715)) (lf 125909316706469) (lf 128649974185995)) (node (node (lf 15235063971) (lf 136347898544192) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 747680008495218710) (lf 48933703852101) (lf 48933703852101)) (lf 1080995317913796782) (lf 1080958476085461016))) (node (node (node (lf 10000343173) (lf 8855247897879028072492) (lf 10000343173) (lf 10000343173)) (node (lf 11611234469) (lf 9150639029324633423974) (lf 11611234469) (lf 11611234469)) (node (lf 16174948497) (lf 909820590197129258) (lf 16174948497) (lf 16174948497)) (lf 3162391)) (node (node (lf 14026940557) (lf 1035926878798266420) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 7010555456314998652936) (lf 828761849185206420) (lf 828761849185206420)) (lf 16711885013) (lf 3424597)) (node (node (lf 85232590831888008332066826) (lf 1026930672914726976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 765688909446594572) (lf 105015844192414) (lf 105015844192414)) (lf 7047274597) (lf 1053941275965161483)) (node (node (lf 125906229436549) (lf 1026930674659786824) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399305) (lf 6789149501329412243482) (lf 14027399305) (lf 14027399305)) (lf 1666396739890462770) (lf 112155286831128))) (node (node (node (lf 9664798852) (lf 94566456229932) (lf 9664798852) (lf 9664798852)) (node (lf 7449600047) (lf 7674476113383164837896) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 882806689014251576) (lf 1744981) (lf 1744981)) (lf 3490077)) (node (node (lf 12013723795) (lf 981884780365217846) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8191237149027105013768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 999919527894007962) (lf 3391845)) (node (node (lf 156132597465100) (lf 1026937269984591936) (lf 156132597465100) (lf 156132597465100)) (node (lf 55530505183301) (lf 675621314945531924) (lf 55530505183301) (lf 55530505183301)) (lf 1630363545429098538) (lf 136348770959424)) (node (node (lf 3825524773) (lf 1026932873683042380) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 6789167521225479897124) (lf 1679437) (lf 1679437)) (lf 16712130791) (lf 1053952271081603096))) (node (node (node (lf 80999653353768227677749252) (lf 1053936879261270060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583834161) (lf 7674521149379438624776) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 1071961172301643838) (lf 1761367) (lf 1761367)) (lf 3424565)) (node (node (lf 99516339626117) (lf 8855464076158700388406) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023605) (lf 7231790286609372577804) (lf 66524816023605) (lf 66524816023605)) (lf 15504023779) (lf 3359091)) (node (node (lf 1826975) (lf 1080983764853276736) (lf 1826975) (lf 1826975)) (node (lf 8412634141899923931268) (lf 7231952420594004721684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1876173) (lf 1117012563684425818)) (node (node (lf 7046897713) (lf 8634112170965712289876) (lf 7046897713) (lf 7046897713)) (node (lf 14027432077) (lf 7453367401470543560740) (lf 14027432077) (lf 14027432077)) (lf 69826438225983) (lf 1080989262411497496)))) (node (node (node (node (lf 1597587) (lf 954848888547180572) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 1053962168028708954) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396576851988690042896) (lf 855775195645329446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293453)) (node (node (lf 1695903) (lf 9150503893848021368884) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 7453232278088559411208) (lf 1482805) (lf 1482805)) (lf 48933972287513) (lf 3162443)) (node (node (lf 963870386419851410) (lf 918836587021303866) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 104466155454618) (lf 7969732107153134878732) (lf 104466155454618) (lf 104466155454618)) (lf 13208400242012188368994) (lf 85770362912779)) (node (node (lf 12013887651) (lf 8855355999663247949896) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 7969822184643240591382) (lf 48933166948361) (lf 48933166948361)) (lf 1974385) (lf 98960341893144))) (node (node (node (lf 11074117765) (lf 9150404810258172526636) (lf 11074117765) (lf 11074117765)) (node (lf 11879686285) (lf 9150666053121420951658) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 7010591507102250238000) (lf 6107603027) (lf 6107603027)) (lf 3326231)) (node (node (lf 1450129) (lf 1116991672091082804) (lf 1450129) (lf 1450129)) (node (lf 93696104730989123407855654) (lf 7010591485112017682440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1794139) (lf 3424599)) (node (node (lf 102814874558611) (lf 1117002666804314176) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 792710507210866700) (lf 5033730115) (lf 5033730115)) (lf 7047274569) (lf 1080966172666970123)) (node (node (lf 8412526040113556504708) (lf 8855491107652069310536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 7969759136447480545306) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 125351036977176))) (node (node (node (lf 13422952585) (lf 918828890439909420) (lf 13422952585) (lf 13422952585)) (node (lf 16040468655) (lf 6493920521460625080328) (lf 16040468655) (lf 16040468655)) (node (lf 12544182333624451366932) (lf 936849884542795832) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3457321)) (node (node (lf 7748434236364146507923) (lf 1080963973643763766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 909801898499457032) (lf 1515577) (lf 1515577)) (lf 14967070935) (lf 3539301)) (node (node (lf 10537312397) (lf 1117009263874179136) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115943860034904068) (lf 6493992585651732906004) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040943787) (lf 1080973869248479243)) (node (node (lf 3288653833) (lf 1053954471447314508) (lf 3288653833) (lf 3288653833)) (node (lf 44535388872717) (lf 6789194542823244169252) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943) (lf 1026932871938015256))) (node (node (node (lf 6346382602072256233604) (lf 819754092523339828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 7453178234893030866952) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967054551) (lf 8191291225207982391364) (lf 14967054551) (lf 14967054551)) (lf 3408183)) (node (node (lf 954848892909928580) (lf 1035927978309894198) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543129) (lf 6051207673089068548108) (lf 4362543129) (lf 4362543129)) (lf 15504007363) (lf 3375481)) (node (node (lf 12819095703) (lf 1053967664244621376) (lf 12819095703) (lf 12819095703)) (node (lf 14430052547) (lf 7453367392674450538516) (lf 14430052547) (lf 14430052547)) (lf 1957999) (lf 126452293746699)) (node (node (lf 10920940896786177097736) (lf 9150639019429028773972) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 5436465227) (lf 7969930278730879074340) (lf 5436465227) (lf 5436465227)) (lf 1040449) (lf 1117019159478976536))))) (node (node (node (node (node (lf 155659) (lf 131949851967512) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 9150566962934502342742) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 7010555472807673069606) (lf 14027448523) (lf 14027448523)) (lf 3547567)) (node (node (lf 139275) (lf 954862082686713908) (lf 139275) (lf 139275)) (node (lf 3959857203) (lf 6493992579054663139336) (lf 3959857203) (lf 3959857203)) (node (lf 16577716439) (lf 999906876395864132) (lf 16577716439) (lf 16577716439)) (lf 3440955)) (node (node (lf 84022336846697872777953286) (lf 900822184887844922) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136351858475188) (lf 7674521151578461880332) (lf 136351858475188) (lf 136351858475188)) (lf 57731139264581) (lf 3219847)) (node (node (lf 10604478608) (lf 1117019159478976576) (lf 10604478608) (lf 10604478608)) (node (lf 15503909071) (lf 972858890352525332) (lf 15503909071) (lf 15503909071)) (lf 110621361578709332299202606) (lf 136347898544139))) (node (node (node (lf 2483101701) (lf 900805695837372444) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 9150621013826612281444) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 936839988938145830) (lf 132505178595533) (lf 132505178595533)) (lf 3260687)) (node (node (lf 5435957261) (lf 8412697181293080428596) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112755220) (lf 6494019600652427411464) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14564384981) (lf 3490125)) (node (node (lf 48929945329673) (lf 1053944575842664506) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956091) (lf 7453232280287582666764) (lf 69823350956091) (lf 69823350956091)) (lf 16577847527) (lf 1026915279751708683)) (node (node (lf 6778363941) (lf 954873080621727816) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745161) (lf 882787997316579350) (lf 57730333745161) (lf 57730333745161)) (lf 16174948529) (lf 100059853537304))) (node (node (node (lf 73735) (lf 918828887084367916) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 5682227753418909384712) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7453367408067613327408) (lf 14295916691) (lf 14295916691)) (lf 3244315)) (node (node (lf 1812111379) (lf 8486340043499488362550) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 7674701293364533772296) (lf 135802505339063) (lf 135802505339063)) (lf 1558295504352788506) (lf 3473755)) (node (node (lf 8043492070650799079562) (lf 1026932871938015296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1663171) (lf 7674755338759085572108) (lf 1663171) (lf 1663171)) (lf 7047258185) (lf 117653516058635)) (node (node (lf 127005875298467) (lf 8486457149184428113996) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 7969903251635556663322) (lf 120410282221763) (lf 120410282221763)) (lf 8121147495) (lf 8456241176))) (node (node (node (lf 614411) (lf 9150548925446248644652) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 666607518621007880) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 7969876249829001691198) (lf 117112149942421) (lf 117112149942421)) (lf 3375405)) (node (node (lf 46732801187861) (lf 8412634131997808754742) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 8781623031379431981064) (lf 4362543159) (lf 4362543159)) (lf 1827033) (lf 3441003)) (node (node (lf 6375596059) (lf 1053959967663112256) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 7010510426915794632724) (lf 125908377215173) (lf 125908377215173)) (lf 1974507) (lf 1117004867103031372)) (node (node (lf 3825606693) (lf 963886876946251860) (lf 3825606693) (lf 3825606693)) (node (lf 14027432139) (lf 7453313358275015016484) (lf 14027432139) (lf 14027432139)) (lf 136905775325369) (lf 1035944469373550616)))) (node (node (node (node (lf 1204357) (lf 810733703289798684) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 9150639020528540401750) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 7453313359374526644262) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 1302673) (lf 1035926877187342388) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 7453223270889304653832) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 972888577166475338) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 100615985488019) (lf 1026922976333267002) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576050203) (lf 7453178237092054122508) (lf 34638576050203) (lf 34638576050203)) (lf 13134550210374361710628) (lf 100059182202891)) (node (node (lf 11208532131) (lf 128651317035072) (lf 11208532131) (lf 11208532131)) (node (lf 126458200178888) (lf 7969732112650693017622) (lf 126458200178888) (lf 126458200178888)) (lf 131407411994831) (lf 94562295316504))) (node (node (node (lf 4630618117) (lf 1116978477951549468) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510409228) (lf 9150666049822886068324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16174948557) (lf 7453313361573549899818) (lf 16174948557) (lf 16174948557)) (lf 3195157)) (node (node (lf 9731940489) (lf 981883683269722164) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 765686710423339016) (lf 101716973625493) (lf 101716973625493)) (lf 16711885015) (lf 3342673)) (node (node (lf 1269787) (lf 954873077803057216) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 7231889365801174908940) (lf 105015911309487) (lf 105015911309487)) (lf 62129454243941) (lf 94566456066059)) (node (node (lf 125906229436579) (lf 981894678385999944) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 6272631660065350516762) (lf 14564270277) (lf 14564270277)) (lf 811091) (lf 102258876825624))) (node (node (node (lf 40133852274697) (lf 1026915279751872556) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468971) (lf 6493884492663606050824) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1071953475720249392) (lf 14698569923) (lf 14698569923)) (lf 3391773)) (node (node (lf 12013707411) (lf 918834384642506806) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 7453367386077380771848) (lf 135802505322647) (lf 135802505322647)) (lf 122060489244826) (lf 3342687)) (node (node (lf 15944730714125) (lf 112158642372672) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 8781559983183671934988) (lf 15235375299) (lf 15235375299)) (lf 1925227) (lf 128649974513675)) (node (node (lf 126456052375714) (lf 981896877409255500) (lf 126456052375714) (lf 126456052375714)) (node (lf 8634058124478226456714) (lf 6789149506826970382372) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8523800663) (lf 981894675969933336))) (node (node (node (lf 1663115) (lf 8855464070661142249516) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 6789077433839769534472) (lf 4362477613) (lf 4362477613)) (node (lf 972894631594852500) (lf 8781587032269226901566) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522861)) (node (node (lf 99516339626131) (lf 8855419040162426601526) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136281) (lf 6124985642184786214924) (lf 66524279136281) (lf 66524279136281)) (lf 6913040483) (lf 3285391)) (node (node (lf 1302683) (lf 1026940568519524416) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 7010555462912068419604) (lf 125908377182341) (lf 125908377182341)) (lf 1974501) (lf 116556688949259)) (node (node (lf 7046897701) (lf 8855464092651374805076) (lf 7046897701) (lf 7046897701)) (node (lf 13758980237) (lf 8781478931584518651940) (lf 13758980237) (lf 13758980237)) (lf 16711876792) (lf 117656200593432)))) (node (node (node (node (lf 1335435) (lf 837755296893321244) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1026940570264436826) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 828753597881057318) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 1433739) (lf 98964502741044) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 6494001586253917896712) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 999917871512141912) (lf 48934106505241) (lf 48934106505241)) (lf 3342661)) (node (node (lf 117658348609682) (lf 1116994970222854202) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015911276699) (lf 7010501415318493364236) (lf 105015911276699) (lf 105015911276699)) (lf 15369543845) (lf 85766202163211)) (node (node (lf 11476983971) (lf 8412634141893413404744) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 6494019608349008805910) (lf 57729796874309) (lf 57729796874309)) (lf 1080995317913600174) (lf 1116987273641295896))) (node (node (node (lf 11074084997) (lf 810742499382820908) (lf 11074084997) (lf 11074084997)) (node (lf 11611234445) (lf 9150666050922397696102) (lf 11611234445) (lf 11611234445)) (node (lf 8855378520966094717072) (lf 936842187961401386) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3211543)) (node (node (lf 1187977) (lf 9150639001836842729524) (lf 1187977) (lf 1187977)) (node (lf 99517749035156) (lf 7453277314084833198088) (lf 99517749035156) (lf 99517749035156)) (lf 136903762026697) (lf 3473749)) (node (node (lf 85232590957989897410068490) (lf 1035937872303685696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844126878) (lf 7010555458514021908492) (lf 105015844126878) (lf 105015844126878)) (lf 62129454243913) (lf 1080962874132037643)) (node (node (lf 1026919682631049378) (lf 8634112164368642523208) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564270217) (lf 7453232287984164061210) (lf 14564270217) (lf 14564270217)) (lf 2023651) (lf 116553870213144))) (node (node (node (lf 109960827576452) (lf 7822320301741961707564) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 630578721601978376) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 7969903268128231079992) (lf 48933972254741) (lf 48933972254741)) (lf 3227943)) (node (node (lf 14161207443) (lf 1026920777310011446) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 882780300735184904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1826911) (lf 3424613)) (node (node (lf 10537361557) (lf 1035944469373550656) (lf 10537361557) (lf 10537361557)) (node (lf 55531042054213) (lf 6272586620770541846548) (lf 55531042054213) (lf 55531042054213)) (lf 1630363545428901930) (lf 8456241163)) (node (node (lf 2617548809) (lf 8855473095452583051340) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 7010528450110397169700) (lf 44535388921925) (lf 44535388921925)) (lf 16712130775) (lf 1080973869248479256))) (node (node (node (lf 81000833945388945089052676) (lf 9150666019036560490540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 675614717875765256) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 7674755369545411149892) (lf 52232775720983) (lf 52232775720983)) (lf 3473717)) (node (node (lf 117108525670533) (lf 9150611981338590085174) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 7453151215494289850380) (lf 3825639449) (lf 3825639449)) (lf 15369789635) (lf 3424627)) (node (node (lf 10671579287) (lf 1117012562409111616) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 7674674278363839266836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876141) (lf 1053967664244621323)) (node (node (lf 7046832137) (lf 8855473099850629562452) (lf 7046832137) (lf 7046832137)) (node (lf 13758931085) (lf 882795693897973796) (lf 13758931085) (lf 13758931085)) (lf 14093884494345342271550) (lf 1117018059967332376)))) (node (node (node (node (lf 1597603) (lf 981870486714056732) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1080983765792981082) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 8781505954281794551846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326221)) (node (node (lf 1695919) (lf 918833288486420532) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869924) (lf 7674593206973476683784) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 66526426865689) (lf 3195211)) (node (node (lf 13745439023113) (lf 954865384040333370) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155389082) (lf 738667311682322444) (lf 104466155389082) (lf 104466155389082)) (lf 108203214782563847118798886) (lf 810742494416699403)) (node (node (lf 15235113123) (lf 9150503904843137646664) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 7969849206241004863510) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913489) (lf 981883680853491736))) (node (node (node (lf 13221601413) (lf 819749698637578284) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 1080992561886003306) (lf 11611185293) (lf 11611185293)) (node (lf 6107619411) (lf 7453313364872084783152) (lf 6107619411) (lf 6107619411)) (lf 3408153)) (node (node (lf 1712273) (lf 7379535399074901999670) (lf 1712273) (lf 1712273)) (node (lf 105015777091763) (lf 7231952413996934955016) (lf 105015777091763) (lf 105015777091763)) (lf 52232909840411) (lf 3277145)) (node (node (lf 120407060603027) (lf 109959619084352) (lf 120407060603027) (lf 120407060603027)) (node (lf 1614019) (lf 7453313345080875483148) (lf 1614019) (lf 1614019)) (lf 62129454227529) (lf 1116994971498381370)) (node (node (lf 1026919682631049348) (lf 1053952272424058952) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979623499) (lf 7969822186842263846938) (lf 58829979623499) (lf 58829979623499)) (lf 1859763) (lf 126450682822680))) (node (node (node (lf 109960827576452) (lf 8855392013067104190508) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 6789068426640514777096) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 972878681561825336) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522857)) (node (node (lf 1220629) (lf 1116992771199598646) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 7969930263337716285448) (lf 35737953558581) (lf 35737953558581)) (lf 14967070927) (lf 3359079)) (node (node (lf 86321998758028) (lf 116556688949312) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111478853827) (lf 6789140490831622602772) (lf 117111478853827) (lf 117111478853827)) (lf 15772442827) (lf 109959619084299)) (node (node (lf 7046832167) (lf 1080976069211586636) (lf 7046832167) (lf 7046832167)) (node (lf 1495239061920104516) (lf 7010555471708161441828) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16577650871) (lf 1117004865827602456))) (node (node (node (lf 7526974222789667537028) (lf 8043600170231632674868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131953275027600) (lf 7674539163777948139528) (lf 131953275027600) (lf 131953275027600)) (node (lf 16577667287) (lf 936856481612562500) (lf 16577667287) (lf 16577667287)) (lf 3473719)) (node (node (lf 954862087519248530) (lf 9150639002936354357302) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705081) (lf 6272568601973985820684) (lf 8120705081) (lf 8120705081)) (lf 15504007331) (lf 3408249)) (node (node (lf 14966579351) (lf 1080989262411497536) (lf 14966579351) (lf 14966579351)) (node (lf 15503794371) (lf 7674728321559367811092) (lf 15503794371) (lf 15503794371)) (lf 62129856929895) (lf 1080992560946429963)) (node (node (lf 10920940896786848186376) (lf 1053958869493825620) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 6376005711) (lf 1071946878650482724) (lf 6376005711) (lf 6376005711)) (lf 991345) (lf 126452293746712))))) (node (node (node (node (node (lf 548883) (lf 136347898544152) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 981902374967394390) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712335) (lf 792724800862027814) (lf 1712335) (lf 1712335)) (lf 3383707)) (node (node (lf 253969) (lf 963869282075672628) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 6789140484234552836104) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 1071964470836527172) (lf 14967038103) (lf 14967038103)) (lf 3473723)) (node (node (lf 84023517438318590189256710) (lf 918836583665762362) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644513974) (lf 6272586616372495335436) (lf 16644513974) (lf 16644513974)) (lf 57731139018789) (lf 3416479)) (node (node (lf 2617548835) (lf 126452293746752) (lf 2617548835) (lf 2617548835)) (node (lf 117661570236610) (lf 6272631657866327261206) (lf 117661570236610) (lf 117661570236610)) (lf 132507192090855) (lf 136348771008632))) (node (node (node (lf 4630585349) (lf 8043735265026314502172) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458404) (lf 1035953267077333092) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448521) (lf 1071947978162110502) (lf 14027448521) (lf 14027448521)) (lf 3293455)) (node (node (lf 3288473609) (lf 8486484157588052852788) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740197) (lf 7231889363602151653384) (lf 101716973740197) (lf 101716973740197)) (lf 119311441764553) (lf 3178833)) (node (node (lf 48932092846089) (lf 1080966173606936634) (lf 48932092846089) (lf 48932092846089)) (node (lf 69823350956087) (lf 747674510937079820) (lf 69823350956087) (lf 69823350956087)) (lf 16040911015) (lf 1053936877918584843)) (node (node (lf 6778429477) (lf 8855401035659521736776) (lf 6778429477) (lf 6778429477)) (node (lf 12101532535098123517960) (lf 7674755344256643710998) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 132507124760752) (lf 1026920777309929496))) (node (node (node (lf 188423) (lf 954857684640202796) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 6051162634893771505672) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 882802290967740464) (lf 14698602707) (lf 14698602707)) (lf 3277083)) (node (node (lf 1812127763) (lf 8855274924974350483510) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 7969849198544423469064) (lf 101717107859607) (lf 101717107859607)) (lf 122610245066955) (lf 3490139)) (node (node (lf 8043618172539944263818) (lf 1053954470104891456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1728707) (lf 7969903243938975268876) (lf 1728707) (lf 1728707)) (lf 8121098345) (lf 119852807749643)) (node (node (lf 127005875364007) (lf 9150539935839179931724) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 936833391868379162) (lf 129207314800843) (lf 129207314800843)) (lf 8121147479) (lf 918844280247222296))) (node (node (node (lf 1155211) (lf 8855419034664868462636) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 8781316786604770230280) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 882809987549134910) (lf 119311307415701) (lf 119311307415701)) (lf 3440941)) (node (node (lf 83417800140907063963435012) (lf 918834387998048310) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 999873891047030792) (lf 66524816023607) (lf 66524816023607)) (lf 1827025) (lf 3457387)) (node (node (lf 4228112407) (lf 1080981565829988416) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 7969741118750436147220) (lf 117111478853765) (lf 117111478853765)) (lf 1925349) (lf 112158642372619)) (node (node (lf 3288637449) (lf 9150566961834990714964) (lf 3288637449) (lf 3288637449)) (node (lf 114912724082829) (lf 7674674287159932289060) (lf 114912724082829) (lf 114912724082829)) (lf 16712122584) (lf 1053958868151468056)))) (node (node (node (node (lf 1335429) (lf 6863008536317934354460) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 1053959969005453398) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 7674674288259443916838) (lf 16040714443) (lf 16040714443)) (lf 3260681)) (node (node (lf 1433745) (lf 1053941275965259828) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 738665112659066888) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 972891875701358672) (lf 66526426882133) (lf 66526426882133)) (lf 3195205)) (node (node (lf 118209782145171) (lf 1035930175722225722) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 7969687071156861091852) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1603336999258325028) (lf 4295163915)) (node (node (lf 11476967587) (lf 1117024657037197376) (lf 11476967587) (lf 11476967587)) (node (lf 126458200178882) (lf 6789149499130388987926) (lf 126458200178882) (lf 126458200178882)) (lf 131407411994799) (lf 900814488306286616))) (node (node (node (lf 4630683653) (lf 810742495222071340) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1080989263351119972) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 7969822195638356869162) (lf 132505178579089) (lf 132505178579089)) (lf 3227925)) (node (node (lf 1187981) (lf 8855464075059188760628) (lf 1187981) (lf 1187981)) (node (lf 101167217918116) (lf 8781415865796572561416) (lf 101167217918116) (lf 101167217918116)) (lf 136903762043081) (lf 3375445)) (node (node (lf 50031738724379) (lf 963880277192015936) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309471) (lf 7453250294686092181516) (lf 105015911309471) (lf 105015911309471)) (lf 66527500755045) (lf 918833285130780683)) (node (node (lf 99517413499013) (lf 8855464086054305038408) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495625) (lf 7453223280784909303834) (lf 13490495625) (lf 13490495625)) (lf 811059) (lf 102263037575192))) (node (node (node (lf 4899151881) (lf 1080958476085624876) (lf 4899151881) (lf 4899151881)) (node (lf 4228243495) (lf 7231754255613330292744) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 855785091249979448) (lf 14698569875) (lf 14698569875)) (lf 3440925)) (node (node (lf 14161191059) (lf 954863182198341686) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 7674728314962298044424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122060489179290) (lf 3514795)) (node (node (lf 156132597514252) (lf 963886874261880896) (lf 156132597514252) (lf 156132597514252)) (node (lf 1613893) (lf 972854492306014220) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 131948912050187)) (node (node (lf 126456052433063) (lf 8486529206778466173004) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634058123378647646346) (lf 747687705076613156) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7986798647) (lf 1026930672914726936))) (node (node (node (lf 1155085) (lf 1026915281496997932) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 7010438362724686807048) (lf 7583703085) (lf 7583703085)) (node (lf 117112082825364) (lf 972881980096708670) (lf 117112082825364) (lf 117112082825364)) (lf 3375413)) (node (node (lf 117108525670547) (lf 981884782781349942) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 6493920523659648335884) (lf 4362543157) (lf 4362543157)) (lf 7181475939) (lf 3309935)) (node (node (lf 1302679) (lf 1035947767908483136) (lf 1302679) (lf 1302679)) (node (lf 8412670172896167502018) (lf 7969786154746709934100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974477) (lf 1053962166686400523)) (node (node (lf 7046733833) (lf 9150611997831264501844) (lf 7046733833) (lf 7046733833)) (node (lf 14027432133) (lf 7453340379872779288612) (lf 14027432133) (lf 14027432133)) (lf 8523735103) (lf 1080983764853276696)))) (node (node (node (node (lf 1597579) (lf 837755301054070812) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 1035947769519194202) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 8781478932684030279718) (lf 1712209) (lf 1712209)) (lf 3244301)) (node (node (lf 1695883) (lf 900818889976905780) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 6789149491433807593480) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 1071975465952804952) (lf 66526426882073) (lf 66526426882073)) (lf 3408201)) (node (node (lf 117659959222418) (lf 102263037624378) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015911211163) (lf 7231862344203410636812) (lf 105015911211163) (lf 105015911211163)) (lf 125909249589412) (lf 1080949679992307723)) (node (node (lf 12013854883) (lf 8486421118188385828936) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 7969786155846221561878) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317645164718) (lf 94566456066072))) (node (node (node (lf 13221568645) (lf 6863008545114027376684) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 1080990362862747750) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 972870984980430890) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 11879456905) (lf 1053941277307781172) (lf 11879456905) (lf 11879456905)) (node (lf 101167217803412) (lf 7969786148149640167432) (lf 101167217803412) (lf 101167217803412)) (lf 16711885001) (lf 3490133)) (node (node (lf 87421711769747) (lf 1053952271081603136) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015575691422) (lf 7453277316283856453644) (lf 105015575691422) (lf 105015575691422)) (lf 7584161895) (lf 98964502642699)) (node (node (lf 1026915284114751620) (lf 8855473093253559795784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 7231889373497756303386) (lf 119310502109321) (lf 119310502109321)) (lf 2023635) (lf 117653516058648))) (node (node (node (lf 109960827576452) (lf 900814491930394668) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 6051198663690790535176) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 909828286778523704) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260711)) (node (node (lf 12013756563) (lf 1035927976698970166) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8781532959386884407304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69825364451415) (lf 3457381)) (node (node (lf 10537361549) (lf 1053958868151468096) (lf 10537361549) (lf 10537361549)) (node (lf 55531042086981) (lf 7453178241490100633620) (lf 55531042086981) (lf 55531042086981)) (lf 1630361895557480490) (lf 9329164352)) (node (node (lf 7046750245) (lf 8855491109851092566092) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921869) (lf 7453250307880231714852) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743) (lf 109959619084312))) (node (node (node (lf 81000834017446539126980612) (lf 1080958477025542188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953275027628) (lf 6272586614173472079880) (lf 131953275027628) (lf 131953275027628)) (node (lf 103367511432038939215151126) (lf 909834883848290372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506485)) (node (node (lf 117110136348821) (lf 1026920779055136822) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 7674512144379207122956) (lf 8120639541) (lf 8120639541)) (lf 15369789603) (lf 3506547)) (node (node (lf 12819095707) (lf 119855223881792) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 7969849205141493235732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1679533) (lf 1080989262411497483)) (node (node (lf 7046897673) (lf 1035944470984310868) (lf 7046897673) (lf 7046897673)) (node (lf 936861435992506508) (lf 7969903257133114802212) (lf 936861435992506508) (lf 936861435992506508)) (lf 1040505) (lf 125352782102552)))) (node (node (node (node (lf 873787397950750852) (lf 1026906483658850332) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055131685) (lf 1117012562812010586) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220432) (lf 7674728331454972461094) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162383)) (node (node (lf 927837191354318986) (lf 8043735278220454035508) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387139475112869908) (lf 7969741112153366380552) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 66526426767385) (lf 3244363)) (node (node (lf 48929945346069) (lf 9150611983537613340730) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816283967642) (lf 6494001588452941152268) (lf 102816283967642) (lf 102816283967642)) (lf 13208400238713586335782) (lf 94562295316491)) (node (node (lf 8338730055520019054755) (lf 918844283602698312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 855766399552307222) (lf 57730333810761) (lf 57730333810761)) (lf 62129856716849) (lf 1116991671687872536))) (node (node (node (lf 11074183301) (lf 837764092986343468) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 1117021358905032810) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 828759095439196208) (lf 14430150867) (lf 14430150867)) (lf 3522841)) (node (node (lf 14027202705) (lf 7527109351664846848054) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 7674674271766769500168) (lf 101717107957927) (lf 101717107957927)) (lf 1558297154224275530) (lf 3342681)) (node (node (lf 120409073885339) (lf 954875276826345536) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 7969822179145682452492) (lf 13624713411) (lf 13624713411)) (lf 7584161893) (lf 109955995140107)) (node (node (lf 1368103) (lf 9150666034429723279432) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 7453367395972985421850) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1728691) (lf 128649974513688))) (node (node (node (lf 106507) (lf 9150539918246993887276) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 7010429355525432049672) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 8781623057767711047736) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162411)) (node (node (lf 29139004497941) (lf 100064014368822) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 8191291192222633558024) (lf 3825655861) (lf 3825655861)) (lf 14967070879) (lf 3457383)) (node (node (lf 1302559) (lf 981902372551442496) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 7010501419716539875348) (lf 117111747289283) (lf 117111747289283)) (lf 15772246187) (lf 1026932871938015243)) (node (node (lf 3825524745) (lf 1117004866230616140) (lf 3825524745) (lf 3825524745)) (node (lf 1495239061920104460) (lf 7453277329477995986980) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2039929) (lf 112158642372632))) (node (node (node (lf 7527046280383705464964) (lf 9150422829054728552500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131953275011216) (lf 693629116385280008) (lf 131953275011216) (lf 131953275011216)) (node (lf 14564384919) (lf 8191327254005001420868) (lf 14564384919) (lf 14564384919)) (lf 3522871)) (node (node (lf 954862087049461892) (lf 1053942376819408950) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639513) (lf 6493929530858903093260) (lf 8120639513) (lf 8120639513)) (lf 15772442787) (lf 3449251)) (node (node (lf 14966841503) (lf 1117018059967332416) (lf 14966841503) (lf 14966841503)) (node (lf 15503843529) (lf 882786897804951572) (lf 15503843529) (lf 15503843529)) (lf 69826572574827) (lf 1117021358502264843)) (node (node (lf 1400875) (lf 1080980467258097748) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 6789167522324991524902) (lf 7449747535) (lf 7449747535)) (lf 991297) (lf 1080992560946429976))))))
set_option maxRecDepth 524288 in
private def p21044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c6a34da5867a0eb41c34da3807a01f259cc0a90142029c59c4da18c66184a6cfc0d11a59367622384db0995366e065816d02aa050a6ccc1b5036e0a341584d97867a121c6b64d95814a00b41ed80769b27050c0a380d90995149600d80cd019e0e3c290c5210a4a17026c8c5010b81363e1a483470b811886031824b0c41363620383889b1710ec25f4d8985120aba6c3c3b500ad3616208838e9b0700841cb83db1b0301446bfcd3b00e905f60be81129ae70cd46b983369afb096c13a4d7b813206126bcc4ed0a1d093612686229aef0ffc30f4d7582e206126b9c291063d35c607d8101019a0aba33fc4a7087e19fa6b7c11500360e1a166c34106e90b2e16682cb0b8135b620883869ad719040994d4f87b601d26a5c57306e934f62038386997b0cf41b8470b803a0dca383ccbf036d1c1600c81ba8e0711540744637820e18dc09946ff867a0e3a37cc6e30cdd1bde19e837286870cf41ba434186860d042e046f582ca187a379c11505af177416842cf859e16e416b46f1997a1222377c0a91a9d1bb602f8d3c8dab017c6a54051808a0142098c061026101de02f8076840b018c102413380c204ca09ac061026901ce02f8072878301941e041c38092070a085c0470215041e02381068213011c0844105808e04121dfc065077d01d602f8074840f018c10346cf8dfe1bd235dc6ff0d751a6e37f86d48c9b1c1c326462f8df218ba30fc7030c3d1a36381869a8cf31a3433c466d8d1a19b232ec68d0cb918fe346863e8d8f1b3c36346b78d9e1ada352c6cf0d491a6636786988ca71b3c32946e78de21b9a36fc6f10dbd1a8e37886a28daf1bc436b46e38e161bca36ec70b0dc51b3638586dc8d131a2436646bf8d121afa356c6890d591a5634486948d971b2c37746c98dda1b2235ec6ed0d791a3e382868e8b671bdc2d946f38de616ca669c06b19a533560358cd4879301b41e4408380ce020a03fc06700fd0f2e03683ca879f01b41e7421b80d6086a109c06b042508560358214842f01ac10b4ca180d6328210cc06b043101f6033807c80f7019c03d408180ce020264dc069193505160348144828701a40a14d698ba6179a65dc34519750ede01b83b69acb056c6b24d678cea19a637886689acb02bc0c24d63895e35862ea85e69a3f05bc68f46a18d121a82320c7030c8135066a089709abf05bc04f4d5d803a0dda6adc18d036d332e01a80568c4b104c04f40898c4a022240ac0351995203e4078327102935661d780569a3f347c089405d806e0172683c0311a0d355e2cf841c9aab02741c3469d8e0a1a726a9c06b04aa027a1e6c06d0799354602787f09a270224689810687a301b41e84d4f872e106a6a6c09104f9352e01080769a93099c19a4d47815e027a6a2c08d013209d26a1c60d0d5535062fd8a1a8c3f187c0444d3f83022042322c045004e0e7402846378c6e19122cac25b0b291a4637c86908c430c340448621026134f602280a100e6014469dc60d0c2d34260bb8d088407018c1014d3984ae09d2447c8b70bf6223a341c7070d05198e35686890c39186e33186cb0c3534de058823704e934d62fc898c8c53019c05882370c51180e30186ac80b300dc02c4d3384ae0722698c6750cb71bc432d4d2f819234b60b781129a57095c67c46278c4e0222694c03319651ac638386b09a4f02dc68b4a3d8c0228f2692c2850539348e2ff8a3e99fb02bc67e462d8c5a1c143054d218812027a68fc00d1965197e381865e9a3b17fc42946558df21952306c6f90c191a0638586809a37262c3ffc5f7131918563828614837b16cc0de86d08c5300ec03d46038112180c31446238c4602223fcc7f9100a160c3ff4d19816a33fa68bc03300a5345601980548c6f1be431b4d138c6e1be43114cfd80ce056c67e46338e0618ca323c6ed0c8d34460b8809e9a1f0eac1b94d0d84be0cd2321c7050c85342e046808f0669188632187050c41342612c8334828f01a40a34d07815a014a682c0c9022518e631c86ed0cad340e31987030c113406382862c99ff00d402941bd8e161bca0dac1b5001e06f20a4c06901a2052267ec03900f533ee1318cf9831a072267bc26319eb06340e54cf380d20522199c41109c50cc61998099066133c604d83348cff0d8c23446058c0a19fa677c19703321702676c10303822e42675c4b50bcd19c6383867099d30a241584ce7997e007a672c27310d9338e21f84a919c303dc2354cdf8876116237ac6f50b651ace37f86b299af335c42646c182e6138a303c6070d8212fa66ec6af19b71c2c3604cd986360c7414b821499af17ec43746738dfe19ca66ac25f0425334e12e821499a31234667c43908ad06460c8818f063d333618d831f00d6063c12f8214999702dc0294cab868a32aa664c06d08160d141e84cc7871217641c34055816a0152662c6ed0c71330e14582ae9983025c00f4cbf8322064c2e04cbd8bb2102c1c44cbb88160e1a65cc0cf08a132de2da85bb091132d61fd841e996702d402943b7816a0edc02a4cb1819203ea657c4b70bd932b605d827c8b2f096c2cb4cab80da102c1e44ca9891217646534ca580da0cfc6524ca7880e0eac19e8388994b0f8c20283c8994706cc0d6801e994306541094c9f8dfa1b4e38386d2993b0ef426247098e161c2264dc0d9028932662218445003d) (q (ReplayFast.packedGroup 6 0x15b45468bdf036a2ed25efc06100be019458681790822354a5dac05f00ca2ad658c8ea503a22cda546ccd30dca0f4c0308065010201fc00780310076085412a876782ae2ed43b38a8d03b62f7a3b3c1d103aa2ad23b1c71d0dca0f4c2068761868a0f2a3afc0af00fd1d3602f80630cd2068c1154741882211ec6d247378f0617ec3a746c780c2019402f85750ae21ddc3bd86e90d4a1b1c1f084c3069e0d5c1a987710ed61d6c2208e328e4f1df42b887268e6b17e430087548e5f0be41524723896213aa375c13f1d751b9603280630dca159c2ba856d0ae61d843b187230dd615543b346eb80be018c375866d0e691b96372805f00c61d7c2bb856f0ad21c943bb87750e5e1cd613782288e5f019403186650dba15543bc46e580be018c372872f0e6a15bc2b4877d0e521dec0d48dad0dd51cd6397805f00c61d8c391856503521d841158dbf0ef51cbe2b885770ec51b9639787350ad615dc37287608e5f018c02f81a90456199436e877b0c021cba39ac7230ad21c9c372c77b09de1b9434d87308e67038c7124731834e38a2397c74d0ad21d0238ec71d0e6e1cd238ec5650e6615b4398877b0dd21a94032805f0ade1cbc1f085710e3a018c375866d1daa141c1154ed58ae21c742b687310aca1ccc3bd86e50d3638b239bc5f90e6d38762998e1c9da7095c0e74ed18a6606940fd8de11d9f1b4c32c41b9803200340dc4ecd857e0732765c18d03993986145831a98c302cc0404c5783163982618cc5718c2153c6184ec986ae37fa763c5dd0bb60e2a762c9b5137215f44de49b58b0215fc4da4ec3816e09f2760c5490a8e26c2199c48106653afe0198cb09d7b063c0db4ebb8882133275cc5c106823ade27e801e9d6b0cf469e4eb386760f541df4cd3832a334a6b2c16f1ac939c605d8e6784ea15c413e459380220cfc73382891ce116462c8809d0b253ac6355841a9d5f016c02a80911d5b00441c34eab82ae01f2754c43b08ad3a9e26481449d4b017c0328b249d47373c1b84ea18bce3a7e2db846a9d3b16ec2374e9b844a01da344c4d90d1218ea301c603083d3a6635c867905493a5e0d48e95854a3a4e71785109d232b641ec8a529ceb04fc73a4e839d062a82747c1a71a493a362b7856507953a2e27685089d1337446f04e8794d6047c52d41bd8506069c2768de10b9e06f2742c68f06b13a0e0e88ab89d0319c414f4e7f83ba2a1273ecb7114b6078c5b04e7b83b607545ed4e7980a639de00781c89ceb0a4418d4e7382ea11fc08a4e7188d203fa72fc0311cbd1666048808f0b3139be1f58e6d867e0f22735ccef0391080e121820282170584063810a9cd302bc0ab807a9ccf1124732c34d0b81398e2648caa9cc309240e14e5f815a015a72ec6e70d8919be36e866e8e03045416c45058cde19e437187010a0a178a72dc1150026027a72cc43f1caf17742e04e5588860dca729c5d70bcd39461aa845f0d6a1ae436b86790a1e16bc1504e4f86aa393627785089c970d4c2a085089c9305c46f94e478d4a1b62722c28f01e20ad2721c1a504da08b2720c4ef0a1637466e886da9c7f038471246858d361a1271ec1a50a2112be2578d02960b38f458283d5160138f61eb83d9174538ee2e985e89b870d3c6e14e39895a340a71bc3570b6716cc71ac6b708ad38ce25884689c63142c717c6d70ce91b2e141829e8c4f12946e045858b0a1b2c3134b358446087c59a4b15962a08845ee4e2d834a38ae277850a9c5314fc2854e278952358270fc06d00d2387a712c43909221162711c29f1c4319e435c4e1f8882134270ec1a51bc134ee01080511a761b5270dc5f70ead340e2ea85ea8c8b09740ca81ca820b191468181049c33095c67a4e17807a01fa0cdc19b033a170270ac5c1033a0c7a709c1f503e23052708c0bb1a21383e05d8b7582e6027a5b9cb75072e2dca706c4130719382e0c782129c13006c6f68c9901f507c60f88ab903be301a0f8c1f303b207c45504e078bfa381c2fc85fb131d381e52086011325381650085fb12b517f62fe85f70bfe2642242c449090a0d242e04e03888e36f2700c4a519c310fc6704dff89de143a6fec043059937ee6f9809f00d20c7a579c3d707aa2bca6fcc5630ad20f226fbc5d5095a179a6fac4bd077d080e11082028c3700fc07f420380e6186c101413182c2031c0984703805e1c0a6f9c06b04be027a6f8ccc90ad232aa316c39b08aa014431680e89a27011c6894def8086007a6f6c4fb1bd7176c2e0411b82ea034408d4de988f6379e208838c86f3102c1bc4cd5862e33526f2c5d7060217aa6b9c335062a35ca11dc23b1bc702c403f427f89ca133213bc27f011e09da6f0c4ed0a15377e36686d09bbb175c2f44101888e133207ec101001a03f20a7c06100be053a6edc25f066d376626e83ca9baf11042344dd58966373a1bcc34507110dbe1b7801106f1374e059807e9ba319e414e4dcf888211aa6e6c28b063d372e35886d30a1216b422b4dc9827e05726e3c5dd05a5371621f846c9b871acc22b4dc1887e11aa6dfc6dd0cc915562bf85549b7b04fc2664dbb86ca11a26dcc0f508dd36de27b84f5003d36d622084ca9b67060c0c0809e9b6303dc15a4daf84e208a26d6c66d045536ae14283109b53063c10a477b80ca018c2abc4ef0aad1d2e3a585fb0ef5369e21d84c49a8f) (ReplayFast.packedGroup 6 0x2812775c5b90bd13ba607187f09db73b6c68d4d1d9a3a21e24ccc35706aa2662773c0e308b13b9616f829c9dc728c42fd897e9b970d5c6e546a3803a0852334c091013a09d22bdc0e10f410f7e33486a30dce08b41ef855104d6105c2bd85a68d8f02dc3634ee183fe155a76fc5fb128d3b7624d8e509c47388c22f4edb8bfe25326a7cd4f0db13b662b784c49daf0a0c2e786e29dab0bb43cd4ecd85060a72759ce2f05493a9e2ed82d49d4b02ec6bd82749d37388c3994e7b8d7218fc09541298d7218fc0944e4785060b740d4829c87c30f84723850e9cf312dc2f34e7387c2391c7264e6585b617a2714c5df0e5137461718dd11d91384e1a58e649c23177c5ef476788621d9a6dcc88b0bf622c26d6c03b00f936ae71782a29a47348c55ac5ff1569360e2d8845c9a9f1adc22f4d358b8e25aa691c82d0bf6208268dc94b0bf6277a66ec1a71bc1334620283ca898b0d1426240ef80da3264234846b067e03bc00f4ca189ae12fa619c36b1b7130a65fc85fb0bee25d25fcc9770bfe287a394cbef0bf61ca25f7c95d0bfe28025efcd1b0bf6348a5ebcbb5177317fc38e4bb5917617ec4494baf8036004407f49f98d6e1b624f9c9f313f12eb605f827c93e716044f949b78afe160c4db4b498afe160c4fa478b81ca038c3c54b41803e0a6459ac44b0b812c5621d8da71623337422b4ab58bee208a3c4c0e501c61e22554c16d02892a362fd85ff125128f651e895d0bf2256251ec5fb137718044ff49b58afa27da48fc94f0bf627923bfc9fd0bf6255a3bec60114211dee192891e8ee30d54668476b8ed617ec51e476f936a26ea3b5cd3513111da62158767896e13aa365c2dd0d951d6e3a687598bf2180444a474d917217ec448473b82da027a394c5f712b51c9e2fb89808e3b17dc44a47178096384a310c1630c411bb605a805a8407028c10146e9966a2c52292c4130a491b960158e9a8dab077c73d46c784ae39e2343c0a51a9d1a0612c8e108ce702946c1466780421bb20cbc1971d9919961fd8eb28ca305e475345f182de04522f7c0d11ce5156e05086d486230a2c18c423b84ba32820c8c55f07da08d411d876700fd02c638e806100ca017c0318735016215942b585670e521ddc0d4822b0cca1a04333873b032217bc5978b0d0ab60c5c5a68311168117be0c880b10aca1cd42b387770e3a1b9402f806500c615ac39481a9045619ac35283e106a61d6c1ab876b0cca1a04333873b19b60f4c03085ef17722f5c2f8803b09aa020c261813f0ee117be0c880b10aca1cd42b387770e3a017c03280630ad61ca40d4822b0cca1a04333873b00c2156c108865117f22ebc18b8bef062317bc3c141918162159439a85670eee1c74372805f00ca018c2b58729035208ac33586a507c20d4c3ad83570ed60f7c3328cdb00c2157c0c88b070622135426484c30ee10646058855f0aca1cd42b387770e3a1b9402f806500c615ac39481a9045619ac35283e106a61d6c1ab876b0cca1a04333873b19b601842f884d509861dc42648bad0322194601d81ba8be3019402f86e500c61ca4115866b0d4a0f7c188c4170e4502c639a871d00c2019402f8063016219cc188865116922cbc58686c70dd21ca43a686870cce1cec18b8b410be21e0a374c05f00c6019459786e50aea08cc3bb8b190ef61ba435283e10a0e2d2a363c3110ca21b1a389c75904291b1e02f80650ae215b438e86c7036a2c62363c56d0ae21c4a328c71d0e6a02c437283d30d8e1c9c394874d0ca21a1c333873b029e1c5c3b4872f19911da62058761879a0f2c00e834b1b7a0862393c7270622017c031871d0e6a02c4363856d036a1c4c58847278e3a1b941e98727080a1d823b3c00f0022085404e83ca8e4f1c7439a80b10d8e1c9c3acc26104aa169a393c6e507a6085400e84c588160f2a188c71d0e6a02c418880af0ce61c9c37283d300c2019470b808100fe00e43ac87290e9a1a1c36286670e761cdc3b884c51b4e10dc237876a8eb31b942b687588ec7055c5dc475987a601fc01d80810e2601840328157175d1cde09f84ce8e4f1b94032805f00c615d42b8823d046a1ddc5eb877b0dd21a941f0850718650c4638e8735016202bc37283d300c2018c363808100fe003c008803b079e0f2c04e82150e5e1c9c394873b0e9a0a1434383108e5f04fc26685bf063d1c9e03080630ada1c4c0ab8bac8e27069c0d187248d8f19cc372806500be15d42b887770ef61ba435283e107be0d5c1a984170ed61c8c3ad46738dca019402f80630efa1c9c2b68775035208ac33586a507c20f7c1ab8353082e1da439187588ccf01840318daa8477023c0488215003a0f2a058c7350e3a1b94030806500be018c26a80b10efa1c9c2b68775035208ac33386650cd619cc66d86a509860f843b7834f06ae0d4c3b48759088211a423784b50e260374397877e81631c7439a84d50dca1b1c39b856d0ec602c40da806500c6017c59786e507a62f5c3b3823b186600c40f78aa88ecf018c0328bd700be2cbc37284d50d8e0f4c6148767015a079c554476780be018c0328b2f00c22ee40ab808081631d8c38e87350dca1354363806500be334c546808f042a003c0c7876701622d2c75281d716311d9e032805f156a1b941e9806100ca02b43b38082951b1c74372873509aa1b1c66987630e6e))) (q (ReplayFast.packedGroup 6 0x97c77f800f199a3c4c15782c51c2a10dc09f875f01ba07fc22c86b50dce155c1dd873709ba36ca357c09b09be1d8439b447786a6130a1efccd9025a04fc1ef84771a821dfc35786c90876135c26086c30d663aa41ab8ede8d5f276c43988b71d5206a435a86b90dae19e428785af0546038c401447787be336409f8139025a15e443389c9022a0dbc7aa8d4108ee266475486af19b61b1450786c98bf62592362c43d0982135c40188ff137a040c37c44778fce27f21efccd9027e15e423b86c507be247c58a894113950f7e2778cd9025a10f41ef84d70d922c5426086c30d663aa41aa85fb12561b3c3efc5d71cf11b3e46686cf11051b2636485d71cf2135c21e84c10d8617ec34d8847110a3b840d48e2a8d9310f42fd8f6111090f7e21e84ef19b204fc09683df162a253442d889d0ba2239c2eb8e791cba267a362c6c512a2281a362c7df139a21ac4f488ad06ae10e40d486c888ef336409f8139025a15e47aa86c50fbe272423b88e1162a25062fd894091c317ec4a7447789ae10f423b8b1511c127263b3843109c6060c04e84150df511de26b85fb087a11dc46749518bf6257a3efc7df0bf638d23efc5fb12a11b164338cd9027204547aa813f1ee21b144f28b1513951b1666c813f025a15e421e83df162a1f7c42d88e70d8a105c218899f06aa3d7a362c43d025a3d1c08184d50ece0dbc4cf815506aa0ad47768ba31a320e8c53843df89de21844e481a5077a327436186c50d3637fc1a989a507be12dc21883db199232227b8c9cd140e21ac4f48dc386ae10e422b86b50dae06947644cd9999a0c6c77f8ed51e4a0c04157419b83361aa2588c13919b11aa62b78e068d3b1a7435449e1942e23a62e98e78878704fc7bb831b065a0cbc1e147e793c223a43f3870189ae10f47a3419b8ade1dac380856f1f0210ec0cd85d30bae370c7c18b110bf624e47b88982962327047b88a3683373e0421d84bb0ade066c0968e791f063e142fd89671272135c1aa8b1109813e164e08e5d86aa39727c1c6010bf23e0c49e4dc3887612ec215876909aa05cc6ed84e3025a055c20684c107ee370c3614f8386aa14f47764f818ade28f2380c56f1f061c04196832f07863e027c1cf770ade3e067bd8f7f8bf63df63008a1c9ef725dc7bcc5f912e50f0e7898183013e0f0c26e87369eef04fc7bac1811bb526761aa899c9ec324fc4ab88cf129e32742778f609ee70d547b948e189821b0c3598ea906aa23847a387c697e709b45f94f738a8a38f237cc545174917462e886f91c8d3dc61aa85311dd911de2e8847702061ed24f1c43b087a278a7a4c5bf1e913116622829c9b5706a46d58dfe9edf17642e08eb789f63ada171c5c905c53db6780801e9ed704fc18d4f6980860dcc00e81b69ecf0bbc4c947999e221e6417d88929ecb069c45544c39bfe0ef43688cdb09853d8e2538dc08df7399c2d346e3889213ec77b45b386ae3b244fc8ea88a0b1a3430942e385060b8c37185b30a0a1bec14e85070bc53d8636786c29e8f17447a34f53860e330a79ecf3d1bfd3d1e08184769e7f06a47ad42e185060b8474d4f1b93f23b22622ce2f1bfd2fce1a9804f17e6311440a8acc88ef11dc2604edd93f237fa303c6070da138d64a1895f1e7e0d5c21c86c99c6a3b2226cc3011ea5022604486c909b123b60718edc90cf006478d46f985061be23f7c86711da3d1c3f746cf850617443674f5f8a8a013c7a18e3c8237046c08b80191ebb0a6477f4705807e1c127adc1a710693d661aa89c89eaf06a413682269eab175c18085e89ea703dc1584f51823a2e5a7a7c4ef0aa53d366b382a49c2b385477f4f4b8cda1b6a1e2c3c51e313d26619835f1e3139060d48e409da307047684e5d8a8a3bb235dc1c10a3911de35d84768aa339742a84de18a6237821eec3bd07b93d1e1708f4583523b327a1c6d90d320ea2770c54512592c561de83571d522c5435a812d0dce3b8418f4f4181ee11c415a804306820dca257c303095d3cfe0d2884a83373bfc18f801903353cf666d86d09e77363c1c7419b803a11440cd451193f2144279cc3571dd93c9600780191e493cde18382b09e6b0c841884f338892328a798c0d5022d3cbe13988429e5b11242e04f2b85163c4c00f4f2983660ad2793c3cb00223c9607f875e9dcb0a0c0d18ee49e471d7c01e815c9dab05c46edc31f1bb60c6a74dc0e31d3537ae20683ca987b13cc28b475f8ebe0572616c00f003a0dc2173c4f31bd5080e10182e71da9080e17e887a805730f459e8c2d0056080a654cd2f19511e6678887990f360b9c3cf4cd981263362789c069002a3bfa788c2f71e263c42790c2fd11293c7e18d831d00d63c6278ecf19003e3c6e09d8efe9e330a5c14c801e9e2f01a4033815c9e2b027404882789e270bcc16e82f10f513c4616f88dc8bd70c0c2f54f0f867e0f2a786c1a305393c2e2958f0988260e1a66cc09902fe3362650c43d19411c062eb829106320c6c669813902761c024edca2b06ae276a783c33f079d1aee35d86c29e0b00e403d4f039c5e3782780c5db09fa170277fc31f0636097c10a4efd820606a45c54ef381363bca64fcc9f0bc53bee21887229df3253403888529def17642e04ef59d6637fa779c091030907e676781f89de3162c6d94eef866e0c62776ce4d1c6b38d436c4a058872) (q (ReplayFast.packedGroup 6 0xa640a5830b07220d7466083cb18aa15e42cd843118b205540ad8d2f07f62ef459f8b9b026202941eb86490d5a10721e2cf490bfe1c8218bc92f1196040c3d841398b7e30cc09f83c481df00ac2ef84c3033603bc2b7813908ee15042fb85ff17be30a4429894d1db206a41de8bf7199a17ac18b830505ee31522f5c12d0ade25344b58155087a11c464e834f1e79150623b819b01de15bc01585df096212942fb85ff17be1f144b5894d127a13bc17c85c70a82327c72544d98bbe0bdc2fb85ff17be237c429893d0506150472044778056177c2618bd6862f189c21f84d8862713bc72540ef8bfa00ae261819b005611dc2b783130b7e0a042dc8297052211ac23480dd01ea0d3c2f581bb060a1e645f4885901de315418b86e710e206a445a46e7877a22ac6d58868862f04fc268431383360c4c313843f062e13662ee81551c290c5e0cd83130d8a189a189c19b08ee15bc09c88670056130c0c08115062e2f7c5eb84ef09b21b9c375846b08e2220c21b834f025a143c3688cdb18520c4c26084d51df51bae0c0859b02960c2c0ad8155199a0c6c77f8bb116362e34196801d026210a41e7864917f62fdc35680a507ae32d2373c56f0272219c0c081150d8a0c143cc846b08e22fa42218043079e0dcc0dd8efb031e138c20a889a88ef11dc7034139888204fc77f801d02711b160c081551bb5180e2cf86028d4704fc3758b111bb511de01584c3062e16e414885ea862f00ac729819b005609fe7ba81551d4100ae261819b0962129425988fd0ade00ac13f8bd709b211dc1488883027e2f7c096831688ef00ac14888fd033615bc13f8883096212cc26184a5027e2f7c5eb84d9025a11dc237834f188a16c4189447797be2f5c26c8437062730a418989c313be0d4c18ecf3d193909fe015819b02aa09fa18bcf67062730a42fd847684ff118c14884b11dfe385400e8ec682b3224c17d879e82731bac08dcdd909a100ae0cd88fd0ade12cc26184a509621e6409c85bf050200ac08d846f069e05645da827f025a0c4c18acc4517bd0c4e0d4886510d221e441d87010f2909fe18e86a302b9056609f827e823700ac09c829711fa05542748713063900ae09c82970b7e130c0cd84b30f320c14252811b11fa15bc18588ff06260c540c084e51ae61bac76c825904ce098c42d814b01ea056c0dd802b0dcd04e6261819b0962129425988fd0ade05644418bb509b22f7c09c83191e261e64182811b030613a40ab8317001e1c4a18bc14b00ae0c5c64c8f1d067a11ba18bc01d031e0dcc5898b5d17162f9c5f18a87023a19ca09cc13f02721e641828317066e027413383cd036a1dfa0acc15902aa0c6a26cc4d903521b120acc19b098612cc3cc830511fa15bc1858ed5027204fc18b8337013a09641338263079a05645ef485b90b6057247fc08f011a0cda1e2c5bf1c3e0f1426848fd833612cc703485b9c2e11ba0acc14b02b206d4015c77f10b600aa44dc3050f322e6c62f8c55185e153c47e8a0d02062002441ceff001e1d7a351c03d1c2e0dcc04786a290b321640d4889a90b73d941de81a510b11dfe5e98bed0a9e2f920c3c33d071500ae6068187005510a621484331bf51b9e43888b511fa283477e880089b3069c44944c38516066c07b82b5199a04fc09681a10dce15bc26c85df0efe11ac23885b7069e3d0477d84d50bee17fc5ef8c29098625323bfc28b033603dc15a86e70ade136468c84b110b612c414580f70bbe0ad4666813f088611841e785f70bfe2f7c61487c5127a253402783bd06a62b3226cc19b0dce15bc14580f7056a333409f813909b211ac2db8f4106663bea26cc28b033603dc373877f0ade0ad425884d910b73da423744d98962380407b828b056a333409f856f09b204b40d0844308c20f3c5ef8c2908ee17ec43c89df1386201c1de8bf288ef25a44a589931276135c23b477f8ade0a2c07b82b10efe11ac2db8f4119d60c1a373c19b06d60a2c26c8e0686d70a2c07b82b5199a04fc09c88671c0215e442d846b08e21b9c221836b09c63cac04e818f1ddd216e14580f705621dfe25983068dcf11c41f784ea8b671bf42f142e3887610e4501419b8336177c5ef86e705220a2c140819b09de23fc2ff85fd0ade1dfc42d888308760b8c41c88cd035216ca441c84b11a6250c0d48dd090b7222443d88830876172471b477f8ade1dfa373c19b0bbe2f7c42d819b11fe17fc2b786e70bbe17dc6148b1512991b9e37385f712d6253421c85431e7123fe714819a91c3096419b42e389de0b8a439c2831c81216e2fe819a8df3176c295419b8336216c37c8872916f0d5c4ce46f98ade0a44145877f1c0a2f5c37c8c290d9206a41ef83571a351be643889d9143223f44c583570df121ce0cd8e0710b70a4414585b910070c0c2f447e78b72179a3bfc28b053216fc09f8dbd09a2137479347618bf6215a39bc0e31ca11be67238e211d511b3e4e085fb1271116625b85ea8337066c6fb8bdf03361b3c6fb86f90dce11646148b150bf6252a37cc19b1bee1ca2373c4db1c051b3e0cd8df70d511b2642886c58bf621e2357c9c30aaf17ec49d43df9dba3aa2162c3031c71066e0cd83df0589116650f8b1513bd0b1639482c518522f7c58a8d1a858b2f7c09f831f0d5e376c22c82c50e51116609f8f251dfd0b1609f831b063e) (ReplayFast.packedGroup 6 0x88c542478793921e1a686ce7f15012a4e549854f15452a9603580691b992a0e5258a83044a2a92116c22d1e96143a403c5fb100d336605a8cca996b12ac26d84ea993f030c0b48106993b17dc4b546e18b5e0a72302c6050dc132261f380b3080a10d21f8c3f11b45009e0548026942717ec5094c838bb60b6235dc5cf0d7531fe23d8cba86970d2c26383d08e17003c38540838072020a4edc28d055d0da61b484688ed71dac00f4415882a276a62fc1c1050e0aea62cc3f50aea385a603cc071d062a3a603cc0703b607545f04c07979e079c60346c58d8a0c221b9c37709620dca056c0310159181e21d84ef06ae14241de860698ab189c2528c3f808211a2187c32b050e0c3a5edc5f70f890be62db82f883cb261c487832b11ad0766203838c83a307945ed81d9187e074460a4bdb97b607a40eb8c0297b72f6c0ee8bcc83cb07940f981ed03c22f2a0f2c1d903a6079460342f5819e0bd20eccbe1179e07645f54c3386a61422516c0bd09d5289625985e68a73289429c85430a8e288a512cc33145a14dc5124c338a6614fc51a4c2f8a8a28b2593c1db164d0096012805097f7005c1b94073804201ca5fbc0c7020d2fce063813297db10342648e6c97d30eac75a4be7804201425f1c00d17c52f9600d800d0ad2159c1b94be380360dca12ec6950c3906560ca825d039122d606888b497a7102c1a2838e8b2f096c6a6859697930cfc6f54bbd8192045a5dac265039d2ec60bd81189747038c74041bb808635740dd4b9b9dd60aba22fc0e108bd2e3607b8ce8869b16ec26684d1069a37aa5c5ce7b08bd2d7620683c8967f13e42954b358bf624aa58dc16d02852c562b7857704ed2c4e0558d569623065c1c78f3b003a0b240e64a7182d211d44344a1987360f646c04a0f81a21942316c0230c5928366ef851e940b170423182b48dcb028c3724a03819217c24f3c01d1c11164e1a58592804f0e5c013805093cb00cc02b49e380820dc24edc25b1c1d276608782d48ed715043b540ad815a01fa4e5c9350b0624da4e4c5fb0ea51d5e2fb85ff0ead269e21d845c8f470c943d146e786da1b9a4cec1711a1926660b68cf281ff010407f4951852a33ca41dc83b1325253e00f813b1e3d25062ee8f2c8f3306cc3cc493b85fe0bac3d2493985fe1f12493c2891bd9089e10082268cdf136c080455384021e3c3378552923f0d84221846e922f19a42d349038bb22cd247ec06900d60c7a464c8c918c921c60368870906f0c9c1928836827b03b409e815c919331fc2f98c82917b111c72b436b86d60e1a45ac175022922ae13681fc8b3316646be4687805a1a1a44dc18f0431220e14582b090f305dc6794871867e007a434c0c3020d219e1a583c890cb0b54168817b0229216e379876b1e65216613181ca90ab10441c44137826e05bc06d483b92520c8c48147ef85120b3a379c2891cad0b3e37982ce8f53113c09e811b099613341e5813d19811e7e4f18a0513cd13062608b768f33328c14787988dbb176c2a085c083e307c436e479981da0ac23c8c32511791b5648b820113190bd617a8a870daa2f323c7c1a31a491dfe16a80d581aa17023b5c5dd16691c06076801e851f0a34147801e8dcf0d84373454185261c020acc2f30bee056217ac54105e91c8664b8c6f0be63252380c295003d1bae6208ac903b6306a186cc3718de0c345e446e781ee1a8a36ec91506562372362c2b7056a0a2418346a39c8a0ad4146801e8bd723642c188d68a83079c0e88a9684ff03dc15b427184fe09c2271cac1187e076c60a44d98bba112c14a85c085f316fc16842f385f20bcc7b388ba85f31f144c982f911290bce1798f20898313045ce44c386461eba260c11d158d0bd660186d5156105660ac82ef05ea1f0a247c48f05ca0bec3d4448f91ba0ba43e1448d92120cac46741f1864e0c9446440cf83e207dc0f981e11529033606680cf0b8111de14a82d085ef0bdc60181e3156111664808323124d0bde0ee81f5152d080e17b820285c71164171849b091a1fb222cc9e50fd612544d243c388b20f0c24d848d0f6d11664a7892d092a1ed2138c27112b509fe13f848f04fe12743db43c38f62124449742e3935212443eb42c584aa09e214cc25b04f104c62b78130852f0a5c30085fb10090a5e3e085f90f8904c60988e0684ff253c24b87b4826300ac2458e53026109c64b484910f8504c62b781308337066c24c849d0f1d066e42a849f0f2104c67038131027304e42fd85f9109d04e643b860110a504c6098802b03360b14245813904e216fc14b8299186611a41af83ef198213ac58884e284e3122c13f413982721a8a0cdc131058a04c4015876b147a066c21584590ed216e42e9818109aa3dd41e1812d02ae138c04e840d066e0fdc18c834f03fe1d6c0d48dff0da21b6c66d86dd0cda19e47a7822704e21fbc17184c084e309c42bf857d130d0f16403849b13850dae2ec852a826300ac1b581310336381c015848b1ac1066e51e819b060a12343f685fb0f6d0c163ea85f90fad066e24d8491134e17e44d441318056122c21581311bee381a098c28b03021b146ed82b5027e04c404e84e309d504c619b8da9062103be749829c805700ac077829108ee13640cd802b01de16fc2a0846908d611dc2ef84c305220c1414b80f503760bdc5f481a9078a)))) (q (q (ReplayFast.packedGroup 6 0x69c5b485331e0530ce2078e6c97f714c42768c3296d30bbc7474b6182f2051a5a8c79112312c760058bfa912713845b0482994be048c5a8457b8af62da441480df1141208e08780da8e3b1c74449481182de204a407c92d093e1ed23a9ce1b0ea51f86127880e8113018425e84010111093e1278823065620423cecb1d0fc203943ce4a2d887e11a241dce271851204e5168184849f0c9419188128497093c1258bfe90730af41984267907220ea05ec0bd04cd2c4e1ff8b128f5300643d441318a0604c2015c50300551c5e0ed871699930f540f64c5581f233225f3c0a117cd29c608f8a709553056c68643f182aa2aa20bac43f18a905260ba8148816702cc1f849e7802e279a2c9c5dd0b251dfe14a877e8f5300343d44e4185363cfa38bc26b0e2d38de1498f008d131a244344da3815e368a71ac0af1d55339e01f8ce697ef05845fb4073844201ca5bec40516f9343e13085611b5116160b585f30b0932a625984ea98bf0cf46874a41895237d237fc5cf18bd102661983531e850ee637f83b8833f07140cf42678812099a51dcca908d128d6516843509d528ce5198a350b0628ea519c57f0b0228ca51fca39148215f451f4e2f859e044a710c95d01ca208a5c3c1a3034a22ba10dc4f909fa086a57dcb8715f62bf2654cca909d538662798ef68e63069c75987309c1f3c0c1524e0985a60b541318af09c0b040c5ce4e0386023622700c4b30bd937ee3b088429beb10fc6e0846900821bda42dc28910b537be32c81fa84bb00b41ac825d00e91b860d486d30ce21b8428541eb8d4214aa0e9c1eb03a5206e06f80e3103503be14280ee8a5f14bc7444ba1959e0f5c5664b95960a2e825c3c06f15f62e1c1128b949bb3363c1c34dd1801e006407d4d7b811e35ea6a5c01d185b352c6164dcd81e603b475b4d87855a186a6c0c323065624f2075c45501d535f620283c89a7703143164d21880237d268fc03f00760572302cc5f0c0a1aea493c289124e3db2688c0cb02892aa60658aa89a1b02bc677c03900f9301e77582b097fb0c046744bd19b1e0e2a526c28f0b8107ae52681e103d5074e52681eb03be074c5474aa3834e301c1524a91803200340db41d59522309c5fe81d515d12a465488aa303de2f42599c0f31665332e28b85bd056914261ab8508999316fc7944c2b81e60ad2603ce2f0a192fae2ef8c2896eb330c6854b33835e290a58ecb1d104e037c44f4b1d81c2038c4054aef80da10345ba421f95de2cec58e821f16652546148895097b316dc2df82d2979f02640e54b898ae215dc21a4b818c5e03a231bc0c70c6d2be6100830e8f1706bc07c82b48d4316f42da82d08c930ff40b5861e84cf099c68844c38f16130c193832b0f59191e0198d8680030ff405283d7097a04cc32486470d4218641df800100e92bbe5778c2b04462f82577c22504422f62117c22f04ed290e14582b492470cf41c341c38386290c57c81f515de248c57c4b7d87c610d2576c25504f9189612d86249247070c52181e312462bb2578ccef03950f0605f83c095d7035c06c85298a4614a42e0463987f6106a1e0c25b1a4102e605c805a86fb0ed475680568593104c1c742c782ce188a0f9c59d084107b61fd833b0781070e0e18af9016a07b468c805b15d60ed40f48aef0d8e0b242f386c483db0b1c0e1863915f2154405a8af103da07cc5758aef006a38646958ccb0a520b4c1be8540858f070c57c8d1f1a320b1c57581ed15e1248e12b8e70907f0ed402d41c383862bb231ccaf9107e18e4578483f84c60b0473b8cb28c7318e40f98aee8c7302d41318e66838720fc0eb8af88217070c31c810a9243034c06a462380c6092c3114341868237ba2d0c0ab0b4210821a5c40d069523161d7805c918713246644841806e02d46ac483f9a322baa41ec03f01f51dee3bd897e83cb0794491832311f520ee47b89810646248241cc83911aa0cac4864839864e0c94461483783ca0c9c19288c488fb11f423c85c08f571eac41c883f0656214a3d5c837107a0c8c42044c38f16130c3e2478b8f161eaa0f8c1f110752bfe046805295f72bec111821f15fd2bee57d822117112da62bd87ea96c3044459fc5dd09112bde21e84be95e72bcc5be4af595ea2e041ec8af695eb0f6c1ea8af49133038c44c4b2780220e2258fc04306ed2a560508d3a950f02a41d084211503350c0284a558cc610722c3c5d30b0e2cfa526ca4917d630540ea8ac0949329240f181d7150d29265e681ef152d07ae0f58bcf03ee2a020f5c1eb03da2a82406c31f02ee0c623d1c7a3101a29340ee8a48901b078c0fa8b1e8f472cec5938a5489c7033c17b84e28f171e8c3d2457b8f1615ec4064a9183ae078c5484a599cfa296453281db16d129665b081dd14b12a0e6038a95150634321e1c1cb05b10b8e17185fb07851e4619387909ae723ac48e832312b92a5660381e903de075c54a4d67912e17ec4404d5d8fae17ec3d840b7816e016a6abc00f003a0dd25e5c43f1ded1ce607b8f16825f01b4033806b00d201c45978b07077a04bc39c4757896211aa2a8c757179512fe1de8551097d2d860f181f516c13506111822116b52f2e04b80170f0e37dc1c388e9071d2a16049808b03092a0e0f181f503de2f2a3c7c78f1ace089a523c0951ce1272654189c9148e087c52649c98442) (q (ReplayFast.packedGroup 6 0x122c77e85df0bee17f46c08efb02e61e2475a8d7b1de6351c4b58a2d0cfe28ec7838c291df225341de830716791e262fb85df17ae1c9c43988528d07080c24e8e288c9b15c470345c98ae217f2101c5ff040509fe1b0827e8407080c3ff45ab834e3b32101c2031e7d0a7614e85ab0bc50d864df873906c21e62101c2030bf90c4e3c4881b0f69080e2b6820285d7070444642e5827605c472342038b92177c1838efd04060bac17285e30dfa1a0c18985710c9a17fc57c464d9dfa17242f186fd0c9a0a2c66188830ade333406e812d0bfe207c4268bc31289317667d819506210c4e2ff8efd0b92177c17582e50bc61bf4358868304060c1c2b8831315f32be44c0431384fe254c7a9828b1106333406e813f19be25b213fc27f01ee26fc0218d9885d717fc2b885c91dfa0bac2f186fd0da638ac77285c905d6178c37e86d31c56177c1838c5d0ade0c4a62ec4b118b90c4e6c08313034a21127b5c57700f93b962b781a5108e16cc42242038bfe3bf410185c90bc61bf436986710ae23dac4268ee511153dae7158f69834e06944174f678bee25321bdc37b051d3d966bd8d469e7b3a445d54dbd813236f279dc1170232034c09b4a19814228620f5c25703d52046256881080e7028403946e78dce352e39c8f3c9a771ce479d46f989fa1be213dc25904f51ea600d87a890cf018443346058b9e18122c9c01b0b2528660168a1881d700bc0754c59801e352a407c1251a7500060b28000815f02bc62c462d824a18b23ccc7991e851ec62fb8ef88933203c24e84990f611b9e39c86e69ec704742614f6180820dda3ecc35506a61f627aec56d1c0d3d6e3ab8e329ea3126424f87ea8927360424f84930fd93d3e21f862702ea03c47b74f49823a2eaa19ac09506691d5e1b3835d1dd632643ab4f3d81ee3a2423781b31e79378e09f8dda846f08dc6f149ed822e2ef4222846a8a87150c4f6457f8afe289a41bc5bf0b7239ac68641e5906e07927a3c0f71ec505060a08f5c92370d9c1ae828e86472534191891a8dab1b544294f43855e0adc079828e9e831c0414782b08b0b100c2c2483d855e0ac4548883c9d670a347594f3f8bfe17dc46f4a3b89b628ea79ec1ad19313cee07b891f1cf611ac2228ca29e7316242d34f378196376a57cc84d12f62be44864f33808203ea4d4c5fb13513cb62fd897c9e570d444e94f299d6e14aa793c51308c13c9606680fa9e4313cc19e8f0a9b3b13146ce4efd9dfa17f278ec5170b7611a278cc099011a09e2789c09d071d3bf62b68efc9df317fc77c8ab48b17176c2c581c70a55118623085c09a9305dc6a4442f994613d442d4425885e109404f47278bfe1c9a72dc01d002206da086c5db05a20b4c0e3810d1cb53b063c58ec09e07326436e421b84be086a197c32d065e027a4f3c01113cd3c0645a8e609dfb17dc2ff854313013bde2dd84fb08d63bae07c8eea987f30fc2354eef880e3762775c0f1003d2e9e2dd852a83d7176c12c825b03d51dfe06482d488931dfc432420d88923dba0bfc13f05162e9c106817f1bb51abe6c086ae947710fc51d4a2d894a28b251dc627094a28ea770c49d0fad392e26d8e4a9d6b03dc75a846a9b0317dc6c046f18de20e0c1bc4d818bfe24f25a8c58d0b1e027a3c8c79111961e446c089048f232d44191879111c53b7e0218c989dbb0a9c1a04ed997c60d02748c16f02312e865d08e9107aa0f6c52849999332057276ac27d047d3b060d58c989cab03dc73d847108d6010c72a4eb581ee16fc79b4eb39ba20ad2688c1451a222a445214eab8ae2159401542f18e660bc474c4ea186ae1f1a74fc5770ad204c2667c6d90d6e333a113c2271d912ec61618bb09b7b026c6d945b39b9616ca63bce1d034a09b4113c2270db52f0e03881509363266c300892a9347321463b84bd178522de4d188b713610836599820c8e5f0d5c496420d8e5e36f4106844e9d2705b40aa818486bf0d7c234470181e61c02576c0bb15d91be60e286f89d1f032408a4921924204525d0cba1149d332666482b49d1303dc6648db09cf703dc73d8db09d0739ec15a4e81893a03842844e7f8ba628920dec533037939f62998e8a999f12446674e7b8b7e11aa73bcf5116dd397651284b31d3d36ee1848d838fbe0c0a664c5bf08dd30060718c00985f03dc2384c019b060a7a5d3c28b1ed526fe07b846f0b7e0ac24d7cc0103be2ab22dac5e70b6a145a25ac5b7096a36ea39dc0690e75015e0458056844f19b4113454b937e150c760854b135d26fe5d38c2f137d2e9e29f8ec0961b0dd42b9837092a313244a8486780be019458644c7898e1034433495192a20c64679433581262a9419a4b9590ee09b44c848758a9e3322331c26d04e621d203bc3fb07ae106c3318076960b018c02f8065165d284625884709283326423748f58656244a3b5c9410ed5113e227844d003d0b9617288f505fa2352172c2eb05ca25fa4e7cb05172a2c0c1ed8ba6938b17ec508427b817609ea408c4470baa136c244c8110911265e0b984ea897f13c42be84be8deb018437a481788ea2fda3f0c997138a0d544e7424f8fc2093c40b4e57808e01245c94e51834a3d6a725c447091135066a081c29c8f0cc478c8dda9c3713742674a3f88fe17c2519ca33147d34c669881fc8a130d5c6a785089a1b16e42de852a96d3) (ReplayFast.packedGroup 6 0x16641e5891e8cc7198c13b88309317277c403498582b20a2416d82b08fbb1f7417d894a8ff714cc3fd480193160bec40047fb930a0bec3fd48318b2220c2301c5db0c0520c65198c4c82b3277c0ac479b8bf61e6a3bfc1a7034a20c2159c289056633a43bf81ab1b1120ce139826d106521660d28c5285670a24508885905662a44432c86519ee33d41698099022928461448d8919d203cc0768d5b10c9277e2eb8e6490b337443bfc9df10b21dfc43249df85a60b445e78e8e844b070c6a0822516d5276614a89d88fff038c3ff44498b7616fc22449a18da6378249fcf1b0235208e03c83f68fb3284c4b447b193be0d5c500472398a23d6236ac5030fc20d5c3ec452b96a214aa301cea7019221922e1c5c31a691276225882286c70d541a9893e869710ac1b187231c6628441a58cfd07ed1176258860281070bb404187268667135c57b42fd8bee0bf2041c5f705fa020a08dc35708b9020e04185ff1ecd020e77e85df134212742ff85f71c0e2ad419987e317be393436c86db0ca619b436a8a430ae2037404187b110a639cc0a881a5077a04b458b811b18511b562ef8e070ae217dc2ff87b10daa214c5dcc1a504552d260388e42893b177c77e85ff0bee2ad4394849d0f89268677e85df0bee26845dc85ff1c0e2ad42b8885306663a5c06f87c48667177c1a783531b0212c419949a19dfa17dc2ef8bb90bfe1ca47108357034e3a523f1c5df100d0cce6eb83331c0d1f6e2ef880704051f661a989a0897f10f425f47cf8fb61f8c1a887ce8b9f1f645a442f181c60bc22d5c4ed0b9d0b7e16f85aa833f13f40cf435f88860d7a25ac4b519d5043614a810c828f34440a3417f954a05fa044c16501111616129858498d713f477b4c639a76395262dc2591ce11e760a5879c98a7069c4194c5186ae0d4c4d246039bae0cca123c2470c0530fe7208896987310c465a4c37821e382203bc0a500ed25762fb895c933302746784293838a0b6207ac00d01ea26620cfc293033d308e0968f22927307044fb45b39ea23b844d242fd85fa24e224ece81093a16a42d9468982d21a22493c2fd0f75146e37389990076146a227c44f124d01ae2b8806b00ce022c04a8ed48cc7198c4c7866318452036145831f101a3442618ccbf1b211b9e68f875e846f00ec11b43618dce0d8469d8d4b054e3c9a49dc2fd1275283603883bd07c1173e2e781c10a66283470e4b1f9ec22c7c15a4c278cf61b4c73e4c2384de2142109c2131c163aca4edc1cd1d96276a093c78b055e06ac0934bdb885635f25d0c99917423c8a502ceb714092f0e3008a2e884b381c21285a6938f10441dc48b7938e22da3bdc77b14612d666a08b58976300e407d4ba58bee17fc3e2849d12b92e8601e851a932f28b439448559e5626ca242c4310962265a1bcc3791b6a21542428de68def11a461f86f6918f026410a880c864f0c9419388c6970b367c6ed817b06352b766d483378632203419b49cf95ba2e8408e89ce96f72b24633839718d52bee57d811d13912d9e1a082b296931f2475087ce947326dc5534997932e06124fec5f913e7180449e48cd9de60e3245fc8bf06560c9c48348bf917e0c9446649ef873a0e8c631451b933201fc0468cf28a1713b428d8ddf0a1526d64da8b4913e526d64ff89b513f927464c285fb1471155e2fb8556938f271c4e889ee918317e4796448d9ae612341928327118127461a8835513a1271e1a98355138d1cf639582010e79270630085fb13812cf62fc88da963b3194563839d18dd201e2b28e068f87201c3e14af98826102c2b1457f8afa15fa57ac52304192bce7a181ab035e3d0255ec2650ac51e262528df48edf0d5455e425185123c943c4876e849309441248c3895b72e147a48ae29477323451d8c3684af095c73549038c4e0dba42fc4bd15b5207e42f881f074a0e641cf8ace8f331e6453a420d9206083400f4add95ea2bcc5bd485f903e217c1cd839315c1217e56a83a118f91e5610f83a51391066e0cd885f09361e52557c01b06e91c2e1b78b1d0e1603dc73d8edf08d513de28b8ccb09ee13d4380481f955e207c1ca839715c5207e56e839d191d1e665d48397174914b62df84431dd60ad2147c7990a59049e147881e824304846088123171d0486093812117212afe5d88f00955f320463c83a315a12a9e020837495372a6c0ed8e7695372d9c08e8b90923f247c6184a93849209445574223979a2c841118bfe9477153c64b49b78036004407d49af9b1e33046ec491f935e247c0f089b6935f07dc0ef89af184e153c61147999d8a1e624dbca931535253e5538ad70a9e2b324a2c04100860ada48fcadb155a153c57447578eae247c1d183951579247e560839718a521ce68a8cd9056d207e77582b088131064204481b81c21ffe1aa8d4f1c9d1e664db89c08f130abc158803f19611dbe29182d48a230d5428887708eaf316c55f839d18a1196632c81fc8a5b1dbc4de45098a5a13b4284472f9b6e150472c433388d210c477d89970665046e220811b067e134236ecded1d6e1b722d6c5ad08b91aee27885830d751a0e1a9872e8cff24fc754894285cb253c172801e86db247c664836d0d451726508875703563a0a08dc44102363aea101ce111e7e17fc5ed86830bfe2f6c10182ed8ada17f2101c5ff0406127c24b82ed0b92))) (q (ReplayFast.packedGroup 6 0x1594274889b1ad2220c6fb817e843f0d946a541c9835235e20d7c1950d3a19920cac3fb07aa1bba08bc1170232003457f4137826e06543c6408d813202320cac27304da1e4a09ec13d04e609bc423413d90ba09b44ac413784de09b43e0408d811a09f207ac30702fe174c15481c901ea0d84279855d078e112207ac2a9060e072478b817f026e04f452180f4827b3c5c2e982a7027a010c10f81b71ab6064c188413d88de16ec2ae40f59b623a2473d8e45051a0cf43a0801f197636d401e80f4826f0aa418381c91e2e05fc0ca82a7026e174c62e831109f213f427d82e51666156456e413786620c1c0bf85d3032a0a9c6fe8cd90552072478b85e70aba16ec2748137027a13042c64137822e04dc08c413d8f22174c2f384e904ae08e42dd833119b2099409e85771976208c383413d89f213ec66c8579035e08f475b813d079e0c5c4e78296862f265429f899a84cb2e7c5648b7918820c5c08e82730fa9095e2dd85d30bce15bc2b88a910a36139465d84ca847308e413b419585520c1c0bf85d3056a16fc2de8195067a3c2c27b8386832b06540e4830702fe0aa452186ed056a180c146883904ae09942c4458d96f627bc5628395158516260f384c18986099c246804f0a8a0d5456a426584ee0bec699856b0b2a343212bc2b5051a16fc78b85d304ae09942c442579a66168c686419583920c1c0bf82a914860ad43018f171072198c5218791056a32ec2df86ed0ba606542c6825703cf13045f88c4103ce2b22260c4c1156607bc5ee458d9a1a2a0c2098594832b0ad42de85bf0ba616340ca8abd1cd51636686858d0b1e36ca331c2b50b7e174c331825704cb39ac13284e90b4d198e15a85899a1a162477846039ad20c1a2aec2a70ba60c4467c8559813a37620e4c1c9054e1562147c9b3137a269414783df135913de04e8e6a83933abc2ac817f051a35ec41b81c909ee35ec0e485a315051566183817f0ba612767798dd8878f174c6658f2118b2072404e8da4860b3bbc40f42a9860e05fc15483050ba60f1c13180f7093a17041a38cb9197637646cd8e1a898307a40fa8a88893b16ec6e680951cd50f1e18885511b990c462e083471e15098e0ca833704c60c42182c551055a0aa4183817f0ba60c141e38e4501f228121e3c9b71de60e1a05fc277175a02fc24e4305860e35a40bf42fb813a35320bfc55102fe15c41c68e0d03b2245a171c4c11052049408f8a6e851f26cc628899e847f0cdc12c8310843f0a9c0d5821f0bca15dc76c421f8aee1c2a0bfc187119a0c1c10f8cd9054e08fc466817f1b7a04620bfc8cd043e0ab417182a71d960c1c18285e50aee3b2c18281af035633642b5823d04720a3c2c887a309d215640bf83c705f61f343eb84d70f9515663c883310c0631a41ed8c6c878f0b947098662860b336411c86e906090b8e17188cd043e0ab41538cd91d960c1c13b8a91060a045c37485e51d9609dc3748a911cba0604274855d0f220cc437583c70ad20a3c2c88acb03c630721e3c5790dce146c0ab8603139e157c1e3855904d236ca2aece5b1522376c6f1815708a230c42e085690aba273c4d846e994b2176c374811f024a29ac0ee8a688dd32a6c54f81dd156d198e4e78603966a267a2edcadb023e049453a421f8dda087c15a8197071a166604e84f7995a2a0a24ec09d1711087e10f86ed060e0aa411fc49d0b31087e376821f047e0ad40cb84f6847f1bb410f815b09ee0654769823e89ef15ac2c8828f03a9087e13b821f056a065c541421f9bf60aa413b81550302056c6ed879106621ba45418195043e27240f78bd4897f003455742e3830e0b8a224c7e705690b8e18382e30892179425f84f6889307646f384ea85c7112418382e30bca332c25fc2a717a10b8e2b684bf19b20b8c2ccc1d9103d0b8e2b38591089215d425f81b3035a13d4153828f05c635ec56e42e386620b8a27acc9908d912fe2248cca85c71e441718c7088930aa41838449093b17945e84449855a16d418342fb8fa61f443e587cd0faa12fc3e342b3813e357c0b88bd881e716dc22440cf81e6033a0acc73d0f01033e17d82b302b20b6c06784f310b6362217dc2db02b2033c1598d8919d200fc0d6849d10b50ace067856d0565033e06781591eaa0bea159c2db0566176c2f48e0685ff09b467242b38566277c7ae42b382b2033c16d82b305f70bfc3fa82fb12fd0bfe17f892685670a242eb82b319d203c44328d88893b16ec27a85dd0a8230dc00f444f8bba27621a5c56906950e0e14a849c85fb0d9471942518b0228aa067c0cf01e70bf44ef878681db1ca45ef893f1a35033e0ac850305b6033c227825101da0e0c57940ed99d203cc0768d890512396c6ad8ea70bb6120c6734251889e033c0ac82db0c0616641284603889e033c0ac82890a060b6c41e859985123d3a227c0cf0bb605644ef82fd0a060b6c4c58603171a362467480ed01e628440d081ab01ba113c3cf88010aee198c2cc4603819e180c3ee82db02b209462ed8ce91b1206bc12847dd82b2180c16d8289019e33a44f381268c070564144850305b6180c41e4663927e1f72301c0cf02b20a2428182db19d2362430180f91ab516663f482fb12b5033e4ef82fd130a262c3fd89df0c9a277c17e81590a060b6c3318d89007e396c6948d5b1d7a15bc40080cf0cd2) (q (ReplayFast.packedGroup 6 0xb40a5800104aa186403a83d307b2303465584bb02aa2ecc0b0863684ab00046628bf702aa2eca122c4e71825090e5f380a11afd085e4b1853312c1074e54b800117ce138c0e986291641014e6d08bf6806700cc02941af9a6e074a090c0bb07a60f6c6778b20821b152c60a40f388e611d41c384111825019e68b8a968017009c1ea833b1d0a182a000c0bb00ce2a5c079812102de30440928b63019234bc7498bb3021a280c2ee800b164200840508001181e139c609866f030a052c0d782171b120aac3f78335085e37f460584f7181a0f941a28d7c842f000460780f300ce2a5c0908c11024a2d8c501810d017605bc0648185035e052c749866f09ce304c5d9800b164200840508baf01fe302c27b8c0d07ca35f20d7c4e7145a10fc1f78407146a15b437b410d80ce2a5c0798121182204945b18d2f019205bc0008c0f0176109c08681af00d205541978142835f06bc6018067152e03cc090816f0002303c21380bb021a37cc5ff824309ce304c608812516c6280c2398d2f00162c840508045176619bc0448c0d0b262f6a086c001181e139c609842b035e300c0338a9701e60484608812516c6280c2398d2f019205bc0058b21014201146048e2f05f2091408641af80ce2a5c079812102de000460780bb0856109c6a98c5b0002303c2738c1300ce2a5c0798121182204945b18a0308e634bc064816f00162c840508045181238bc17c824b021b168c2668cab1766022460640f38002024e2748c0e80cf02ec02d80010766303a005c001181e341c54b84e9182204840928d6516c500060008d070002002c5b1815b09c618a40e9400b952e002c6058397015204740928b8f182211fc2f888b500362ecc60a80671b0a2f4c1648c13181a305c25e83d50cca1a742244067952e04745c7816f024a304423f81190016302c2f880930002019c05d837f021a034e34084e2812722d45d98cbb1ade30342088c13097a06ba005c00101760cf40058b63023a04945c78c1102de11fc1d68741023222d40798cbb1d8e304c5d984d3181a12f460a8efd074617a44d5400b867a056c67e818502de04841d684670aea2a9a000c00b1816034c5c780010126026c10b8a97024204745b1804108ce0cf41d68da5154e331c1c4847909e6293406684c0842f002c60581ed81762312000c0d3171e002c60580011822048408f8a9716c6044e1d78d148003002c60581ed01a62e3c0238b21014a02ec1db8a97023a2d8c0208c5b18120614749814b09ca2ecc60980c707fa00043108c0d17fe0cfc2af825504623c7c10b40d381a6280c5b18b21116a2ecc0a6816f022a03040058c0b02260eb41d7835b1821044e6cb8cbb1826000460640d382de002c60580bb01a6044c682800d16c611fc608812504c3356454b40d383da316c2a8800b181609845b1844f02de38bc19e80d305ae304401b835b824a2a5a13cc25b081e357a130c00b181607b42a8833d0082316c16b4221874630520f6cc150176002c60588c505ed07460528a5500e9002e05d800b07220e5c02d8a9680172c8400581d1148e105454b83db03da08746ca861d0d5a1bba0f6cc5b1812105454b804507b6029402f80bb1d4a052c34386130c3a1a34356841d0b3609e478c824104aa096c30f864917fe305c0b38163182621d45c78bb3181a03444a88d9e83a3002c2ac403587b6185c34f86ab0ab61b94589821d04422f3460b8bff031e343c1308215181a15340f6400b9642014c005803500662f345b18c150a0e16b40e883db005a10542ec8691076a0d6c22a8c108bb30f6c0528eb08b7b17c45c745b38c7a04aa20ac3ff07fa305c20a8c1280a702ec029425d87b609722d6c0bb00b5034e0698a3e8b47304409081251b3e2d8c1488d9a88930ffc22445958c7230322c7c59d182902ee2c780bb1805163e38b858e8ab3156454b439f873e30522c7c0b5152d16261ce8c148b0b0e9460a455d952a1b9410e8221179a343c5ff45598e2e300a0fcc1f91c3915062e985d90971036e7798d7b0e76357c06d42d78a820b5a2abc50f0a371adc2d64129825238fa282c0cf054904b6096831c847f0a2c11f450189922d7227bc33b07b2348428280748983119c07f44939bee12dc3b4842b138d123e57d8225844a2d62126c063049911262ce841c888b159c75e43cf8c02220218bc6710d620c5a1e3c5d714490f1618080f486c326a44974317853e16c4773431184da0c4217fc5d31eaa0bfa188c1a30f1d0bfe07a85e885530bfc15443098bf626ca149c5bf0b6e0a4a172c60112990aa64be826f1099015e0058056854f124c51685b283ef0c0c2eb830883c307840fb8a9884fb2aec60481e3189d0996375826503ea078c60242659566077454c4257819e24ec247423d9ed2222c0d1884c8343373c2358471088a2e820bfc17f031e10c411e417f82fe063c0d082570ada3af40088043006a00fc01d8d1f19aa15946698da90e26027413084e709d211c42b78dc90ada166c13285010a320a9c13e82a91dfa3d4464b8b4f15c63254637805f008a02842c242a98ada28c450083c51d550a9e2ab85f7116e232414783a515a62b0c2f98ad6851f321463385f3190d09961b582650aae09f64e185b3051d09966c6881e82ff15b40bf81b484af159444d417f82fe063c11ec5650e2505fe75e803f17fa) (ReplayFast.packedGroup 6 0xf5c1fd839f03a100de19e80c91822166c607802116c600a4000805301e6304c1fe81d1150e0f4c54b8cab006e0ebc75140f380a60cf405d8073118a2a5a039c06d00422d8c014800117ce090c1e98cab0a0212ec0398bb28193303c06480f301f702940108b63005200041da847b08fe304c5c780b3018618d430a8d010d0e01d40748c0b07a6114c01b8cbc81e703242cd8c0f014a00845b18029076a32ec60683d707f601d430e86ad083d0326607802116c600a400080c7952e19cc60580c704860f5c606807780ee0eb465d40c7981e088454b40b380422d8c000847308fe327c5c74077875a11cc0108b630002014c63f847f18262e3c0b48869198a183c5f383b7152d014e1c880bb00a601dc14c4053872202ec60980b300ba014a059c391067e32ec01080bb016632ac25d80c7181e2df42b68902818f11cc0108b630002105c1fe80c70d122e3a063c391004211fc0f98dc1006e0dc2059c391197611cc20580bb07c60fac6078b21014a0ff40448b8f00ba07ca044c05f00422d8c00080bb018605a468982410e75014e54b8077072232ec239802116c6008c0008bb301120f4c1f183eb181e07cc59080a5171e05340298074811332ec0808caa80ef0e4465d8c7f18220e846078ca5099219ba039c02116c6053406286090c16190430a813300422d8c0a680bb02ca058c6098c09081a39243408072805b13a46084025817600944628025067a303c0108b6300022a5c01180a9005a0e1c04d83f9182a0e8c5408066805b303c54b80a900422d8c011800101760e441d68051182a182430885510c661ab4016806707f20ffc04f8c1704b6138a033c551017610842d0859d1806189460b402d982200845b18173182629c40b78b8e804b303c6058025005a019c03b83fd09ca304a03bcc150002303c54b80270c221ab40548397084216842cd808d1805019e04d80bb06f900b60128c0b181e02ec2728c1307fa00b441f8a96805b000405d8397004e02a40198611181a1ab40368bd30dde10841e98c15005a131201ac1eb09c500ce0138d43032900b62ce8b51182d00966058c1100422d8c22a8001182a17b477e87e8804300b40108c0b004a2e3c0648033181e048401a8ebf152e02245d88b20806b28b45014033805a00945c7803502de139c4094025806a30440168001004a032c5d98067006601dc60781d30c1218cc40b824480ef00cc54b802501962ecc0108c0b0002031c01383ff0c12305c319852508e62fda033c021181600d46088399182900960108c0b006a304405d802507220e6c4f28a96804b0084605802d0176009460984e7181e04846948a97011201da012c025176600d460880010176205c662860f00ce00b400080bb17ce01de12a8b20804b008401a802d07e2366c6eb80fd01f600fc6614021808202ec1308077006a00b40108c0f17d20eac71c8f3308ca00942168369021900961d58407008202ec62f856d086900860128b2100420cf401a8c1100020e845f386110d5a02241e983d7181a01b42058cab098a02cc543859b01e6163c60b40f3817630542d08c0304b6023404f40b381760ff41ff8c13182e136c26f8b51071d0226000803518220e845f386110d5a182c30a80a108360ffc1fd8c17181a01b42ae84151805009601a8c11005a00040598c0f02262a5c05483a101121aac3068025179a18a42714077867a00d4608802d000202ec06080c901962e3c5d9804700c2058403b8b2119de02cc60781af01e6041c31d86ad01120a6602e8a96811300b40598c0f017633bc01a8c1101520e8404441af87d630341fd8391075e2a5c60a80a901121a9c30f8241035e0bda03bc0c9171e032c5d9816100c2011c009833d006a304400080bb00ee0e441d783ab152e303c0508be70c1218cc40b8bf7182611cc0b984110a4a027c60b82411aed01de0648b8f01962ecc0b080c1006a304400080f3020e33143078d15152e16145f34035806a01dc605804108ce0cf41a1857313c501de04980350176345c54b80c707fa0fec6098c7f181900d603b80bb005a345c54b82ab16420084050800107220ec41d68051181e305460586110c1a048435680350892108c6018c170b360a6203bc2ab164202ec68b8a97000208742748c0f00ee0e441d68a9507b6302a03bc077181a13a460780bb005a345c54b8cbb18fe129460980fd07fa031c6058041068606c46b8407789d2303c10e80bb1a2e2a5c1558b210042088403b42ab817600b412accef0aee3c12063c02d000204840138d430ddd00b6016815b164102261e983eb0b2901ce5ff8073180500b66948a97004200b4605814b000205545d980c7171e280c239866f0112303c0f9824307a60f5c6558c0c83e7303c54b83a108fe3042044c0a1008a00042738ca51826303404484bd04821c442038db2818f00040b080c709ce13a46098c11102e18d43218bf3097612f46528c0c818f2a5c6078c1502c2008405080010746090c5f383d307ae18243088c0d0c821ab45f984bb1cda30cc1fc81f3182d00b601680a11a522a5a016c0bb005a3044323814b00022a5c3398092805b052c05d80c7171e0554033802d00020e6c1218a1907a63034501866f1955031e12a847308ea304c0aa8bb3018e0584208802d02960aac03a86130c8204cc25d86c085570f6c2738c0e84ab))))) (q (q (q (ReplayFast.packedGroup 6 0xc606800107620eb46078033181500260178a970012302c2c48029182600b40048c0b005e2a5c0008025016633143078027012500960168009181600845b18001182237140124029805a0024605802f152e00845b1800108f61204608846d005100b60188c0f006a00b412240358012302c0178589152d00b60188c0f005a0e1c008802f152e000405d804517ce00d4590404586c2000c6068401008a0024605833b0002182434683bf09ae1f5a022c031181e00b41c380110012302c0018c0d01760f6401b8b208063000c6068009181600bc54b8001006500b60048c0b005e2a5c0018c0d0002101c0198c0e80130cf40048473070e00bc27180bb013a399a004c02f152e02ec60a8045181e00245c780311642014c1d2802c80a700845b180c3005e2a5c0008be70c1218cc0838169048900c601e80368013329c5f48407182a154419e802f152e05bc6cb80090062340c029805d0782138a02ecc091826305c1b585f309f21a8410189c280a7101c2a8802f01a5011660a802116c600bc54b80230006303400083fb01520e8c02886110d5a01145c7816f00cd0116000802f152e30541d1802116c6008c05480510c1218cc30684170aa202ec4348bf702d22ecc609841100a61cea017c1ed008a304403a8c0f000630340108b630002302c017833b07260f5422a83590d261af460a8efd0945011605d883e806f101c01ac3f31712374a018c3a51822002623f8be8800f03145d94003800613a40038c0b00da000405d8c0f0062002454b80450152009c3048641006e102c1a28bd3182a00d45c7805d013e2bbc39d815f02e2304c5d9810518120ff437a825304960ca460b8561026a12ec1e8405d817600040368c0f006200242058bd3006a2e3c0038c0b152e009c30680a9008a138c04c80bb082a09646a98c09058e2ffa029c099181e2a5c05480450176034c604816709c610546a9862317fd00d60b78119006a357a01bc02116c6030406185bc8063001c6058001006218240138009152d00c6001863308f602cc6094009817620fc00140078006001c03b8b20800f000c01e80bb07d6385c19f857506e5000e0018b211a0e0024609800316420eec003805d006d00260018b2107da10340108b6300122ecc06280031642304400080bb00a6302c018808100fe02b40a58011152e1c0c40783c90c56021c25d8d6a806300845b18053181600bc0018b211822000405d821d00e60044018803b1bd62a5c5e6854d07362bbc120820b17fe062410286610c1a009c0288037806e303a039c0531816131c206802116c600245d980c500062c846088001017601f40a587030c5619042b583cd0f520d3425d813302c2058c5c78c09059634b2029c003164202ec70b856b179100260018b21017601cc60980090296194400683ed00f900260298c0f1822000c5908073182610342648e6f18160e4c0108b6308aa00bc0bc80bb00da027c0008089171e030c381862b0c62197c34a8cab11860f4c1ac80090142055c5b040a18a9a0904185820f040e2ffa044c073182605e4264840d00da02ec068814902fa0a4419782ce80e7014c037c4d509d5017654b80a9000d014e05d800316420f9c202805300fa3184008856b0795014e00181571641000e1dd806f00ba304c0b980bb152e3044036802100a62ecc26484e70006052c64d814501ae036a029c345014200845b1814d101e01cc0298c0a80df01bc03ac3b30b5901be2058c1100422d8c6078003029605345d9806f171e01d46098e630ad2230a03ac0a507fa11d4044406f941e13aa02eca970142001a01bc3e7006e0ecc60a8a97014e300c11b8a48806f0d142058e8d1911001e6068007152e304460783a100422d8c000802300a218243198a71171e05bc30886ad07fa019c60a4007982200845b18a970002001c21583e308e2302c014c39b004b11543e44007880a2a5c05d8025000e0eac5be4025982200845b180230002302c238839b08aa014430786bd0942128c23984c5068a34f42188c150ace151c2a14007867e3a32001c05d09c601740108b63004a030c5c78007006e01d410e8003072207cc19e8f15070d000e02e8075043a2a5c003806f008600845b18025018a2ecc03480c3171e000c0608037181e029401480010176090c5f383d307ae1834606833f10e214040c78c1317fe0ff413c827b182e30240b5824c80df001c420803700de01d654b802116c600940618b8f0182000433381f30be100960108b6300520004003802500a6017454b8be70c163404073829b01d2114c333821d04860f4c01b84c500de159c0dd406f843a01bc05d82f5058a088a02ec841000d00960128c11000e303c0108b630052000405d8c0d07ae031c54b80750722017203ac02116c600a46078c0d07ae029403a861d0d5a18e2063c3a104850096607802116c600a400080c7076e001e607802116c600a40008c0b0ce61a1c54b86170c5e001c1c98c1101f603cc07484530049001e6078c0b000219cc54b802116c60324608800708a603ec01240f380422d8c06180c5171e17bc5d940078d0e185c31780a50052097400380e881931a1c30b862f014a1154381800704b900de60780a500422d8c01480010192304401b8c0b07261154343825d0c2e001c5c04037819230442cd8c0f00422d8c0148037181a) (q (ReplayFast.packedGroup 6 0x30a404280ad135a0d542a28ee901cd02b60d38d63140e0bc43f84085819e0b7447740799efe25da032cd87055a1c12031c4451b510186241852880bf15d410f805f1c3e2a942b9872b0e32159c3b9876502b204ba02fc36500be03c417e844308c6328c78e405f86ca0db40d681b3096213d2002c53319b9000e00185ff000617dc3aa400380c61cd43a7800500c6000c3a184b300f21c7c2b68d690e921d2c0ca8f4b1c39000e031808500c2017c38780e102a2192c32786b3000600140328cdb1b4e1d1c71f88110e89018e03c819b00be018c1368229010a19ac329814e810b000c38a85fb0e3501e603c85710e6a1e0a03cc5fb0e6a15c43a74003800600163a885fb0f09000e030806500c6000c03c8235000a1d8a03cc56b0aee01e42628b0480f3017c032800504662c641188b3700ca017c0f48b4a800b15ac2bb84c48007052c05880c5010a000c2b985690ade06ac74f80ad01a600141f68e5f07ea01e4734815a800b052c02f81c30dda0012069c89b04320a3415a4005960a0fa400240ad97fa0cc402f8063095a1bb41e28023056e366444d803b14962bf45958f630385000e06280b1000612b41e28c0680070314058814b00c2018c63181bb01a6000c056815702b606445dd8bb7073629da001c0b1018a318c0dd80d30296017c0e181830dda001400181df03a5034e0f0836e810b031405888e902aa034c0428f2301d6055c032805f00c6060c4628b2f14a219140018b2503b62cda075c4b717da0cfc2758cd11cf2159c2dc8b1e810b02c4474815501a61d2c25b8391018a2ff414d814b00be018c0e8815d0386367c04280eb035e2cc2075c05f00c603ac5968b010abe334c08f8b2303821c32075c4550e8617ec3b6408580ca017c5a18b471606047c0754005810a001402f806314962cc43168b2c83a312dc0a58085000a018403180ad02ae056c0c88b5517762edc3168a7682b70214002806100ca07420aac4b711d203140a58085000a0184032842b0ed22c542b4818302aa056c0ab83ed1a0e07465e28a7b16ae18b45df415b82ba230c1fb41558ade15a42c8806500be0fa41fa88c5168e2d145a681c314a22cdc2cf81250ff1031606281d102b60fa40aa886683c314546fb83c5173503160aa80c483bf017c0ef85650ace04dc09e82a9009e0d5452741df80ca017c03184c5165e294466981db1649074e032805f00c62cdc0d78b2883771cfc2fd875c818b0314030805f00c606ec55480c5818a1bb40e984ad02aa056c65d886683a715bc58a815b02aa018402f8b0f16162914584839b0231031669480c503a32aa40aa806100be018c0ddcb0710ce06be2af84c48357019402f80630e4a1d243bb87790eea36bc6df8554833717ec396419580be018c5dc418f9a322b6a0c4c28b04c505f677e80cf0bc60a742d48e3082f3309460f839d153901ae035864c82e30374235406b80d605ac257406b9e8e2a1403581ab087e3d6a07cc5db02462d4a035ca2d06ce0d7403586a300d603e40b584a71ac20c1a07cc0f906f60aba0b5c16b0c9905be6428c91072e2b9a0b5c4a90bba179a0b2c85910d9058e22582950a52113a0b0c3011eb9057e0e7809d1621053668c86e880f73dac03d414980b601540488b26828b126c0954141834e0d5c15086750cee1b5c2ab413585c21ff2099c0e1000d04862fd8962823b2e5c08e8ab681d7115407584a30d7e18c2053c3011cf2029a08cc6cf04de3cba004c2e90011044e0e080fa821b0c0473c84ad01e9041e2b68571028d028e59c80ab0146294a029c05302ae3bca082c7ad0bf61eba025c04b1da1040627682df034e14cc71840fb8a6609b40d281f881e7276c00040e98bf615ea072c0e501cf069c1528aa30a3619da06dc1b11c05034e07b8e5c81a3037472e40c99bee0f12054c0a91c75031e25885c880a705b402940c591d2124a061c2ef062102fe2d280be8183033c78840bb8a7a1022059c49b103502be1c8819a81530c0447480a79bee03d2052cce30ae203d413f40a184fa078456481df1835024e2fd88ca81130c2449940878bf21b3a040c5450a2101fe2998e1d1bbe1aea03ec799023a2e0c1cb8b7e80ef2e6455c811d16e101d613781a31a623c32039c1a704da1b8432c4067834e268202ece9908b5014e0ab8f6480a30c4c404404583ee32ba01ac77113f22fea019cbdf1a360ef4614403189e2154a017c019028100b62fd80299ca221bc0d188b0804f2ef4798846e80472ef47988f3a8043008401182568043095c16d85e90ba6033c04e80270042073c2714027813a39c2012c56f0ada0dba011c2db0bd217b46578e010a8237dc1c6402185b632bc376400b8bf622e2004c1c10001001e3cd87a0800719a46a28d528003002c1e98007181600241d58c0f000630341eb8b211b460cf401e8001005e2a5c1c8802116c6008c05480510c1634040a58e35176603140748453015e0dda005c001005e2a5c004839100422d8c011800718160eac60780a900a2184435680030b29001e0128c1100120e440108b63005e2a5c0118003181a000422a800b181e30540f78bcd000e182c5f38b2109c60fcc11b400780422d8c0128c1108aa00040178a970006303419d800900460e4460a81ef179a02ec3478d0106b20f4c1ec8b211b5a052c0ab80070e050096004802f152e) (ReplayFast.packedGroup 6 0x248c0c38037133214a4279847717c60c0435440198b760054001833d1d8e0a24087811108fe00641c48039066a0b0c75c804116cd00e623f8003002a043c08880191bca0cf41c484f305123b1c0308039154e37f436240398aa231aa017cc2b0309006600b833d1d8e0a2404b809d13320e146608341039601046f286c5059d00560018059067a3b1c144800f002a006401784fd033236dc0c9838b07120b3404e809102d609d4541402f80320cf47638289005e00dc24185c0806f248c04d8114805f006400a800f067a3b1c144802f08c20dd46518d89060211f425c402f802a005c19e828918b200bc67080f708d6248c0c38999052500be77983891e9e0e1a00bc02f002e13fc01c821115f1005e017833d1d8e2f9400b402f867a3b1c14480370076005c4638eff005e0364065813b0b822ff415886c50a26051a01dc0370072104c00c800f154a0cf414486f9071600ec1bc8e590e5e064c0ce8db1101900ee0078c2c8073003c19e828907120e1c71b81c5087e120c753816106e900de19e864d154a0a241808bfd01b62bcc0938a38802f2a94144801f068225140208e030d89000e001801d00360a2400b834700221b741a4876b071a026c048805b03b2363c2eb881f0972250407b81848007000c01b8cd900b634545218d0a806f00e408f8003006e0a2401d809107120e1c23c85210602381c62d85a68077000c19a803b065e104c196811f006e0c0437d8e06807700e408f800305860b0401b830105120ae44cc8389070e1464239847908f600ec37985211c3205e410d804700922ea41ce8a72809301341ce804902d205ba026cae115262aac2a5818b0b4e042c6848a7c809301241ce816f192630d42018c570cae1954662824d009a0422023cc7d03c62b3a01dc039000626641c3847b08f211cc1c48519023e0b0c160803706020a2415c847d05ce148410d803b008e096473340478b4e152c6238ad503b6308201dc397072a1e645508ae71cae05a41fe8ae904922ab462b818b0caa042c1268a7f0156342455c40039d8e0a2403d8eaf060a01ec1c3809b023e0c0476384b9000624847478e9c8007000c08f830100f612e41c383f90136024404b8cbb1d5e0e2c78480371d8e0a2416c8529038a163464c8463015a315433485a70a961e6402381670a5a00ec0c2814b00ee028c09b807d139e2b841238ae880ef31246238b3b157201dc339407b9d8e0a2401c847f08f20b6403d8389013a2bc201cc0370dda207a01bc11f06020a2469e8d8d006e02fc03d8039012a02640e38c830906121c0878e370a42007c1348e07102615c40bf8c2a80f70a2423f847d0a46320a01ccd3d145a047c6c6812f080e02e401b80bf02820c0476382890aa2027c08884e11126320c7258cb70526149c57a873b1b6639841098df11bf200e477e87c300f602f442d851680f70e941cc849b129e27ea01cce6100f603e43628039015d03e615681430f86176c07c8a6482870a9c2fd84988283101c5c440bd963a050403dca3b0e420c344924037817e04bc2038335065e363469e828900f600dc0a18b89017a006427e88bd10f1050e08f82c101722a0a01bc11f025e00dc2038335065e36340a1815d055a1c044ce819e828704bc6ba407b823e04bc2038335065e0b0c1608d8d1a7a3b1c144807b1aea347c615407b9a922e9c27384e9167d00de2038335065e0a2403d8177006e003401d8c2b028502f610684f3036d01ee19a80bd029e055401c870100f505561448d3d017a053c19a8383003e00ec0a8cc2b1ae9053e37c8d8c817b0cd405e41419dfa15143bd412f823e0c042198e06815f1e54057411f9d8e0a2408f8d3d1b1a058c0308335025e342c5ba888319ce00fc2dd84831682063416a412f825e3b1c6c68d3d00c20cd42038289038e0acc294412f9d8e363469e8061066a0a24753817b09061bcc6748dcd0309047e376811e80c30a246e3806105a1047e067875682370d5c0d38021028216bc2d8850f13f2046a07dc8f5132103c62fd89008103069c04040d38bf200d205dc5fb00f102c60108736806b2fac50f803500f2021651281f71c0100d64bb8035135a27a40588085142901e65f58a1f1eaa01e443589770ae23df203cc8ef017625dc5f58a1f00f202a450b81c101f615b450a40bb85d21fc2056c78b193100d65fc8977015a00d405480bb1bee15d450389e9115a1fc443581a305e102ee73f80ac806b28544bb80ad0ba600d451289e8815b35440564067838214ec03381a71bdd02b650b80d3142a13b405680f110d502b605685710aee287405d89cc81e3285c0698a150a7602b470e86d90d3203c450e856f139a0d4c1d340f19c3a1b6c32e81a504de03ae01081fc81a715b450b853b143a25dc1398a170ace15d450d859104ee15f462640c581c60c5a056c7f1093e125450f8df7140d02162b68f7e806b02c461480ad034a021443589ad0aee27346fb8a0705fe00d450b40b19efe034c05880c481a730a429989e0818b3dfc6148d63140e10e406984570d6a1b5c0628e8b142d034e6148d63140e12443f840c59ac6281c21c8d6909163bb42b28a1a815b30a47bf84530a0602b44d683550a8a26b43f8804f0ade0dbc5fa8cd915a902b67bf80ad01630d5c2b789cc815b358c50384b71ad2285c27685330fe2333c2864085915a))) (q (ReplayFast.packedGroup 6 0x27c01380a2815b01ec3dc8043004a02ac41d895f092a3d7c2b8884a8157010c012804f0a8a01ec00c835509360ea434b86d30d62372c726867f0ad225c2051c021004a013c18186ed14d9027e03d87b900860094614801f00420f1443989bf009e1dbc00c409998520f1c614807b008600943dc804f013225bc00188890032126c03b896d0ada25cc01a8581013e12b43768ae50ace164204fc07b12de010c01287b90032222424d807712da15b44b980350b02038c02786ed1c1a0e2c5d78a66813330a403d809f003202644b6856d12e6010c012854909e6000c44485d70f72013c07186ed14ca033430d80ff1879027e1e38c288133010c001807b111200946148d6909161ee403b80850031010e6148d630132010c01a4099985212dc2f680991b0630a204ccc2911d201ec25b896f12be007c04c8de511a6008429981c101e61ee4011810311d2057c5c9409980f625b204bc5d30152200a04ac34f06a611740124093800603d2044c1a90161020e20c8024803f007c03d87b880f30d5401240438ada020a00fc079004a30a4021801e80f330a46fb80790722233203cc0791ad101f63768a6080f717ec01a4079809e010c01084ad096603f403d807900fa17942458391025618f4338829f0502127203ec3911de613a403e8a5d1d5a015203ec39112462dca03dc043101637dc451807d0966227c71f86b90c7e013c03d407d9ca6010c6fb88a3092a202c43e8103011212cc4f6807d0ada35a445288a70a622eaa044c021113e1e74094407d808622a40218df7114621f408184950bce3cf42e98535114d01ee010889f0f3a051203cc0df01c6209a03bc1a70161010e021808911d201f403c8077012601ec05d88d312de16ac42540939eaa022203dc57100f5020e2fc808281132fac05d89748087010c614408780420694455404380fa01e403b80790086021c04480250176207400c8355093602cc22f89710d6a1b5c7b9856b10950226012807d00f2151403b408789660122041c5fb12e501f62b6807b80f202ec7bc40778bf625b2030c80501c627fa02cc5fb0031012e02585830afa28ba026ca210afe288a025c251145100964fe86cf0ae20094026804b1bf50136357804d1eaa024c4714025804a26e42fd8934809700844fe86cf0ada02242b28113126e01344fe86cf0d5e3d54012856d011224f4465807f1269009635789fd0d9e15b404480251ad2122c755804b009b01346b3404b8ba635a42b885650ade0a2c17f83850dc60f2c23e85bb09fa3854463810708f6132a024c5e70bda17541e240258092012c4e080250112012c367853f023209dc026888100061e441988c4080970094044804d0d5e15bc2b280591102210c49e892b126e24147aa81a5009608044658dff0d0a0c3a02cc7610aca01642fd89bc80b30094044804d00b201842fd891880c31abc2fd8c77137237dc17f40598bf6225a012c6af0ada1b3c2b38277023201640018791066200942c88ec5188501661e7804d80b224f402680890ada021a02cc04d011215b44e0404d809a24f402c80cf05ba238a02cc04d127a27040248503009a215c02c88e31e8a19d436b8283053630fc49e86af0ade15944cf89bd1d9213bc62289a5069e29041b085d1086e12cc2344059853601240268c3f10ae24f435785d700b21b3c2b78565133e26f406189190bce122c6ae8eab104a2d2406f8f4c80b327cc026c04d0bf624ac2b78086809b0a6c02486af0efe00842fc86cf0aca17ec49b804b1bfe3bd436c86db01ba1adc33c8d5d1802397400c404b8aca24dc27783d30a061abc1a78683148212cc1b08d691bae272c1998930809315c402489c1127901262b88086808f15b44454045834a28c2021c5fb0f7100ee4c688d90656244201cca6714be17cc53140378242282a012c5d31bee0bfc4014019947a15c400c401f808a39e200cc56d12a6211c00c8885035206d400f892d0f6a013c2b780250dda0d8c54540198ada211c4a9801912aa007c00185ab119d007e010856d1c52256c4238953003225546b187df096e10c446784eb0096271a00cc01912ba256a00ccd690f6a38ec2e9810d110a39e4496856512ae0b6c2b689531006013c2a281a71c561b6c32e81fb037e161c4ab8f55110a35a42458021125a15b44a98e2b0db619e469289090ade3aac1b183131de9005e175887a802b17ec4ff40138bfe3bf406785f70bbe381c00a8571002e25ac00987c4802f214c2b689811dfa033c2ee843f0c4e05d451680dd0e0e0d3c74b88950ade03dc04140159dfa033c00a8ba50bc500562ff85f70bbe381c2b689810b8a17842e18987002a2f5c0d3817c802b0e0400140138b8e125c2f1400d972a09bc13988528007000c7aa86ae8007006400a8003002e0cf47638289001a004c19a8d0b0682054400f401380060cf41448ec7002e005400c801300720e2400682d905a6148c1808bcb006e154476e4037867a2c3402086c48027003419e8ec70512248c4d7804318563bca006c33d002e3b1c1448013001a00dc49181871e120274048809b13320b64169852306023c0c1ba83710aea34e42124037802e0cf47638289006e00e604e8999070a0f0a01bc33d09b2004c144838909e63d3c25f401980060cf476382890032035401b84830de500662dd8003002e0cf476382890032) (q (ReplayFast.packedGroup 6 0x7c03d80cd0b9a030c03880df0bf2069406d809501f22f7c2778dff02aa0f8436d83bb0cda02f411584d503fe08040688f3501e503e606685f90aca036a06fc6a900260354067871d0066030c703809500d706a4085825701be3bd403540f5809e2aea077c01f02a503b605180ee81a709b411640d19bfe1b4436d87090cda0562065c0f50006031c38e832501a502f605e80b0806700cc7034045984e043a019c5710ade032c022856d0026016408380cf0186069401980f90872159406880ec820f17ec022c0cb1a3a02fc76d8071019a09b42b68013008a041c11680ff89de01aa065c11301fe3b6c0668d1d17de032c136856d002601142b2822717bd03fe07f803301f217ec07b87290aca15b45ef801304e2370a089c56d002103062bb836e815f02b408f86f1016100ce019815e803f389c00f4081978e324425e8c8a809b0084152403595b212f456f401f9eba007a015c0451a39007e71380348023007c02688070021007e02681630026193400f828b154a011476d880717be00ac2bc848b024205a421e810b09222fbc04a812d0101007e0268013018e0304703816303523b6c32685651d562f7c245801f17de041c0898ef4803f15945ef80951dea311406e81570b6211c4611831c8023004c326802b0916059c08c80af0af204842df828b003e049c6f58011175e1d7a090c11911fa0c6c18f825f030236cc214812109d5059e07b816702d3004c01980f882cf2f7c1de80130c9a00ac0b1847319421b0c34d85fb0af206946ff809504e102be05e80af024e11a40908f0e809b19342b4804c82c7193407f4161823204a20afc56d002505761ab89a68117022c3e7415b95ce217c53f41598bea153c1154157817a05c20aac4ef01fe069407b8a0d1a45054e049827e82a314e473c85d702a223e429f88f082a314dc29988f2829f17ec3fe414b897215042f44025875200920a3c397004905161d18024809f013c01241438a7600920a0c395004904fe1ce8024826f126c01241318a920092097c4bb08a104ae25d8cf2803f133400f4129899e007a093c4d1003d048626e801e823f136c00f4119827e007a08ac44d003d02b6223801e80bf017c0564031804200c2088c0210e6104362f2810c821f008437f405f896a017a084c0210c0901ce010807280eb008403a408b8a06173a037c353004900d600980339c0e00d4281856517be042400f856f01ee00cc03787890e5101be045810f1bfe1b6435283dd082e04443688cdb00de362a088c08b021e122c25283df0e5104262b2856f1b39022e01a8025069e0d544cb4035806a0e0408440359c0e00d439484ab1872007c2b780f7086201bc04540d181c2042a045c5330c0e01ae2b28bde806b381c068806b006a28b43138f4701fe03dc06e8d23090a01c404581531236193c7a7869b1c3a0422068ce071872007c0878bd7022a15bc088806b145a0e0407f834f0212072436d8679054a0a8c17985b10bf60342088c7290876044208ac0dd0c4e044c39440d189da072436886db1dae19e428280d08227038c08541118aca03b2087ce070ae2069407f401380263b8a021c01300850116009804480bf004c02f4033802600ca085c0130f85042600989d0820f004c3d840ff80261b22076c01301d903e600987d881ef004c68d40f5802607c2079c0131229036e009898e81ab004c4a540d3802621fa068c01311b9033e0098850819b004c4c940cb802624a2063c0131175030e0098820817f004c416404d802604c42b98ee28097012c02640bd8882007a05dc2910b8102e60ee8c4e816709b446d401385da1c9c2fe8571002502c6265801e815f3aec00f40ad8e7201da009c7db00261bf43698efd0fc617fc2fb88531c5a2632052c2b9117e0c8a03bc4b100ed027e1a880248103318c07b8c2f018e3c8a03bc0f7185e39ec23581a10e16246c7604061896e0094259848b0042029405680770ada2014030809e80ef122c25b8025014a12cc05684ad015e01dc04087ec815f008425b802509161fdc02780e3171502b6012802706a227742b689d2814b12dc01280a506a20b92052c59b052e008407184b7004a122c04fc04f1715022653c84bd159901fe300807b814a01ec4b3808912c2027c4438f55015225ac4688037015a212403f856512c902b603d857112cd027e03d89670112258404f80a50aca174c6b488e912ca28942458025014600643ff87b6815739d400f40a5993a25a2051c5450049027e4b081a7004200dc04f89690a5e0a0c46880130dfa1b4c002409f842e25840d38021013e007c05180dd1baa006407187b6813f258404f801901a2258410b81a70042028e7078036813f00dc0d38021087606f446885d70f6e23b473c8024813323a401b40898ada259c03dc5f912d5019e3008804808722ec1428928806b15dc1a540278e46009200fc07b003e15b47bd401f985201ec4b680350132234c0218025003e1ee4013801906aa126c06989730ade0dbc755890b06620cac6328571095a212c04f8043004a126c03d80891111009e0138417185201ec4b68043004a019c4b98419128620ec2598ca906be35b2033c099008630a400f80a500f61ee40218025009e008404c88d31852222418180671c7625ba013c07b12da0264469804301a625cc3dc80ab1076257c08180ad069e) (ReplayFast.packedGroup 6 0x19ec369856712fa15ac70e884e80a31f0415c828b016a2e140e080510a66159c4be40519726040c053403b812617ec15c85830ada030c03d85650f7e25ec08184ed038214cc01d828b016a2e145c9403b8572244401d828700a1024e2fd80930b0616044478565112102de6ab81cc816715b424881370186218a04dc04f0135029e01f807a813b122c06940518b96014433e86df0a3d024e14d8091857200d2047c35d003e006c6538d8501d90076049801c80cb019400e408b814e0072042c0f30039008601080e480bb008402e407d83ee0072038cabf003901b60108e2280d70084370406980422e8a02fc0211d35016e0cb801c80af034400e405580420ce2029c2ad0039014601082ba80830b0c00e403d857a007201cc063001100d6181801c803702b4274801d00a202b406580a7010a039c06a84e50dda32ec01e80c10aee00d40b688b500a601046cd8571147a015c00d801d0196039c65d80a701d6021405885bb022a3c2c78482c1003a039c053803900a9015e0088007139e227202ac01d01ce029c14780bd00d604c403e88ae8073022c038805f009e00e200dc12b003606e45758599070d010600e80ad0196039c27280d519761bb4053808500a200f4060803501d60a442b88d8f1bb2024477982fb1d2604ec08c812f019a296451e875b01c60a5a01ec01d015a035406580e70dda029c0428051036a015402b804106de355c25f8da506862c542f8809d00da00f410a805a80af007402a80ad01aa032c0738cbb0dda139405380eb00a2015c01a816d00a60fdc0348d930af201b46d9838709f6162a036c6691e7101a600e80e7014e03ac1488d8f1bb23c2433485a70af1015600e80ad01aa032c0738cbb0dda139405380eb010a014427c806900ae00d406b8055052202ec6c78dd9025e0584779405589f2032c06b8b1b09f206040c1805516a208ec2b140698ad20dba02bc06900da015c01a405b852e123c09c4051815a00742b680cb014e0214073805b052e15b42458a3d0042014203ec04f01c600e202dc56d0eb5015606584f90a55010e2fc800c805b17ec5e1400f803a03f40fb821d008601f4059802d04ee09b400781b516b6180407b400f843a039c0278a5b1cbe015402d8cd90ace0894007808f042900b600e821d0ada06d40fb80e7016601f402180fd04da013c0168b5b016e295a059c07d04da001c0d18043043a03f407481b51d4a2d6a03ec01d008607dc00c807d000e025405987bb01d315b414b40b3817a022204acdbb003901f600e80fd0086006403e83030346032401082a50cee1adc00c813719be0254712807a80fb00740fb830301660324027813700fa03547578a648167039c023404381d2010a038c08b00f2027c44c405f80f2215200ec0b3003900d601a812880a3013c02f4043862601440998018803b010c06d86ed008602e403880db02960e3400e809d1ce2138a07bcb8702c9023604688e081eb180451b40d993ae27742c189d4803b07340e7801d1e25035e06c80d70b81029605288bf11cd033615f852880832ebc0204093819a024c0fb406780ce1f12030c48d00f2099a008c061002102a60548010812f025c00840a7814e0042079c10d002103be2da801081db32a400840eb90060042073ce790021037e3b3801081b712dc00840d5895a0042069c5e7002103462f28010819f175c00840cd8baa0042065c5d3002103263ef8010818f00446b189c6818b23a400840c39ac6004204cc0111bee026205fcd61002102f60088e790145011e09888910146011a05ac063031100be65980b51a3200ba05cc4b3002102ce6ee8010815b35a4008400181260002050c04f1591026e09b8ac6810b02140084095802212b42ea80ad023e1222044c02100f2039a01bc5cb0b9a00da040c0a31c7901de3768a8e8083010458640719c720042037cb7903ea297a035c13101461fca01ac06b00de01c403b813f006a29f203bcc75097a2f02038c14502820222037c06f028a0504569406f95be04fc63d406b82b6268c0a3808080bf038c06285b28013000c1984001802232bc000806300061bb401084c3009e002413380a315810026008800100c6000c261804f00421bb402f856d0362025c13b87ab1d960794558800904de02ca000c01100c600041988caf00050006031805f000234ac40a80a080c73d54008400180be00440108c3b012e3b2c05c800080bf2e6c008403f9bee0042001c0110192004471c801105160abc441803f00060624552805f0ba60e3404e83370466018a02fcd8f17a23764784809b1e6e3ca2024c53304cd010e2f68010806700442f685e7009207da015ca250021004e02780ea80233d7403b85fb002202fc00986a91db601dc0198e07012a010c3268d1d005601c406940439c0e03fc00940118d523b6c03580130066004402f82f3018e010c70381a7018501ae05e8bd700d6095c03b86a9002603dc2fd806f0c9a00ac076406b80d62a3403b40bd80d600cc00f829b0006032c19880210216024c75780f480d7381c019801f0c9a01ac001828b1ea6159472d8d5515b901ae5eb801302c600443548e071a4603dc037806a80ef381c2b880bd002203cc01986a904ae004c067875300ee1c740d4828501aa381c061c0130066159404a831480ef01dc07740bd819e004c35480d50066)))) (q (q (ReplayFast.packedGroup 6 0x132003c0090eb2001c2b6800a800f36e43ad8571003e025400688a100f2002441a8007014602047678086801b17ec0044007809e001a004c011018a004400e888b001a20bc44684ed0a66387436886cd0186225401b80090a3a032400b40118022222c00ec56d00010046023800d1ed2140c0da8007009e01da006c5710eb5000614b800101ba0044031800d011a00f2006c011000203740068a430516010c00180b500c6012a006c02f00020044031802b011e0384127801d01ba018c01f80a9011600340f280570b72008c29b818f056900be00e8001011e0384008806301ba00fc04580570b7200bc74882e2805f003403d8063022e2e740818d3f005d0076300801c807b00f4031803906620a2c521804b970a012a01ec01b00c6016c76582b4803b0044031800101ba00f4028805304d600fc0458e9100ae16e400e82b480a70044031802b0662006c02981e71d960992029c00101ba004468c82b50b72022a028c0110006000406e80b500c60a2c5c28a430086012e06d814c8087018c117823e807b000404780e10bf620aa00ec183047233fc06e811d024a3a1a008c01f0eb600040718a3c801b007c00c849100f5000600085f9001a0044021801d0aea22c200ec0430036003400e800100c6000c14580b5170a00fc06d85751412289c47b85370079010e00f801b00020034008804300fa22cc45080e7026e15dc284889c8087000400d801d001a00fc031828b170a02d400180db0aee01fc00f853f007a23ec47588e70922142201ec01f02062eac5c9849112710076038801d00e2018c000800d015215d401e803f0086012c248807e8097007c198848d0ad616444da8c728087007c29f8537011212444f5403d80e200342bb803f0aea036c05480630662000401e8b7718de2ef40a88e05011100f600f848d03ca099c28480a4800300443ad8001007a34a468c8a42807b0004145803d06420c6405a8aed008500f60008063016a00f40218aed047d010e52c8053150500f61458063007a23fc68b8cff148500f6006831904123b0c02f400180c60cc4015805100c600ac19880010d8e349c40a8b7916ca075c5af4001803e0bec135801d00c600ac000800d003601547698597007e022c06d85770aea15ac34583b90b6e08e435884e7098a075405889b501b205740254001807e007c03188db00320044000807b0206124402e80db066200ac7488b9c802b14cc2768108801b00440218015007a01a402e80150bf6003200ac01f0086005413b806f16e201945f080f700c601a400180db007e020a034c06300860cc4015806880df010c00a801100de018c06780bd115d01be01f804304ee005401a80010152036c0a88093007e01d403d4043802a01bc038806304ee00fc06d80c50086020c0a880890127040c047849116de2ef45cb408f803e28f2044c5370131020e5b88c4b177a2e640918d29157101be00e8070802b01c400e801f04ee01bc00a80c30106006403d84910112003404b80db130e14dc62540898bf20052041c601002901c6008875a80df0044031875a80d309dc028c05100bf34a45b68b7903d234645af405183ce014c0378b6c8057017c0494015802a032401540158022014402e80f10022014401f801500021d6a00ac01f00ba00fc06d80e700fa09dc05a807100ea040c0348491002901d601f89c480d32eac5cb81dd1721017600f803f0032224403d8063000202a405a80710922236c06d8ced1305014600f803f0056036c07380c501920cc403e805d0032264446d807b1306014407d81c1092231c45da8c1880bb00ac064805d00bf0c9c22c405d803e00ac06480e704ee01f4198805d00be014c09e8b6c80bf00ac06d80c901ce09dc03e833100ba014c5bb8b6d04da02ca02ec0db01de21040f3402b802200fc000874c8023007c02f8019007e01ec21c84910056033c073801100d2213c0d1805d013e01e44a4857312f901a600f802b0022017c06780e7003200fc03d8491087201a42ba897c80d3007c00c81a700f20172008c5f9002100ae008805f00562cf202fc5fb0021016600f8058804b028c0444011807e00ac00888df132201ec06780248023007c51e802b0c021df448084390922033c06980e7002215dc43b81a300ba01e42b98a2e804b007c00c80e701a600942d78011022215cc4c04025803e04c40278019092201a403a869710a615dc4a6809f01060092015c2830056007c00c805f014d00ae00f8a3d0d9619dc35b873300561b2c33b86b70e6602fc06a802b8c02271200fc01b0056007c05c8469011e061a015c5b7005500b601688c11301024e07d88da80db037c073806d02e616e4017406d810a037c21880c6803b0074045403d9066224201dc09f026e038c03640338bf6160c2c080330f8215943df4033801214640a4805100fa00d40198019001204dc02781430a322b8c6f48ae70be62b2401e803f17a100ce00480b90065002606480090b02146401d40518012160428c8063007717ac2b288da801316042fd8093007601440428008816f306c7698ecb03cd00262b680010dda0ae40048003003e006415c8519038202ec2618061009e04dc56880b7153d02ee00f801901361eec08280790089014637682b90012000c0a187c101f6028201dc0930bf6160c2c0803b1312014407d8913021e) (q (ReplayFast.packedGroup 4 0x6600f80188047007c3f24021803e27aa00bc01f13e9004e00f89f68023007c475400f803e27c2006c01f1239002600d80050016260c2b780088017166c00040098012007c00c8005000e031406180c900f6235c17087bc8013000400f8019000a00242458137015a1ef2004c01f0012006403c80070016003440c80a30041003600f80090032001c189811a8017007c00c80791d56002c755801b003e006400280070f7a243c142803a8017007c00c80070f66241c2b280e3050a251c6d5857110890026002801b12f1001600e8009000a15c40164009800200142b68cd7003e003c00f8005000e002401a80cf000215b443787f713e2260401480e304da013433a865b01ce050c00940098bf6024402c8005000e002400e823d11aa033c02087bb01c6013433b86b70e660274073807b19be03540574009803a00144608005000e08f402c809111aa1eec071804d0cee1adc067884d0066027466f80ab121a00c42b2897a800b007c00280190bf6007c00380050a6600640048861020201cc47580cf0fd6039c0274009803e00642b889ba800b00d40048007000a038c00587970ae2019a005c7c50a6609b40358e1d16d21a2c36d81050cda0a447ab81ff06320c8402a4009800e069c29980330b96142a002c007000a001c0d386db0cf2) (ReplayFast.packedGroup 3 0x84011808f0ada00940018063005a17ec0078011001a009c02240238042000401280030dda018c2b6802900460124261801f009e2b52011c56d0052009401c8143004601e463340238286009401c86ed00c6008c0e080b6804700a401280390dda018c3d388e5009e027c5614021804a018c00181e500721bb40178017004615b40278021005200c4561402f804a018c00181e500721bb4000856d005200bc561804f029d00be04f802e804b007400d8009000a00942fd8012804b0024002814f000e038c0128005144e17ec004401f803e0182013c01f004d00c600f86d4805f007c3f0402d803e1232014c01f06dd))) (q (ReplayFast.packedGroup 2 0x1ef408287c5001e1e9200ac0190022005400bc56d004a000c376806303ca0124261801f009e2b542b78028801b0034008c0a9004900360068011004215bc00b4021804a018c001800d002207940a78015804a00e4376808501350046012800300c615bc0a1802b052e009401c86ed0141003e0198014801b) (q (ReplayFast.packedGroup 1 0x1c0028001001701b400140078bf6000c009800b000e032404c813511f5002e001806d01e9000e005800d0002009400180630ada004400b80150f76) (ReplayFast.packedGroup 0 0x80030036002a001c003003a0022001c003018a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21044 : (runProg 6 (evenMask 217) (s21044,get4 s21044 0) p21044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h99 h112 h116 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u48 := (R u112 Z2454 112)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s21044 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4899 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R Z5788 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z7576 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z297,(R Z5340 u96 96),Z297,Z297⟩,⟨Z1235,Z6793,Z1235,Z1235⟩,⟨(R u99 Z2226 99),(R Z7813 u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3589⟩,⟨⟨(R Z492 u76 76),(R Z5507 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1424,Z6909,Z1424,Z1424⟩,Z2556,Z3864⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R Z5642 u96 96) u127 127),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R u99 Z1799 99),Z7158,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2830,Z4716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4989 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5853,Z1079,Z1079⟩,⟨(R Z2055 u48 48),(R Z7610 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3384⟩,⟨⟨(R u7 Z335 7),(R Z5381 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u58 58),(R Z6816 u116 116),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R Z2264 u48 48),Z3670⟩,⟨⟨Z554,(R Z5576 u127 127),Z554,Z554⟩,⟨Z1553,Z6961,Z1553,Z1553⟩,(R u99 Z2651 99),(R Z4204 u96 96)⟩,⟨⟨Z864,Z5667,Z864,Z864⟩,⟨Z1836,Z7266,Z1836,Z1836⟩,Z2897,(R (R Z4798 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5234 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z5872 u127 127),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z7703 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3441⟩,⟨⟨Z387,Z5421,Z387,Z387⟩,⟨Z1372,(R Z6846 u116 116),Z1372,Z1372⟩,(R (R Z2318 u46 46) u61 61),Z3733⟩,⟨⟨Z644,(R Z5599 u96 96),Z644,Z644⟩,⟨(R u65 Z1694 65),Z7003,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2680,(R Z4427 u96 96)⟩,⟨⟨(R u20 Z926 20),(R Z5706 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1894,Z7372,Z1894,Z1894⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4835 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5276 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z6744,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R Z7768 u116 116),Z2164,Z2164⟩,Z3521⟩,⟨⟨Z453,Z5443,Z453,Z453⟩,⟨Z1397,(R Z6876 u116 116),Z1397,Z1397⟩,(R u112 Z2434 112),Z3792⟩,⟨⟨(R u7 Z716 7),(R Z5619 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z7096,Z1746,Z1746⟩,Z2761,Z4539⟩,⟨⟨(R u20 Z979 20),Z5757,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7520 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 Z3077 64),(R Z4860 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4939 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R Z5806 u127 127),Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z7588,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3351⟩,⟨⟨(R u7 Z317 7),(R Z5344 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),Z6797,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z7833,Z2238,Z2238⟩,Z3613⟩,⟨⟨Z518,(R Z5511 u96 96),Z518,Z518⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6921,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R (R Z2581 u54 54) u58 58),Z3880⟩,⟨⟨(R u1 Z817 1),(R Z5647 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7204,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2857,(R (R Z4738 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5020 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5857,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u112 Z2064 112),Z7637,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3390⟩,⟨⟨(R u7 Z341 7),Z5394,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1317,Z6823,Z1317,Z1317⟩,Z2271,Z3690⟩,⟨⟨(R Z569 u16 16),(R Z5586 u127 127),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1564,Z6971,Z1564,Z1564⟩,(R u99 Z2659 99),Z4243⟩,⟨⟨Z882,(R Z5679 u127 127),Z882,Z882⟩,⟨Z1844,(R Z7285 u116 116),Z1844,Z1844⟩,(R u57 Z2939 57),(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5238 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z6718,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z7725 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3449⟩,⟨⟨(R u65 Z415 65),Z5429,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z6854 u116 116),Z1376,Z1376⟩,Z2336,Z3754⟩,⟨⟨Z651,(R Z5605 u96 96),Z651,Z651⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7024,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u20 Z2685 20),(R Z4447 u96 96)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5716 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1919,(R Z7393 u116 116),Z1919,Z1919⟩,(R u57 Z3022 57),(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5290,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,Z6751,Z1177,Z1177⟩,⟨(R (R Z2183 u110 110) u122 122),Z7775,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3531⟩,⟨⟨Z462,Z5469,Z462,Z462⟩,⟨(R u20 Z1402 20),(R Z6883 u116 116),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u112 (R u80 Z2498 80) 112),Z3808⟩,⟨⟨(R u7 Z723 7),(R Z5623 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z7105 u116 116),Z1755,Z1755⟩,(R u126 (R u118 Z2806 118) 126),Z4575⟩,⟨⟨(R u20 Z983 20),(R Z5767 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u118 Z1956 118),Z7527,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4953 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,(R Z5815 u127 127),Z1067,Z1067⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7593,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3359⟩,⟨⟨(R u71 Z322 71),(R Z5349 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z6805,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2246,(R Z7846 u116 116),Z2246,Z2246⟩,Z3635⟩,⟨⟨Z538,(R Z5517 u96 96),Z538,Z538⟩,⟨(R (R Z1472 u30 30) u61 61),Z6947,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2586 u54 54) u58 58),(R Z4020 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5651 u96 96) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z7223,Z1818,Z1818⟩,(R Z2872 u127 127),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5196,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1106 118),(R Z5862 u127 127),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u112 Z2073 112),(R Z7650 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3420⟩,⟨⟨(R u71 Z363 71),(R Z5407 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6829,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u112 Z2279 112),Z3708⟩,⟨⟨Z620,(R Z5590 u96 96),Z620,Z620⟩,⟨(R (R Z1601 u96 96) u127 127),Z6978,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2669,Z4291⟩,⟨⟨Z908,Z5696,Z908,Z908⟩,⟨(R u99 Z1849 99),Z7316,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u57 Z2947 57),(R (R Z4826 u76 76) u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5245 u96 96),Z163,Z163⟩,⟨(R u7 Z1148 7),Z6725,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,Z7743,Z2131,Z2131⟩,Z3455⟩,⟨⟨(R u65 Z424 65),(R Z5434 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z6859,Z1389,Z1389⟩,(R (R Z2346 u110 110) u125 125),Z3775⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5609 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z7044,Z1723,Z1723⟩,(R (R Z2740 u54 54) u61 61),(R Z4463 u96 96)⟩,⟨⟨(R u20 Z971 20),Z5741,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1923,Z7500,Z1923,Z1923⟩,(R u57 Z3034 57),(R Z4844 u76 76)⟩⟩,⟨⟨⟨Z267,Z5308,Z267,Z267⟩,⟨Z1197,Z6756,Z1197,Z1197⟩,⟨(R (R Z2188 u110 110) u122 122),Z7793,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3564⟩,⟨⟨Z476,Z5494,Z476,Z476⟩,⟨Z1406,Z6891,Z1406,Z1406⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5628 u96 96),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1760,(R Z7126 u116 116),Z1760,Z1760⟩,(R u126 (R u118 Z2813 118) 126),Z4639⟩,⟨⟨(R u20 Z987 20),(R Z5778 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1963,(R Z7537 u116 116),Z1963,Z1963⟩,(R u64 Z3221 64),(R (R Z4882 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4980 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,Z5833,Z1074,Z1074⟩,⟨Z2042,Z7601,Z2042,Z2042⟩,Z3376⟩,⟨⟨(R u71 Z330 71),Z5367,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z6809,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2256,Z3658⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5531 u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6953,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2613,Z4116⟩,⟨⟨(R u65 Z853 65),Z5659,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,(R Z7246 u116 116),Z1832,Z1832⟩,(R Z2877 u127 127),(R Z4784 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5209 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 Z1115 118),(R Z5868 u127 127),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u57 Z2086 57),(R Z7687 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨(R u71 Z367 71),(R Z5416 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z6837 u116 116),Z1341,Z1341⟩,(R Z2292 u76 76),Z3715⟩,⟨⟨Z628,(R Z5595 u96 96),Z628,Z628⟩,⟨(R (R Z1627 u16 16) u30 30),Z6987,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,(R u20 Z2675 20),Z4408⟩,⟨⟨(R Z914 u84 84),(R Z5701 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1870 u116 116),Z7337,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z2957 121),(R (R Z4830 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5266,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z6735,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7759,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3509⟩,⟨⟨(R u65 Z431 65),(R Z5439 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z6869,Z1393,Z1393⟩,(R Z2423 u48 48),Z3782⟩,⟨⟨Z683,(R Z5614 u96 96),Z683,Z683⟩,⟨Z1734,Z7083,Z1734,Z1734⟩,(R u118 Z2748 118),Z4499⟩,⟨⟨(R u20 Z975 20),Z5748,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1931,(R Z7510 u116 116),Z1931,Z1931⟩,(R u121 Z3058 121),(R Z4849 u76 76)⟩⟩,⟨⟨⟨Z291,(R Z5312 u127 127),Z291,Z291⟩,⟨(R Z1231 u84 84),Z6771,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 Z2217 99),Z7808,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3570⟩,⟨⟨Z486,Z5500,Z486,Z486⟩,⟨Z1410,(R Z6899 u116 116),Z1410,Z1410⟩,(R u121 Z2544 121),Z3854⟩,⟨⟨(R u71 Z746 71),(R Z5638 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z7143 u116 116),Z1764,Z1764⟩,(R u118 Z2821 118),(R Z4691 u127 127)⟩,⟨⟨(R u20 Z992 20),Z5783,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1977,Z7556,Z1977,Z1977⟩,(R u64 (R u62 Z3266 62) 64),(R Z4895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4900 u76 76) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1044,Z5793,Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z7578,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328⟩,⟨⟨Z298,(R Z5341 u96 96),Z298,Z298⟩,⟨(R u57 Z1239 57),Z6794,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2230 99),Z7814,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3591⟩,⟨⟨Z503,(R Z5508 u127 127),Z503,Z503⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6911,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z2560,Z3866⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z5644 u96 96),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u99 Z1805 99),(R Z7165 u116 116),(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2836,(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4990 u96 96) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z5854,Z1082,Z1082⟩,⟨(R Z2056 u48 48),(R Z7621 u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3385⟩,⟨⟨(R u7 Z337 7),Z5382,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6817,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2268 u48 48),Z3675⟩,⟨⟨Z555,(R Z5580 u127 127),Z555,Z555⟩,⟨Z1554,Z6963,Z1554,Z1554⟩,(R u99 Z2655 99),Z4211⟩,⟨⟨(R u20 Z875 20),Z5670,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1837,Z7267,Z1837,Z1837⟩,(R u118 Z2908 118),(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5235 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z6713,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z7704,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443⟩,⟨⟨(R u1 Z389 1),Z5425,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z6848,Z1373,Z1373⟩,(R (R Z2319 u46 46) u61 61),Z3737⟩,⟨⟨Z646,(R Z5600 u96 96),Z646,Z646⟩,⟨(R u65 Z1695 65),Z7010,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u20 Z2681 20),(R Z4431 u96 96)⟩,⟨⟨Z943,(R Z5707 u127 127),Z943,Z943⟩,⟨Z1899,(R Z7375 u116 116),Z1899,Z1899⟩,(R u57 Z3019 57),(R (R Z4836 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5282,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z6745,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z7771,Z2166,Z2166⟩,Z3524⟩,⟨⟨Z456,(R Z5453 u127 127),Z456,Z456⟩,⟨Z1398,(R Z6879 u116 116),Z1398,Z1398⟩,(R Z2453 u127 127),Z3801⟩,⟨⟨(R u7 Z719 7),(R Z5620 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,Z7097,Z1749,Z1749⟩,(R Z2771 u125 125),Z4543⟩,⟨⟨(R u20 Z980 20),Z5759,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1951,Z7523,Z1951,Z1951⟩,(R Z3095 u58 58),(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4944,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,(R Z5810 u127 127),Z1053,Z1053⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7589,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3352⟩,⟨⟨(R u71 Z318 71),(R Z5346 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1268 121),Z6798,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z7835 u116 116),Z2242,Z2242⟩,Z3615⟩,⟨⟨Z519,(R Z5513 u96 96),Z519,Z519⟩,⟨Z1447,Z6924,Z1447,Z1447⟩,(R (R Z2582 u54 54) u58 58),Z3881⟩,⟨⟨(R u1 Z823 1),(R Z5648 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z7205,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2858,(R (R Z4750 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5055 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5859 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u112 Z2067 112),(R Z7641 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3412⟩,⟨⟨(R u7 Z344 7),Z5395,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1322,Z6824,Z1322,Z1322⟩,(R u112 Z2273 112),Z3691⟩,⟨⟨(R Z572 u16 16),(R Z5587 u96 96),(R Z572 u16 16),(R Z572 u16 16)⟩,⟨Z1566,Z6973,Z1566,Z1566⟩,(R Z2661 u116 116),Z4248⟩,⟨⟨Z895,Z5685,Z895,Z895⟩,⟨(R u99 Z1845 99),(R Z7288 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u57 Z2941 57),(R (R Z4812 u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5239 u96 96),Z141,Z141⟩,⟨(R u7 Z1143 7),Z6719,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z7728 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3451⟩,⟨⟨(R u65 Z418 65),(R Z5431 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,Z6855,Z1379,Z1379⟩,(R (R Z2342 u110 110) u125 125),Z3756⟩,⟨⟨Z652,(R Z5606 u96 96),Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z7025 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u20 Z2686 20),(R Z4451 u96 96)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5724 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1920,Z7490,Z1920,Z1920⟩,(R u57 Z3029 57),(R Z4840 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5291 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z6753,Z1182,Z1182⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7789 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3533⟩,⟨⟨Z466,(R Z5472 u127 127),Z466,Z466⟩,⟨(R u20 Z1403 20),Z6887,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R (R u112 (R Z2501 u110 110) 112) u128 128),Z3809⟩,⟨⟨(R u7 Z725 7),(R (R Z5624 u96 96) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z7107,Z1756,Z1756⟩,(R u126 (R u118 Z2807 118) 126),Z4579⟩,⟨⟨(R u20 Z984 20),Z5774,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1957,(R Z7529 u116 116),Z1957,Z1957⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4867 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4965 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5816 u127 127),Z1070,Z1070⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7594,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3372⟩,⟨⟨(R u71 Z324 71),(R Z5350 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z6806,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R Z7848 u116 116),Z2250,Z2250⟩,Z3637⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5518 u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1484,Z6949,Z1484,Z1484⟩,Z2596,(R Z4035 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5652 u96 96) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z7225 u116 116),Z1829,Z1829⟩,(R Z2873 u127 127),(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5205,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u118 Z1109 118),Z5864,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u112 Z2076 112),(R Z7676 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3422⟩,⟨⟨(R u71 Z364 71),(R Z5411 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1338 u122 122),Z6830,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u112 Z2280 112),Z3710⟩,⟨⟨Z621,(R Z5592 u96 96),Z621,Z621⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6980 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u20 Z2670 20),Z4299⟩,⟨⟨Z910,(R Z5697 u127 127),Z910,Z910⟩,⟨(R u99 Z1851 99),Z7322,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4827 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5246 u96 96) u127 127),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z6726,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z7746 u116 116),Z2136,Z2136⟩,Z3456⟩,⟨⟨(R u65 Z427 65),(R Z5435 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z6860,Z1390,Z1390⟩,(R Z2347 u125 125),Z3776⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5611 u96 96),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1724,(R Z7051 u116 116),Z1724,Z1724⟩,(R (R Z2741 u54 54) u61 61),(R Z4464 u96 96)⟩,⟨⟨(R u20 Z972 20),(R Z5742 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1924,Z7502,Z1924,Z1924⟩,(R u121 Z3046 121),(R Z4845 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z5309 u127 127),Z268,Z268⟩,⟨(R u20 Z1200 20),Z6759,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2189,(R Z7796 u116 116),Z2189,Z2189⟩,Z3566⟩,⟨⟨Z483,Z5496,Z483,Z483⟩,⟨Z1407,Z6893,Z1407,Z1407⟩,(R u121 Z2535 121),Z3833⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5629 u96 96),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1761,Z7129,Z1761,Z1761⟩,(R u126 (R u118 Z2815 118) 126),Z4644⟩,⟨⟨(R u20 Z988 20),Z5779,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u118 Z1966 118),Z7540,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3231,(R Z4891 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4981 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R Z5834 u127 127),Z1075,Z1075⟩,⟨(R Z2052 u48 48),(R Z7603 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3378⟩,⟨⟨(R u71 Z331 71),Z5371,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,Z6812,Z1288,Z1288⟩,Z2257,Z3661⟩,⟨⟨(R Z545 u67 67),(R Z5541 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6955,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2634 u35 35),(R Z4119 u127 127)⟩,⟨⟨(R u65 Z854 65),Z5660,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z7253,Z1833,Z1833⟩,Z2878,(R (R Z4786 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 Z1118 118),Z5869,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u57 Z2089 57),Z7688,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3430⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5417 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1363,Z6839,Z1363,Z1363⟩,Z2295,Z3719⟩,⟨⟨Z631,(R Z5596 u96 96),Z631,Z631⟩,⟨(R u1 Z1666 1),(R Z6990 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u20 Z2676 20),Z4411⟩,⟨⟨Z915,Z5702,Z915,Z915⟩,⟨Z1871,Z7339,Z1871,Z1871⟩,(R u121 Z2961 121),(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z5267 u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z6737,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u58 58),(R Z7761 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3512⟩,⟨⟨Z436,(R Z5440 u96 96),Z436,Z436⟩,⟨Z1394,(R Z6872 u116 116),Z1394,Z1394⟩,(R u112 Z2428 112),Z3783⟩,⟨⟨(R u80 Z689 80),(R Z5615 u96 96),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1738,Z7084,Z1738,Z1738⟩,(R u118 Z2749 118),Z4503⟩,⟨⟨(R u20 Z976 20),(R Z5749 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1937,Z7512,Z1937,Z1937⟩,(R u121 Z3059 121),(R Z4853 u76 76)⟩⟩,⟨⟨⟨Z294,(R Z5314 u96 96),Z294,Z294⟩,⟨(R Z1232 u96 96),Z6773,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u99 Z2220 99),Z7809,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3574⟩,⟨⟨(R Z488 u76 76),(R Z5502 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u20 Z1411 20),Z6903,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u121 Z2547 121),Z3858⟩,⟨⟨(R u71 Z748 71),(R Z5639 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1793 99),Z7146,(R u99 Z1793 99),(R u99 Z1793 99)⟩,Z2825,(R Z4707 u127 127)⟩,⟨⟨(R u20 Z994 20),Z5784,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u7 Z1981 7),Z7557,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u64 (R u62 Z3268 62) 64),(R Z4896 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4902 u76 76) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,Z5794,Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z7579,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3339⟩,⟨⟨(R u7 Z302 7),(R Z5342 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1242 57),Z6795,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u99 Z2232 99),(R Z7815 u116 116),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3593⟩,⟨⟨Z514,(R Z5509 u96 96),Z514,Z514⟩,⟨(R (R Z1443 u76 76) u96 96),Z6912,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,Z2563,Z3868⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z5645 u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨(R u99 Z1808 99),(R Z7168 u116 116),(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2850,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5001 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z5855,Z1088,Z1088⟩,⟨Z2059,(R Z7625 u116 116),Z2059,Z2059⟩,Z3386⟩,⟨⟨(R u7 Z338 7),Z5391,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6818,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u112 Z2269 112),Z3677⟩,⟨⟨Z561,(R Z5583 u127 127),Z561,Z561⟩,⟨Z1557,Z6965,Z1557,Z1557⟩,(R u99 Z2656 99),Z4231⟩,⟨⟨(R u20 Z877 20),(R Z5671 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1838,(R Z7270 u116 116),Z1838,Z1838⟩,(R u118 Z2920 118),(R (R Z4800 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5236 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z6715,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z7706,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩,⟨⟨(R u1 Z392 1),Z5426,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,Z6851,Z1374,Z1374⟩,(R (R Z2320 u46 46) u61 61),Z3738⟩,⟨⟨Z647,(R Z5602 u96 96),Z647,Z647⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7022,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u20 Z2682 20),(R Z4435 u96 96)⟩,⟨⟨Z958,Z5712,Z958,Z958⟩,⟨Z1902,Z7384,Z1902,Z1902⟩,(R u57 Z3020 57),(R (R (R Z4837 u76 76) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5283,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6746 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z7772,Z2171,Z2171⟩,Z3527⟩,⟨⟨Z459,Z5458,Z459,Z459⟩,⟨(R u20 Z1399 20),Z6880,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u112 (R u80 Z2487 80) 112),Z3805⟩,⟨⟨(R u7 Z720 7),(R Z5621 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,Z7098,Z1752,Z1752⟩,(R u126 (R u118 Z2800 118) 126),Z4548⟩,⟨⟨(R u20 Z981 20),(R Z5760 u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u118 Z1953 118),Z7525,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3107,(R Z4863 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4951 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,Z5812,Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z7591,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨(R u71 Z320 71),(R Z5347 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),Z6800,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,(R Z7838 u116 116),Z2244,Z2244⟩,Z3620⟩,⟨⟨Z531,(R Z5515 u96 96),Z531,Z531⟩,⟨Z1461,Z6926,Z1461,Z1461⟩,(R Z2584 u58 58),(R Z3991 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5649 u96 96) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z7211,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2863,(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5056 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5860,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u112 Z2070 112),Z7646,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3413⟩,⟨⟨(R u71 Z361 71),(R Z5396 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1328,(R Z6827 u116 116),Z1328,Z1328⟩,(R u112 Z2274 112),Z3696⟩,⟨⟨Z599,(R Z5588 u96 96),Z599,Z599⟩,⟨Z1590,Z6974,Z1590,Z1590⟩,Z2667,(R Z4251 u127 127)⟩,⟨⟨Z899,(R Z5686 u127 127),Z899,Z899⟩,⟨(R u99 Z1846 99),Z7308,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u57 Z2945 57),(R (R Z4813 u76 76) u96 96)⟩⟩,⟨⟨⟨Z159,(R Z5241 u96 96),Z159,Z159⟩,⟨(R u7 Z1145 7),Z6720,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z7732 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3452⟩,⟨⟨(R u65 Z421 65),(R Z5432 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z6857,Z1386,Z1386⟩,(R (R Z2344 u110 110) u125 125),Z3757⟩,⟨⟨Z657,(R (R Z5607 u96 96) u127 127),Z657,Z657⟩,⟨(R u65 Z1704 65),Z7026,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2719,(R Z4455 u96 96)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5731 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1921,Z7491,Z1921,Z1921⟩,(R u57 Z3030 57),(R Z4841 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5300,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1193 20),Z6754,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2186 u122 122),Z7790,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3534⟩,⟨⟨Z472,Z5485,Z472,Z472⟩,⟨Z1404,Z6888,Z1404,Z1404⟩,(R u57 Z2509 57),Z3823⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5626 u96 96),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1758,Z7119,Z1758,Z1758⟩,(R u126 (R u118 Z2809 118) 126),(R Z4587 u127 127)⟩,⟨⟨(R u20 Z985 20),Z5776,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u118 Z1960 118),Z7530,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4875 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4966 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,(R Z5827 u127 127),Z1072,Z1072⟩,⟨(R u71 Z2023 71),(R Z7595 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨(R u71 Z325 71),(R (R Z5351 u96 96) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z6807,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,(R Z7849 u116 116),Z2251,Z2251⟩,Z3641⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5519 u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1485,Z6950,Z1485,Z1485⟩,(R u118 Z2605 118),(R Z4071 u96 96)⟩,⟨⟨(R u65 Z849 65),Z5657,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z7227,Z1830,Z1830⟩,(R Z2875 u127 127),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5207 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 Z1112 118),Z5866,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2079,(R Z7680 u116 116),Z2079,Z2079⟩,Z3424⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5413,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6833,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2282,Z3712⟩,⟨⟨Z625,(R Z5593 u96 96),Z625,Z625⟩,⟨(R (R Z1603 u96 96) u127 127),Z6983,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2672,Z4303⟩,⟨⟨(R Z912 u84 84),Z5698,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u99 Z1853 99),Z7326,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u121 Z2955 121),(R (R Z4828 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5248,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1158 71),(R Z6729 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z7755,Z2151,Z2151⟩,Z3501⟩,⟨⟨(R u65 Z428 65),(R Z5437 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z6861 u116 116),Z1391,Z1391⟩,Z2401,Z3778⟩,⟨⟨(R u80 Z679 80),(R Z5612 u96 96),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1726,Z7056,Z1726,Z1726⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R u20 Z973 20),Z5744,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1925,Z7503,Z1925,Z1925⟩,(R u121 Z3047 121),(R Z4846 u76 76)⟩⟩,⟨⟨⟨Z269,Z5310,Z269,Z269⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6762 u116 116),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2196,Z7803,Z2196,Z2196⟩,Z3568⟩,⟨⟨Z484,Z5497,Z484,Z484⟩,⟨(R u20 Z1408 20),Z6895,(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R u121 Z2541 121),Z3837⟩,⟨⟨(R u71 Z742 71),(R Z5630 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z7132,Z1762,Z1762⟩,(R u126 (R u118 Z2816 118) 126),Z4679⟩,⟨⟨(R u20 Z989 20),Z5780,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u118 Z1969 118),(R Z7544 u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z3237 u61 61),(R Z4892 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4983 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5836 u127 127),Z1076,Z1076⟩,⟨Z2053,Z7604,Z2053,Z2053⟩,Z3380⟩,⟨⟨(R u71 Z332 71),(R Z5372 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6813,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2258,Z3663⟩,⟨⟨Z548,(R Z5550 u127 127),Z548,Z548⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6957 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2635,Z4191⟩,⟨⟨(R u65 Z856 65),Z5661,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z7261,Z1834,Z1834⟩,Z2884,(R Z4791 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5221 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u118 Z1121 118),(R Z5870 u127 127),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u57 Z2095 57),Z7691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3433⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5419,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1368,Z6840,Z1368,Z1368⟩,Z2310,Z3729⟩,⟨⟨Z632,(R (R Z5597 u96 96) u127 127),Z632,Z632⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6995,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2678,Z4416⟩,⟨⟨(R Z916 u84 84),(R Z5704 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1879,Z7358,Z1879,Z1879⟩,(R u121 Z2962 121),(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5274,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z6738,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7764 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3515⟩,⟨⟨Z440,(R Z5441 u96 96),Z440,Z440⟩,⟨Z1395,Z6874,Z1395,Z1395⟩,(R u112 Z2429 112),Z3784⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5616 u96 96) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1740,Z7085,Z1740,Z1740⟩,(R u118 Z2751 118),(R Z4511 u127 127)⟩,⟨⟨(R u20 Z977 20),(R Z5751 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7513,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z3060 121),(R Z4857 u76 76)⟩⟩,⟨⟨⟨Z295,Z5319,Z295,Z295⟩,⟨(R (R Z1233 u84 84) u96 96),Z6774,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u99 Z2223 99),(R Z7810 u116 116),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3577⟩,⟨⟨(R Z489 u76 76),Z5504,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u20 Z1412 20),Z6905,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u121 Z2548 121),Z3859⟩,⟨⟨(R u71 Z749 71),(R Z5640 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1794 99),Z7147,(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2826,Z4711⟩,⟨⟨(R u20 Z996 20),(R Z5785 u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u7 Z1986 7),(R Z7566 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z4897 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4903 u76 76) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R Z5795 u127 127),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7586 u116 116),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3341⟩,⟨⟨(R u7 Z304 7),(R Z5343 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),Z6796,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2233 99),(R Z7817 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3594⟩,⟨⟨Z515,(R Z5510 u96 96),Z515,Z515⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6920,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z2576,Z3875⟩,⟨⟨(R u1 Z814 1),(R (R Z5646 u96 96) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z7203,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2852,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5013,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5856 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u112 Z2061 112),(R Z7632 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3388⟩,⟨⟨(R u7 Z340 7),Z5392,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1316,Z6821,Z1316,Z1316⟩,Z2270,Z3689⟩,⟨⟨Z566,(R Z5585 u127 127),Z566,Z566⟩,⟨Z1560,(R Z6969 u116 116),Z1560,Z1560⟩,(R u99 Z2658 99),Z4239⟩,⟨⟨(R u20 Z879 20),Z5677,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1842 u35 35),Z7278,(R Z1842 u35 35),(R Z1842 u35 35)⟩,(R (R Z2929 u116 116) u128 128),(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5237 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z6717,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z7710 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3446⟩,⟨⟨(R u1 Z398 1),Z5428,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z6852,Z1375,Z1375⟩,Z2332,Z3739⟩,⟨⟨Z649,(R Z5604 u96 96),Z649,Z649⟩,⟨(R u99 (R u65 Z1700 65) 99),Z7023,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u20 Z2684 20),(R Z4439 u96 96)⟩,⟨⟨Z961,Z5715,Z961,Z961⟩,⟨Z1911,(R Z7390 u116 116),Z1911,Z1911⟩,(R u57 Z3021 57),(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5289,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z6747,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,(R Z7774 u116 116),Z2177,Z2177⟩,Z3530⟩,⟨⟨Z461,(R Z5463 u127 127),Z461,Z461⟩,⟨Z1401,(R Z6881 u116 116),Z1401,Z1401⟩,(R u112 (R u80 Z2489 80) 112),Z3806⟩,⟨⟨(R u7 Z722 7),(R Z5622 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,Z7103,Z1753,Z1753⟩,(R u126 (R u118 Z2803 118) 126),(R Z4551 u127 127)⟩,⟨⟨(R u20 Z982 20),Z5766,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1954,Z7526,Z1954,Z1954⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4864 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4952,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z5813 u127 127),Z1064,Z1064⟩,⟨(R u71 Z2019 71),Z7592,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3355⟩,⟨⟨(R u71 Z321 71),(R Z5348 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R Z6804 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z7844 u116 116),Z2245,Z2245⟩,Z3633⟩,⟨⟨Z535,(R Z5516 u96 96),Z535,Z535⟩,⟨(R (R Z1469 u30 30) u61 61),Z6928,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5650 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z7217,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2864,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5195 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5861 u127 127),Z1103,Z1103⟩,⟨Z2072,Z7648,Z2072,Z2072⟩,Z3415⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5405,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6828,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2276,Z3707⟩,⟨⟨Z609,(R Z5589 u96 96),Z609,Z609⟩,⟨Z1591,Z6976,Z1591,Z1591⟩,Z2668,Z4271⟩,⟨⟨Z907,Z5695,Z907,Z907⟩,⟨(R u99 Z1848 99),Z7314,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u57 Z2946 57),(R (R Z4825 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5244 u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1146 7),Z6723,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z7739 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3454⟩,⟨⟨(R u65 Z422 65),(R Z5433 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z6858,Z1388,Z1388⟩,(R (R Z2345 u110 110) u125 125),Z3763⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5608 u96 96),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1712,(R Z7032 u116 116),Z1712,Z1712⟩,Z2735,(R Z4459 u96 96)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5738,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1922,(R Z7499 u116 116),Z1922,Z1922⟩,(R u57 Z3033 57),(R Z4843 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5302 u127 127),Z247,Z247⟩,⟨(R u20 Z1195 20),Z6755,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7792 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3563⟩,⟨⟨Z473,(R Z5487 u127 127),Z473,Z473⟩,⟨(R u20 Z1405 20),Z6890,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u57 Z2512 57),Z3824⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5627 u96 96),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1759,Z7124,Z1759,Z1759⟩,(R u126 (R u118 Z2812 118) 126),Z4635⟩,⟨⟨(R u20 Z986 20),Z5777,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u118 Z1962 118),Z7533,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u64 Z3220 64),(R Z4880 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4978 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,(R Z5831 u127 127),Z1073,Z1073⟩,⟨Z2030,Z7596,Z2030,Z2030⟩,Z3375⟩,⟨⟨(R u71 Z326 71),(R Z5362 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z6808,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,(R Z7851 u116 116),Z2252,Z2252⟩,Z3653⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5520 u96 96) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1487,Z6951,Z1487,Z1487⟩,(R (R Z2610 u116 116) u122 122),Z4111⟩,⟨⟨(R u65 Z851 65),Z5658,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z7244,Z1831,Z1831⟩,(R Z2876 u127 127),(R (R Z4783 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5208,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z5867 u127 127),Z1114,Z1114⟩,⟨Z2083,(R Z7683 u116 116),Z2083,Z2083⟩,Z3425⟩,⟨⟨(R u71 Z366 71),(R Z5414 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6835,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u112 Z2285 112),Z3713⟩,⟨⟨Z626,(R Z5594 u96 96),Z626,Z626⟩,⟨(R (R Z1604 u96 96) u127 127),Z6986,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u20 Z2673 20),(R Z4311 u127 127)⟩,⟨⟨(R Z913 u84 84),Z5699,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1859,Z7335,Z1859,Z1859⟩,(R u121 Z2956 121),(R (R Z4829 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5257 u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),Z6734,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7757 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3503⟩,⟨⟨(R u65 Z430 65),(R Z5438 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z6862,Z1392,Z1392⟩,Z2413,Z3780⟩,⟨⟨(R u80 Z680 80),(R Z5613 u96 96),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1729,Z7062,Z1729,Z1729⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R u20 Z974 20),Z5747,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1928,Z7506,Z1928,Z1928⟩,(R u121 Z3048 121),(R (R Z4848 u76 76) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5311 u127 127),Z270,Z270⟩,⟨(R (R Z1230 u84 84) u96 96),Z6767,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2212,(R Z7806 u116 116),Z2212,Z2212⟩,Z3569⟩,⟨⟨Z485,(R Z5498 u127 127),Z485,Z485⟩,⟨(R u20 Z1409 20),Z6896,(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u121 Z2542 121),Z3840⟩,⟨⟨(R u71 Z745 71),(R (R Z5631 u96 96) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z7141,Z1763,Z1763⟩,(R u126 (R u118 Z2818 118) 126),Z4683⟩,⟨⟨(R u20 Z990 20),(R Z5782 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1972 u110 110),Z7553,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z4893 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4985 u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1077,(R Z5837 u127 127),Z1077,Z1077⟩,⟨(R Z2054 u48 48),Z7607,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3382⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5374,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6814,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2262,Z3665⟩,⟨⟨Z550,Z5575,Z550,Z550⟩,⟨(R (R Z1498 u94 94) u125 125),Z6960,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2637 u35 35),(R Z4203 u96 96)⟩,⟨⟨Z859,(R Z5662 u127 127),Z859,Z859⟩,⟨Z1835,(R Z7263 u116 116),Z1835,Z1835⟩,Z2888,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5222 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R Z5871 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),(R Z7695 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3439⟩,⟨⟨(R u71 Z370 71),Z5420,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,Z6843,Z1369,Z1369⟩,(R (R Z2316 u46 46) u61 61),Z3732⟩,⟨⟨Z635,(R Z5598 u96 96),Z635,Z635⟩,⟨(R u65 Z1692 65),Z6997,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u20 Z2679 20),(R Z4423 u96 96)⟩,⟨⟨Z917,Z5705,Z917,Z917⟩,⟨Z1893,Z7371,Z1893,Z1893⟩,(R u121 Z2963 121),(R (R Z4834 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5275,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z6739,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7765,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3517⟩,⟨⟨Z452,(R (R Z5442 u96 96) u127 127),Z452,Z452⟩,⟨(R u20 Z1396 20),Z6875,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u112 Z2431 112),Z3789⟩,⟨⟨Z705,(R Z5617 u96 96),Z705,Z705⟩,⟨Z1743,Z7086,Z1743,Z1743⟩,(R u118 Z2755 118),Z4531⟩,⟨⟨(R u20 Z978 20),(R Z5752 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7516,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3071,(R (R Z4858 u76 76) u127 127)⟩⟩,⟨⟨⟨Z296,Z5338,Z296,Z296⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z6777 u116 116),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u99 Z2224 99),Z7812,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3579⟩,⟨⟨(R Z490 u76 76),(R Z5505 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u20 Z1414 20),Z6906,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u121 Z2551 121),Z3861⟩,⟨⟨(R u71 Z751 71),(R Z5641 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1797 99),(R Z7150 u116 116),(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2827,Z4715⟩,⟨⟨Z1023,(R Z5787 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z7568,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u64 (R u62 Z3277 62) 64),(R Z4898 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21044 ok21044)
